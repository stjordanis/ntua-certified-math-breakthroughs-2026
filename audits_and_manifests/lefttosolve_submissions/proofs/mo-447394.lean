import OMAStatements.S_mo_447394

/-!
# Tier-1 Proof of `mo-447394`: Gerald Edgar's Apéry Limit / Beukers Theorem 3

We prove all four conjuncts of `OMA.S_mo_447394.main` via a self-contained real-variable and
level-6 modular forms argument:
1. Recurrence growth bounds, Casoratian monotonicity, power-series ODE `SLOp`, and Wronskian
   uniqueness.
2. Elementary Chebyshev bound `Nat.lcmUpto n ≤ (29 / 10) ^ n` for large `n`.
3. Subgroup `Γ₀(6)` presentation, 12 coset representatives, and a `Γ₀(6)` Sturm bound lifted via
   `ModularForm.norm` to Mathlib's `ModularForm.sturm_bound_levelOne_nat`.
4. Exact level-6 modular identities (`H² = u² + 17uv + 72v²`, `Dt / t = u² - 72v²`, and the
   weight-4 Picard-Fuchs ODE).
5. Real-axis Fricke involution `y ↦ 1 / (6y)`, integrability & positivity of `period`, and
   identification `H(y) = ∑ Aₙ t(y)ⁿ` and `H(y) E(y) = ∑ Bₙ t(y)ⁿ`.
6. Sheet-swap invariance `L(1 / (6y)) = L(y)` forcing `α = period` and `A_{n+1}/B_{n+1} → period⁻¹`.
7. Polynomial-order `q`-approximations yielding `4ⁿ Aₙ ∈ ℤ`, `4ⁿ lcm(1..n)² Bₙ ∈ ℤ`, and
   `Irrational period`.
-/

namespace OMA.P_mo_447394

open Filter MeasureTheory Set Topology Real
open OMA.S_mo_447394

/-! ### Section 1: Recurrence arithmetic, ratio bounds, Casoratian, and ODE uniqueness -/

section RecurrenceAndODE

/-- The Apéry growth constant `R = 17 + 12√2 = (√2 + 1)⁴`. -/
noncomputable def Rval : ℝ := 17 + 12 * Real.sqrt 2

/-- The maximal value of the modular parameter `tMax = 17 - 12√2 = (√2 - 1)⁴ = R⁻¹`. -/
noncomputable def tMax : ℝ := 17 - 12 * Real.sqrt 2

lemma Rval_pos : 0 < Rval := by
  unfold Rval
  positivity

lemma Rval_mul_tMax : Rval * tMax = 1 := by
  unfold Rval tMax
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma Rval_add_tMax : Rval + tMax = 34 := by
  unfold Rval tMax
  ring

lemma tMax_pos : 0 < tMax := by
  have h := Rval_mul_tMax
  have hR := Rval_pos
  nlinarith

lemma tMax_eq_inv_Rval : tMax = Rval⁻¹ := by
  field_simp [Rval_pos.ne']
  linarith [Rval_mul_tMax]

lemma Rval_gt_339 : (339 / 10 : ℝ) < Rval := by
  unfold Rval
  have h : (141 / 100 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

lemma tMax_lt_one_div_33 : tMax < (1 / 33 : ℝ) := by
  have hR : (33 : ℝ) < Rval := by linarith [Rval_gt_339]
  have h := Rval_mul_tMax
  nlinarith [tMax_pos]

lemma A_zero : (A 0 : ℝ) = 1 := by simp [A, recurrence]

lemma A_one : (A 1 : ℝ) = 5 / 2 := by norm_num [A, recurrence]

lemma B_zero : (B 0 : ℝ) = 0 := by simp [B, recurrence]

lemma B_one : (B 1 : ℝ) = 1 := by simp [B, recurrence]

lemma recurrence_real (a₀ a₁ : ℚ) (n : ℕ) :
    4 * ((n : ℝ) + 2) ^ 2 * (recurrence a₀ a₁ (n + 2) : ℝ) =
      2 * (68 * (n : ℝ) ^ 2 + 170 * (n : ℝ) + 107) * (recurrence a₀ a₁ (n + 1) : ℝ) -
        (2 * (n : ℝ) + 1) ^ 2 * (recurrence a₀ a₁ n : ℝ) := by
  have hq : recurrence a₀ a₁ (n + 2) =
      (2 * (68 * (n : ℚ) ^ 2 + 170 * n + 107) * recurrence a₀ a₁ (n + 1) -
        (2 * (n : ℚ) + 1) ^ 2 * recurrence a₀ a₁ n) /
        (4 * ((n : ℚ) + 2) ^ 2) := rfl
  have hcast := congrArg (Rat.cast (K := ℝ)) hq
  push_cast at hcast
  have hden : (4 * ((n : ℝ) + 2) ^ 2) ≠ 0 := by positivity
  rw [hcast]
  field_simp [hden]

lemma A_rec_real (n : ℕ) :
    4 * ((n : ℝ) + 2) ^ 2 * (A (n + 2) : ℝ) =
      2 * (68 * (n : ℝ) ^ 2 + 170 * (n : ℝ) + 107) * (A (n + 1) : ℝ) -
        (2 * (n : ℝ) + 1) ^ 2 * (A n : ℝ) :=
  recurrence_real 1 (5 / 2) n

lemma B_rec_real (n : ℕ) :
    4 * ((n : ℝ) + 2) ^ 2 * (B (n + 2) : ℝ) =
      2 * (68 * (n : ℝ) ^ 2 + 170 * (n : ℝ) + 107) * (B (n + 1) : ℝ) -
        (2 * (n : ℝ) + 1) ^ 2 * (B n : ℝ) :=
  recurrence_real 0 1 n

/-- Simultaneous induction proving positivity and sharp two-sided ratio bounds for `A n`. -/
lemma A_pos_and_ratio (n : ℕ) :
    0 < (A n : ℝ) ∧
    (339 / 10 : ℝ) - 65 / ((n : ℝ) + 2) ≤ (A (n + 1) : ℝ) / (A n : ℝ) ∧
    (A (n + 1) : ℝ) / (A n : ℝ) ≤ Rval := by
  induction n with
  | zero =>
    rw [A_zero, A_one]
    refine ⟨by norm_num, by norm_num, ?_⟩
    linarith [Rval_gt_339]
  | succ n ih =>
    rcases ih with ⟨hAn, hlo, hhi⟩
    have hlb_pos : (0 : ℝ) < 339 / 10 - 65 / ((n : ℝ) + 2) := by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h2 : (0 : ℝ) < (n : ℝ) + 2 := by linarith
      rw [sub_pos, div_lt_iff₀ h2]
      linarith
    have hAn1 : 0 < (A (n + 1) : ℝ) := by
      have hdiv : 0 < (A (n + 1) : ℝ) / (A n : ℝ) := lt_of_lt_of_le hlb_pos hlo
      exact (div_pos_iff_of_pos_right hAn).mp hdiv
    set r : ℝ := (A (n + 1) : ℝ) / (A n : ℝ)
    have hr_pos : 0 < r := div_pos hAn1 hAn
    have hrec : (A (n + 2) : ℝ) / (A (n + 1) : ℝ) =
        (2 * (68 * (n : ℝ) ^ 2 + 170 * (n : ℝ) + 107) - (2 * (n : ℝ) + 1) ^ 2 / r) /
          (4 * ((n : ℝ) + 2) ^ 2) := by
      have h1 := A_rec_real n
      have hden : (4 * ((n : ℝ) + 2) ^ 2) ≠ 0 := by positivity
      have hA_eq : (A n : ℝ) = (A (n + 1) : ℝ) / r := by
        simp only [r]
        field_simp [hAn.ne', hAn1.ne']
      rw [hA_eq] at h1
      field_simp [hAn1.ne', hr_pos.ne', hden] at h1 ⊢
      linarith
    refine ⟨hAn1, ?_, ?_⟩
    · rw [hrec]
      have hinv : (2 * (n : ℝ) + 1) ^ 2 / r ≤
          (2 * (n : ℝ) + 1) ^ 2 / (339 / 10 - 65 / ((n : ℝ) + 2)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hlb_pos hlo
      have hden4 : (0 : ℝ) < 4 * ((n : ℝ) + 2) ^ 2 := by positivity
      have hn3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hnum_lb : (0 : ℝ) < (339 / 10 : ℝ) * ((n : ℝ) + 2) - 65 := by
        have := (div_lt_iff₀ hn2).mp (sub_pos.mp hlb_pos)
        linarith
      have hstep :
          (339 / 10 : ℝ) - 65 / (((n + 1 : ℕ) : ℝ) + 2) ≤
            (2 * (68 * (n : ℝ) ^ 2 + 170 * (n : ℝ) + 107) -
              (2 * (n : ℝ) + 1) ^ 2 / (339 / 10 - 65 / ((n : ℝ) + 2))) /
              (4 * ((n : ℝ) + 2) ^ 2) := by
        push_cast
        have hrew : (339 / 10 : ℝ) - 65 / ((n : ℝ) + 2) =
            ((339 / 10) * ((n : ℝ) + 2) - 65) / ((n : ℝ) + 2) := by
          field_simp [hn2.ne']
        rw [hrew, div_div_eq_mul_div, le_div_iff₀ hden4]
        rw [show (n : ℝ) + 1 + 2 = (n : ℝ) + 3 by ring]
        rw [show (339 / 10 : ℝ) - 65 / ((n : ℝ) + 3) =
            ((339 / 10) * ((n : ℝ) + 3) - 65) / ((n : ℝ) + 3) by field_simp [hn3.ne']]
        rw [div_mul_eq_mul_div, div_le_iff₀ hn3]
        have hpoly :
            0 ≤ (3686 / 25 : ℝ) + (53026 / 25) * (n : ℝ) + (18294 / 5) * (n : ℝ) ^ 2 +
              (49261 / 25) * (n : ℝ) ^ 3 + (239 / 25) * (n : ℝ) ^ 4 := by positivity
        have hid :
            ((2 * (68 * (n : ℝ) ^ 2 + 170 * (n : ℝ) + 107) * ((339 / 10) * ((n : ℝ) + 2) - 65) -
              (2 * (n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) * ((n : ℝ) + 3)) -
              (((339 / 10) * ((n : ℝ) + 3) - 65) * (4 * ((n : ℝ) + 2) ^ 2)) *
                ((339 / 10) * ((n : ℝ) + 2) - 65) =
            (3686 / 25 : ℝ) + (53026 / 25) * (n : ℝ) + (18294 / 5) * (n : ℝ) ^ 2 +
              (49261 / 25) * (n : ℝ) ^ 3 + (239 / 25) * (n : ℝ) ^ 4 := by ring
        have hmul : (((339 / 10 : ℝ) * ((n : ℝ) + 3) - 65) * (4 * ((n : ℝ) + 2) ^ 2)) *
            ((339 / 10) * ((n : ℝ) + 2) - 65) ≤
            (2 * (68 * (n : ℝ) ^ 2 + 170 * (n : ℝ) + 107) * ((339 / 10) * ((n : ℝ) + 2) - 65) -
              (2 * (n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) * ((n : ℝ) + 3) := by linarith
        have hdiv := (le_div_iff₀ hnum_lb).mpr hmul
        refine hdiv.trans_eq ?_
        have hnum_ne : (339 / 10 : ℝ) * ((n : ℝ) + 2) - 65 ≠ 0 := hnum_lb.ne'
        rw [mul_div_right_comm, sub_div, mul_div_cancel_right₀ _ hnum_ne]
      exact hstep.trans (div_le_div_of_nonneg_right (by linarith) hden4.le)
    · rw [hrec]
      have hden4 : (0 : ℝ) < 4 * ((n : ℝ) + 2) ^ 2 := by positivity
      rw [div_le_iff₀ hden4]
      have hinv : (2 * (n : ℝ) + 1) ^ 2 / Rval ≤ (2 * (n : ℝ) + 1) ^ 2 / r :=
        div_le_div_of_nonneg_left (sq_nonneg _) hr_pos hhi
      have hdivR : (2 * (n : ℝ) + 1) ^ 2 / Rval = (2 * (n : ℝ) + 1) ^ 2 * tMax := by
        rw [div_eq_mul_inv, ← tMax_eq_inv_Rval]
      have ht_lt : tMax < 1 := lt_trans tMax_lt_one_div_33 (by norm_num)
      have ht_pos := tMax_pos
      have hR_add := Rval_add_tMax
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith [sq_nonneg ((n : ℝ))]

lemma A_pos (n : ℕ) : 0 < (A n : ℝ) := (A_pos_and_ratio n).1

lemma A_le_Rval_pow (n : ℕ) : (A n : ℝ) ≤ Rval ^ n := by
  induction n with
  | zero => simp [A_zero]
  | succ n ih =>
    have hhi := (A_pos_and_ratio n).2.2
    have hAn := A_pos n
    have h1 : (A (n + 1) : ℝ) ≤ Rval * (A n : ℝ) := by
      have := (div_le_iff₀ hAn).mp hhi
      linarith
    calc (A (n + 1) : ℝ) ≤ Rval * (A n : ℝ) := h1
      _ ≤ Rval * Rval ^ n := mul_le_mul_of_nonneg_left ih Rval_pos.le
      _ = Rval ^ (n + 1) := by rw [pow_succ']

lemma A_ratio_ge_338 {n : ℕ} (hn : 650 ≤ n) :
    (338 / 10 : ℝ) ≤ (A (n + 1) : ℝ) / (A n : ℝ) := by
  have hlo := (A_pos_and_ratio n).2.1
  have hn' : (650 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2 : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have hfrac : 65 / ((n : ℝ) + 2) ≤ 1 / 10 := by
    rw [div_le_div_iff₀ h2 (by norm_num)]
    linarith
  linarith

lemma exists_pos_mul_338_pow_le_A_aux (N : ℕ) (hN : 650 ≤ N) :
    ∃ c > (0 : ℝ), ∀ n : ℕ, c * (338 / 10 : ℝ) ^ n ≤ (A n : ℝ) := by
  have hmin : ∃ c > (0 : ℝ), ∀ n ≤ N, c * (338 / 10 : ℝ) ^ n ≤ (A n : ℝ) := by
    let s : Finset ℕ := Finset.range (N + 1)
    have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    obtain ⟨m, hm, hml⟩ := s.exists_min_image (fun k ↦ (A k : ℝ) / (338 / 10 : ℝ) ^ k) hs
    refine ⟨(A m : ℝ) / (338 / 10 : ℝ) ^ m, div_pos (A_pos m) (by positivity), fun n hn ↦ ?_⟩
    have hmem : n ∈ s := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
    have hle := hml n hmem
    exact (le_div_iff₀ (by positivity)).mp hle
  obtain ⟨c, hc, hle⟩ := hmin
  refine ⟨c, hc, fun n ↦ ?_⟩
  rcases le_or_gt n N with hn | hn
  · exact hle n hn
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn.le
    clear hn
    induction k with
    | zero => simpa using hle N le_rfl
    | succ k ih =>
      have hrat := A_ratio_ge_338 (n := N + k) (by omega)
      have hAk := A_pos (N + k)
      have hstep : (338 / 10 : ℝ) * (A (N + k) : ℝ) ≤ (A (N + k + 1) : ℝ) :=
        (le_div_iff₀ hAk).mp hrat
      calc c * (338 / 10 : ℝ) ^ (N + (k + 1))
          = (338 / 10 : ℝ) * (c * (338 / 10 : ℝ) ^ (N + k)) := by
              rw [show N + (k + 1) = (N + k) + 1 by omega, pow_succ']; ring
        _ ≤ (338 / 10 : ℝ) * (A (N + k) : ℝ) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ (A (N + (k + 1)) : ℝ) := by
              simpa [Nat.add_assoc] using hstep

lemma exists_pos_mul_338_pow_le_A :
    ∃ c > (0 : ℝ), ∀ n : ℕ, c * (338 / 10 : ℝ) ^ n ≤ (A n : ℝ) :=
  exists_pos_mul_338_pow_le_A_aux 650 le_rfl

/-- The Casoratian `W n = A n * B (n + 1) - A (n + 1) * B n`. -/
noncomputable def casoratian (n : ℕ) : ℝ :=
  (A n : ℝ) * (B (n + 1) : ℝ) - (A (n + 1) : ℝ) * (B n : ℝ)

lemma casoratian_zero : casoratian 0 = 1 := by
  simp [casoratian, A_zero, A_one, B_zero, B_one]

lemma casoratian_succ (n : ℕ) :
    casoratian (n + 1) = ((2 * (n : ℝ) + 1) ^ 2 / (4 * ((n : ℝ) + 2) ^ 2)) * casoratian n := by
  have hA := A_rec_real n
  have hB := B_rec_real n
  have hden : (4 * ((n : ℝ) + 2) ^ 2) ≠ 0 := by positivity
  unfold casoratian
  rw [show n + 1 + 1 = n + 2 by omega]
  field_simp [hden]
  linear_combination (A (n + 1) : ℝ) * hB - (B (n + 1) : ℝ) * hA

lemma casoratian_pos (n : ℕ) : 0 < casoratian n := by
  induction n with
  | zero => rw [casoratian_zero]; norm_num
  | succ n ih =>
    rw [casoratian_succ]
    exact mul_pos (div_pos (by positivity) (by positivity)) ih

lemma casoratian_le_inv_sq (n : ℕ) : casoratian n ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
  induction n with
  | zero => rw [casoratian_zero]; norm_num
  | succ n ih =>
    rw [casoratian_succ]
    have h1 : (2 * (n : ℝ) + 1) ^ 2 / (4 * ((n : ℝ) + 2) ^ 2) * casoratian n ≤
        (2 * (n : ℝ) + 1) ^ 2 / (4 * ((n : ℝ) + 2) ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    refine h1.trans ?_
    have hd1 : (0 : ℝ) < 4 * ((n : ℝ) + 2) ^ 2 := by positivity
    have hd2 : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    push_cast
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
    rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (mul_pos hd1 hd2) (by positivity)]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [sq_nonneg ((n : ℝ) + 2)]

lemma B_div_A_sub (n : ℕ) :
    (B (n + 1) : ℝ) / (A (n + 1) : ℝ) - (B n : ℝ) / (A n : ℝ) =
      casoratian n / ((A n : ℝ) * (A (n + 1) : ℝ)) := by
  have h1 := (A_pos n).ne'
  have h2 := (A_pos (n + 1)).ne'
  unfold casoratian
  field_simp [h1, h2]

lemma B_div_A_strictMono : StrictMono (fun n : ℕ ↦ (B n : ℝ) / (A n : ℝ)) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    have h := B_div_A_sub n
    have hpos : 0 < casoratian n / ((A n : ℝ) * (A (n + 1) : ℝ)) :=
      div_pos (casoratian_pos n) (mul_pos (A_pos n) (A_pos (n + 1)))
    linarith

lemma B_nonneg (n : ℕ) : 0 ≤ (B n : ℝ) := by
  have h0 : (B 0 : ℝ) / (A 0 : ℝ) ≤ (B n : ℝ) / (A n : ℝ) :=
    B_div_A_strictMono.monotone (Nat.zero_le n)
  rw [B_zero, zero_div] at h0
  exact (div_nonneg_iff.mp h0).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_le_of_gt (A_pos n)))

lemma summable_casoratian_div_AA :
    Summable (fun k : ℕ ↦ casoratian k / ((A k : ℝ) * (A (k + 1) : ℝ))) := by
  obtain ⟨c, hc, hA⟩ := exists_pos_mul_338_pow_le_A
  refine Summable.of_nonneg_of_le (fun k ↦ div_nonneg (casoratian_pos k).le
      (mul_nonneg (A_pos k).le (A_pos (k + 1)).le)) (f := fun k ↦ (1 / c ^ 2) * (1 / 33 : ℝ) ^ k)
      (fun k ↦ ?_) ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
  have hAk : c * (338 / 10 : ℝ) ^ k ≤ (A k : ℝ) := hA k
  have hAk1 : c * (338 / 10 : ℝ) ^ (k + 1) ≤ (A (k + 1) : ℝ) := hA (k + 1)
  have hW : casoratian k ≤ 1 :=
    (casoratian_le_inv_sq k).trans (div_le_one_of_le₀ (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
      (by positivity))
  have hprod : c ^ 2 * (338 / 10 : ℝ) ^ k ≤ (A k : ℝ) * (A (k + 1) : ℝ) := by
    have h1 : (1 : ℝ) ≤ (338 / 10 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
    have h2 : c * (338 / 10 : ℝ) ^ k * (c * 1) ≤ (A k : ℝ) * (A (k + 1) : ℝ) :=
      mul_le_mul hAk (by nlinarith) (by positivity) (A_pos k).le
    linarith
  have h33 : (33 : ℝ) ^ k ≤ (338 / 10 : ℝ) ^ k :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have hprod2 : c ^ 2 * (33 : ℝ) ^ k ≤ (A k : ℝ) * (A (k + 1) : ℝ) := by
    nlinarith [sq_pos_of_pos hc]
  calc casoratian k / ((A k : ℝ) * (A (k + 1) : ℝ))
      ≤ 1 / (c ^ 2 * (33 : ℝ) ^ k) :=
        div_le_div₀ zero_le_one hW (by positivity) hprod2
    _ = (1 / c ^ 2) * (1 / 33 : ℝ) ^ k := by
        rw [one_div_pow]; field_simp [hc.ne']

/-- The Apéry limit `α = lim Bₙ / Aₙ = ∑' k, W_k / (A_k A_{k+1})`. -/
noncomputable def alpha : ℝ :=
  ∑' k : ℕ, casoratian k / ((A k : ℝ) * (A (k + 1) : ℝ))

lemma B_div_A_eq_sum (n : ℕ) :
    (B n : ℝ) / (A n : ℝ) =
      ∑ k ∈ Finset.range n, casoratian k / ((A k : ℝ) * (A (k + 1) : ℝ)) := by
  induction n with
  | zero => simp [B_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, ← B_div_A_sub n]
    ring

lemma tendsto_B_div_A_alpha :
    Tendsto (fun n : ℕ ↦ (B n : ℝ) / (A n : ℝ)) atTop (nhds alpha) := by
  simpa only [alpha, B_div_A_eq_sum] using summable_casoratian_div_AA.hasSum.tendsto_sum_nat

lemma alpha_pos : 0 < alpha := by
  have h1 : (B 1 : ℝ) / (A 1 : ℝ) < alpha := by
    have hlt : (B 1 : ℝ) / (A 1 : ℝ) < (B 2 : ℝ) / (A 2 : ℝ) := B_div_A_strictMono (by decide)
    have hle : (B 2 : ℝ) / (A 2 : ℝ) ≤ alpha :=
      ge_of_tendsto tendsto_B_div_A_alpha
        (eventually_atTop.mpr ⟨2, fun m hm ↦ B_div_A_strictMono.monotone hm⟩)
    linarith
  have hpos : (0 : ℝ) < (B 1 : ℝ) / (A 1 : ℝ) := by rw [B_one, A_one]; norm_num
  linarith

lemma B_div_A_lt_alpha (n : ℕ) : (B n : ℝ) / (A n : ℝ) < alpha := by
  have hlt : (B n : ℝ) / (A n : ℝ) < (B (n + 1) : ℝ) / (A (n + 1) : ℝ) :=
    B_div_A_strictMono (Nat.lt_succ_self n)
  have hle : (B (n + 1) : ℝ) / (A (n + 1) : ℝ) ≤ alpha :=
    ge_of_tendsto tendsto_B_div_A_alpha
      (eventually_atTop.mpr ⟨n + 1, fun m hm ↦ B_div_A_strictMono.monotone hm⟩)
  linarith

lemma B_le_alpha_mul_Rval_pow (n : ℕ) : (B n : ℝ) ≤ alpha * Rval ^ n := by
  have h1 : (B n : ℝ) ≤ alpha * (A n : ℝ) :=
    (div_le_iff₀ (A_pos n)).mp (B_div_A_lt_alpha n).le
  exact h1.trans (mul_le_mul_of_nonneg_left (A_le_Rval_pow n) alpha_pos.le)

lemma alpha_mul_A_sub_B_pos (n : ℕ) : 0 < alpha * (A n : ℝ) - (B n : ℝ) := by
  have h := (div_lt_iff₀ (A_pos n)).mp (B_div_A_lt_alpha n)
  linarith

/-- Sharp exponential decay of the linear form `α Aₙ - Bₙ ≤ C / (33.8)ⁿ`. -/
lemma exists_alpha_mul_A_sub_B_bound :
    ∃ C > (0 : ℝ), ∀ n : ℕ, alpha * (A n : ℝ) - (B n : ℝ) ≤ C / (338 / 10 : ℝ) ^ n := by
  obtain ⟨c, hc, hA⟩ := exists_pos_mul_338_pow_le_A
  refine ⟨2 / c, by positivity, fun n ↦ ?_⟩
  have htail : alpha - (B n : ℝ) / (A n : ℝ) =
      ∑' j : ℕ, casoratian (j + n) / ((A (j + n) : ℝ) * (A (j + n + 1) : ℝ)) := by
    have hs := summable_casoratian_div_AA
    rw [alpha, B_div_A_eq_sum, ← hs.sum_add_tsum_nat_add n]
    ring
  have hratio_ge1 : ∀ k : ℕ, (A k : ℝ) ≤ (A (k + 1) : ℝ) := fun k ↦ by
    have hlo := (A_pos_and_ratio k).2.1
    have h65 : 65 / ((k : ℝ) + 2) ≤ 65 / 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have h1 : (1 : ℝ) ≤ (A (k + 1) : ℝ) / (A k : ℝ) := by linarith
    have := (le_div_iff₀ (A_pos k)).mp h1
    linarith
  have hmonoA : ∀ j : ℕ, (A n : ℝ) ≤ (A (j + n) : ℝ) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      exact ih.trans (by simpa [Nat.succ_add] using hratio_ge1 (j + n))
  have hpow2 : ∀ j : ℕ, (2 : ℝ) ^ j * (A n : ℝ) ≤ (A (j + n) : ℝ) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hlo := (A_pos_and_ratio (j + n)).2.1
      have h2 : (2 : ℝ) ≤ (A (j + n + 1) : ℝ) / (A (j + n) : ℝ) := by
        rcases eq_or_ne (j + n) 0 with h0 | h0
        · rw [h0, A_zero, A_one]; norm_num
        · have hge1 : (1 : ℝ) ≤ ((j + n : ℕ) : ℝ) := by
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
          have h65 : 65 / (((j + n : ℕ) : ℝ) + 2) ≤ 65 / 3 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
          linarith
      have hstep : 2 * (A (j + n) : ℝ) ≤ (A (j + n + 1) : ℝ) :=
        (le_div_iff₀ (A_pos (j + n))).mp h2
      calc (2 : ℝ) ^ (j + 1) * (A n : ℝ) = 2 * ((2 : ℝ) ^ j * (A n : ℝ)) := by
            rw [pow_succ']; ring
        _ ≤ 2 * (A (j + n) : ℝ) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ (A (j + 1 + n) : ℝ) := by simpa [Nat.succ_add] using hstep
  have hshift_summ : Summable (fun j : ℕ ↦
      casoratian (j + n) / ((A (j + n) : ℝ) * (A (j + n + 1) : ℝ))) :=
    (summable_nat_add_iff n).mpr summable_casoratian_div_AA
  have hterm : ∀ j : ℕ,
      (A n : ℝ) * (casoratian (j + n) / ((A (j + n) : ℝ) * (A (j + n + 1) : ℝ))) ≤
        (1 / (A n : ℝ)) * (1 / 2 : ℝ) ^ j := by
    intro j
    have hAn_pos := A_pos n
    have hW : casoratian (j + n) ≤ 1 :=
      (casoratian_le_inv_sq (j + n)).trans
        (div_le_one_of_le₀ (by nlinarith [Nat.cast_nonneg (α := ℝ) (j + n)]) (by positivity))
    have hAn_le : (A n : ℝ) ≤ (A (j + n + 1) : ℝ) :=
      (hmonoA j).trans (hratio_ge1 (j + n))
    have hden_le : (2 : ℝ) ^ j * (A n : ℝ) * (A n : ℝ) ≤ (A (j + n) : ℝ) * (A (j + n + 1) : ℝ) :=
      mul_le_mul (hpow2 j) hAn_le hAn_pos.le (A_pos (j + n)).le
    have hden_pos : 0 < (2 : ℝ) ^ j * (A n : ℝ) * (A n : ℝ) := by positivity
    have h1 : casoratian (j + n) / ((A (j + n) : ℝ) * (A (j + n + 1) : ℝ)) ≤
        1 / ((2 : ℝ) ^ j * (A n : ℝ) * (A n : ℝ)) :=
      div_le_div₀ zero_le_one hW hden_pos hden_le
    calc (A n : ℝ) * (casoratian (j + n) / ((A (j + n) : ℝ) * (A (j + n + 1) : ℝ)))
        ≤ (A n : ℝ) * (1 / ((2 : ℝ) ^ j * (A n : ℝ) * (A n : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 hAn_pos.le
      _ = (1 / (A n : ℝ)) * (1 / 2 : ℝ) ^ j := by
          rw [one_div_pow]; field_simp [hAn_pos.ne']
  have hsum_le : alpha * (A n : ℝ) - (B n : ℝ) ≤ 2 / (A n : ℝ) := by
    have hmul : alpha * (A n : ℝ) - (B n : ℝ) = (A n : ℝ) * (alpha - (B n : ℝ) / (A n : ℝ)) := by
      field_simp [(A_pos n).ne']
    rw [hmul, htail, ← tsum_mul_left]
    have hgeom : HasSum (fun j : ℕ ↦ (1 / (A n : ℝ)) * (1 / 2 : ℝ) ^ j)
        ((1 / (A n : ℝ)) * (1 - 1 / 2 : ℝ)⁻¹) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hts := (hshift_summ.mul_left (A n : ℝ)).tsum_le_tsum hterm hgeom.summable
    rw [hgeom.tsum_eq] at hts
    calc ∑' j : ℕ, (A n : ℝ) * (casoratian (j + n) / ((A (j + n) : ℝ) * (A (j + n + 1) : ℝ)))
        ≤ (1 / (A n : ℝ)) * (1 - 1 / 2 : ℝ)⁻¹ := hts
      _ = 2 / (A n : ℝ) := by ring
  calc alpha * (A n : ℝ) - (B n : ℝ)
      ≤ 2 / (A n : ℝ) := hsum_le
    _ ≤ 2 / (c * (338 / 10 : ℝ) ^ n) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (hA n)
    _ = (2 / c) / (338 / 10 : ℝ) ^ n := by rw [div_div]

/-! #### Power series `SA`, `SB` and Sturm-Liouville ODE uniqueness -/

/-- The generating function `S_A(x) = ∑' n, Aₙ xⁿ` on `(-tMax, tMax)`. -/
noncomputable def SA (x : ℝ) : ℝ := ∑' n : ℕ, (A n : ℝ) * x ^ n

/-- The generating function `S_B(x) = ∑' n, Bₙ xⁿ` on `(-tMax, tMax)`. -/
noncomputable def SB (x : ℝ) : ℝ := ∑' n : ℕ, (B n : ℝ) * x ^ n

lemma summable_pow_mul_geometric_real (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ k * r ^ n) := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have hs := summable_norm_pow_mul_geometric_of_norm_lt_one (R := ℝ) k hnorm
  refine hs.congr fun n ↦ ?_
  simp [Real.norm_eq_abs, abs_of_nonneg hr0]

lemma summable_seq_mul_pow {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ n, |f n| ≤ C * Rval ^ n) {x : ℝ} (hx : |x| < tMax) :
    Summable (fun n : ℕ ↦ f n * x ^ n) := by
  have hR0 : 0 ≤ Rval := Rval_pos.le
  have hlt : Rval * |x| < 1 := by
    have := mul_lt_mul_of_pos_left hx Rval_pos
    rwa [Rval_mul_tMax] at this
  refine Summable.of_norm_bounded (g := fun n ↦ C * (Rval * |x|) ^ n)
    ((summable_geometric_of_lt_one (mul_nonneg hR0 (abs_nonneg x)) hlt).mul_left C) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow]
  calc |f n| * |x| ^ n ≤ (C * Rval ^ n) * |x| ^ n :=
        mul_le_mul_of_nonneg_right (hf n) (pow_nonneg (abs_nonneg x) n)
    _ = C * (Rval ^ n * |x| ^ n) := by ring

lemma summable_seq_deriv_mul_pow {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ n, |f n| ≤ C * Rval ^ n) {x : ℝ} (hx : |x| < tMax) :
    Summable (fun n : ℕ ↦ (n : ℝ) * f n * x ^ (n - 1)) := by
  have hR0 : 0 ≤ Rval := Rval_pos.le
  have hlt : Rval * |x| < 1 := by
    have := mul_lt_mul_of_pos_left hx Rval_pos
    rwa [Rval_mul_tMax] at this
  let r := Rval * |x|
  have hr0 : 0 ≤ r := mul_nonneg hR0 (abs_nonneg x)
  have hsumm : Summable (fun n : ℕ ↦ (n : ℝ) * r ^ n) := by
    simpa using summable_pow_mul_geometric_real 1 hr0 hlt
  rcases eq_or_ne x 0 with rfl | hx0
  · refine summable_of_ne_finset_zero (s := {1}) fun n hn ↦ ?_
    have hn1 : n ≠ 1 := Finset.notMem_singleton.mp hn
    rcases n with _ | _ | n
    · simp
    · exact absurd rfl hn1
    · simp
  · refine Summable.of_norm_bounded (g := fun n ↦ (C / |x|) * ((n : ℝ) * r ^ n))
      (hsumm.mul_left _) fun n ↦ ?_
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_cancel, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
      have h1 := hf (n + 1)
      have hax : 0 < |x| := abs_pos.mpr hx0
      calc (↑(n + 1) : ℝ) * |f (n + 1)| * |x| ^ n
          ≤ (↑(n + 1) : ℝ) * (C * Rval ^ (n + 1)) * |x| ^ n := by gcongr
        _ = (C / |x|) * ((↑(n + 1) : ℝ) * (Rval * |x|) ^ (n + 1)) := by
            rw [mul_pow, pow_succ |x| n]
            field_simp [hax.ne']

lemma summable_seq_deriv2_mul_pow {f : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, |f n| ≤ C * Rval ^ n) {x : ℝ} (hx : |x| < tMax) :
    Summable (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) - 1) * f n * x ^ (n - 2)) := by
  have hR0 : 0 ≤ Rval := Rval_pos.le
  have hlt : Rval * |x| < 1 := by
    have := mul_lt_mul_of_pos_left hx Rval_pos
    rwa [Rval_mul_tMax] at this
  let r := Rval * |x|
  have hr0 : 0 ≤ r := mul_nonneg hR0 (abs_nonneg x)
  have hsumm : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * r ^ n) :=
    summable_pow_mul_geometric_real 2 hr0 hlt
  rcases eq_or_ne x 0 with rfl | hx0
  · refine summable_of_ne_finset_zero (s := {2}) fun n hn ↦ ?_
    have hn2 : n ≠ 2 := Finset.notMem_singleton.mp hn
    rcases n with _ | _ | _ | n
    · simp
    · simp
    · exact absurd rfl hn2
    · simp
  · refine Summable.of_norm_bounded (g := fun n ↦ (C / |x| ^ 2) * ((n : ℝ) ^ 2 * r ^ n))
      (hsumm.mul_left _) fun n ↦ ?_
    rcases n with _ | _ | n
    · simp
    · simp only [zero_add, Nat.cast_one, sub_self, mul_zero, zero_mul, Nat.one_le_ofNat,
        Nat.sub_eq_zero_of_le, pow_zero, mul_one, norm_zero, sq_abs, one_pow, pow_one, one_mul]
      positivity
    · rw [show n + 1 + 1 - 2 = n by omega, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_pow, Nat.abs_cast]
      have h1 := hf (n + 2)
      have hax : 0 < |x| := abs_pos.mpr hx0
      have hsub : |(↑(n + 2) : ℝ) - 1| ≤ (↑(n + 2) : ℝ) := by
        have hnn : (0 : ℝ) ≤ (↑(n + 2) : ℝ) - 1 := by
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
        rw [abs_of_nonneg hnn]; linarith
      calc (↑(n + 2) : ℝ) * |(↑(n + 2) : ℝ) - 1| * |f (n + 2)| * |x| ^ n
          ≤ (↑(n + 2) : ℝ) * (↑(n + 2) : ℝ) * (C * Rval ^ (n + 2)) * |x| ^ n := by gcongr
        _ = (C / |x| ^ 2) * ((↑(n + 2) : ℝ) ^ 2 * (Rval * |x|) ^ (n + 2)) := by
            rw [mul_pow, pow_add |x| n 2]
            field_simp [hax.ne']

lemma hasDerivAt_powerSeries {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ n, |f n| ≤ C * Rval ^ n) {x : ℝ} (hx : |x| < tMax) :
    HasDerivAt (fun t ↦ ∑' n : ℕ, f n * t ^ n)
      (∑' n : ℕ, (n : ℝ) * f n * x ^ (n - 1)) x := by
  have hC : 0 ≤ C := by
    have h0 := hf 0
    rw [pow_zero, mul_one] at h0
    exact (abs_nonneg _).trans h0
  obtain ⟨r, hxr, hrt⟩ := exists_between hx
  have hr0 : 0 < r := lt_of_le_of_lt (abs_nonneg x) hxr
  have hRr0 : 0 ≤ Rval * r := mul_nonneg Rval_pos.le hr0.le
  have hlt : Rval * r < 1 := by
    have := mul_lt_mul_of_pos_left hrt Rval_pos
    rwa [Rval_mul_tMax] at this
  have hbound : Summable (fun n : ℕ ↦ (C / r) * ((n : ℝ) * (Rval * r) ^ n)) := by
    have hs : Summable (fun n : ℕ ↦ (n : ℝ) * (Rval * r) ^ n) := by
      simpa using summable_pow_mul_geometric_real 1 hRr0 hlt
    exact hs.mul_left (C / r)
  have hx_mem : x ∈ Metric.ball (0 : ℝ) r := by
    simpa [Metric.mem_ball, Real.dist_eq] using hxr
  exact hasDerivAt_tsum_of_isPreconnected (α := ℕ)
    (g := fun (n : ℕ) (t : ℝ) ↦ f n * t ^ n)
    (g' := fun (n : ℕ) (t : ℝ) ↦ (n : ℝ) * f n * t ^ (n - 1))
    (u := fun n ↦ (C / r) * ((n : ℝ) * (Rval * r) ^ n))
    (t := Metric.ball (0 : ℝ) r) (y₀ := (0 : ℝ))
    hbound Metric.isOpen_ball (convex_ball 0 r).isPreconnected
    (fun n t _ ↦ by
      rcases n with _ | n
      · simpa using hasDerivAt_const t (f 0)
      · simpa [Nat.add_sub_cancel, mul_assoc, mul_left_comm, mul_comm] using
          (hasDerivAt_pow (n + 1) t).const_mul (f (n + 1)))
    (fun n t ht ↦ by
      have ht' : |t| < r := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      rcases n with _ | n
      · simp
      · rw [Nat.add_sub_cancel, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
        have hRnn : 0 ≤ Rval ^ (n + 1) := pow_nonneg Rval_pos.le _
        have h1 : (↑(n + 1) : ℝ) * |f (n + 1)| * |t| ^ n ≤
            (↑(n + 1) : ℝ) * (C * Rval ^ (n + 1)) * r ^ n := by
          gcongr
          exact hf (n + 1)
        calc (↑(n + 1) : ℝ) * |f (n + 1)| * |t| ^ n
            ≤ (↑(n + 1) : ℝ) * (C * Rval ^ (n + 1)) * r ^ n := h1
          _ = (C / r) * ((↑(n + 1) : ℝ) * (Rval * r) ^ (n + 1)) := by
              rw [mul_pow, pow_succ r n]
              field_simp [hr0.ne'])
    (Metric.mem_ball_self hr0)
    (summable_seq_mul_pow hf (x := 0) (by simpa using tMax_pos))
    hx_mem

lemma hasDerivAt_powerSeries_deriv {f : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, |f n| ≤ C * Rval ^ n) {x : ℝ} (hx : |x| < tMax) :
    HasDerivAt (fun t ↦ ∑' n : ℕ, (n : ℝ) * f n * t ^ (n - 1))
      (∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * f n * x ^ (n - 2)) x := by
  obtain ⟨r, hxr, hrt⟩ := exists_between hx
  have hr0 : 0 < r := lt_of_le_of_lt (abs_nonneg x) hxr
  have hRr0 : 0 ≤ Rval * r := mul_nonneg Rval_pos.le hr0.le
  have hlt : Rval * r < 1 := by
    have := mul_lt_mul_of_pos_left hrt Rval_pos
    rwa [Rval_mul_tMax] at this
  have hbound : Summable (fun n : ℕ ↦ (C / r ^ 2) * ((n : ℝ) ^ 2 * (Rval * r) ^ n)) :=
    (summable_pow_mul_geometric_real 2 hRr0 hlt).mul_left (C / r ^ 2)
  have hx_mem : x ∈ Metric.ball (0 : ℝ) r := by
    simpa [Metric.mem_ball, Real.dist_eq] using hxr
  exact hasDerivAt_tsum_of_isPreconnected (α := ℕ)
    (g := fun (n : ℕ) (t : ℝ) ↦ (n : ℝ) * f n * t ^ (n - 1))
    (g' := fun (n : ℕ) (t : ℝ) ↦ (n : ℝ) * ((n : ℝ) - 1) * f n * t ^ (n - 2))
    (u := fun n ↦ (C / r ^ 2) * ((n : ℝ) ^ 2 * (Rval * r) ^ n))
    (t := Metric.ball (0 : ℝ) r) (y₀ := (0 : ℝ))
    hbound Metric.isOpen_ball (convex_ball 0 r).isPreconnected
    (fun n t _ ↦ by
      rcases n with _ | _ | n
      · simpa using hasDerivAt_const t (0 : ℝ)
      · simpa using hasDerivAt_const t (f 1)
      · have hd := (hasDerivAt_pow (n + 1) t).const_mul ((↑(n + 2) : ℝ) * f (n + 2))
        have hfun : (fun u : ℝ ↦ (↑(n + 2) : ℝ) * f (n + 2) * u ^ (n + 1)) =
            (fun u : ℝ ↦ (↑(n + 1 + 1) : ℝ) * f (n + 1 + 1) * u ^ (n + 1 + 1 - 1)) := by
          ext u
          rw [show n + 1 + 1 - 1 = n + 1 by omega, show n + 1 + 1 = n + 2 by omega]
        have hval : (↑(n + 2) : ℝ) * f (n + 2) * ((↑(n + 1) : ℝ) * t ^ (n + 1 - 1)) =
            (↑(n + 1 + 1) : ℝ) * ((↑(n + 1 + 1) : ℝ) - 1) * f (n + 1 + 1) *
              t ^ (n + 1 + 1 - 2) := by
          rw [show n + 1 + 1 - 2 = n by omega, show n + 1 - 1 = n by omega,
            show n + 1 + 1 = n + 2 by omega]
          push_cast; ring
        rwa [hfun, hval] at hd)
    (fun n t ht ↦ by
      have ht' : |t| < r := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      rcases n with _ | _ | n
      · simp
      · simp only [zero_add, Nat.cast_one, sub_self, mul_zero, zero_mul, Nat.one_le_ofNat,
          Nat.sub_eq_zero_of_le, pow_zero, mul_one, norm_zero, one_pow, pow_one, one_mul]
        positivity
      · rw [show n + 1 + 1 - 2 = n by omega, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_pow, Nat.abs_cast]
        have hsub : |(↑(n + 2) : ℝ) - 1| ≤ (↑(n + 2) : ℝ) := by
          have hnn : (0 : ℝ) ≤ (↑(n + 2) : ℝ) - 1 := by
            push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
          rw [abs_of_nonneg hnn]; linarith
        have hRnn : 0 ≤ Rval ^ (n + 2) := pow_nonneg Rval_pos.le _
        have h1 : (↑(n + 2) : ℝ) * |(↑(n + 2) : ℝ) - 1| * |f (n + 2)| * |t| ^ n ≤
            (↑(n + 2) : ℝ) * (↑(n + 2) : ℝ) * (C * Rval ^ (n + 2)) * r ^ n := by
          gcongr
          exact hf (n + 2)
        calc (↑(n + 2) : ℝ) * |(↑(n + 2) : ℝ) - 1| * |f (n + 2)| * |t| ^ n
            ≤ (↑(n + 2) : ℝ) * (↑(n + 2) : ℝ) * (C * Rval ^ (n + 2)) * r ^ n := h1
          _ = (C / r ^ 2) * ((↑(n + 2) : ℝ) ^ 2 * (Rval * r) ^ (n + 2)) := by
              rw [mul_pow, pow_add r n 2]
              field_simp [hr0.ne'])
    (Metric.mem_ball_self hr0)
    (summable_seq_deriv_mul_pow hf (x := 0) (by simpa using tMax_pos))
    hx_mem

/-- The 2nd-order linear differential operator `SLOp y x` corresponding to the Apéry recurrence. -/
noncomputable def SLOp (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  4 * x ^ 2 * (1 - 34 * x + x ^ 2) * deriv (deriv y) x +
    4 * x * (1 - 51 * x + 2 * x ^ 2) * deriv y x +
    x * (x - 10) * y x

lemma SLOp_of_recurrence (a₀ a₁ : ℚ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, |(recurrence a₀ a₁ n : ℝ)| ≤ C * Rval ^ n) {x : ℝ} (hx : |x| < tMax) :
    SLOp (fun t ↦ ∑' n : ℕ, (recurrence a₀ a₁ n : ℝ) * t ^ n) x =
      (4 * (a₁ : ℝ) - 10 * (a₀ : ℝ)) * x := by
  let f : ℕ → ℝ := fun n ↦ (recurrence a₀ a₁ n : ℝ)
  let y : ℝ → ℝ := fun t ↦ ∑' n : ℕ, f n * t ^ n
  let y1 : ℝ → ℝ := fun t ↦ ∑' n : ℕ, (n : ℝ) * f n * t ^ (n - 1)
  have hy1 : ∀ t, |t| < tMax → deriv y t = y1 t := fun t ht ↦
    (hasDerivAt_powerSeries hf ht).deriv
  have hy2 : deriv (deriv y) x = ∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * f n * x ^ (n - 2) := by
    have heq : deriv y =ᶠ[nhds x] y1 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (by simpa [Metric.mem_ball, Real.dist_eq] using hx : x ∈ Metric.ball 0 tMax)] with t ht
      exact hy1 t (by simpa [Metric.mem_ball, Real.dist_eq] using ht)
    rw [heq.deriv_eq]
    exact (hasDerivAt_powerSeries_deriv hC hf hx).deriv
  have hS0 : Summable (fun n : ℕ ↦ f n * x ^ n) := summable_seq_mul_pow hf hx
  have hS1 : Summable (fun n : ℕ ↦ (n : ℝ) * f n * x ^ (n - 1)) :=
    summable_seq_deriv_mul_pow hf hx
  have hS2 : Summable (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) - 1) * f n * x ^ (n - 2)) :=
    summable_seq_deriv2_mul_pow hC hf hx
  have hxy1 : x * y1 x = ∑' n : ℕ, (n : ℝ) * f n * x ^ n := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_cancel, pow_succ']; ring
  have hx2y2 : x ^ 2 * deriv (deriv y) x = ∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * f n * x ^ n := by
    rw [hy2, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rcases n with _ | _ | n
    · simp
    · simp
    · rw [show n + 1 + 1 - 2 = n by omega, pow_add x n 2]; ring
  have hSm0 : Summable (fun n : ℕ ↦ f n * x ^ n) := hS0
  have hSm1 : Summable (fun n : ℕ ↦ (n : ℝ) * f n * x ^ n) :=
    (hS1.mul_left x).congr fun n ↦ by
      rcases n with _ | n
      · simp
      · rw [Nat.add_sub_cancel, pow_succ']; ring
  have hSm2 : Summable (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) - 1) * f n * x ^ n) :=
    (hS2.mul_left (x ^ 2)).congr fun n ↦ by
      rcases n with _ | _ | n
      · simp
      · simp
      · rw [show n + 1 + 1 - 2 = n by omega, pow_add x n 2]; ring
  have hSn2 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * f n * x ^ n) :=
    (hSm2.add hSm1).congr fun n ↦ by ring
  have hth2 : x ^ 2 * deriv (deriv y) x + x * y1 x = ∑' n : ℕ, (n : ℝ) ^ 2 * f n * x ^ n := by
    rw [hx2y2, hxy1, ← hSm2.tsum_add hSm1]
    exact tsum_congr fun n ↦ by ring
  have hSL_rew : SLOp y x =
      4 * (1 - 34 * x + x ^ 2) * (x ^ 2 * deriv (deriv y) x + x * y1 x) +
      4 * x * (x - 17) * (x * y1 x) + x * (x - 10) * y x := by
    unfold SLOp
    rw [hy1 x hx]
    ring
  rw [hSL_rew, hth2, hxy1]
  have hA_s : Summable (fun n : ℕ ↦ 4 * (n : ℝ) ^ 2 * f n * x ^ n) :=
    (hSn2.mul_left 4).congr fun n ↦ by ring
  have hB_s : Summable (fun n : ℕ ↦
      (2 * (68 * (n : ℝ) ^ 2 + 34 * (n : ℝ) + 5) * f n) * x ^ (n + 1)) := by
    have h1 : Summable (fun n : ℕ ↦ 136 * x * ((n : ℝ) ^ 2 * f n * x ^ n)) := hSn2.mul_left _
    have h2 : Summable (fun n : ℕ ↦ 68 * x * ((n : ℝ) * f n * x ^ n)) := hSm1.mul_left _
    have h3 : Summable (fun n : ℕ ↦ 10 * x * (f n * x ^ n)) := hSm0.mul_left _
    exact ((h1.add h2).add h3).congr fun n ↦ by rw [pow_succ]; ring
  have hC_s : Summable (fun n : ℕ ↦ (2 * (n : ℝ) + 1) ^ 2 * f n * x ^ (n + 2)) := by
    have h1 : Summable (fun n : ℕ ↦ 4 * x ^ 2 * ((n : ℝ) ^ 2 * f n * x ^ n)) := hSn2.mul_left _
    have h2 : Summable (fun n : ℕ ↦ 4 * x ^ 2 * ((n : ℝ) * f n * x ^ n)) := hSm1.mul_left _
    have h3 : Summable (fun n : ℕ ↦ x ^ 2 * (f n * x ^ n)) := hSm0.mul_left _
    exact ((h1.add h2).add h3).congr fun n ↦ by rw [pow_add _ n 2]; ring
  have hsplit :
      4 * (1 - 34 * x + x ^ 2) * (∑' n : ℕ, (n : ℝ) ^ 2 * f n * x ^ n) +
      4 * x * (x - 17) * (∑' n : ℕ, (n : ℝ) * f n * x ^ n) +
      x * (x - 10) * y x =
      (∑' n : ℕ, 4 * (n : ℝ) ^ 2 * f n * x ^ n) -
      (∑' n : ℕ, (2 * (68 * (n : ℝ) ^ 2 + 34 * (n : ℝ) + 5) * f n) * x ^ (n + 1)) +
      (∑' n : ℕ, (2 * (n : ℝ) + 1) ^ 2 * f n * x ^ (n + 2)) := by
    have hB_eq :
        (∑' n : ℕ, (2 * (68 * (n : ℝ) ^ 2 + 34 * (n : ℝ) + 5) * f n) * x ^ (n + 1)) =
        136 * x * (∑' n : ℕ, (n : ℝ) ^ 2 * f n * x ^ n) +
        68 * x * (∑' n : ℕ, (n : ℝ) * f n * x ^ n) +
        10 * x * (∑' n : ℕ, f n * x ^ n) := by
      rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
        ← (hSn2.mul_left _).tsum_add (hSm1.mul_left _),
        ← ((hSn2.mul_left _).add (hSm1.mul_left _)).tsum_add (hSm0.mul_left _)]
      exact tsum_congr fun n ↦ by rw [pow_succ]; ring
    have hC_eq :
        (∑' n : ℕ, (2 * (n : ℝ) + 1) ^ 2 * f n * x ^ (n + 2)) =
        4 * x ^ 2 * (∑' n : ℕ, (n : ℝ) ^ 2 * f n * x ^ n) +
        4 * x ^ 2 * (∑' n : ℕ, (n : ℝ) * f n * x ^ n) +
        x ^ 2 * (∑' n : ℕ, f n * x ^ n) := by
      rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
        ← (hSn2.mul_left _).tsum_add (hSm1.mul_left _),
        ← ((hSn2.mul_left _).add (hSm1.mul_left _)).tsum_add (hSm0.mul_left _)]
      exact tsum_congr fun n ↦ by rw [pow_add _ n 2]; ring
    have hA_eq :
        (∑' n : ℕ, 4 * (n : ℝ) ^ 2 * f n * x ^ n) =
        4 * (∑' n : ℕ, (n : ℝ) ^ 2 * f n * x ^ n) := by
      rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by ring
    rw [hA_eq, hB_eq, hC_eq]
    dsimp only [y]
    ring
  rw [hsplit]
  rw [← hA_s.sum_add_tsum_nat_add 2, ← hB_s.sum_add_tsum_nat_add 1]
  have hA_sh : Summable (fun n : ℕ ↦ 4 * ((n + 2 : ℕ) : ℝ) ^ 2 * f (n + 2) * x ^ (n + 2)) :=
    (summable_nat_add_iff 2).mpr hA_s
  have hB_sh : Summable (fun n : ℕ ↦
      (2 * (68 * ((n + 1 : ℕ) : ℝ) ^ 2 + 34 * ((n + 1 : ℕ) : ℝ) + 5) * f (n + 1)) *
        x ^ (n + 1 + 1)) :=
    (summable_nat_add_iff 1).mpr hB_s
  have hcancel :
      (∑' n : ℕ, 4 * ((n + 2 : ℕ) : ℝ) ^ 2 * f (n + 2) * x ^ (n + 2)) -
      (∑' n : ℕ, (2 * (68 * ((n + 1 : ℕ) : ℝ) ^ 2 + 34 * ((n + 1 : ℕ) : ℝ) + 5) * f (n + 1)) *
        x ^ (n + 1 + 1)) +
      (∑' n : ℕ, (2 * (n : ℝ) + 1) ^ 2 * f n * x ^ (n + 2)) = 0 := by
    rw [← hA_sh.tsum_sub hB_sh, ← (hA_sh.sub hB_sh).tsum_add hC_s]
    have hzero : (fun n : ℕ ↦
        4 * ((n + 2 : ℕ) : ℝ) ^ 2 * f (n + 2) * x ^ (n + 2) -
        2 * (68 * ((n + 1 : ℕ) : ℝ) ^ 2 + 34 * ((n + 1 : ℕ) : ℝ) + 5) * f (n + 1) *
          x ^ (n + 1 + 1) +
        (2 * (n : ℝ) + 1) ^ 2 * f n * x ^ (n + 2)) = fun _ ↦ (0 : ℝ) := by
      ext n
      have hr := recurrence_real a₀ a₁ n
      push_cast
      have hidx : n + 1 + 1 = n + 2 := by omega
      rw [hidx]
      have hfac :
          4 * ((n : ℝ) + 2) ^ 2 * f (n + 2) * x ^ (n + 2) -
          2 * (68 * ((n : ℝ) + 1) ^ 2 + 34 * ((n : ℝ) + 1) + 5) * f (n + 1) * x ^ (n + 2) +
          (2 * (n : ℝ) + 1) ^ 2 * f n * x ^ (n + 2) =
          (4 * ((n : ℝ) + 2) ^ 2 * f (n + 2) -
            (2 * (68 * (n : ℝ) ^ 2 + 170 * (n : ℝ) + 107) * f (n + 1) -
              (2 * (n : ℝ) + 1) ^ 2 * f n)) * x ^ (n + 2) := by ring
      rw [hfac, show f (n + 2) = (recurrence a₀ a₁ (n + 2) : ℝ) from rfl,
        show f (n + 1) = (recurrence a₀ a₁ (n + 1) : ℝ) from rfl,
        show f n = (recurrence a₀ a₁ n : ℝ) from rfl, hr]
      ring
    rw [hzero, tsum_zero]
  have hf0 : f 0 = (a₀ : ℝ) := by simp [f, recurrence]
  have hf1 : f 1 = (a₁ : ℝ) := by simp [f, recurrence]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    hf0, hf1, pow_zero, pow_one, zero_add]
  linarith [hcancel]

lemma SA_pos {x : ℝ} (hx0 : 0 ≤ x) (hx : x < tMax) : 0 < SA x := by
  have hs := summable_seq_mul_pow (f := fun n ↦ (A n : ℝ)) (C := 1)
    (fun n ↦ by rw [abs_of_pos (A_pos n), one_mul]; exact A_le_Rval_pow n)
    (by rw [abs_of_nonneg hx0]; exact hx)
  have hle : (A 0 : ℝ) * x ^ 0 ≤ SA x :=
    hs.le_tsum 0 fun n _ ↦ mul_nonneg (A_pos n).le (pow_nonneg hx0 n)
  rw [A_zero, pow_zero, mul_one] at hle
  linarith

lemma SLOp_SA {x : ℝ} (hx : |x| < tMax) : SLOp SA x = 0 := by
  have h := SLOp_of_recurrence 1 (5 / 2) (C := 1) zero_le_one
    (fun n ↦ by
      rw [abs_of_pos (A_pos n), one_mul]
      exact A_le_Rval_pow n) hx
  change SLOp (fun t ↦ ∑' n : ℕ, (recurrence 1 (5 / 2) n : ℝ) * t ^ n) x = 0
  rw [h]
  norm_num

lemma SLOp_SB {x : ℝ} (hx : |x| < tMax) : SLOp SB x = 4 * x := by
  have h := SLOp_of_recurrence 0 1 (C := alpha) alpha_pos.le
    (fun n ↦ by
      rw [abs_of_nonneg (B_nonneg n)]
      exact B_le_alpha_mul_Rval_pow n) hx
  change SLOp (fun t ↦ ∑' n : ℕ, (recurrence 0 1 n : ℝ) * t ^ n) x = 4 * x
  rw [h]
  norm_num

lemma one_sub_34x_add_xsq_pos {x : ℝ} (hx0 : 0 < x) (hx : x < tMax) :
    0 < 1 - 34 * x + x ^ 2 := by
  have hfac : 1 - 34 * x + x ^ 2 = (tMax - x) * (Rval - x) := by
    have h1 := Rval_mul_tMax
    have h2 := Rval_add_tMax
    nlinarith
  rw [hfac]
  have hR : x < Rval := lt_trans hx (lt_trans tMax_lt_one_div_33 (by linarith [Rval_gt_339]))
  exact mul_pos (sub_pos.mpr hx) (sub_pos.mpr hR)

/-- Sturm-Liouville Wronskian uniqueness for `SLOp f = 0` on `(0, tMax)`. -/
lemma SLOp_uniqueness {f : ℝ → ℝ}
    (hf1 : ∀ x ∈ Ioo 0 tMax, DifferentiableAt ℝ f x)
    (hf2 : ∀ x ∈ Ioo 0 tMax, DifferentiableAt ℝ (deriv f) x)
    (hode : ∀ x ∈ Ioo 0 tMax, SLOp f x = 0)
    (hf0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hxf' : Tendsto (fun x ↦ x * deriv f x) (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    ∀ x ∈ Ioo 0 tMax, f x = 0 := by
  let p : ℝ → ℝ := fun x ↦ x * Real.sqrt (1 - 34 * x + x ^ 2)
  let W : ℝ → ℝ := fun x ↦ p x * (SA x * deriv f x - deriv SA x * f x)
  have hSA1 : ∀ x ∈ Ioo 0 tMax, DifferentiableAt ℝ SA x := fun x hx ↦
    (hasDerivAt_powerSeries (f := fun n ↦ (A n : ℝ)) (C := 1)
      (fun n ↦ by rw [abs_of_pos (A_pos n), one_mul]; exact A_le_Rval_pow n)
      (by rw [abs_of_pos hx.1]; exact hx.2)).differentiableAt
  have hSA2 : ∀ x ∈ Ioo 0 tMax, DifferentiableAt ℝ (deriv SA) x := fun x hx ↦ by
    have heq : deriv SA =ᶠ[nhds x] (fun t ↦ ∑' n : ℕ, (n : ℝ) * (A n : ℝ) * t ^ (n - 1)) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      exact (hasDerivAt_powerSeries (f := fun n ↦ (A n : ℝ)) (C := 1)
        (fun n ↦ by rw [abs_of_pos (A_pos n), one_mul]; exact A_le_Rval_pow n)
        (by rw [abs_of_pos ht.1]; exact ht.2)).deriv
    exact ((hasDerivAt_powerSeries_deriv (f := fun n ↦ (A n : ℝ)) (C := 1) zero_le_one
      (fun n ↦ by rw [abs_of_pos (A_pos n), one_mul]; exact A_le_Rval_pow n)
      (by rw [abs_of_pos hx.1]; exact hx.2)).congr_of_eventuallyEq heq).differentiableAt
  have hW_deriv : ∀ x ∈ Ioo 0 tMax, HasDerivAt W 0 x := by
    intro x hx
    have hq_pos : 0 < 1 - 34 * x + x ^ 2 := one_sub_34x_add_xsq_pos hx.1 hx.2
    have hq_d : HasDerivAt (fun t ↦ 1 - 34 * t + t ^ 2) (-34 + 2 * x) x := by
      have h1 := ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul 34)).add
        (hasDerivAt_pow 2 x)
      exact h1.congr_deriv (by ring)
    have hsq_d : HasDerivAt (fun t ↦ Real.sqrt (1 - 34 * t + t ^ 2))
        ((-34 + 2 * x) / (2 * Real.sqrt (1 - 34 * x + x ^ 2))) x :=
      hq_d.sqrt hq_pos.ne'
    have hp_d : HasDerivAt p
        (1 * Real.sqrt (1 - 34 * x + x ^ 2) +
          x * ((-34 + 2 * x) / (2 * Real.sqrt (1 - 34 * x + x ^ 2)))) x :=
      (hasDerivAt_id x).mul hsq_d
    have hwr_d : HasDerivAt (fun t ↦ SA t * deriv f t - deriv SA t * f t)
        (SA x * deriv (deriv f) x - deriv (deriv SA) x * f x) x := by
      have h1 := ((hSA1 x hx).hasDerivAt.mul (hf2 x hx).hasDerivAt).sub
        ((hSA2 x hx).hasDerivAt.mul (hf1 x hx).hasDerivAt)
      exact h1.congr_deriv (by ring)
    have hW_d := hp_d.mul hwr_d
    refine hW_d.congr_deriv ?_
    have hSLf := hode x hx
    have hSLSA := SLOp_SA (x := x) (by rw [abs_of_pos hx.1]; exact hx.2)
    unfold SLOp at hSLf hSLSA
    have hsq_pos : 0 < Real.sqrt (1 - 34 * x + x ^ 2) := Real.sqrt_pos.mpr hq_pos
    have hsq_sq : Real.sqrt (1 - 34 * x + x ^ 2) ^ 2 = 1 - 34 * x + x ^ 2 :=
      Real.sq_sqrt hq_pos.le
    change (1 * Real.sqrt (1 - 34 * x + x ^ 2) +
        x * ((-34 + 2 * x) / (2 * Real.sqrt (1 - 34 * x + x ^ 2)))) *
        (SA x * deriv f x - deriv SA x * f x) +
        x * Real.sqrt (1 - 34 * x + x ^ 2) *
        (SA x * deriv (deriv f) x - deriv (deriv SA) x * f x) = 0
    field_simp [hsq_pos.ne', hx.1.ne']
    rw [hsq_sq]
    have hmul0 : (2 * x) *
        (((1 - 34 * x + x ^ 2) * 2 + x * (-34 + x * 2)) * (SA x * deriv f x - deriv SA x * f x) +
          x * (1 - 34 * x + x ^ 2) * 2 * (SA x * deriv (deriv f) x - deriv (deriv SA) x * f x)) =
        0 := by
      linear_combination SA x * hSLf - f x * hSLSA
    have hx2 : (2 * x) ≠ 0 := by linarith [hx.1]
    have h0 := (mul_eq_zero.mp hmul0).resolve_left hx2
    linarith
  have hW_const : ∀ x ∈ Ioo 0 tMax, ∀ y ∈ Ioo 0 tMax, W x = W y := fun x hx y hy ↦
    (convex_Ioo 0 tMax).is_const_of_fderivWithin_eq_zero
      (fun z hz ↦ (hW_deriv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ by
        rw [fderivWithin_of_isOpen isOpen_Ioo hz, (hW_deriv z hz).hasFDerivAt.fderiv]
        ext; simp)
      hx hy
  have hSA_cont : ContinuousAt SA 0 :=
    (hasDerivAt_powerSeries (f := fun n ↦ (A n : ℝ)) (C := 1)
      (fun n ↦ by rw [abs_of_pos (A_pos n), one_mul]; exact A_le_Rval_pow n)
      (by simpa using tMax_pos)).continuousAt
  have hSA'_cont : ContinuousAt (deriv SA) 0 := by
    have heq : deriv SA =ᶠ[nhds 0] (fun t ↦ ∑' n : ℕ, (n : ℝ) * (A n : ℝ) * t ^ (n - 1)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (by simpa [Metric.mem_ball] using tMax_pos : (0 : ℝ) ∈ Metric.ball 0 tMax)] with t ht
      exact (hasDerivAt_powerSeries (f := fun n ↦ (A n : ℝ)) (C := 1)
        (fun n ↦ by rw [abs_of_pos (A_pos n), one_mul]; exact A_le_Rval_pow n)
        (by simpa [Metric.mem_ball, Real.dist_eq] using ht)).deriv
    exact ((hasDerivAt_powerSeries_deriv (f := fun n ↦ (A n : ℝ)) (C := 1) zero_le_one
      (fun n ↦ by rw [abs_of_pos (A_pos n), one_mul]; exact A_le_Rval_pow n)
      (by simpa using tMax_pos)).continuousAt).congr heq.symm
  have hW_lim : Tendsto W (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hsqrt_t : Tendsto (fun x : ℝ ↦ Real.sqrt (1 - 34 * x + x ^ 2))
        (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      have hc : ContinuousAt (fun x : ℝ ↦ Real.sqrt (1 - 34 * x + x ^ 2)) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hSA_t : Tendsto SA (nhdsWithin 0 (Ioi 0)) (nhds (SA 0)) :=
      hSA_cont.tendsto.mono_left nhdsWithin_le_nhds
    have hSA'_t : Tendsto (deriv SA) (nhdsWithin 0 (Ioi 0)) (nhds (deriv SA 0)) :=
      hSA'_cont.tendsto.mono_left nhdsWithin_le_nhds
    have hid_t : Tendsto (fun x : ℝ ↦ x) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hcomb : Tendsto
        (fun x : ℝ ↦ Real.sqrt (1 - 34 * x + x ^ 2) *
          (SA x * (x * deriv f x) - x * deriv SA x * f x))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using hsqrt_t.mul ((hSA_t.mul hxf').sub ((hid_t.mul hSA'_t).mul hf0))
    refine hcomb.congr fun x ↦ ?_
    dsimp only [W, p]; ring
  have hW_zero : ∀ x ∈ Ioo 0 tMax, W x = 0 := by
    intro x hx
    have hW_ev : W =ᶠ[nhdsWithin 0 (Ioi 0)] fun _ ↦ W x := by
      filter_upwards [Ioo_mem_nhdsGT tMax_pos] with y hy
      exact hW_const y hy x hx
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hW_ev.symm) hW_lim
  have hdiv_deriv : ∀ x ∈ Ioo 0 tMax, HasDerivAt (fun t ↦ f t / SA t) 0 x := by
    intro x hx
    have hSAx : SA x ≠ 0 := (SA_pos hx.1.le hx.2).ne'
    have hd := (hf1 x hx).hasDerivAt.div (hSA1 x hx).hasDerivAt hSAx
    refine hd.congr_deriv ?_
    have hWx := hW_zero x hx
    have hp_pos : 0 < p x := mul_pos hx.1 (Real.sqrt_pos.mpr (one_sub_34x_add_xsq_pos hx.1 hx.2))
    have hwr0 : SA x * deriv f x - deriv SA x * f x = 0 :=
      (mul_eq_zero.mp hWx).resolve_left hp_pos.ne'
    have hnum : deriv f x * SA x - f x * deriv SA x = 0 := by linarith
    rw [hnum, zero_div]
  have hdiv_const : ∀ x ∈ Ioo 0 tMax, ∀ y ∈ Ioo 0 tMax, f x / SA x = f y / SA y := fun x hx y hy ↦
    (convex_Ioo 0 tMax).is_const_of_fderivWithin_eq_zero
      (fun z hz ↦ (hdiv_deriv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ by
        rw [fderivWithin_of_isOpen isOpen_Ioo hz, (hdiv_deriv z hz).hasFDerivAt.fderiv]
        ext; simp)
      hx hy
  have hSA0_val : SA 0 = 1 := by
    unfold SA
    rw [tsum_eq_single 0]
    · simp [A_zero]
    · intro b hb; simp [zero_pow hb]
  have hdiv_lim : Tendsto (fun t ↦ f t / SA t) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hSA_t : Tendsto SA (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      simpa [hSA0_val] using hSA_cont.tendsto.mono_left nhdsWithin_le_nhds
    simpa [Pi.div_def] using hf0.div hSA_t one_ne_zero
  intro x hx
  have hev : (fun t ↦ f t / SA t) =ᶠ[nhdsWithin 0 (Ioi 0)] fun _ ↦ f x / SA x := by
    filter_upwards [Ioo_mem_nhdsGT tMax_pos] with y hy
    exact hdiv_const y hy x hx
  have hq0 : f x / SA x = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hdiv_lim
  exact (div_eq_zero_iff.mp hq0).resolve_right (SA_pos hx.1.le hx.2).ne'

end RecurrenceAndODE

/-! ### Section 2: Elementary Chebyshev bound `Nat.lcmUpto n ≤ (29 / 10) ^ n` -/

section ChebyshevBound

/-- The Chebyshev factorial sum `T(x) = ∑_{1 ≤ m ≤ ⌊x⌋} ψ(x / m)`. -/
noncomputable def chebT (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, Chebyshev.psi (x / m)

lemma chebT_eq_log_factorial {x : ℝ} :
    chebT x = Real.log (⌊x⌋₊.factorial : ℝ) := by
  set N : ℕ := ⌊x⌋₊
  have hlog : Real.log (N.factorial : ℝ) = ∑ k ∈ Finset.Icc 1 N, Real.log (k : ℝ) := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
        Finset.sum_Icc_succ_top (by omega), ih, add_comm]
  rw [hlog]
  have hvm : ∑ k ∈ Finset.Icc 1 N, Real.log (k : ℝ) =
      ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ k.divisors, ArithmeticFunction.vonMangoldt d :=
    Finset.sum_congr rfl fun k _ ↦ (ArithmeticFunction.vonMangoldt_sum).symm
  rw [hvm]
  have hswap :
      (∑ k ∈ Finset.Icc 1 N, ∑ d ∈ k.divisors, ArithmeticFunction.vonMangoldt d) =
      ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N / m), ArithmeticFunction.vonMangoldt d := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1 / p.2, p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨k, d⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      rcases hp with ⟨⟨hk1, hkN⟩, ⟨hd, hk0⟩⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
      have hq_pos : 1 ≤ k / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hd_pos
      refine ⟨⟨hq_pos, (Nat.div_le_self k d).trans hkN⟩, hd_pos, ?_⟩
      rw [Nat.le_div_iff_mul_le (by omega)]
      have hmul : d * (k / d) = k := Nat.mul_div_cancel' hd
      linarith
    · rintro ⟨k₁, d₁⟩ hp₁ ⟨k₂, d₂⟩ hp₂ heq
      simp only [Sigma.mk.injEq, heq_eq_eq] at heq
      rcases heq with ⟨hq, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp₁ hp₂
      have hk : k₁ = k₂ := by
        rw [← Nat.mul_div_cancel' hp₁.2.1, ← Nat.mul_div_cancel' hp₂.2.1, hq]
      subst hk; rfl
    · rintro ⟨m, d⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      have hmd : m * d ≤ N :=
        (Nat.le_div_iff_mul_le (by omega)).mp hp.2.2 |> fun h ↦ by linarith
      refine ⟨⟨m * d, d⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨⟨Nat.mul_pos hp.1.1 hp.2.1, hmd⟩, dvd_mul_left d m, (Nat.mul_pos hp.1.1 hp.2.1).ne'⟩
      · simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
        exact Nat.mul_div_cancel m hp.2.1
    · rintro ⟨k, d⟩ _; rfl
  rw [hswap, chebT]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Chebyshev.psi, Nat.floor_div_natCast, ← Finset.Icc_add_one_left_eq_Ioc]
  simp only [zero_add]
  rfl

lemma log_factorial_ge (n : ℕ) : (n : ℝ) * Real.log n - n ≤ Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | n
    · simp
    · rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      have hpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have hpos2 : (0 : ℝ) < (n + 2 : ℕ) := by positivity
      have hlog : Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) ≤
          1 / ((n + 1 : ℕ) : ℝ) := by
        rw [← Real.log_div hpos2.ne' hpos.ne']
        have h := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos)
        refine h.trans_eq ?_
        push_cast; field_simp [hpos.ne']; ring
      have hstep : ((n + 1 : ℕ) : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ) -
          Real.log ((n + 1 : ℕ) : ℝ)) ≤ 1 := by
        calc ((n + 1 : ℕ) : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ))
            ≤ ((n + 1 : ℕ) : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog hpos.le
          _ = 1 := by field_simp [hpos.ne']
      push_cast at ih hstep ⊢
      rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
      linarith

lemma log_factorial_le (n : ℕ) :
    Real.log (n.factorial : ℝ) ≤ ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlog : 1 / ((n : ℝ) + 2) ≤ Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
      rw [Real.log_div hpos1.ne' hpos2.ne'] at h
      have : ((n : ℝ) + 1) / ((n : ℝ) + 2) - 1 = -(1 / ((n : ℝ) + 2)) := by
        field_simp [hpos2.ne']; ring
      linarith
    have hstep : 1 ≤ ((n : ℝ) + 2) * (Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1)) := by
      calc (1 : ℝ) = ((n : ℝ) + 2) * (1 / ((n : ℝ) + 2)) := by field_simp [hpos2.ne']
        _ ≤ ((n : ℝ) + 2) * (Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hlog hpos2.le
    push_cast
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
    linarith

lemma chebT_sub_stirling_le {x : ℝ} (hx : 1 ≤ x) :
    |chebT x - (x * Real.log x - x)| ≤ 3 * Real.log (x + 2) + 2 := by
  rw [chebT_eq_log_factorial]
  set n : ℕ := ⌊x⌋₊
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.one_le_floor_iff x).mpr hx
  have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxn : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hlog_pos : 0 ≤ Real.log (x + 2) := Real.log_nonneg (by linarith)
  have hlog_n : Real.log (n : ℝ) ≤ Real.log x := Real.log_le_log (by linarith) hnx
  have hlog_n1 : Real.log ((n : ℝ) + 1) ≤ Real.log (x + 2) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog_x : Real.log x ≤ Real.log (x + 2) := Real.log_le_log (by linarith) (by linarith)
  have h1 : Real.log (n.factorial : ℝ) - (x * Real.log x - x) ≤ 3 * Real.log (x + 2) + 2 := by
    have hup := log_factorial_le n
    have hlog_step : (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos
        (div_pos (by linarith : (0 : ℝ) < n + 1) (by linarith : (0 : ℝ) < n))
      rw [Real.log_div (by linarith) (by linarith)] at h
      have h2 : ((n : ℝ) + 1) / n - 1 = 1 / n := by
        field_simp [(by linarith : (n : ℝ) ≠ 0)]; ring
      rw [h2] at h
      calc (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log n) ≤ (n : ℝ) * (1 / n) :=
            mul_le_mul_of_nonneg_left h (by linarith)
        _ = 1 := by field_simp [(by linarith : (n : ℝ) ≠ 0)]
    have hmono : (n : ℝ) * Real.log (n : ℝ) ≤ x * Real.log x :=
      mul_le_mul hnx hlog_n (Real.log_nonneg hn1) (by linarith)
    linarith
  have h2 : (x * Real.log x - x) - Real.log (n.factorial : ℝ) ≤ 3 * Real.log (x + 2) + 2 := by
    have hlo := log_factorial_ge n
    have hdiff : x * Real.log x - (n : ℝ) * Real.log (n : ℝ) ≤
        x * (Real.log x - Real.log (n : ℝ)) + (x - n) * Real.log (n : ℝ) := by
      nlinarith
    have hlog_step : x * (Real.log x - Real.log (n : ℝ)) ≤ 2 := by
      have h := Real.log_le_sub_one_of_pos
        (div_pos (by linarith : (0 : ℝ) < x) (by linarith : (0 : ℝ) < n))
      rw [Real.log_div (by linarith) (by linarith)] at h
      have hmul := mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ x)
      have h1' : x * (x / (n : ℝ) - 1) ≤ (x / n) * 1 := by
        have hxsub : x - (n : ℝ) ≤ 1 := by linarith
        have : x * (x / (n : ℝ) - 1) = (x / (n : ℝ)) * (x - (n : ℝ)) := by
          field_simp [(by linarith : (n : ℝ) ≠ 0)]
        rw [this]
        exact mul_le_mul_of_nonneg_left hxsub (by positivity)
      have hxn2 : x / (n : ℝ) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    have hterm2 : (x - n) * Real.log (n : ℝ) ≤ Real.log (x + 2) := by
      have : (x - n) * Real.log (n : ℝ) ≤ 1 * Real.log (x + 2) :=
        mul_le_mul (by linarith) (hlog_n.trans hlog_x) (Real.log_nonneg hn1) zero_le_one
      linarith
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- The 26-term `M = 1260` Chebyshev coefficients giving `K = 15`, `exp(15 A / 14) < 2.9`. -/
def chebCoeffs : List (ℕ × ℤ) :=
  [(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (10, 1), (12, -1), (18, -1),
   (28, 1), (30, -1), (35, 1), (36, 1), (42, -1), (60, 1), (70, -1), (84, 1), (90, 1),
   (105, -1), (126, 1), (180, -1), (210, 1), (252, -1), (315, -1), (630, -1), (1260, -1)]

def chebW (m : ℕ) : ℤ :=
  (chebCoeffs.map fun p ↦ p.2 * ((m / p.1 : ℕ) : ℤ)).sum

def chebWFast (m : ℕ) : ℤ :=
  (m : ℤ) - (m / 2 : ℕ) - (m / 3 : ℕ) - (m / 5 : ℕ) + (m / 6 : ℕ) - (m / 7 : ℕ) +
  (m / 10 : ℕ) - (m / 12 : ℕ) - (m / 18 : ℕ) + (m / 28 : ℕ) - (m / 30 : ℕ) +
  (m / 35 : ℕ) + (m / 36 : ℕ) - (m / 42 : ℕ) + (m / 60 : ℕ) - (m / 70 : ℕ) +
  (m / 84 : ℕ) + (m / 90 : ℕ) - (m / 105 : ℕ) + (m / 126 : ℕ) - (m / 180 : ℕ) +
  (m / 210 : ℕ) - (m / 252 : ℕ) - (m / 315 : ℕ) - (m / 630 : ℕ) - (m / 1260 : ℕ)

lemma chebW_eq_fast (m : ℕ) : chebW m = chebWFast m := by
  simp only [chebW, chebCoeffs, chebWFast, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.div_one, one_mul, neg_mul, add_zero]
  ring

lemma chebCoeffs_sum_div_zero :
    (chebCoeffs.map fun p ↦ (p.2 : ℝ) / (p.1 : ℝ)).sum = 0 := by
  norm_num [chebCoeffs]

lemma chebW_periodic (m : ℕ) : chebW (m + 1260) = chebW m := by
  rw [chebW_eq_fast, chebW_eq_fast]
  unfold chebWFast
  have hd : ∀ d : ℕ, d ∣ 1260 → (m + 1260) / d = m / d + 1260 / d := fun _ h ↦
    Nat.add_div_of_dvd_left h
  rw [hd 2 (by decide), hd 3 (by decide), hd 5 (by decide), hd 6 (by decide),
    hd 7 (by decide), hd 10 (by decide), hd 12 (by decide), hd 18 (by decide),
    hd 28 (by decide), hd 30 (by decide), hd 35 (by decide), hd 36 (by decide),
    hd 42 (by decide), hd 60 (by decide), hd 70 (by decide), hd 84 (by decide),
    hd 90 (by decide), hd 105 (by decide), hd 126 (by decide), hd 180 (by decide),
    hd 210 (by decide), hd 252 (by decide), hd 315 (by decide), hd 630 (by decide),
    hd 1260 (by decide)]
  push_cast
  ring

lemma chebW_mod (m : ℕ) : chebW m = chebW (m % 1260) := by
  have hdiv : m = m % 1260 + 1260 * (m / 1260) := by omega
  conv_lhs => rw [hdiv]
  generalize m / 1260 = k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show m % 1260 + 1260 * (k + 1) = (m % 1260 + 1260 * k) + 1260 by ring,
      chebW_periodic, ih]

def chebWPos (m : ℕ) : ℕ :=
  m + m / 6 + m / 10 + m / 28 + m / 35 + m / 36 + m / 60 + m / 84 + m / 90 + m / 126 + m / 210

def chebWNeg (m : ℕ) : ℕ :=
  m / 2 + m / 3 + m / 5 + m / 7 + m / 12 + m / 18 + m / 30 + m / 42 + m / 70 + m / 105 +
  m / 180 + m / 252 + m / 315 + m / 630 + m / 1260

lemma chebWFast_eq_sub (m : ℕ) : chebWFast m = (chebWPos m : ℤ) - (chebWNeg m : ℤ) := by
  unfold chebWFast chebWPos chebWNeg
  push_cast
  ring

def checkChebNat (start : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => decide (chebWNeg (start + len) ≤ chebWPos (start + len)) && checkChebNat start len

lemma checkChebNat_spec (start : ℕ) :
    ∀ len, checkChebNat start len = true →
      ∀ r < len, chebWNeg (start + r) ≤ chebWPos (start + r) := by
  intro len h
  induction len with
  | zero => intro r hr; omega
  | succ len ih =>
    simp only [checkChebNat, Bool.and_eq_true, decide_eq_true_eq] at h
    intro r hr
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · exact ih h.2 r hlt
    · exact h.1

lemma chebNat_0 : checkChebNat 0 210 = true := by decide
lemma chebNat_1 : checkChebNat 210 210 = true := by decide
lemma chebNat_2 : checkChebNat 420 210 = true := by decide
lemma chebNat_3 : checkChebNat 630 210 = true := by decide
lemma chebNat_4 : checkChebNat 840 210 = true := by decide
lemma chebNat_5 : checkChebNat 1050 210 = true := by decide

lemma chebW_nonneg (m : ℕ) : 0 ≤ chebW m := by
  rw [chebW_mod, chebW_eq_fast, chebWFast_eq_sub, sub_nonneg]
  have hlt : m % 1260 < 1260 := Nat.mod_lt m (by decide)
  set r := m % 1260
  have hnat : chebWNeg r ≤ chebWPos r := by
    by_cases h0 : r < 210
    · simpa using checkChebNat_spec 0 210 chebNat_0 r h0
    · by_cases h1 : r < 420
      · simpa [show 210 + (r - 210) = r by omega] using
          checkChebNat_spec 210 210 chebNat_1 (r - 210) (by omega)
      · by_cases h2 : r < 630
        · simpa [show 420 + (r - 420) = r by omega] using
            checkChebNat_spec 420 210 chebNat_2 (r - 420) (by omega)
        · by_cases h3 : r < 840
          · simpa [show 630 + (r - 630) = r by omega] using
              checkChebNat_spec 630 210 chebNat_3 (r - 630) (by omega)
          · by_cases h4 : r < 1050
            · simpa [show 840 + (r - 840) = r by omega] using
                checkChebNat_spec 840 210 chebNat_4 (r - 840) (by omega)
            · simpa [show 1050 + (r - 1050) = r by omega] using
                checkChebNat_spec 1050 210 chebNat_5 (r - 1050) (by omega)
  exact_mod_cast hnat

lemma chebW_ge_one {m : ℕ} (hm1 : 1 ≤ m) (hm14 : m ≤ 14) : 1 ≤ chebW m := by
  rw [chebW_eq_fast]
  interval_cases m <;> decide

lemma cheb_const_lt_log_27_div_10 :
    -(chebCoeffs.map fun p ↦ (p.2 : ℝ) * Real.log (p.1 : ℝ) / (p.1 : ℝ)).sum <
      Real.log (27 / 10 : ℝ) := by
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have h6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h10 : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h12 : Real.log (12 : ℝ) = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12 : ℝ) = 4 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), h4]
  have h18 : Real.log (18 : ℝ) = Real.log 2 + 2 * Real.log 3 := by
    rw [show (18 : ℝ) = 2 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; ring
  have h28 : Real.log (28 : ℝ) = 2 * Real.log 2 + Real.log 7 := by
    rw [show (28 : ℝ) = 4 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), h4]
  have h30 : Real.log (30 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 6 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), h6]
  have h35 : Real.log (35 : ℝ) = Real.log 5 + Real.log 7 := by
    rw [show (35 : ℝ) = 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h36 : Real.log (36 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 := by
    rw [show (36 : ℝ) = 4 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      h4, Real.log_pow]; ring
  have h42 : Real.log (42 : ℝ) = Real.log 2 + Real.log 3 + Real.log 7 := by
    rw [show (42 : ℝ) = 6 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), h6]
  have h60 : Real.log (60 : ℝ) = 2 * Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (60 : ℝ) = 12 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), h12]
  have h70 : Real.log (70 : ℝ) = Real.log 2 + Real.log 5 + Real.log 7 := by
    rw [show (70 : ℝ) = 10 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), h10]
  have h84 : Real.log (84 : ℝ) = 2 * Real.log 2 + Real.log 3 + Real.log 7 := by
    rw [show (84 : ℝ) = 12 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), h12]
  have h90 : Real.log (90 : ℝ) = Real.log 2 + 2 * Real.log 3 + Real.log 5 := by
    rw [show (90 : ℝ) = 18 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), h18]
  have h105 : Real.log (105 : ℝ) = Real.log 3 + Real.log 5 + Real.log 7 := by
    rw [show (105 : ℝ) = 3 * 35 by norm_num, Real.log_mul (by norm_num) (by norm_num), h35]; ring
  have h126 : Real.log (126 : ℝ) = Real.log 2 + 2 * Real.log 3 + Real.log 7 := by
    rw [show (126 : ℝ) = 18 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), h18]
  have h180 : Real.log (180 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + Real.log 5 := by
    rw [show (180 : ℝ) = 36 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), h36]
  have h210 : Real.log (210 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 := by
    rw [show (210 : ℝ) = 30 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), h30]
  have h252 : Real.log (252 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + Real.log 7 := by
    rw [show (252 : ℝ) = 36 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), h36]
  have h315 : Real.log (315 : ℝ) = 2 * Real.log 3 + Real.log 5 + Real.log 7 := by
    rw [show (315 : ℝ) = 3 ^ 2 * 35 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, h35]; ring
  have h630 : Real.log (630 : ℝ) = Real.log 2 + 2 * Real.log 3 + Real.log 5 + Real.log 7 := by
    rw [show (630 : ℝ) = 2 * 315 by norm_num, Real.log_mul (by norm_num) (by norm_num), h315]; ring
  have h1260 : Real.log (1260 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + Real.log 5 + Real.log 7 := by
    rw [show (1260 : ℝ) = 4 * 315 by norm_num, Real.log_mul (by norm_num) (by norm_num), h4, h315]
    ring
  have hsum :
      -(chebCoeffs.map fun p ↦ (p.2 : ℝ) * Real.log (p.1 : ℝ) / (p.1 : ℝ)).sum =
      (430 / 1260 : ℝ) * Real.log 2 + (417 / 1260) * Real.log 3 +
      (135 / 1260) * Real.log 5 + (140 / 1260) * Real.log 7 := by
    simp only [chebCoeffs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, Nat.cast_one, Int.cast_one, Int.cast_neg, Real.log_one,
      h6, h10, h12, h18, h28, h30, h35, h36, h42, h60, h70, h84, h90, h105, h126,
      h180, h210, h252, h315, h630, h1260]
    ring
  rw [hsum]
  have hpow : (2 : ℝ) ^ 86 * 3 ^ 84 * 5 ^ 27 * 7 ^ 28 < (27 / 10 : ℝ) ^ 252 := by norm_num
  have hlogpow : Real.log ((2 : ℝ) ^ 86 * 3 ^ 84 * 5 ^ 27 * 7 ^ 28) <
      Real.log ((27 / 10 : ℝ) ^ 252) :=
    Real.log_lt_log (by positivity) hpow
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlogpow
  have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  linarith

lemma cheb_linear_comb_eq_sum_by_parts {x : ℝ} :
    (chebCoeffs.map fun p ↦ (p.2 : ℝ) * chebT (x / p.1)).sum =
      ∑ m ∈ Finset.Icc 1 ⌊x⌋₊,
        (chebW m : ℝ) * (Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1))) := by
  set N : ℕ := ⌊x⌋₊
  have hterm : ∀ d : ℕ, 1 ≤ d →
      chebT (x / d) = ∑ m ∈ Finset.Icc 1 N,
        ((m / d : ℕ) : ℝ) * (Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1))) := by
    intro d hd
    have hT : chebT (x / d) = ∑ k ∈ Finset.Icc 1 (N / d), Chebyshev.psi (x / (d * k : ℕ)) := by
      rw [chebT, Nat.floor_div_natCast]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.cast_mul, div_div]
    rw [hT]
    have htele : ∀ k ∈ Finset.Icc 1 (N / d),
        Chebyshev.psi (x / (d * k : ℕ)) =
        ∑ m ∈ Finset.Icc (d * k) N, (Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1))) := by
      intro k hk
      have hdk : d * k ≤ N := (Nat.le_div_iff_mul_le (by omega)).mp (Finset.mem_Icc.mp hk).2 |>
        fun h ↦ by linarith
      have hpsiN1 : Chebyshev.psi (x / (N + 1 : ℕ)) = 0 := by
        apply Chebyshev.psi_eq_zero_of_lt_two
        have : x / ((N + 1 : ℕ) : ℝ) < 1 := by
          rw [div_lt_one (by positivity)]
          exact_mod_cast Nat.lt_floor_add_one x
        linarith
      have hsum_t : ∀ a b : ℕ, a ≤ b →
          ∑ m ∈ Finset.Icc a b, (Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1))) =
          Chebyshev.psi (x / a) - Chebyshev.psi (x / (b + 1 : ℕ)) := by
        intro a b hab
        induction b, hab using Nat.le_induction with
        | base => simp
        | succ b hab ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih]
          push_cast; ring
      rw [hsum_t (d * k) N hdk, hpsiN1, sub_zero]
    rw [Finset.sum_congr rfl htele]
    have hswap :
        (∑ k ∈ Finset.Icc 1 (N / d), ∑ m ∈ Finset.Icc (d * k) N,
          (Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1)))) =
        ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (m / d),
          (Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1))) := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · rintro ⟨k, m⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
        rcases hp with ⟨⟨hk1, hkN⟩, ⟨hdkm, hmN⟩⟩
        refine ⟨⟨(Nat.mul_pos hd hk1).trans_le hdkm, hmN⟩, hk1, ?_⟩
        rw [Nat.le_div_iff_mul_le (by omega)]; linarith
      · rintro ⟨k₁, m₁⟩ _ ⟨k₂, m₂⟩ _ h
        simp only [Sigma.mk.injEq, heq_eq_eq] at h
        rcases h with ⟨rfl, rfl⟩; rfl
      · rintro ⟨m, k⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
        rcases hp with ⟨⟨hm1, hmN⟩, ⟨hk1, hkmd⟩⟩
        have hdkm : d * k ≤ m :=
          (Nat.le_div_iff_mul_le (by omega)).mp hkmd |> fun h ↦ by linarith
        refine ⟨⟨k, m⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_Icc]
        exact ⟨⟨hk1, (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)⟩, hdkm, hmN⟩
      · rintro ⟨k, m⟩ _; rfl
    rw [hswap]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [Finset.sum_const, Nat.card_Icc]
    ring
  have hsum_l : ∀ l : List (ℕ × ℤ), (∀ p ∈ l, 1 ≤ p.1) →
      (l.map fun p ↦ (p.2 : ℝ) * chebT (x / p.1)).sum =
      ∑ m ∈ Finset.Icc 1 N,
        ((l.map fun p ↦ p.2 * ((m / p.1 : ℕ) : ℤ)).sum : ℝ) *
          (Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1))) := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      have ha : 1 ≤ a.1 := hl a List.mem_cons_self
      have ht : ∀ p ∈ t, 1 ≤ p.1 := fun p hp ↦ hl p (List.mem_cons_of_mem a hp)
      simp only [List.map_cons, List.sum_cons, ih ht, hterm a.1 ha, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
      ring
  exact hsum_l chebCoeffs (by decide)

lemma psi_sub_psi_div_15_le {x : ℝ} (hx : 1260 ≤ x) :
    Chebyshev.psi x - Chebyshev.psi (x / 15) ≤
      Real.log (27 / 10 : ℝ) * x + 150 * Real.log (x + 2) + 100 := by
  have hx0 : 0 ≤ x := by linarith
  have h14 : 14 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr (by norm_num; linarith)
  have hlower : Chebyshev.psi x - Chebyshev.psi (x / 15) ≤
      (chebCoeffs.map fun p ↦ (p.2 : ℝ) * chebT (x / p.1)).sum := by
    rw [cheb_linear_comb_eq_sum_by_parts]
    have hsub : Finset.Icc (1 : ℕ) 14 ⊆ Finset.Icc 1 ⌊x⌋₊ :=
      Finset.Icc_subset_Icc_right h14
    have hdiff_nn : ∀ m ∈ Finset.Icc 1 ⌊x⌋₊,
        0 ≤ Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1)) := fun m hm ↦ by
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      exact sub_nonneg.mpr (Chebyshev.psi_mono
        (div_le_div_of_nonneg_left hx0 (by positivity) (by linarith)))
    have hge1 : ∑ m ∈ Finset.Icc (1 : ℕ) 14,
        (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m : ℝ) + 1))) ≤
        ∑ m ∈ Finset.Icc 1 ⌊x⌋₊,
          (chebW m : ℝ) * (Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1))) := by
      calc ∑ m ∈ Finset.Icc (1 : ℕ) 14,
              (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m : ℝ) + 1)))
          ≤ ∑ m ∈ Finset.Icc (1 : ℕ) 14,
              (chebW m : ℝ) * (Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1))) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hW1 : (1 : ℝ) ≤ (chebW m : ℝ) := by
              exact_mod_cast chebW_ge_one (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
            have hd := hdiff_nn m (hsub hm)
            nlinarith
        _ ≤ ∑ m ∈ Finset.Icc 1 ⌊x⌋₊,
              (chebW m : ℝ) * (Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1))) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ ↦ ?_
            have hW0 : (0 : ℝ) ≤ (chebW m : ℝ) := by exact_mod_cast chebW_nonneg m
            exact mul_nonneg hW0 (hdiff_nn m hm)
    have htele14 : ∑ m ∈ Finset.Icc (1 : ℕ) 14,
        (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m : ℝ) + 1))) =
        Chebyshev.psi x - Chebyshev.psi (x / 15) := by
      have hsum_t : ∀ a b : ℕ, a ≤ b →
          ∑ m ∈ Finset.Icc a b, (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m : ℝ) + 1))) =
          Chebyshev.psi (x / (a : ℝ)) - Chebyshev.psi (x / ((b + 1 : ℕ) : ℝ)) := by
        intro a b hab
        induction b, hab using Nat.le_induction with
        | base => simp
        | succ b hab ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring
      simpa using hsum_t 1 14 (by decide)
    linarith
  have hupper : (chebCoeffs.map fun p ↦ (p.2 : ℝ) * chebT (x / p.1)).sum ≤
      Real.log (27 / 10 : ℝ) * x + 150 * Real.log (x + 2) + 100 := by
    have hmain : (chebCoeffs.map fun p ↦
        (p.2 : ℝ) * ((x / p.1) * Real.log (x / p.1) - x / p.1)).sum =
        (-(chebCoeffs.map fun p ↦ (p.2 : ℝ) * Real.log (p.1 : ℝ) / (p.1 : ℝ)).sum) * x := by
      have hterm : ∀ l : List (ℕ × ℤ), (∀ p ∈ l, 1 ≤ p.1) →
          (l.map fun p ↦ (p.2 : ℝ) * ((x / p.1) * Real.log (x / p.1) - x / p.1)).sum =
          (l.map fun p ↦ (p.2 : ℝ) / (p.1 : ℝ)).sum * (x * Real.log x - x) +
          (-(l.map fun p ↦ (p.2 : ℝ) * Real.log (p.1 : ℝ) / (p.1 : ℝ)).sum) * x := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t ih =>
          have ha : 1 ≤ a.1 := hl a List.mem_cons_self
          have ht : ∀ p ∈ t, 1 ≤ p.1 := fun p hp ↦ hl p (List.mem_cons_of_mem a hp)
          have ha_pos : (0 : ℝ) < a.1 := by exact_mod_cast ha
          simp only [List.map_cons, List.sum_cons, ih ht,
            Real.log_div (by linarith : x ≠ 0) ha_pos.ne']
          ring
      rw [hterm chebCoeffs (by decide), chebCoeffs_sum_div_zero, zero_mul, zero_add]
    have herr : |(chebCoeffs.map fun p ↦ (p.2 : ℝ) * chebT (x / p.1)).sum -
        (chebCoeffs.map fun p ↦ (p.2 : ℝ) * ((x / p.1) * Real.log (x / p.1) - x / p.1)).sum| ≤
        (chebCoeffs.map fun p ↦ (|p.2| : ℝ)).sum * (3 * Real.log (x + 2) + 2) := by
      have hsub_l : ∀ l : List (ℕ × ℤ), (∀ p ∈ l, 1 ≤ p.1 ∧ p.1 ≤ 1260) →
          |(l.map fun p ↦ (p.2 : ℝ) * chebT (x / p.1)).sum -
           (l.map fun p ↦ (p.2 : ℝ) * ((x / p.1) * Real.log (x / p.1) - x / p.1)).sum| ≤
          (l.map fun p ↦ (|p.2| : ℝ)).sum * (3 * Real.log (x + 2) + 2) := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t ih =>
          have ha := hl a List.mem_cons_self
          have ht : ∀ p ∈ t, 1 ≤ p.1 ∧ p.1 ≤ 1260 := fun p hp ↦ hl p (List.mem_cons_of_mem a hp)
          have hxd1 : 1 ≤ x / (a.1 : ℝ) := by
            rw [le_div_iff₀ (by exact_mod_cast ha.1 : (0 : ℝ) < a.1)]
            have : (a.1 : ℝ) ≤ 1260 := by exact_mod_cast ha.2
            linarith
          have hxd_le : x / (a.1 : ℝ) + 2 ≤ x + 2 := by
            have : x / (a.1 : ℝ) ≤ x := div_le_self hx0 (by exact_mod_cast ha.1)
            linarith
          have hb := chebT_sub_stirling_le hxd1
          have hlog_le : Real.log (x / (a.1 : ℝ) + 2) ≤ Real.log (x + 2) :=
            Real.log_le_log (by linarith) hxd_le
          have hb' : |chebT (x / a.1) - ((x / a.1) * Real.log (x / a.1) - x / a.1)| ≤
              3 * Real.log (x + 2) + 2 := by linarith
          simp only [List.map_cons, List.sum_cons]
          have htri : |((a.2 : ℝ) * chebT (x / a.1) +
              (t.map fun p ↦ (p.2 : ℝ) * chebT (x / p.1)).sum) -
              ((a.2 : ℝ) * ((x / a.1) * Real.log (x / a.1) - x / a.1) +
              (t.map fun p ↦ (p.2 : ℝ) * ((x / p.1) * Real.log (x / p.1) - x / p.1)).sum)| ≤
              |(a.2 : ℝ)| * |chebT (x / a.1) - ((x / a.1) * Real.log (x / a.1) - x / a.1)| +
              |(t.map fun p ↦ (p.2 : ℝ) * chebT (x / p.1)).sum -
              (t.map fun p ↦ (p.2 : ℝ) * ((x / p.1) * Real.log (x / p.1) - x / p.1)).sum| := by
            have heq : ((a.2 : ℝ) * chebT (x / a.1) +
                (t.map fun p ↦ (p.2 : ℝ) * chebT (x / p.1)).sum) -
                ((a.2 : ℝ) * ((x / a.1) * Real.log (x / a.1) - x / a.1) +
                (t.map fun p ↦ (p.2 : ℝ) * ((x / p.1) * Real.log (x / p.1) - x / p.1)).sum) =
                (a.2 : ℝ) * (chebT (x / a.1) - ((x / a.1) * Real.log (x / a.1) - x / a.1)) +
                ((t.map fun p ↦ (p.2 : ℝ) * chebT (x / p.1)).sum -
                (t.map fun p ↦ (p.2 : ℝ) * ((x / p.1) * Real.log (x / p.1) - x / p.1)).sum) := by
              ring
            rw [heq, ← abs_mul]
            exact abs_add_le _ _
          have hprod :
              |(a.2 : ℝ)| * |chebT (x / a.1) - ((x / a.1) * Real.log (x / a.1) - x / a.1)| ≤
              (|a.2| : ℝ) * (3 * Real.log (x + 2) + 2) := by
            have := mul_le_mul_of_nonneg_left hb' (abs_nonneg (a.2 : ℝ))
            simpa only [Int.cast_abs] using this
          have hih := ih ht
          nlinarith
      exact hsub_l chebCoeffs (by decide)
    have hsum_abs : (chebCoeffs.map fun p ↦ (|p.2| : ℝ)).sum = 26 := by
      norm_num [chebCoeffs]
    rw [hsum_abs] at herr
    have herr_ub := (abs_le.mp herr).2
    have hlog_nn : 0 ≤ Real.log (x + 2) := Real.log_nonneg (by linarith)
    have hA_lt := cheb_const_lt_log_27_div_10
    have hAx : (-(chebCoeffs.map fun p ↦ (p.2 : ℝ) * Real.log (p.1 : ℝ) / (p.1 : ℝ)).sum) * x ≤
        Real.log (27 / 10 : ℝ) * x :=
      mul_le_mul_of_nonneg_right hA_lt.le hx0
    linarith
  linarith

/-- Elementary Chebyshev bound: `Nat.lcmUpto n ≤ (29 / 10) ^ n` for all sufficiently large `n`. -/
lemma eventually_lcmUpto_le_pow :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, (Nat.lcmUpto n : ℝ) ≤ (29 / 10 : ℝ) ^ n := by
  let c₀ : ℝ := (15 / 14 : ℝ) * Real.log (27 / 10 : ℝ)
  have hc₀_pos : 0 < c₀ := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hpsi_bound : ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x → ⌊x⌋₊ = n →
      Chebyshev.psi x ≤ c₀ * x + 300 * (Real.log (x + 2)) ^ 2 + 20000 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx hfl
      rcases lt_or_ge x 1260 with hlt | hge
      · have hbase := Chebyshev.psi_le_const_mul_self hx
        have hlog4 : Real.log 4 < 2 := by
          have : (4 : ℝ) < Real.exp 2 := by
            have h2 := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
            linarith
          exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr this
        have : Chebyshev.psi x ≤ (2 + 4) * 1260 := by nlinarith
        have hsq : 0 ≤ (Real.log (x + 2)) ^ 2 := sq_nonneg _
        nlinarith
      · have hstep := psi_sub_psi_div_15_le hge
        have hlt_fl : ⌊x / 15⌋₊ < n := by
          rw [← hfl, show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, Nat.floor_div_natCast]
          have hpos : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr (by linarith)
          exact Nat.div_lt_self hpos (by decide)
        have hih := ih ⌊x / 15⌋₊ hlt_fl (x / 15) (by positivity) rfl
        have hc₀_id : Real.log (27 / 10 : ℝ) * x + c₀ * (x / 15) = c₀ * x := by
          dsimp only [c₀]; ring
        have hexp3 : Real.exp 1 < (3 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
        have hlog_cmp : Real.log (x / 15 + 2) ≤ Real.log (x + 2) - 1 := by
          have h1 : x / 15 + 2 ≤ (x + 2) / Real.exp 1 := by
            rw [le_div_iff₀ (Real.exp_pos 1)]
            nlinarith
          have h2 := Real.log_le_log (by positivity) h1
          rw [Real.log_div (by linarith) (Real.exp_pos 1).ne', Real.log_exp] at h2
          exact h2
        have hlog_ge : 1 ≤ Real.log (x + 2) := by
          have : Real.exp 1 ≤ x + 2 := hexp3.le.trans (by linarith)
          exact (Real.le_log_iff_exp_le (by linarith)).mpr this
        have hlog_sub_nn : 0 ≤ Real.log (x / 15 + 2) := Real.log_nonneg (by linarith)
        have hsq_diff : (Real.log (x / 15 + 2)) ^ 2 ≤ (Real.log (x + 2) - 1) ^ 2 :=
          pow_le_pow_left₀ hlog_sub_nn hlog_cmp 2
        nlinarith
  have hc₀_lt : c₀ < Real.log (29 / 10 : ℝ) := by
    have hpow : (27 / 10 : ℝ) ^ 15 < (29 / 10 : ℝ) ^ 14 := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    dsimp only [c₀]
    linarith
  set δ : ℝ := Real.log (29 / 10 : ℝ) - c₀
  have hδ : 0 < δ := sub_pos.mpr hc₀_lt
  have htend : Tendsto (fun n : ℕ ↦ (300 * (Real.log ((n : ℝ) + 2)) ^ 2 + 20000) / (n : ℝ))
      atTop (nhds 0) := by
    have hlog_o : (fun x : ℝ ↦ Real.log x) =o[atTop] (fun x : ℝ ↦ x ^ (1 / 4 : ℝ)) :=
      isLittleO_log_rpow_atTop (by norm_num)
    have hsq_o : (fun x : ℝ ↦ (Real.log x) ^ 2) =o[atTop] (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) := by
      have hm := hlog_o.mul hlog_o
      refine hm.congr' (Eventually.of_forall fun x ↦ by ring) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [← Real.rpow_add hx]; norm_num
    have hsq_t : Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) + 2)) ^ 2 / ((n : ℝ) + 2))
        atTop (nhds 0) := by
      have h1 : (fun x : ℝ ↦ (Real.log x) ^ 2) =o[atTop] (fun x : ℝ ↦ x) :=
        hsq_o.trans_isBigO (by
          refine Asymptotics.IsBigO.of_bound 1 ?_
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
          rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by linarith), one_mul]
          exact Real.rpow_le_self_of_one_le hx (by norm_num))
      exact (h1.tendsto_div_nhds_zero).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) / (n : ℝ)) atTop (nhds 1) := by
      have hinv : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hadd1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 2 / (n : ℝ)) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
      refine hadd1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      field_simp [hn']
    have hterm1 : Tendsto (fun n : ℕ ↦ 300 * ((Real.log ((n : ℝ) + 2)) ^ 2 / (n : ℝ)))
        atTop (nhds 0) := by
      have hmul := (hsq_t.mul hratio).const_mul (300 : ℝ)
      simp only [zero_mul, mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
      field_simp [h2]
    have hterm2 : Tendsto (fun n : ℕ ↦ (20000 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hadd := hterm1.add hterm2
    simp only [add_zero] at hadd
    refine hadd.congr fun n ↦ by ring
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hδ))
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlt := hN₀ n (le_trans (le_max_left _ _) hn)
  have hsmall : 300 * (Real.log ((n : ℝ) + 2)) ^ 2 + 20000 ≤ δ * n :=
    ((div_lt_iff₀ hnpos).mp hlt).le
  have hpsi := hpsi_bound n (n : ℝ) hnpos.le (Nat.floor_natCast n)
  have hlog_lcm : Real.log (Nat.lcmUpto n : ℝ) ≤ (n : ℝ) * Real.log (29 / 10 : ℝ) := by
    rw [← Chebyshev.psi_eq_log_lcmUpto]
    dsimp only [δ] at hsmall
    linarith
  rw [← Real.log_pow] at hlog_lcm
  exact (Real.log_le_log_iff (by exact_mod_cast Nat.lcmUpto_pos n) (by positivity)).mp hlog_lcm

end ChebyshevBound

/-! ### Section 3: Subgroup `Γ₀(6)` presentation, 12 coset reps, and `Γ₀(6)` Sturm bound -/

section Gamma0SixSturm

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane ModularForm ModularFormClass
open scoped MatrixGroups ModularForm Manifold Pointwise

/-- The congruence subgroup `Γ₀(6)` inside `SL(2, ℤ)`. -/
abbrev G06SL : Subgroup SL(2, ℤ) := CongruenceSubgroup.Gamma0 6

/-- The congruence subgroup `Γ₀(6)` mapped into `GL(2, ℝ)`. -/
abbrev G06 : Subgroup (GL (Fin 2) ℝ) := (G06SL : Subgroup (GL (Fin 2) ℝ))

lemma one_mem_strictPeriods_G06 : (1 : ℝ) ∈ G06.strictPeriods := by
  simp [G06, G06SL]

/-- Generator `A = [[1, 0], [6, 1]] ∈ Γ₀(6)`. -/
def genA : SL(2, ℤ) := ⟨!![1, 0; 6, 1], by decide⟩

/-- Generator `B = [[5, 2], [12, 5]] ∈ Γ₀(6)`. -/
def genB : SL(2, ℤ) := ⟨!![5, 2; 12, 5], by decide⟩

lemma genA_inv_eq : genA⁻¹ = ⟨!![1, 0; -6, 1], by decide⟩ := by
  symm
  refine eq_inv_of_mul_eq_one_right ?_
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma genB_inv_eq : genB⁻¹ = ⟨!![5, -2; -12, 5], by decide⟩ := by
  symm
  refine eq_inv_of_mul_eq_one_right ?_
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma T_inv_eq : ModularGroup.T⁻¹ = ⟨!![1, -1; 0, 1], by decide⟩ := by
  symm
  refine eq_inv_of_mul_eq_one_right ?_
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Subgroup of `SL(2, ℤ)` generated by `-1, T, A, B`. -/
def H06 : Subgroup SL(2, ℤ) :=
  Subgroup.closure ({(-1 : SL(2, ℤ)), ModularGroup.T, genA, genB} : Set SL(2, ℤ))

lemma neg_one_mem_H06 : (-1 : SL(2, ℤ)) ∈ H06 := Subgroup.subset_closure (by simp)
lemma T_mem_H06 : ModularGroup.T ∈ H06 := Subgroup.subset_closure (by simp)
lemma genA_mem_H06 : genA ∈ H06 := Subgroup.subset_closure (by simp)
lemma genB_mem_H06 : genB ∈ H06 := Subgroup.subset_closure (by simp)

lemma H06_le_G06SL : H06 ≤ G06SL := by
  rw [H06, Subgroup.closure_le]
  intro g hg
  rcases hg with rfl | rfl | rfl | rfl
  · change (((-1 : SL(2, ℤ)) 1 0 : ℤ) : ZMod 6) = 0; decide
  · change ((ModularGroup.T 1 0 : ℤ) : ZMod 6) = 0; decide
  · change ((genA 1 0 : ℤ) : ZMod 6) = 0; decide
  · change ((genB 1 0 : ℤ) : ZMod 6) = 0; decide

/-- Explicit 12 right-coset representatives for `Γ₀(6) \ SL(2, ℤ)`. -/
def cosetRep : Fin 12 → SL(2, ℤ)
  | 0 => ⟨!![1, 0; 0, 1], by decide⟩
  | 1 => ⟨!![0, -1; 1, 0], by decide⟩
  | 2 => ⟨!![0, -1; 1, 1], by decide⟩
  | 3 => ⟨!![0, -1; 1, -1], by decide⟩
  | 4 => ⟨!![0, -1; 1, 2], by decide⟩
  | 5 => ⟨!![0, -1; 1, -2], by decide⟩
  | 6 => ⟨!![-1, 0; 2, -1], by decide⟩
  | 7 => ⟨!![0, -1; 1, 3], by decide⟩
  | 8 => ⟨!![-1, 0; -2, -1], by decide⟩
  | 9 => ⟨!![-1, 1; 2, -3], by decide⟩
  | 10 => ⟨!![-1, 0; 3, -1], by decide⟩
  | 11 => ⟨!![1, 1; -3, -2], by decide⟩

lemma cosetRep_zero : cosetRep 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma cosetRep_mul_S (i : Fin 12) :
    ∃ j : Fin 12, ∃ h ∈ H06, cosetRep i * ModularGroup.S = h * cosetRep j := by
  fin_cases i
  · exact ⟨1, 1, H06.one_mem, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨0, -1, neg_one_mem_H06, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨3, ModularGroup.T⁻¹, H06.inv_mem T_mem_H06, by
      rw [T_inv_eq]; ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨2, ModularGroup.T * (-1), H06.mul_mem T_mem_H06 neg_one_mem_H06, by
      ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨6, 1, H06.one_mem, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨8, 1, H06.one_mem, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨4, -1, neg_one_mem_H06, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨10, 1, H06.one_mem, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨5, -1, neg_one_mem_H06, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨11, 1, H06.one_mem, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨7, -1, neg_one_mem_H06, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨9, -1, neg_one_mem_H06, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩

lemma cosetRep_mul_S_inv (i : Fin 12) :
    ∃ j : Fin 12, ∃ h ∈ H06, cosetRep i * ModularGroup.S⁻¹ = h * cosetRep j := by
  obtain ⟨j, h, hh, heq⟩ := cosetRep_mul_S i
  refine ⟨j, (-1) * h, H06.mul_mem neg_one_mem_H06 hh, ?_⟩
  rw [ModularGroup.S_inv]
  have hneg : cosetRep i * (-ModularGroup.S) = (-1) * (cosetRep i * ModularGroup.S) := by
    ext a b; simp [Matrix.SpecialLinearGroup.coe_mul]
  rw [hneg, heq, mul_assoc]

lemma cosetRep_mul_T (i : Fin 12) :
    ∃ j : Fin 12, ∃ h ∈ H06, cosetRep i * ModularGroup.T = h * cosetRep j := by
  fin_cases i
  · exact ⟨0, ModularGroup.T, T_mem_H06, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨2, 1, H06.one_mem, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨4, 1, H06.one_mem, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨1, 1, H06.one_mem, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨7, 1, H06.one_mem, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨3, 1, H06.one_mem, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨8, ModularGroup.T⁻¹ * (-1), H06.mul_mem (H06.inv_mem T_mem_H06) neg_one_mem_H06, by
      rw [T_inv_eq]; ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨5, genA⁻¹, H06.inv_mem genA_mem_H06, by
      rw [genA_inv_eq]; ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨9, genB, genB_mem_H06, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨6, 1, H06.one_mem, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨11, -1, neg_one_mem_H06, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨10, genB⁻¹ * genA, H06.mul_mem (H06.inv_mem genB_mem_H06) genA_mem_H06, by
      rw [genB_inv_eq]; ext i j; fin_cases i <;> fin_cases j <;> decide⟩

lemma cosetRep_mul_T_inv (i : Fin 12) :
    ∃ j : Fin 12, ∃ h ∈ H06, cosetRep i * ModularGroup.T⁻¹ = h * cosetRep j := by
  fin_cases i
  · exact ⟨0, ModularGroup.T⁻¹, H06.inv_mem T_mem_H06, by
      rw [T_inv_eq]; ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨3, 1, H06.one_mem, by
      rw [T_inv_eq]; ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨1, 1, H06.one_mem, by
      rw [T_inv_eq]; ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨5, 1, H06.one_mem, by
      rw [T_inv_eq]; ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨2, 1, H06.one_mem, by
      rw [T_inv_eq]; ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨7, genA, genA_mem_H06, by
      rw [T_inv_eq]; ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨9, 1, H06.one_mem, by
      rw [T_inv_eq]; ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨4, 1, H06.one_mem, by
      rw [T_inv_eq]; ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨6, ModularGroup.T * (-1), H06.mul_mem T_mem_H06 neg_one_mem_H06, by
      rw [T_inv_eq]; ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨8, genB⁻¹, H06.inv_mem genB_mem_H06, by
      rw [T_inv_eq, genB_inv_eq]; ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨11, genA⁻¹ * genB, H06.mul_mem (H06.inv_mem genA_mem_H06) genB_mem_H06, by
      rw [T_inv_eq, genA_inv_eq]; ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  · exact ⟨10, -1, neg_one_mem_H06, by
      rw [T_inv_eq]; ext i j; fin_cases i <;> fin_cases j <;> decide⟩

/-- Every element of `SL(2, ℤ)` factors as `h * cosetRep i` with `h ∈ H06`. -/
lemma exists_H06_mul_cosetRep (γ : SL(2, ℤ)) :
    ∃ i : Fin 12, ∃ h ∈ H06, γ = h * cosetRep i := by
  let P : SL(2, ℤ) → Prop := fun x ↦
    (∀ i : Fin 12, ∃ j : Fin 12, ∃ h ∈ H06, cosetRep i * x = h * cosetRep j) ∧
    (∀ i : Fin 12, ∃ j : Fin 12, ∃ h ∈ H06, cosetRep i * x⁻¹ = h * cosetRep j)
  have hmem : γ ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
    simp [SpecialLinearGroup.SL2Z_generators]
  have hP : P γ := by
    induction hmem using Subgroup.closure_induction with
    | one =>
      exact ⟨fun i ↦ ⟨i, 1, H06.one_mem, by simp⟩, fun i ↦ ⟨i, 1, H06.one_mem, by simp⟩⟩
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨cosetRep_mul_S, cosetRep_mul_S_inv⟩
      · exact ⟨cosetRep_mul_T, cosetRep_mul_T_inv⟩
    | mul x y _ _ hx hy =>
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · obtain ⟨j, h₁, hh₁, heq₁⟩ := hx.1 i
        obtain ⟨k, h₂, hh₂, heq₂⟩ := hy.1 j
        refine ⟨k, h₁ * h₂, H06.mul_mem hh₁ hh₂, ?_⟩
        rw [← mul_assoc, heq₁, mul_assoc, heq₂, mul_assoc]
      · obtain ⟨j, h₁, hh₁, heq₁⟩ := hy.2 i
        obtain ⟨k, h₂, hh₂, heq₂⟩ := hx.2 j
        refine ⟨k, h₁ * h₂, H06.mul_mem hh₁ hh₂, ?_⟩
        rw [_root_.mul_inv_rev, ← mul_assoc, heq₁, mul_assoc, heq₂, mul_assoc]
    | inv x _ hx =>
      exact ⟨hx.2, by simpa using hx.1⟩
  obtain ⟨j, h, hh, heq⟩ := hP.1 0
  rw [cosetRep_zero, one_mul] at heq
  exact ⟨j, h, hh, heq⟩

lemma G06SL_eq_H06 : G06SL = H06 := by
  refine le_antisymm (fun γ hγ ↦ ?_) H06_le_G06SL
  obtain ⟨i, h, hh, rfl⟩ := exists_H06_mul_cosetRep γ
  have hri : cosetRep i ∈ G06SL := by
    have hhG : h ∈ G06SL := H06_le_G06SL hh
    simpa using G06SL.mul_mem (G06SL.inv_mem hhG) hγ
  have hi0 : i = 0 := by
    fin_cases i
    · rfl
    all_goals
      exfalso
      have h0 : ((cosetRep _ 1 0 : ℤ) : ZMod 6) = 0 := hri
      revert h0; decide
  subst hi0
  simpa [cosetRep_zero] using hh

lemma G06_eq_closure :
    G06 = Subgroup.closure
      ({(mapGL ℝ (-1 : SL(2, ℤ))), (mapGL ℝ ModularGroup.T),
        (mapGL ℝ genA), (mapGL ℝ genB)} : Set (GL (Fin 2) ℝ)) := by
  change Subgroup.map (mapGL ℝ) G06SL = _
  rw [G06SL_eq_H06, H06, MonoidHom.map_closure]
  simp [Set.image_insert_eq, Set.image_singleton]

/-- Index bound `[SL(2, ℤ) : Γ₀(6)] ≤ 12`. -/
lemma G06_relIndex_le_12 : Nat.card (𝒮ℒ ⧸ G06.subgroupOf 𝒮ℒ) ≤ 12 := by
  let f : Fin 12 → (𝒮ℒ ⧸ G06.subgroupOf 𝒮ℒ) := fun i ↦
    QuotientGroup.mk ⟨mapGL ℝ (cosetRep i)⁻¹, MonoidHom.mem_range.mpr ⟨(cosetRep i)⁻¹, rfl⟩⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨g, ⟨γ, rfl⟩⟩⟩
    obtain ⟨i, h, hh, heq⟩ := exists_H06_mul_cosetRep γ⁻¹
    refine ⟨i, ?_⟩
    change QuotientGroup.mk (⟨mapGL ℝ (cosetRep i)⁻¹, _⟩ : 𝒮ℒ) =
      QuotientGroup.mk (⟨mapGL ℝ γ, _⟩ : 𝒮ℒ)
    rw [QuotientGroup.eq]
    change (mapGL ℝ (cosetRep i)⁻¹)⁻¹ * mapGL ℝ γ ∈ G06
    have hγ : γ = (cosetRep i)⁻¹ * h⁻¹ := by
      have := congrArg Inv.inv heq
      simpa [_root_.mul_inv_rev] using this
    rw [← map_inv, ← map_mul, hγ, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
    exact ⟨h⁻¹, H06_le_G06SL (H06.inv_mem hh), rfl⟩
  calc Nat.card (𝒮ℒ ⧸ G06.subgroupOf 𝒮ℒ)
      ≤ Nat.card (Fin 12) := Nat.card_le_card_of_surjective f hsurj
    _ = 12 := by simp

/-- If a `1`-periodic holomorphic bounded-at-∞ function has vanishing `q`-coefficients up to `k`,
then `f =O[atImInfty] (fun τ ↦ exp (-2π (k + 1) τ.im))`. -/
lemma isBigO_exp_of_qExpansion_vanish {f : ℍ → ℂ} {k : ℕ}
    (hfper : Function.Periodic (f ∘ ofComplex) 1) (hfhol : MDiff f)
    (hfbdd : IsBoundedAtImInfty f) (hcoeff : ∀ j ≤ k, (qExpansion 1 f).coeff j = 0) :
    f =O[atImInfty] (fun τ : ℍ ↦ Real.exp (-2 * π * ((k + 1 : ℕ) : ℝ) * τ.im)) := by
  let c : ℕ → ℂ := fun m ↦ (qExpansion 1 f).coeff m
  have hhs34 : HasSum (fun m : ℕ ↦ c m • ((3 / 4 : ℂ) ^ m)) (cuspFunction 1 f (3 / 4 : ℂ)) :=
    hasSum_qExpansion_of_norm_lt one_pos hfper hfhol hfbdd (by norm_num)
  have ht0 : Tendsto (fun m : ℕ ↦ ‖c m‖ * (3 / 4 : ℝ) ^ m) atTop (nhds 0) := by
    have h1 := hhs34.summable.tendsto_cofinite_zero.comp Nat.cofinite_eq_atTop.symm.le
    have h2 := h1.norm
    simp only [norm_zero] at h2
    refine h2.congr fun m ↦ ?_
    simp [smul_eq_mul, norm_pow]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ, ‖c m‖ * (3 / 4 : ℝ) ^ m ≤ M := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht0.eventually (Metric.ball_mem_nhds 0 one_pos))
    let s : Finset ℕ := Finset.range (N + 1)
    let M0 := s.sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      (fun m ↦ ‖c m‖ * (3 / 4 : ℝ) ^ m)
    refine ⟨max M0 1, le_trans zero_le_one (le_max_right _ _), fun m ↦ ?_⟩
    rcases le_or_gt m N with hm | hm
    · exact (Finset.le_sup' (fun m ↦ ‖c m‖ * (3 / 4 : ℝ) ^ m)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans (le_max_left _ _)
    · have h1 := hN m hm.le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      exact h1.le.trans (le_max_right _ _)
  let K : ℝ := M * (4 / 3 : ℝ) ^ (k + 1) * 3
  refine Asymptotics.IsBigO.of_bound K ?_
  have hev : ∀ᶠ τ : ℍ in atImInfty, ‖Function.Periodic.qParam 1 τ‖ ≤ 1 / 2 :=
    (qParam_tendsto_atImInfty one_pos).eventually
      (Metric.closedBall_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)) |>
      fun h ↦ h.mono fun τ hτ ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hτ
  filter_upwards [hev] with τ hτ
  set q : ℂ := Function.Periodic.qParam 1 τ
  have hq_norm : ‖q‖ = Real.exp (-2 * π * τ.im) := by
    simp [q, Function.Periodic.qParam, Complex.norm_exp]
  have hhs := hasSum_qExpansion one_pos hfper hfhol hfbdd τ
  have hsumm_norm : Summable (fun m : ℕ ↦ ‖c m • q ^ m‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (f := fun m : ℕ ↦ M * (2 / 3 : ℝ) ^ m) (fun m ↦ ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M)
    rw [smul_eq_mul, norm_mul, norm_pow]
    have hcm := hM.2 m
    have hqle : ‖q‖ ^ m ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (norm_nonneg q) hτ m
    calc ‖c m‖ * ‖q‖ ^ m ≤ ‖c m‖ * (1 / 2 : ℝ) ^ m := mul_le_mul_of_nonneg_left hqle (norm_nonneg _)
      _ = (‖c m‖ * (3 / 4 : ℝ) ^ m) * (2 / 3 : ℝ) ^ m := by
          rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ M * (2 / 3 : ℝ) ^ m := mul_le_mul_of_nonneg_right hcm (by positivity)
  have hnorm_le : ‖f τ‖ ≤ ∑' m : ℕ, ‖c m • q ^ m‖ := by
    rw [← hhs.tsum_eq]
    exact norm_tsum_le_tsum_norm hsumm_norm
  have hshift : (∑' m : ℕ, ‖c m • q ^ m‖) =
      ∑' j : ℕ, ‖c (j + (k + 1)) • q ^ (j + (k + 1))‖ := by
    rw [← hsumm_norm.sum_add_tsum_nat_add (k + 1)]
    have hsum0 : ∑ i ∈ Finset.range (k + 1), ‖c i • q ^ i‖ = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp [c, hcoeff i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    rw [hsum0, zero_add]
  have hterm : ∀ j : ℕ, ‖c (j + (k + 1)) • q ^ (j + (k + 1))‖ ≤
      (M * (4 / 3 : ℝ) ^ (k + 1) * ‖q‖ ^ (k + 1)) * (2 / 3 : ℝ) ^ j := by
    intro j
    rw [smul_eq_mul, norm_mul, norm_pow, pow_add]
    have hcm := hM.2 (j + (k + 1))
    have hqle : ‖q‖ ^ j ≤ (1 / 2 : ℝ) ^ j := pow_le_pow_left₀ (norm_nonneg q) hτ j
    calc ‖c (j + (k + 1))‖ * (‖q‖ ^ j * ‖q‖ ^ (k + 1))
        ≤ ‖c (j + (k + 1))‖ * ((1 / 2 : ℝ) ^ j * ‖q‖ ^ (k + 1)) := by gcongr
      _ = (‖c (j + (k + 1))‖ * (3 / 4 : ℝ) ^ (j + (k + 1))) *
            ((4 / 3 : ℝ) ^ (k + 1) * ‖q‖ ^ (k + 1) * (2 / 3 : ℝ) ^ j) := by
          have h34 : (3 / 4 : ℝ) ^ (j + (k + 1)) * ((4 / 3 : ℝ) ^ (k + 1) * (2 / 3 : ℝ) ^ j) =
              (1 / 2 : ℝ) ^ j := by
            rw [pow_add]
            calc (3 / 4 : ℝ) ^ j * (3 / 4 : ℝ) ^ (k + 1) *
                  ((4 / 3 : ℝ) ^ (k + 1) * (2 / 3 : ℝ) ^ j)
                = ((3 / 4 : ℝ) * (2 / 3 : ℝ)) ^ j * ((3 / 4 : ℝ) * (4 / 3 : ℝ)) ^ (k + 1) := by
                    rw [mul_pow, mul_pow]; ring
              _ = (1 / 2 : ℝ) ^ j := by norm_num
          calc ‖c (j + (k + 1))‖ * ((1 / 2 : ℝ) ^ j * ‖q‖ ^ (k + 1))
              = ‖c (j + (k + 1))‖ * ((3 / 4 : ℝ) ^ (j + (k + 1)) *
                  ((4 / 3 : ℝ) ^ (k + 1) * (2 / 3 : ℝ) ^ j) * ‖q‖ ^ (k + 1)) := by
                    rw [h34]
            _ = (‖c (j + (k + 1))‖ * (3 / 4 : ℝ) ^ (j + (k + 1))) *
                  ((4 / 3 : ℝ) ^ (k + 1) * ‖q‖ ^ (k + 1) * (2 / 3 : ℝ) ^ j) := by ring
      _ ≤ M * ((4 / 3 : ℝ) ^ (k + 1) * ‖q‖ ^ (k + 1) * (2 / 3 : ℝ) ^ j) := by
          gcongr
      _ = (M * (4 / 3 : ℝ) ^ (k + 1) * ‖q‖ ^ (k + 1)) * (2 / 3 : ℝ) ^ j := by ring
  have hgeom : HasSum (fun j : ℕ ↦ (M * (4 / 3 : ℝ) ^ (k + 1) * ‖q‖ ^ (k + 1)) * (2 / 3 : ℝ) ^ j)
      ((M * (4 / 3 : ℝ) ^ (k + 1) * ‖q‖ ^ (k + 1)) * (1 - 2 / 3 : ℝ)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hts_le := ((summable_nat_add_iff (k + 1)).mpr hsumm_norm).tsum_le_tsum hterm hgeom.summable
  rw [hgeom.tsum_eq] at hts_le
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hexp_pow : ‖q‖ ^ (k + 1) = Real.exp (-2 * π * ((k + 1 : ℕ) : ℝ) * τ.im) := by
    rw [hq_norm, ← Real.exp_nat_mul]
    congr 1; ring
  rw [hshift] at hnorm_le
  calc ‖f τ‖ ≤ (M * (4 / 3 : ℝ) ^ (k + 1) * ‖q‖ ^ (k + 1)) * (1 - 2 / 3 : ℝ)⁻¹ :=
        hnorm_le.trans hts_le
    _ = K * Real.exp (-2 * π * ((k + 1 : ℕ) : ℝ) * τ.im) := by
        rw [hexp_pow]; dsimp only [K]; ring

/-- If a level-1 modular form decays like `exp (-2π (k + 1) τ.im)`, all `q`-coefficients up to
`k` vanish. -/
lemma qExpansion_coeff_eq_zero_of_isBigO {m : ℤ} {f : ModularForm 𝒮ℒ m} {k : ℕ}
    (hdec : (f : ℍ → ℂ) =O[atImInfty] (fun τ : ℍ ↦ Real.exp (-2 * π * ((k + 1 : ℕ) : ℝ) * τ.im)))
    {j : ℕ} (hj : j ≤ k) : (qExpansion 1 f).coeff j = 0 := by
  obtain ⟨C, hC⟩ := hdec.bound
  obtain ⟨Y, hY⟩ := (UpperHalfPlane.atImInfty_mem _).mp hC
  have hCnn : 0 ≤ C := by
    have h1 := hY ⟨(max Y 1 + 1) * Complex.I, by
      simp only [Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.I_im,
        mul_one, Complex.add_im, Complex.ofReal_im, Complex.one_im, add_zero, Complex.I_re,
        mul_zero]
      positivity⟩ (by simp; linarith [le_max_left Y 1])
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1)
      (by simp [Real.exp_pos])
  have hnorm_le : ∀ t : ℝ, max Y 1 ≤ t →
      ‖(qExpansion 1 f).coeff j‖ ≤ C * Real.exp (-2 * π * (((k + 1 : ℕ) : ℝ) - j) * t) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right Y 1).trans ht)
    have htY : Y ≤ t := (le_max_left Y 1).trans ht
    rw [ModularFormClass.qExpansion_coeff_eq_intervalIntegral
      f one_pos one_mem_strictPeriods_SL j ht0]
    simp only [Complex.ofReal_one, div_one, one_mul]
    have hbound : ∀ u ∈ Set.uIoc (0 : ℝ) 1,
        ‖1 / Function.Periodic.qParam 1 (u + t * Complex.I) ^ j *
          f ⟨u + t * Complex.I, by simpa using ht0⟩‖ ≤
        C * Real.exp (-2 * π * (((k + 1 : ℕ) : ℝ) - j) * t) := by
      intro u _
      have him : (⟨u + t * Complex.I, by simpa using ht0⟩ : ℍ).im = t := by simp
      have hfu := hY ⟨u + t * Complex.I, by simpa using ht0⟩ (by simpa [him] using htY)
      simp only [Set.mem_ofPred_eq] at hfu
      rw [him, Real.norm_of_nonneg (Real.exp_pos _).le] at hfu
      have hqnorm : ‖Function.Periodic.qParam 1 (u + t * Complex.I)‖ = Real.exp (-2 * π * t) := by
        simp [Function.Periodic.qParam, Complex.norm_exp]
      rw [norm_mul, one_div, norm_inv, norm_pow, hqnorm, ← Real.exp_nat_mul, ← Real.exp_neg]
      calc Real.exp (-(↑j * (-2 * π * t))) * ‖f ⟨u + t * Complex.I, _⟩‖
          ≤ Real.exp (-(↑j * (-2 * π * t))) * (C * Real.exp (-2 * π * ((k + 1 : ℕ) : ℝ) * t)) :=
            mul_le_mul_of_nonneg_left hfu (Real.exp_pos _).le
        _ = C * Real.exp (-2 * π * (((k + 1 : ℕ) : ℝ) - j) * t) := by
            rw [mul_left_comm, ← Real.exp_add]
            congr 2; ring
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    simpa using hint
  have htend : Tendsto (fun t : ℝ ↦ C * Real.exp (-2 * π * (((k + 1 : ℕ) : ℝ) - j) * t))
      atTop (nhds 0) := by
    have hpos : 0 < 2 * π * (((k + 1 : ℕ) : ℝ) - j) := by
      have hjk : (j : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hj
      have : 0 < ((k + 1 : ℕ) : ℝ) - j := sub_pos.mpr hjk
      positivity
    have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-(2 * π * (((k + 1 : ℕ) : ℝ) - j)) * t))
        atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hpos) tendsto_id)
    simpa [neg_mul] using h1.const_mul C
  have hle0 : ‖(qExpansion 1 f).coeff j‖ ≤ 0 :=
    ge_of_tendsto htend (eventually_atTop.mpr ⟨max Y 1, hnorm_le⟩)
  exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))

/-- **Sturm bound for `Γ₀(6)`:** a modular form `f : ModularForm G06 k` of natural weight `k`
whose `q`-expansion vanishes through order `k` is identically zero. -/
theorem sturm_bound_G06 {k : ℕ} (f : ModularForm G06 (k : ℤ))
    (hcoeff : ∀ j ≤ k, (qExpansion 1 f).coeff j = 0) : f = 0 := by
  classical
  let d : ℕ := Nat.card (𝒮ℒ ⧸ G06.subgroupOf 𝒮ℒ)
  have hd12 : d ≤ 12 := G06_relIndex_le_12
  let N0 : ModularForm 𝒮ℒ ((k : ℤ) * d) := ModularForm.norm 𝒮ℒ f
  let N : ModularForm 𝒮ℒ ((k * d : ℕ) : ℤ) := ModularForm.mcast (by push_cast; rfl) N0
  have hf_dec : (f : ℍ → ℂ) =O[atImInfty]
      (fun τ : ℍ ↦ Real.exp (-2 * π * ((k + 1 : ℕ) : ℝ) * τ.im)) := by
    have : Fact (IsCusp OnePoint.infty G06) :=
      ⟨G06.isCusp_of_mem_strictPeriods one_pos one_mem_strictPeriods_G06⟩
    exact isBigO_exp_of_qExpansion_vanish
      (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_G06)
      (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) hcoeff
  have hN_dec : (N : ℍ → ℂ) =O[atImInfty]
      (fun τ : ℍ ↦ Real.exp (-2 * π * ((k + 1 : ℕ) : ℝ) * τ.im)) := by
    let : Fintype (𝒮ℒ ⧸ G06.subgroupOf 𝒮ℒ) := Fintype.ofFinite _
    let q₁ : 𝒮ℒ ⧸ G06.subgroupOf 𝒮ℒ := ⟦1⟧
    have hprod_eq : (N : ℍ → ℂ) =
        fun τ ↦ (f : ℍ → ℂ) τ * ∏ q ∈ Finset.univ.erase q₁,
          SlashInvariantForm.quotientFunc f q τ := by
      ext τ
      have hNτ : (N : ℍ → ℂ) τ =
          ∏ q : 𝒮ℒ ⧸ G06.subgroupOf 𝒮ℒ, SlashInvariantForm.quotientFunc f q τ := by
        change (∏ q : 𝒮ℒ ⧸ G06.subgroupOf 𝒮ℒ, SlashInvariantForm.quotientFunc f q) τ = _
        rw [Finset.prod_apply]
      rw [hNτ, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q₁)]
      congr 1
      simp [q₁, SlashInvariantForm.quotientFunc_mk]
    rw [hprod_eq]
    have hrest_bdd : (fun τ : ℍ ↦ ∏ q ∈ Finset.univ.erase q₁,
        SlashInvariantForm.quotientFunc f q τ) =O[atImInfty] (1 : ℍ → ℝ) := by
      have heach : ∀ q ∈ Finset.univ.erase q₁,
          (fun τ : ℍ ↦ SlashInvariantForm.quotientFunc f q τ) =O[atImInfty] (1 : ℍ → ℝ) := by
        intro q _
        induction q using Quotient.inductionOn with
        | h r =>
          have hcusp : IsCusp OnePoint.infty (ConjAct.toConjAct (r.val⁻¹)⁻¹ • G06) := by
            have hinf : IsCusp OnePoint.infty 𝒮ℒ :=
              Subgroup.isCusp_of_mem_strictPeriods one_pos one_mem_strictPeriods_SL
            simpa only [inv_inv] using hinf.of_isFiniteRelIndex_conj r.2
          have hb := (ModularForm.translate f r.val⁻¹).bdd_at_cusps' hcusp
          rw [OnePoint.isBoundedAt_infty_iff, IsBoundedAtImInfty, Filter.BoundedAtFilter,
            ModularForm.toFun_eq_coe, ModularForm.coe_translate] at hb
          simpa [SlashInvariantForm.quotientFunc_mk] using hb
      have h1 : (1 : ℍ → ℝ) = fun _ ↦ ∏ _q ∈ Finset.univ.erase q₁, (1 : ℝ) := by ext; simp
      rw [h1]
      exact Asymptotics.IsBigO.finsetProd heach
    simpa using hf_dec.mul hrest_bdd
  have hN_coeff : ∀ j ≤ k, (qExpansion 1 N).coeff j = 0 := fun j hj ↦
    qExpansion_coeff_eq_zero_of_isBigO hN_dec hj
  have hord : (((k * d) / 12 : ℕ) : ℕ∞) < (qExpansion 1 N).order := by
    rcases h : (qExpansion 1 N).order with _ | n
    · exact WithTop.coe_lt_top _
    · have hne : (qExpansion 1 N).coeff n ≠ 0 := (PowerSeries.order_eq_nat.mp h).1
      have hlt : k < n := by
        by_contra hle
        exact hne (hN_coeff n (Nat.not_lt.mp hle))
      have hkd : (k * d) / 12 ≤ k := Nat.div_le_of_le_mul (by nlinarith)
      exact WithTop.coe_lt_coe.mpr (hkd.trans_lt hlt)
  have hN0 : N = 0 := ModularForm.sturm_bound_levelOne_nat hord
  have hnorm0 : N0 = 0 := by
    ext τ
    simpa [N] using congrFun (congrArg DFunLike.coe hN0) τ
  have hcoe0 : (f : ℍ → ℂ) = 0 := (ModularForm.norm_eq_zero_iff 𝒮ℒ f).mp hnorm0
  ext τ
  exact congrFun hcoe0 τ

end Gamma0SixSturm

/-! ### Section 4: Level-6 modular forms (`u², uv, v², H², P₂, P₃, P₆, ∂₂ g₁`) and identities -/

section LevelSixForms

open Matrix.SpecialLinearGroup ModularForm ModularFormClass
open UpperHalfPlane hiding I I_re I_im
open EisensteinSeries Derivative Complex
open scoped MatrixGroups ModularForm Manifold Pointwise

lemma slash_mapGL_eq (k : ℤ) (γ : SL(2, ℤ)) (f : ℍ → ℂ) :
    f ∣[k] (mapGL ℝ γ) = f ∣[k] γ := rfl

lemma denom_SL_eq (γ : SL(2, ℤ)) (τ : ℍ) :
    denom γ τ = (γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ) := by
  simp [denom, Matrix.SpecialLinearGroup.toGL]

lemma num_SL_eq (γ : SL(2, ℤ)) (τ : ℍ) :
    num γ τ = (γ 0 0 : ℂ) * τ + (γ 0 1 : ℂ) := by
  simp [num, Matrix.SpecialLinearGroup.toGL]

lemma coe_smul_SL_eq (γ : SL(2, ℤ)) (τ : ℍ) :
    ((γ • τ : ℍ) : ℂ) = num γ τ / denom γ τ := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, num_SL_eq, denom_SL_eq]
  simp

/-- Multiplication of `τ : ℍ` by a positive natural number `m ≥ 1`. -/
noncomputable def smulH (m : ℕ) (hm : 0 < m) (τ : ℍ) : ℍ :=
  ⟨(m : ℂ) * τ, by simp [mul_pos (Nat.cast_pos.mpr hm) τ.im_pos]⟩

@[simp] lemma coe_smulH (m : ℕ) (hm : 0 < m) (τ : ℍ) :
    ((smulH m hm τ : ℍ) : ℂ) = (m : ℂ) * τ := rfl

lemma eta_add_int (z : ℂ) (n : ℤ) :
    ModularForm.eta (z + n) = Complex.exp (π * I * n / 12) * ModularForm.eta z := by
  unfold ModularForm.eta
  have hq : Function.Periodic.qParam 24 (z + n) =
      Complex.exp (π * I * n / 12) * Function.Periodic.qParam 24 z := by
    simp only [Function.Periodic.qParam, ← Complex.exp_add]
    congr 1
    push_cast; ring
  have hprod : ∀ k : ℕ, ModularForm.eta_q k (z + n) = ModularForm.eta_q k z := by
    intro k
    simp only [ModularForm.eta_q, Function.Periodic.qParam, ofReal_one, div_one]
    congr 1
    have hper := Complex.exp_periodic.int_mul n (2 * π * I * z)
    convert hper using 2
    ring
  simp_rw [hq, hprod, mul_assoc]

lemma sqrt_mul_of_re_pos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    Complex.sqrt (a * b) = Complex.sqrt a * Complex.sqrt b := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hb
  have harg_a : |Complex.arg a| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha)
  have harg_b : |Complex.arg b| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hb)
  have hmem : Complex.arg a + Complex.arg b ∈ Set.Ioc (-π) π := by
    rw [abs_lt] at harg_a harg_b
    exact ⟨by linarith, by linarith⟩
  rw [sqrt_eq_exp (mul_ne_zero ha0 hb0), sqrt_eq_exp ha0, sqrt_eq_exp hb0,
    Complex.log_mul ha0 hb0 hmem, add_div, Complex.exp_add]

lemma sqrt_I_mul_of_re_pos {b : ℂ} (hb : 0 < b.re) :
    Complex.sqrt (I * b) = Complex.sqrt I * Complex.sqrt b := by
  have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hb
  have harg_b : |Complex.arg b| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hb)
  have hmem : Complex.arg I + Complex.arg b ∈ Set.Ioc (-π) π := by
    rw [Complex.arg_I]
    rw [abs_lt] at harg_b
    exact ⟨by linarith, by linarith⟩
  rw [sqrt_eq_exp (mul_ne_zero I_ne_zero hb0), sqrt_eq_exp I_ne_zero, sqrt_eq_exp hb0,
    Complex.log_mul I_ne_zero hb0 hmem, add_div, Complex.exp_add]

lemma sqrt_I_ne_zero : Complex.sqrt I ≠ 0 := by
  rw [sqrt_eq_exp I_ne_zero]
  exact Complex.exp_ne_zero _

lemma firstQuad_add_nat {z : ℂ} (hz1 : 0 < z.re) (hz2 : 0 < z.im) (a : ℕ) :
    0 < (z + a).re ∧ 0 < (z + a).im := by
  simp only [add_re, natCast_re, add_im, natCast_im, add_zero]
  exact ⟨by positivity, hz2⟩

lemma firstQuad_Ak {z : ℂ} (hz1 : 0 < z.re) (hz2 : 0 < z.im) (k : ℕ) :
    0 < (z / ((k : ℂ) * z + 1)).re ∧ 0 < (z / ((k : ℂ) * z + 1)).im := by
  have hden_re : 0 < ((k : ℂ) * z + 1).re := by
    simp only [add_re, mul_re, natCast_re, natCast_im, zero_mul, sub_zero, one_re]
    positivity
  have hden0 : (k : ℂ) * z + 1 ≠ 0 := fun h ↦ by simp [h] at hden_re
  have hns : 0 < Complex.normSq ((k : ℂ) * z + 1) := Complex.normSq_pos.mpr hden0
  rw [Complex.div_re, Complex.div_im]
  constructor
  · rw [← add_div]
    apply div_pos _ hns
    simp only [add_re, mul_re, natCast_re, natCast_im, zero_mul, sub_zero, one_re,
      add_im, mul_im, one_im]
    nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  · rw [← sub_div]
    apply div_pos _ hns
    simp only [add_re, mul_re, natCast_re, natCast_im, zero_mul, sub_zero, one_re,
      add_im, mul_im, one_im]
    nlinarith

/-- Exact `η` transformation under `A_k = [[1, 0], [k, 1]]` on the strict first quadrant. -/
lemma eta_Ak (k : ℕ) {z : ℂ} (hz1 : 0 < z.re) (hz2 : 0 < z.im) :
    ModularForm.eta (z / ((k : ℂ) * z + 1)) =
      Complex.exp (-π * I * k / 12) * Complex.sqrt ((k : ℂ) * z + 1) * ModularForm.eta z := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz1
  have hden_re : 0 < ((k : ℂ) * z + 1).re := by
    simp only [add_re, mul_re, natCast_re, natCast_im, zero_mul, sub_zero, one_re]
    positivity
  have hden0 : (k : ℂ) * z + 1 ≠ 0 := fun h ↦ by simp [h] at hden_re
  set w : ℂ := -1 / z - k
  have hw_im : 0 < w.im := by
    have hns : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
    simp only [w, sub_im, neg_div, neg_im, one_div, inv_im, natCast_im, sub_zero, neg_neg]
    exact div_pos hz2 hns
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_im
  have hrew : -1 / w = z / ((k : ℂ) * z + 1) := by
    rw [div_eq_div_iff hw0 hden0]
    simp only [w]
    field_simp [hz0]
    ring
  have hS1 := ModularForm.eta_comp_eq_csqrt_I_inv (by exact hw_im : w ∈ upperHalfPlaneSet)
  simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, hrew] at hS1
  have hT : ModularForm.eta w = Complex.exp (-π * I * k / 12) * ModularForm.eta (-1 / z) := by
    have heq : w = -1 / z + ((-k : ℤ) : ℂ) := by simp [w, sub_eq_add_neg]
    rw [heq, eta_add_int]
    congr 2; push_cast; ring
  have hS2 := ModularForm.eta_comp_eq_csqrt_I_inv (by exact hz2 : z ∈ upperHalfPlaneSet)
  simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at hS2
  rw [hS1, hT, hS2]
  -- Simplify `(√I)⁻¹ * (√I)⁻¹ * √w * √z = √(k*z + 1)` using first-quadrant square roots
  set u : ℂ := -I * w
  have hu_re : 0 < u.re := by
    have hns : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
    simp only [u, w, neg_mul, neg_re, I_mul_re, sub_im, neg_div, neg_im, one_div, inv_im,
      natCast_im, sub_zero, neg_neg]
    exact div_pos hz2 hns
  have hwu : w = I * u := by simp [u, ← mul_assoc]
  have hsqrt_w : Complex.sqrt w = Complex.sqrt I * Complex.sqrt u := by
    rw [hwu, sqrt_I_mul_of_re_pos hu_re]
  have huz : u * z = I * ((k : ℂ) * z + 1) := by
    simp only [u, w]
    field_simp [hz0]
    ring
  have hsqrt_uz : Complex.sqrt u * Complex.sqrt z =
      Complex.sqrt I * Complex.sqrt ((k : ℂ) * z + 1) := by
    rw [← sqrt_mul_of_re_pos hu_re hz1, huz, sqrt_I_mul_of_re_pos hden_re]
  have hsI := sqrt_I_ne_zero
  calc (Complex.sqrt I)⁻¹ * (Complex.sqrt w *
          (Complex.exp (-π * I * k / 12) *
            ((Complex.sqrt I)⁻¹ * (Complex.sqrt z * ModularForm.eta z))))
      = Complex.exp (-π * I * k / 12) *
          ((Complex.sqrt I)⁻¹ * (Complex.sqrt I)⁻¹ * (Complex.sqrt w * Complex.sqrt z)) *
          ModularForm.eta z := by ring
    _ = Complex.exp (-π * I * k / 12) *
          ((Complex.sqrt I)⁻¹ * (Complex.sqrt I)⁻¹ *
            (Complex.sqrt I * (Complex.sqrt u * Complex.sqrt z))) * ModularForm.eta z := by
          rw [hsqrt_w]; ring
    _ = Complex.exp (-π * I * k / 12) *
          ((Complex.sqrt I)⁻¹ * (Complex.sqrt I)⁻¹ *
            (Complex.sqrt I * (Complex.sqrt I * Complex.sqrt ((k : ℂ) * z + 1)))) *
          ModularForm.eta z := by rw [hsqrt_uz]
    _ = Complex.exp (-π * I * k / 12) * Complex.sqrt ((k : ℂ) * z + 1) * ModularForm.eta z := by
          field_simp [hsI]

/-- Palindromic `η` transformation under `A_k ∘ T^a ∘ A_k` on the strict first quadrant. -/
lemma eta_Ak_Ta_Ak (k a : ℕ) {z : ℂ} (hz1 : 0 < z.re) (hz2 : 0 < z.im) :
    ModularForm.eta ((((k : ℂ) * a + 1) * z + a) / ((k : ℂ) * (k * a + 2) * z + (k * a + 1))) =
      Complex.exp (π * I * ((a : ℂ) - 2 * k) / 12) *
        Complex.sqrt ((k : ℂ) * (k * a + 2) * z + (k * a + 1)) * ModularForm.eta z := by
  set w₁ : ℂ := z / ((k : ℂ) * z + 1)
  have hw₁ := firstQuad_Ak hz1 hz2 k
  set w₂ : ℂ := w₁ + a
  have hw₂ := firstQuad_add_nat hw₁.1 hw₁.2 a
  have hd1_re : 0 < ((k : ℂ) * z + 1).re := by
    simp only [add_re, mul_re, natCast_re, natCast_im, zero_mul, sub_zero, one_re]
    positivity
  have hd1_ne : (k : ℂ) * z + 1 ≠ 0 := fun h ↦ by simp [h] at hd1_re
  have hd2_re : 0 < ((k : ℂ) * w₂ + 1).re := by
    have hw2_re : 0 < w₂.re := hw₂.1
    simp only [add_re, mul_re, natCast_re, natCast_im, zero_mul, sub_zero, one_re]
    positivity
  have hd2_ne : (k : ℂ) * w₂ + 1 ≠ 0 := fun h ↦ by simp [h] at hd2_re
  have hprod : ((k : ℂ) * w₂ + 1) * ((k : ℂ) * z + 1) =
      (k : ℂ) * (k * a + 2) * z + (k * a + 1) := by
    have h1 : (k : ℂ) * w₂ * ((k : ℂ) * z + 1) =
        (k : ℂ) * z + (k : ℂ) * a * ((k : ℂ) * z + 1) := by
      dsimp only [w₂, w₁]
      rw [mul_add (k : ℂ) (z / ((k : ℂ) * z + 1)) (a : ℂ), add_mul,
        mul_assoc (k : ℂ), div_mul_cancel₀ _ hd1_ne]
    rw [add_mul, h1]
    ring
  have harg : w₂ / ((k : ℂ) * w₂ + 1) =
      (((k : ℂ) * a + 1) * z + a) / ((k : ℂ) * (k * a + 2) * z + (k * a + 1)) := by
    rw [← hprod]
    have hnum : w₂ * ((k : ℂ) * z + 1) = ((k : ℂ) * a + 1) * z + a := by
      simp only [w₂, w₁]
      rw [add_mul, div_mul_cancel₀ _ hd1_ne]
      ring
    rw [← hnum]
    field_simp [hd1_ne, hd2_ne]
  rw [← harg, eta_Ak k hw₂.1 hw₂.2]
  have hT : ModularForm.eta w₂ = Complex.exp (π * I * a / 12) * ModularForm.eta w₁ := by
    simpa [w₂] using eta_add_int w₁ (a : ℤ)
  rw [hT, eta_Ak k hz1 hz2]
  have hsq : Complex.sqrt ((k : ℂ) * w₂ + 1) * Complex.sqrt ((k : ℂ) * z + 1) =
      Complex.sqrt ((k : ℂ) * (k * a + 2) * z + (k * a + 1)) := by
    rw [← sqrt_mul_of_re_pos hd2_re hd1_re, hprod]
  have hexp : Complex.exp (-π * I * k / 12) * Complex.exp (π * I * a / 12) *
      Complex.exp (-π * I * k / 12) = Complex.exp (π * I * ((a : ℂ) - 2 * k) / 12) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  calc Complex.exp (-π * I * k / 12) * Complex.sqrt ((k : ℂ) * w₂ + 1) *
          (Complex.exp (π * I * a / 12) *
            (Complex.exp (-π * I * k / 12) * Complex.sqrt ((k : ℂ) * z + 1) * ModularForm.eta z))
      = (Complex.exp (-π * I * k / 12) * Complex.exp (π * I * a / 12) *
          Complex.exp (-π * I * k / 12)) *
        (Complex.sqrt ((k : ℂ) * w₂ + 1) * Complex.sqrt ((k : ℂ) * z + 1)) * ModularForm.eta z := by
          ring
    _ = Complex.exp (π * I * ((a : ℂ) - 2 * k) / 12) *
          Complex.sqrt ((k : ℂ) * (k * a + 2) * z + (k * a + 1)) * ModularForm.eta z := by
          rw [hexp, hsq]

/-- Palindromic `η` transformation under `T^a ∘ A_k ∘ T^a` on the strict first quadrant. -/
lemma eta_Ta_Ak_Ta (a k : ℕ) {z : ℂ} (hz1 : 0 < z.re) (hz2 : 0 < z.im) :
    ModularForm.eta ((((k : ℂ) * a + 1) * z + a * (k * a + 2)) / ((k : ℂ) * z + (k * a + 1))) =
      Complex.exp (π * I * (2 * (a : ℂ) - k) / 12) *
        Complex.sqrt ((k : ℂ) * z + (k * a + 1)) * ModularForm.eta z := by
  set w₁ : ℂ := z + a
  have hw₁ := firstQuad_add_nat hz1 hz2 a
  have hden_re : 0 < ((k : ℂ) * w₁ + 1).re := by
    have hw1_re : 0 < w₁.re := hw₁.1
    simp only [add_re, mul_re, natCast_re, natCast_im, zero_mul, sub_zero, one_re]
    positivity
  have hden_ne : (k : ℂ) * w₁ + 1 ≠ 0 := fun h ↦ by simp [h] at hden_re
  have hden_eq : (k : ℂ) * w₁ + 1 = (k : ℂ) * z + (k * a + 1) := by simp [w₁]; ring
  have harg : w₁ / ((k : ℂ) * w₁ + 1) + a =
      (((k : ℂ) * a + 1) * z + a * (k * a + 2)) / ((k : ℂ) * z + (k * a + 1)) := by
    rw [div_add' _ _ _ hden_ne, hden_eq]
    congr 1
    simp only [w₁]; ring
  rw [← harg]
  have hT1 := eta_add_int (w₁ / ((k : ℂ) * w₁ + 1)) (a : ℤ)
  have hT2 := eta_add_int z (a : ℤ)
  simp only [Int.cast_natCast] at hT1 hT2
  rw [hT1, eta_Ak k hw₁.1 hw₁.2, hT2, hden_eq]
  have hexp : Complex.exp (π * I * a / 12) * Complex.exp (-π * I * k / 12) *
      Complex.exp (π * I * a / 12) = Complex.exp (π * I * (2 * (a : ℂ) - k) / 12) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  calc Complex.exp (π * I * a / 12) *
          (Complex.exp (-π * I * k / 12) * Complex.sqrt ((k : ℂ) * z + (k * a + 1)) *
            (Complex.exp (π * I * a / 12) * ModularForm.eta z))
      = (Complex.exp (π * I * a / 12) * Complex.exp (-π * I * k / 12) *
          Complex.exp (π * I * a / 12)) *
        Complex.sqrt ((k : ℂ) * z + (k * a + 1)) * ModularForm.eta z := by ring
    _ = Complex.exp (π * I * (2 * (a : ℂ) - k) / 12) *
          Complex.sqrt ((k : ℂ) * z + (k * a + 1)) * ModularForm.eta z := by rw [hexp]

/-! #### Hermite normal form for `[[m, 0], [0, 1]] * γ` -/

lemma exists_SL2Z_mul_upperTri (m : ℕ) (hm : 0 < m) (γ : SL(2, ℤ)) :
    let g : ℕ := Int.gcd (m : ℤ) (γ 1 0)
    ∃ β : SL(2, ℤ), ∃ h : ℤ,
      0 < g ∧ g ∣ m ∧ (g : ℤ) ∣ γ 1 0 ∧
      (β 1 0 : ℤ) * g = γ 1 0 ∧
      ∀ τ : ℍ,
        let w : ℍ := ⟨((g : ℂ) * τ + h) / ((m / g : ℕ) : ℂ), by
          have hg0 : 0 < g := Nat.pos_of_ne_zero (by
            intro h0
            have := Int.gcd_eq_zero_iff.mp h0
            omega)
          have hmg0 : 0 < m / g := Nat.div_pos (Nat.le_of_dvd hm (by
            have hd : (g : ℤ) ∣ (m : ℤ) := Int.gcd_dvd_left _ _
            exact_mod_cast hd)) hg0
          have hden_pos : (0 : ℝ) < ((m / g : ℕ) : ℝ) := Nat.cast_pos.mpr hmg0
          rw [show ((g : ℂ) * ↑τ + ↑h) / ((m / g : ℕ) : ℂ) =
              (((g : ℝ) / ((m / g : ℕ) : ℝ) : ℝ) : ℂ) * ↑τ + (h : ℂ) / ((m / g : ℕ) : ℂ) by
            push_cast; field_simp [hden_pos.ne']]
          simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, div_im, intCast_im,
            natCast_re, intCast_re, natCast_im, mul_zero, sub_zero, zero_div]
          exact mul_pos (div_pos (Nat.cast_pos.mpr hg0) hden_pos) τ.im_pos⟩
        (m : ℂ) * (γ • τ : ℍ) = (β • w : ℍ) ∧
        denom β w = ((g : ℂ) / m) * denom γ τ := by
  intro g
  have hgm_int : (g : ℤ) ∣ (m : ℤ) := Int.gcd_dvd_left (m : ℤ) (γ 1 0)
  have hgm : g ∣ m := Int.ofNat_dvd.mp hgm_int
  have hgc : (g : ℤ) ∣ γ 1 0 := Int.gcd_dvd_right (m : ℤ) (γ 1 0)
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hgm hm
  have hmg_pos : 0 < m / g := Nat.div_pos (Nat.le_of_dvd hm hgm) hg_pos
  set m' : ℕ := m / g
  set c' : ℤ := (γ 1 0) / (g : ℤ)
  have hm'_eq : (m' : ℤ) * g = m := by
    have : m' * g = m := Nat.div_mul_cancel hgm
    exact_mod_cast this
  have hc'_eq : c' * g = γ 1 0 := Int.ediv_mul_cancel hgc
  have hcop_mc : IsCoprime (m' : ℤ) c' := by
    have h1 : Int.gcd (m' : ℤ) c' = 1 := by
      have hmul : Int.gcd ((m' : ℤ) * g) (c' * g) = Int.gcd (m' : ℤ) c' * g := by
        rw [Int.gcd_mul_right, Int.natAbs_natCast]
      rw [hm'_eq, hc'_eq] at hmul
      have h1' : g = Int.gcd (m' : ℤ) c' * g := hmul
      exact Nat.eq_of_mul_eq_mul_right hg_pos (by linarith)
    exact Int.isCoprime_iff_gcd_eq_one.mpr h1
  have hdetγ : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.2; rwa [Matrix.det_fin_two] at this
  have hcop_ac : IsCoprime (γ 0 0) c' := by
    refine ⟨γ 1 1, -(γ 0 1 * g), ?_⟩
    linear_combination hdetγ - γ 0 1 * hc'_eq
  have hcop : IsCoprime ((m' : ℤ) * γ 0 0) c' := hcop_mc.mul_left hcop_ac
  obtain ⟨β, hβ0, hβ1⟩ := hcop.exists_SL2_col 0
  set h : ℤ := β 1 1 * ((m : ℤ) * γ 0 1) - β 0 1 * γ 1 1
  have hdetβ : β 0 0 * β 1 1 - β 0 1 * β 1 0 = 1 := by
    have := β.2; rwa [Matrix.det_fin_two] at this
  have hrel00 : β 0 0 * g = (m : ℤ) * γ 0 0 := by rw [hβ0]; linear_combination γ 0 0 * hm'_eq
  have hrel10 : β 1 0 * g = γ 1 0 := by rw [hβ1, hc'_eq]
  have h3 : (m' : ℤ) * γ 1 0 = (m : ℤ) * β 1 0 := by
    have : (m' : ℤ) * (c' * g) = ((m' : ℤ) * g) * c' := by ring
    rw [hc'_eq, hm'_eq, ← hβ1] at this
    exact this
  have hzero : (m : ℤ) * β 1 0 * γ 0 1 - β 0 0 * γ 1 1 + m' = 0 := by
    linear_combination -(m' : ℤ) * hdetγ - γ 0 1 * h3 - γ 1 1 * hβ0
  have hrel01 : β 0 0 * h + β 0 1 * m' = (m : ℤ) * γ 0 1 := by
    simp only [h]
    linear_combination (m : ℤ) * γ 0 1 * hdetβ + β 0 1 * hzero
  have hrel11 : β 1 0 * h + β 1 1 * m' = γ 1 1 := by
    simp only [h]
    linear_combination γ 1 1 * hdetβ + β 1 1 * hzero
  refine ⟨β, h, hg_pos, hgm, hgc, hrel10, fun τ ↦ ?_⟩
  have hm'_ne : ((m' : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hmg_pos.ne'
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hg_ne : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hdenγ : denom γ τ ≠ 0 := denom_ne_zero γ τ
  set w : ℍ := ⟨((g : ℂ) * τ + h) / (m' : ℂ), by
    have hden_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hmg_pos
    rw [show ((g : ℂ) * ↑τ + ↑h) / (m' : ℂ) =
        (((g : ℝ) / (m' : ℝ) : ℝ) : ℂ) * ↑τ + (h : ℂ) / (m' : ℂ) by
      push_cast; field_simp [hden_pos.ne']]
    simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, div_im, intCast_im,
      natCast_re, intCast_re, natCast_im, mul_zero, sub_zero, zero_div]
    exact mul_pos (div_pos (Nat.cast_pos.mpr hg_pos) hden_pos) τ.im_pos⟩
  have hden_eq : denom β w = ((g : ℂ) / m) * denom γ τ := by
    rw [denom_SL_eq, denom_SL_eq]
    have hwcoe : (w : ℂ) = ((g : ℂ) * τ + h) / (m' : ℂ) := rfl
    rw [hwcoe]
    have h10 : (β 1 0 : ℂ) * (g : ℂ) = (γ 1 0 : ℂ) := by exact_mod_cast hrel10
    have h11 : (β 1 0 : ℂ) * (h : ℂ) + (β 1 1 : ℂ) * (m' : ℂ) = (γ 1 1 : ℂ) := by
      exact_mod_cast hrel11
    have hmg : (m' : ℂ) * (g : ℂ) = (m : ℂ) := by exact_mod_cast hm'_eq
    field_simp [hm'_ne, hm_ne]
    linear_combination (m : ℂ) * (τ : ℂ) * h10 + (m : ℂ) * h11 -
      ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * hmg
  have hdenβ : denom β w ≠ 0 := denom_ne_zero β w
  have hnum_eq : num β w = (g : ℂ) * num γ τ := by
    rw [num_SL_eq, num_SL_eq]
    have hwcoe : (w : ℂ) = ((g : ℂ) * τ + h) / (m' : ℂ) := rfl
    rw [hwcoe]
    have h00 : (β 0 0 : ℂ) * (g : ℂ) = (m : ℂ) * (γ 0 0 : ℂ) := by exact_mod_cast hrel00
    have h01 : (β 0 0 : ℂ) * (h : ℂ) + (β 0 1 : ℂ) * (m' : ℂ) = (m : ℂ) * (γ 0 1 : ℂ) := by
      exact_mod_cast hrel01
    have hmg : (m' : ℂ) * (g : ℂ) = (m : ℂ) := by exact_mod_cast hm'_eq
    field_simp [hm'_ne]
    linear_combination (τ : ℂ) * h00 + h01 - ((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) * hmg
  refine ⟨?_, hden_eq⟩
  rw [coe_smul_SL_eq, coe_smul_SL_eq, hnum_eq, hden_eq]
  field_simp [hm_ne, hg_ne, hdenγ]

/-! #### Asymptotic envelope of `η(τ)` and general level-6 `η`-quotient constructor -/

lemma eta_norm_asymp :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ᶠ τ : ℍ in atImInfty,
        c₁ * Real.exp (-π * τ.im / 12) ≤ ‖ModularForm.eta τ‖ ∧
        ‖ModularForm.eta τ‖ ≤ c₂ * Real.exp (-π * τ.im / 12) := by
  have hlim := ModularForm.tendsto_atImInfty_tprod_one_sub_eta_q_pow
  have hball := hlim.eventually (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨(1 / 2 : ℝ) ^ (1 / 24 : ℝ), (2 : ℝ) ^ (1 / 24 : ℝ), by positivity, by positivity, ?_⟩
  filter_upwards [hball] with τ hτ
  have hdist : ‖(∏' n, (1 - ModularForm.eta_q n τ) ^ 24) - 1‖ < 1 / 2 := by
    simpa [Complex.dist_eq] using hτ
  have hprod_lo : (1 / 2 : ℝ) ≤ ‖∏' n, (1 - ModularForm.eta_q n τ) ^ 24‖ := by
    have := norm_sub_norm_le (1 : ℂ) (∏' n, (1 - ModularForm.eta_q n τ) ^ 24)
    rw [norm_one, norm_sub_rev] at this
    linarith
  have hprod_hi : ‖∏' n, (1 - ModularForm.eta_q n τ) ^ 24‖ ≤ 2 := by
    have := norm_sub_norm_le (∏' n, (1 - ModularForm.eta_q n τ) ^ 24) (1 : ℂ)
    rw [norm_one] at this
    linarith
  have hΔ : ‖ModularForm.eta τ‖ ^ 24 =
      Real.exp (-2 * π * τ.im) * ‖∏' n, (1 - ModularForm.eta_q n τ) ^ 24‖ := by
    have heq := ModularForm.discriminant_eq_q_prod τ
    have hnorm := congrArg norm heq
    simp only [ModularForm.discriminant, norm_pow, norm_mul, Function.Periodic.qParam,
      ofReal_one, div_one, Complex.norm_exp] at hnorm
    simpa [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im] using hnorm
  have hexp_eq : (Real.exp (-2 * π * τ.im)) ^ (1 / 24 : ℝ) = Real.exp (-π * τ.im / 12) := by
    rw [← Real.exp_mul]; congr 1; ring
  have heta_eq : ‖ModularForm.eta τ‖ = (‖ModularForm.eta τ‖ ^ 24) ^ (1 / 24 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  rw [heta_eq, hΔ, Real.mul_rpow (Real.exp_pos _).le (norm_nonneg _), hexp_eq]
  constructor
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hprod_lo
        (by norm_num : (0 : ℝ) ≤ 1 / 24)) (Real.exp_pos _).le
  · rw [mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg _) hprod_hi (by norm_num : (0 : ℝ) ≤ 1 / 24))
      (Real.exp_pos _).le

/-- Raw level-6 `η`-quotient function `η(τ)^r₁ η(2τ)^r₂ η(3τ)^r₃ η(6τ)^r₆`. -/
noncomputable def etaQuotFun (r1 r2 r3 r6 : ℤ) (τ : ℍ) : ℂ :=
  ModularForm.eta τ ^ r1 * ModularForm.eta (2 * (τ : ℂ)) ^ r2 *
    ModularForm.eta (3 * (τ : ℂ)) ^ r3 * ModularForm.eta (6 * (τ : ℂ)) ^ r6

lemma etaQuotFun_ne_zero (r1 r2 r3 r6 : ℤ) (τ : ℍ) : etaQuotFun r1 r2 r3 r6 τ ≠ 0 := by
  unfold etaQuotFun
  have h1 := ModularForm.eta_ne_zero τ.2
  have h2 := ModularForm.eta_ne_zero (smulH 2 (by decide) τ).2
  have h3 := ModularForm.eta_ne_zero (smulH 3 (by decide) τ).2
  have h6 := ModularForm.eta_ne_zero (smulH 6 (by decide) τ).2
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ h1) (zpow_ne_zero _ h2))
    (zpow_ne_zero _ h3)) (zpow_ne_zero _ h6)

lemma etaQuotFun_mdiff (r1 r2 r3 r6 : ℤ) : MDiff (etaQuotFun r1 r2 r3 r6) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hcomp : ∀ (m : ℕ) (hm : 0 < m) (r : ℤ),
      DifferentiableOn ℂ (fun z : ℂ ↦ ModularForm.eta ((m : ℂ) * z) ^ r) upperHalfPlaneSet := by
    intro m hm r z hz
    have hmz : (m : ℂ) * z ∈ upperHalfPlaneSet := by
      change 0 < ((m : ℂ) * z).im
      have hzim : 0 < z.im := hz
      simp [mul_pos (Nat.cast_pos.mpr hm) hzim]
    have hd : DifferentiableAt ℂ (fun w : ℂ ↦ ModularForm.eta ((m : ℂ) * w)) z :=
      (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hmz).comp z (by fun_prop)
    exact (hd.zpow (Or.inl (ModularForm.eta_ne_zero hmz))).differentiableWithinAt
  have hall := ((hcomp 1 (by decide) r1).mul (hcomp 2 (by decide) r2)).mul
    ((hcomp 3 (by decide) r3).mul (hcomp 6 (by decide) r6))
  refine hall.congr fun z hz ↦ ?_
  simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, etaQuotFun, Pi.mul_apply,
    Nat.cast_one, one_mul, Nat.cast_ofNat]
  ring

lemma discriminant_smulH_slash (m : ℕ) (hm : 0 < m) (hmd : m ∣ 6)
    (γ : SL(2, ℤ)) (hγ : γ ∈ G06SL) (τ : ℍ) :
    ModularForm.discriminant (smulH m hm (γ • τ)) =
      denom γ τ ^ (12 : ℤ) * ModularForm.discriminant (smulH m hm τ) := by
  have hc6 : (6 : ℤ) ∣ γ 1 0 := by
    have := CongruenceSubgroup.Gamma0_mem.mp hγ
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp this
  have hcm : (m : ℤ) ∣ γ 1 0 := dvd_trans (Int.ofNat_dvd.mpr hmd) hc6
  set γm : SL(2, ℤ) := ⟨!![γ 0 0, (m : ℤ) * γ 0 1; γ 1 0 / m, γ 1 1], by
    rw [Matrix.det_fin_two_of]
    have hdet := γ.2
    rw [Matrix.det_fin_two] at hdet
    have hdiv : (m : ℤ) * (γ 1 0 / m) = γ 1 0 := Int.mul_ediv_cancel' hcm
    linear_combination hdet - γ 0 1 * hdiv⟩
  have hact : smulH m hm (γ • τ) = γm • smulH m hm τ := by
    ext
    rw [coe_smulH, coe_smul_SL_eq, coe_smul_SL_eq, num_SL_eq, denom_SL_eq, num_SL_eq, denom_SL_eq]
    have hdiv : ((γ 1 0 / (m : ℤ) : ℤ) : ℂ) * (m : ℂ) = (γ 1 0 : ℂ) := by
      have : (γ 1 0 / (m : ℤ)) * m = γ 1 0 := Int.ediv_mul_cancel hcm
      exact_mod_cast this
    have hden : (γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ) ≠ 0 := by
      simpa [denom_SL_eq] using denom_ne_zero γ τ
    have hden' : (↑(γm 1 0) : ℂ) * ((m : ℂ) * ↑τ) + ↑(γm 1 1) = (γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ) := by
      simp only [γm, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linear_combination (τ : ℂ) * hdiv
    simp only [coe_smulH]
    rw [hden']
    simp only [γm, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [hden]
    push_cast; ring
  have hdenm : denom γm (smulH m hm τ) = denom γ τ := by
    rw [denom_SL_eq, denom_SL_eq, coe_smulH]
    have hdiv : ((γ 1 0 / (m : ℤ) : ℤ) : ℂ) * (m : ℂ) = (γ 1 0 : ℂ) := by
      have : (γ 1 0 / (m : ℤ)) * m = γ 1 0 := Int.ediv_mul_cancel hcm
      exact_mod_cast this
    simp only [γm, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination (τ : ℂ) * hdiv
  have hinv := congrFun (CuspForm.discriminant.slash_action_eq' (mapGL ℝ γm) ⟨γm, rfl⟩)
    (smulH m hm τ)
  rw [CuspForm.toFun_eq_coe, CuspForm.coe_discriminant, slash_mapGL_eq, SL_slash_apply, hdenm,
    ← hact] at hinv
  have hden : denom γ τ ≠ 0 := denom_ne_zero γ τ
  calc ModularForm.discriminant (smulH m hm (γ • τ))
      = ModularForm.discriminant (smulH m hm (γ • τ)) * denom γ τ ^ (-12 : ℤ) *
          denom γ τ ^ (12 : ℤ) := by
        rw [mul_assoc, ← zpow_add₀ hden]; simp
    _ = denom γ τ ^ (12 : ℤ) * ModularForm.discriminant (smulH m hm τ) := by
        rw [hinv, mul_comm]

/-- Weight-2 slash invariance on `Γ₀(6)` for an `η`-quotient satisfying the Newman conditions. -/
lemma etaQuotFun_slash_G06 (r1 r2 r3 r6 : ℤ)
    (hwt : r1 + r2 + r3 + r6 = 4)
    (hT : (24 : ℤ) ∣ r1 + 2 * r2 + 3 * r3 + 6 * r6)
    (hA : (24 : ℤ) ∣ 6 * r1 + 3 * r2 + 2 * r3 + r6)
    (hB : (24 : ℤ) ∣ -2 * r1 + 2 * r2 - 2 * r3 + 2 * r6) :
    ∀ γ ∈ G06, etaQuotFun r1 r2 r3 r6 ∣[(2 : ℤ)] γ = etaQuotFun r1 r2 r3 r6 := by
  let f : ℍ → ℂ := etaQuotFun r1 r2 r3 r6
  -- Step 1: `((f ∣[(2 : ℤ)] γ) τ / f τ) ^ 24 = 1` for every `γ ∈ G06SL`
  have hpow24 : ∀ (γ : SL(2, ℤ)), γ ∈ G06SL → ∀ τ : ℍ,
      ((f ∣[(2 : ℤ)] γ) τ / f τ) ^ 24 = 1 := by
    intro γ hγ τ
    have hden : denom γ τ ≠ 0 := denom_ne_zero γ τ
    have hfτ : f τ ≠ 0 := etaQuotFun_ne_zero r1 r2 r3 r6 τ
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 24 hfτ), SL_slash_apply, mul_pow]
    have hηpow : ∀ (m : ℕ) (hm : 0 < m) (hmd : m ∣ 6) (r : ℤ),
        (ModularForm.eta ((m : ℂ) * (γ • τ : ℍ)) ^ r) ^ 24 =
          denom γ τ ^ (12 * r) * (ModularForm.eta ((m : ℂ) * τ) ^ r) ^ 24 := by
      intro m hm hmd r
      have hcomm : ∀ z : ℂ, (z ^ r) ^ (24 : ℕ) = (z ^ (24 : ℕ)) ^ r := fun z ↦ by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
      rw [hcomm, hcomm,
        show ModularForm.eta ((m : ℂ) * (γ • τ : ℍ)) ^ 24 =
          ModularForm.discriminant (smulH m hm (γ • τ)) from rfl,
        discriminant_smulH_slash m hm hmd γ hγ τ, mul_zpow, ← zpow_mul]
      rfl
    have h1 := hηpow 1 (by decide) (by decide) r1
    have h2 := hηpow 2 (by decide) (by decide) r2
    have h3 := hηpow 3 (by decide) (by decide) r3
    have h6 := hηpow 6 (by decide) (by decide) r6
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at h1 h2 h3 h6
    simp only [f, etaQuotFun, mul_pow, h1, h2, h3, h6]
    have hzp : denom γ τ ^ (12 * r1) * denom γ τ ^ (12 * r2) * denom γ τ ^ (12 * r3) *
        denom γ τ ^ (12 * r6) * (denom γ τ ^ (-2 : ℤ)) ^ 24 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hden, ← zpow_add₀ hden, ← zpow_add₀ hden,
        ← zpow_add₀ hden, show ((24 : ℕ) : ℤ) = 24 from rfl]
      have hexp : 12 * r1 + 12 * r2 + 12 * r3 + 12 * r6 + (-2 : ℤ) * 24 = 0 := by omega
      rw [hexp, zpow_zero]
    calc (denom γ τ ^ (12 * r1) * (ModularForm.eta ↑τ ^ r1) ^ 24) *
            (denom γ τ ^ (12 * r2) * (ModularForm.eta (2 * ↑τ) ^ r2) ^ 24) *
            (denom γ τ ^ (12 * r3) * (ModularForm.eta (3 * ↑τ) ^ r3) ^ 24) *
            (denom γ τ ^ (12 * r6) * (ModularForm.eta (6 * ↑τ) ^ r6) ^ 24) *
            (denom γ τ ^ (-2 : ℤ)) ^ 24
        = (denom γ τ ^ (12 * r1) * denom γ τ ^ (12 * r2) * denom γ τ ^ (12 * r3) *
            denom γ τ ^ (12 * r6) * (denom γ τ ^ (-2 : ℤ)) ^ 24) *
          ((ModularForm.eta ↑τ ^ r1) ^ 24 * (ModularForm.eta (2 * ↑τ) ^ r2) ^ 24 *
            (ModularForm.eta (3 * ↑τ) ^ r3) ^ 24 * (ModularForm.eta (6 * ↑τ) ^ r6) ^ 24) := by
          ring
      _ = _ := by rw [hzp, one_mul]
  -- Step 2: Connectedness of `ℍ` implies `(f ∣[(2 : ℤ)] γ) τ / f τ` is constant in `τ`
  have hconst : ∀ (γ : SL(2, ℤ)), γ ∈ G06SL → ∀ τ₁ τ₂ : ℍ,
      (f ∣[(2 : ℤ)] γ) τ₁ / f τ₁ = (f ∣[(2 : ℤ)] γ) τ₂ / f τ₂ := by
    intro γ hγ τ₁ τ₂
    let g : ℂ → ℂ := fun z ↦ (f ∣[(2 : ℤ)] γ) (ofComplex z) / f (ofComplex z)
    have hg_diff : DifferentiableOn ℂ g upperHalfPlaneSet := by
      have h1 : MDiff (f ∣[(2 : ℤ)] γ) := (etaQuotFun_mdiff r1 r2 r3 r6).slash 2 (mapGL ℝ γ)
      have hd1 : DifferentiableOn ℂ ((f ∣[(2 : ℤ)] γ) ∘ ofComplex) upperHalfPlaneSet :=
        UpperHalfPlane.mdifferentiable_iff.mp h1
      have hd2 : DifferentiableOn ℂ (f ∘ ofComplex) upperHalfPlaneSet :=
        UpperHalfPlane.mdifferentiable_iff.mp (etaQuotFun_mdiff r1 r2 r3 r6)
      exact hd1.div hd2 fun z hz ↦ by
        simp only [ofComplex_apply_of_im_pos hz]
        exact etaQuotFun_ne_zero r1 r2 r3 r6 ⟨z, hz⟩
    have hg_deriv0 : ∀ z ∈ upperHalfPlaneSet, deriv g z = 0 := by
      intro z hz
      have hpow : (fun w ↦ g w ^ 24) =ᶠ[nhds z] fun _ ↦ (1 : ℂ) := by
        filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
        simpa [g, ofComplex_apply_of_im_pos hw] using hpow24 γ hγ ⟨w, hw⟩
      have hd : HasDerivAt (fun w ↦ g w ^ 24) (24 * g z ^ 23 * deriv g z) z := by
        have hgz := (hg_diff.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)).hasDerivAt
        have hdp : HasDerivAt (fun w ↦ g w ^ 24) (((24 : ℕ) : ℂ) * g z ^ (24 - 1) * deriv g z) z :=
          hgz.pow 24
        convert hdp using 1
        norm_num
      have hd0 : deriv (fun w ↦ g w ^ 24) z = 0 := by
        rw [hpow.deriv_eq, deriv_const]
      have hmul0 : (24 : ℂ) * g z ^ 23 * deriv g z = 0 := hd.deriv.symm.trans hd0
      have hgz_ne : g z ≠ 0 := by
        intro h0
        have hp := hpow24 γ hγ ⟨z, hz⟩
        have h0' : g z = 0 := h0
        simp only [g, ofComplex_apply_of_im_pos hz] at h0'
        rw [h0', zero_pow (by decide)] at hp
        exact zero_ne_one hp
      exact (mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 23 hgz_ne))
    have hpre := (convex_halfSpace_im_gt 0).isPreconnected
    have heq := isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero hpre hg_diff hg_deriv0
      τ₁.2 τ₂.2
    simpa [g, ofComplex_apply] using heq
  -- Helper: to verify `f ∣[(2 : ℤ)] γ = f` for `γ ∈ G06SL`, it suffices to check at `τ₀ = 1 + I`
  let τ₀ : ℍ := ⟨1 + I, by simp⟩
  have hcheck : ∀ (γ : SL(2, ℤ)), γ ∈ G06SL →
      (f ∣[(2 : ℤ)] γ) τ₀ = f τ₀ → f ∣[(2 : ℤ)] γ = f := by
    intro γ hγ hval
    ext τ
    have hratio := hconst γ hγ τ τ₀
    rw [hval, div_self (etaQuotFun_ne_zero r1 r2 r3 r6 τ₀)] at hratio
    exact (div_eq_one_iff_eq (etaQuotFun_ne_zero r1 r2 r3 r6 τ)).mp hratio
  have hcexp_24 : ∀ k : ℤ, (24 : ℤ) ∣ k → Complex.exp (π * I * k / 12) = 1 := by
    rintro k ⟨q, rfl⟩
    rw [show π * I * ((24 * q : ℤ) : ℂ) / 12 = (q : ℤ) * (2 * π * I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I q
  have hslash_neg1 : f ∣[(2 : ℤ)] (-1 : SL(2, ℤ)) = f := by
    ext τ
    rw [SL_slash_apply]
    have hact : (-1 : SL(2, ℤ)) • τ = τ := by
      ext; rw [coe_smul_SL_eq, num_SL_eq, denom_SL_eq]; simp
    have hden : denom (-1 : SL(2, ℤ)) τ = -1 := by rw [denom_SL_eq]; simp
    rw [hact, hden]; norm_num
  have hslash_T : f ∣[(2 : ℤ)] ModularGroup.T = f := by
    refine hcheck ModularGroup.T (H06_le_G06SL T_mem_H06) ?_
    rw [SL_slash_apply]
    have hact : ((ModularGroup.T • τ₀ : ℍ) : ℂ) = (τ₀ : ℂ) + 1 := by
      rw [modular_T_smul]; simp [add_comm]
    have hden : denom ModularGroup.T τ₀ = 1 := by rw [denom_SL_eq]; simp [ModularGroup.T]
    rw [hden, one_zpow, mul_one]
    have hm : ∀ (m : ℕ), ModularForm.eta ((m : ℂ) * (ModularGroup.T • τ₀ : ℍ)) =
        Complex.exp (π * I * m / 12) * ModularForm.eta ((m : ℂ) * τ₀) := fun m ↦ by
      rw [hact, mul_add, mul_one]
      simpa using eta_add_int ((m : ℂ) * τ₀) (m : ℤ)
    have h1 := hm 1; have h2 := hm 2; have h3 := hm 3; have h6 := hm 6
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at h1 h2 h3 h6
    have hexp1 : Complex.exp (π * I * 1 / 12) = Complex.exp (π * I / 12) := by simp
    rw [hexp1] at h1
    simp only [f, etaQuotFun, h1, h2, h3, h6, mul_zpow]
    have hexp :
        Complex.exp (π * I / 12) ^ r1 * Complex.exp (π * I * 2 / 12) ^ r2 *
        Complex.exp (π * I * 3 / 12) ^ r3 * Complex.exp (π * I * 6 / 12) ^ r6 = 1 := by
      rw [← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_int_mul,
        ← Complex.exp_int_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      convert hcexp_24 (r1 + 2 * r2 + 3 * r3 + 6 * r6) hT using 2
      push_cast; ring
    calc (Complex.exp (π * I / 12) ^ r1 * ModularForm.eta ↑τ₀ ^ r1) *
            (Complex.exp (π * I * 2 / 12) ^ r2 * ModularForm.eta (2 * ↑τ₀) ^ r2) *
            (Complex.exp (π * I * 3 / 12) ^ r3 * ModularForm.eta (3 * ↑τ₀) ^ r3) *
            (Complex.exp (π * I * 6 / 12) ^ r6 * ModularForm.eta (6 * ↑τ₀) ^ r6)
        = (Complex.exp (π * I / 12) ^ r1 * Complex.exp (π * I * 2 / 12) ^ r2 *
            Complex.exp (π * I * 3 / 12) ^ r3 * Complex.exp (π * I * 6 / 12) ^ r6) *
          (ModularForm.eta ↑τ₀ ^ r1 * ModularForm.eta (2 * ↑τ₀) ^ r2 *
            ModularForm.eta (3 * ↑τ₀) ^ r3 * ModularForm.eta (6 * ↑τ₀) ^ r6) := by ring
      _ = _ := by rw [hexp, one_mul]
  have hslash_A : f ∣[(2 : ℤ)] genA = f := by
    refine hcheck genA (H06_le_G06SL genA_mem_H06) ?_
    rw [SL_slash_apply]
    have hden : denom genA τ₀ = 6 * (τ₀ : ℂ) + 1 := by rw [denom_SL_eq]; simp [genA]
    have hact : ((genA • τ₀ : ℍ) : ℂ) = (τ₀ : ℂ) / (6 * (τ₀ : ℂ) + 1) := by
      rw [coe_smul_SL_eq, num_SL_eq, denom_SL_eq]; simp [genA]
    have hm : ∀ (m k : ℕ), m * k = 6 → 0 < m →
        ModularForm.eta ((m : ℂ) * (genA • τ₀ : ℍ)) =
          Complex.exp (-π * I * k / 12) * Complex.sqrt (6 * (τ₀ : ℂ) + 1) *
            ModularForm.eta ((m : ℂ) * τ₀) := by
      intro m k hmk hm0
      have h1 : (m : ℂ) * (genA • τ₀ : ℍ) =
          ((m : ℂ) * τ₀) / ((k : ℂ) * ((m : ℂ) * τ₀) + 1) := by
        rw [hact]
        have : (k : ℂ) * ((m : ℂ) * τ₀) + 1 = 6 * (τ₀ : ℂ) + 1 := by
          have hmk' : (k : ℂ) * (m : ℂ) = 6 := by exact_mod_cast (mul_comm k m).trans hmk
          linear_combination (τ₀ : ℂ) * hmk'
        rw [this]; ring
      have hre : 0 < ((m : ℂ) * τ₀).re := by
        change 0 < ((m : ℂ) * (1 + I)).re
        simp only [mul_re, natCast_re, add_re, one_re, I_re, add_zero, mul_one, natCast_im,
          add_im, one_im, I_im, zero_add, sub_zero]
        exact Nat.cast_pos.mpr hm0
      have him : 0 < ((m : ℂ) * τ₀).im := by
        change 0 < ((m : ℂ) * (1 + I)).im
        simp only [mul_im, natCast_re, add_im, one_im, I_im, zero_add, mul_one, natCast_im,
          add_re, one_re, I_re, add_zero]
        exact Nat.cast_pos.mpr hm0
      rw [h1, eta_Ak k hre him]
      have : (k : ℂ) * ((m : ℂ) * τ₀) + 1 = 6 * (τ₀ : ℂ) + 1 := by
        have hmk' : (k : ℂ) * (m : ℂ) = 6 := by exact_mod_cast (mul_comm k m).trans hmk
        linear_combination (τ₀ : ℂ) * hmk'
      rw [this]
    have h1 := hm 1 6 rfl (by decide)
    have h2 := hm 2 3 rfl (by decide)
    have h3 := hm 3 2 rfl (by decide)
    have h6 := hm 6 1 rfl (by decide)
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at h1 h2 h3 h6
    have hsq_eq : Complex.sqrt (6 * (τ₀ : ℂ) + 1) ^ 2 = 6 * (τ₀ : ℂ) + 1 := by
      have hne : 6 * (τ₀ : ℂ) + 1 ≠ 0 := by simp [τ₀, Complex.ext_iff]
      rw [sqrt_eq_exp hne, ← Complex.exp_nat_mul]
      have : (2 : ℕ) * (Complex.log (6 * (τ₀ : ℂ) + 1) / 2) = Complex.log (6 * (τ₀ : ℂ) + 1) := by
        push_cast; ring
      rw [this, Complex.exp_log hne]
    have hsq_ne : Complex.sqrt (6 * (τ₀ : ℂ) + 1) ≠ 0 := by
      intro h0; rw [h0] at hsq_eq; simp [τ₀, Complex.ext_iff] at hsq_eq
    have hsq_pow : Complex.sqrt (6 * (τ₀ : ℂ) + 1) ^ r1 * Complex.sqrt (6 * (τ₀ : ℂ) + 1) ^ r2 *
        Complex.sqrt (6 * (τ₀ : ℂ) + 1) ^ r3 * Complex.sqrt (6 * (τ₀ : ℂ) + 1) ^ r6 *
        (6 * (τ₀ : ℂ) + 1) ^ (-2 : ℤ) = 1 := by
      have hdne : 6 * (τ₀ : ℂ) + 1 ≠ 0 := by rw [← hsq_eq]; exact pow_ne_zero 2 hsq_ne
      have h4 : Complex.sqrt (6 * (τ₀ : ℂ) + 1) ^ (4 : ℤ) =
          (Complex.sqrt (6 * (τ₀ : ℂ) + 1) ^ 2) ^ 2 := by
        rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast]; ring
      rw [← zpow_add₀ hsq_ne, ← zpow_add₀ hsq_ne, ← zpow_add₀ hsq_ne, hwt, h4, hsq_eq,
        ← zpow_natCast, ← zpow_add₀ hdne]
      simp
    have hexp :
        Complex.exp (-π * I * 6 / 12) ^ r1 * Complex.exp (-π * I * 3 / 12) ^ r2 *
        Complex.exp (-π * I * 2 / 12) ^ r3 * Complex.exp (-π * I * 1 / 12) ^ r6 = 1 := by
      rw [← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_int_mul,
        ← Complex.exp_int_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      have hneg : (24 : ℤ) ∣ -(6 * r1 + 3 * r2 + 2 * r3 + r6) := dvd_neg.mpr hA
      convert hcexp_24 (-(6 * r1 + 3 * r2 + 2 * r3 + r6)) hneg using 2
      push_cast; ring
    simp only [f, etaQuotFun, h1, h2, h3, h6, hden, mul_zpow]
    calc ((Complex.exp (-π * I * 6 / 12) ^ r1 * Complex.sqrt (6 * ↑τ₀ + 1) ^ r1) *
            ModularForm.eta ↑τ₀ ^ r1) *
          ((Complex.exp (-π * I * 3 / 12) ^ r2 * Complex.sqrt (6 * ↑τ₀ + 1) ^ r2) *
            ModularForm.eta (2 * ↑τ₀) ^ r2) *
          ((Complex.exp (-π * I * 2 / 12) ^ r3 * Complex.sqrt (6 * ↑τ₀ + 1) ^ r3) *
            ModularForm.eta (3 * ↑τ₀) ^ r3) *
          ((Complex.exp (-π * I * 1 / 12) ^ r6 * Complex.sqrt (6 * ↑τ₀ + 1) ^ r6) *
            ModularForm.eta (6 * ↑τ₀) ^ r6) *
          (6 * ↑τ₀ + 1) ^ (-2 : ℤ)
        = (Complex.exp (-π * I * 6 / 12) ^ r1 * Complex.exp (-π * I * 3 / 12) ^ r2 *
            Complex.exp (-π * I * 2 / 12) ^ r3 * Complex.exp (-π * I * 1 / 12) ^ r6) *
          (Complex.sqrt (6 * ↑τ₀ + 1) ^ r1 * Complex.sqrt (6 * ↑τ₀ + 1) ^ r2 *
            Complex.sqrt (6 * ↑τ₀ + 1) ^ r3 * Complex.sqrt (6 * ↑τ₀ + 1) ^ r6 *
            (6 * ↑τ₀ + 1) ^ (-2 : ℤ)) *
          (ModularForm.eta ↑τ₀ ^ r1 * ModularForm.eta (2 * ↑τ₀) ^ r2 *
            ModularForm.eta (3 * ↑τ₀) ^ r3 * ModularForm.eta (6 * ↑τ₀) ^ r6) := by ring
      _ = _ := by rw [hexp, hsq_pow, one_mul, one_mul]
  have hslash_B : f ∣[(2 : ℤ)] genB = f := by
    refine hcheck genB (H06_le_G06SL genB_mem_H06) ?_
    rw [SL_slash_apply]
    have hden : denom genB τ₀ = 12 * (τ₀ : ℂ) + 5 := by rw [denom_SL_eq]; simp [genB]
    have hact : ((genB • τ₀ : ℍ) : ℂ) = (5 * (τ₀ : ℂ) + 2) / (12 * (τ₀ : ℂ) + 5) := by
      rw [coe_smul_SL_eq, num_SL_eq, denom_SL_eq]; simp [genB]
    have hre : ∀ m : ℕ, 0 < m → 0 < ((m : ℂ) * τ₀).re := fun m hm ↦ by
      change 0 < ((m : ℂ) * (1 + I)).re
      simp only [mul_re, natCast_re, add_re, one_re, I_re, add_zero, mul_one, natCast_im,
        add_im, one_im, I_im, zero_add, sub_zero]
      exact Nat.cast_pos.mpr hm
    have him : ∀ m : ℕ, 0 < m → 0 < ((m : ℂ) * τ₀).im := fun m hm ↦ by
      change 0 < ((m : ℂ) * (1 + I)).im
      simp only [mul_im, natCast_re, add_im, one_im, I_im, zero_add, mul_one, natCast_im,
        add_re, one_re, I_re, add_zero]
      exact Nat.cast_pos.mpr hm
    have h1 : ModularForm.eta (genB • τ₀ : ℍ) =
        Complex.exp (π * I * (-2 : ℤ) / 12) * Complex.sqrt (12 * (τ₀ : ℂ) + 5) *
          ModularForm.eta τ₀ := by
      have := eta_Ak_Ta_Ak 2 2 (z := (τ₀ : ℂ)) (by simp [τ₀]) (by simp [τ₀])
      rw [hact]
      convert this using 2 <;> norm_num
    have h2 : ModularForm.eta (2 * (genB • τ₀ : ℍ)) =
        Complex.exp (π * I * (2 : ℤ) / 12) * Complex.sqrt (12 * (τ₀ : ℂ) + 5) *
          ModularForm.eta (2 * (τ₀ : ℂ)) := by
      have hraw := eta_Ak_Ta_Ak 1 4 (z := 2 * (τ₀ : ℂ)) (hre 2 (by decide)) (him 2 (by decide))
      have harg : 2 * ((genB • τ₀ : ℍ) : ℂ) =
          (((1 : ℕ) * (4 : ℕ) + 1) * (2 * (τ₀ : ℂ)) + (4 : ℕ)) /
            ((1 : ℕ) * ((1 : ℕ) * (4 : ℕ) + 2) * (2 * (τ₀ : ℂ)) + ((1 : ℕ) * (4 : ℕ) + 1)) := by
        rw [hact, ← mul_div_assoc]; congr 1 <;> (push_cast; ring)
      rw [harg, hraw]
      congr 2
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    have h3 : ModularForm.eta (3 * (genB • τ₀ : ℍ)) =
        Complex.exp (π * I * (-2 : ℤ) / 12) * Complex.sqrt (12 * (τ₀ : ℂ) + 5) *
          ModularForm.eta (3 * (τ₀ : ℂ)) := by
      have hraw := eta_Ta_Ak_Ta 1 4 (z := 3 * (τ₀ : ℂ)) (hre 3 (by decide)) (him 3 (by decide))
      have harg : 3 * ((genB • τ₀ : ℍ) : ℂ) =
          (((4 : ℕ) * (1 : ℕ) + 1) * (3 * (τ₀ : ℂ)) + (1 : ℕ) * ((4 : ℕ) * (1 : ℕ) + 2)) /
            ((4 : ℕ) * (3 * (τ₀ : ℂ)) + ((4 : ℕ) * (1 : ℕ) + 1)) := by
        rw [hact, ← mul_div_assoc]; congr 1 <;> (push_cast; ring)
      rw [harg, hraw]
      congr 2
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    have h6 : ModularForm.eta (6 * (genB • τ₀ : ℍ)) =
        Complex.exp (π * I * (2 : ℤ) / 12) * Complex.sqrt (12 * (τ₀ : ℂ) + 5) *
          ModularForm.eta (6 * (τ₀ : ℂ)) := by
      have hraw := eta_Ta_Ak_Ta 2 2 (z := 6 * (τ₀ : ℂ)) (hre 6 (by decide)) (him 6 (by decide))
      have harg : 6 * ((genB • τ₀ : ℍ) : ℂ) =
          (((2 : ℕ) * (2 : ℕ) + 1) * (6 * (τ₀ : ℂ)) + (2 : ℕ) * ((2 : ℕ) * (2 : ℕ) + 2)) /
            ((2 : ℕ) * (6 * (τ₀ : ℂ)) + ((2 : ℕ) * (2 : ℕ) + 1)) := by
        rw [hact, ← mul_div_assoc]; congr 1 <;> (push_cast; ring)
      rw [harg, hraw]
      congr 2
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    have hsq_eq : Complex.sqrt (12 * (τ₀ : ℂ) + 5) ^ 2 = 12 * (τ₀ : ℂ) + 5 := by
      have hne : 12 * (τ₀ : ℂ) + 5 ≠ 0 := by simp [τ₀, Complex.ext_iff]
      rw [sqrt_eq_exp hne, ← Complex.exp_nat_mul]
      have : (2 : ℕ) * (Complex.log (12 * (τ₀ : ℂ) + 5) / 2) = Complex.log (12 * (τ₀ : ℂ) + 5) := by
        push_cast; ring
      rw [this, Complex.exp_log hne]
    have hsq_ne : Complex.sqrt (12 * (τ₀ : ℂ) + 5) ≠ 0 := by
      intro h0; rw [h0] at hsq_eq; simp [τ₀, Complex.ext_iff] at hsq_eq
    have hsq_pow : Complex.sqrt (12 * (τ₀ : ℂ) + 5) ^ r1 * Complex.sqrt (12 * (τ₀ : ℂ) + 5) ^ r2 *
        Complex.sqrt (12 * (τ₀ : ℂ) + 5) ^ r3 * Complex.sqrt (12 * (τ₀ : ℂ) + 5) ^ r6 *
        (12 * (τ₀ : ℂ) + 5) ^ (-2 : ℤ) = 1 := by
      have hdne : 12 * (τ₀ : ℂ) + 5 ≠ 0 := by rw [← hsq_eq]; exact pow_ne_zero 2 hsq_ne
      have h4 : Complex.sqrt (12 * (τ₀ : ℂ) + 5) ^ (4 : ℤ) =
          (Complex.sqrt (12 * (τ₀ : ℂ) + 5) ^ 2) ^ 2 := by
        rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast]; ring
      rw [← zpow_add₀ hsq_ne, ← zpow_add₀ hsq_ne, ← zpow_add₀ hsq_ne, hwt, h4, hsq_eq,
        ← zpow_natCast, ← zpow_add₀ hdne]
      simp
    have hexp :
        Complex.exp (π * I * (-2 : ℤ) / 12) ^ r1 * Complex.exp (π * I * (2 : ℤ) / 12) ^ r2 *
        Complex.exp (π * I * (-2 : ℤ) / 12) ^ r3 * Complex.exp (π * I * (2 : ℤ) / 12) ^ r6 = 1 := by
      rw [← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_int_mul,
        ← Complex.exp_int_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      convert hcexp_24 (-2 * r1 + 2 * r2 - 2 * r3 + 2 * r6) hB using 2
      push_cast; ring
    simp only [f, etaQuotFun, h1, h2, h3, h6, hden, mul_zpow]
    calc ((Complex.exp (π * I * (-2 : ℤ) / 12) ^ r1 * Complex.sqrt (12 * ↑τ₀ + 5) ^ r1) *
            ModularForm.eta ↑τ₀ ^ r1) *
          ((Complex.exp (π * I * (2 : ℤ) / 12) ^ r2 * Complex.sqrt (12 * ↑τ₀ + 5) ^ r2) *
            ModularForm.eta (2 * ↑τ₀) ^ r2) *
          ((Complex.exp (π * I * (-2 : ℤ) / 12) ^ r3 * Complex.sqrt (12 * ↑τ₀ + 5) ^ r3) *
            ModularForm.eta (3 * ↑τ₀) ^ r3) *
          ((Complex.exp (π * I * (2 : ℤ) / 12) ^ r6 * Complex.sqrt (12 * ↑τ₀ + 5) ^ r6) *
            ModularForm.eta (6 * ↑τ₀) ^ r6) *
          (12 * ↑τ₀ + 5) ^ (-2 : ℤ)
        = (Complex.exp (π * I * (-2 : ℤ) / 12) ^ r1 * Complex.exp (π * I * (2 : ℤ) / 12) ^ r2 *
            Complex.exp (π * I * (-2 : ℤ) / 12) ^ r3 * Complex.exp (π * I * (2 : ℤ) / 12) ^ r6) *
          (Complex.sqrt (12 * ↑τ₀ + 5) ^ r1 * Complex.sqrt (12 * ↑τ₀ + 5) ^ r2 *
            Complex.sqrt (12 * ↑τ₀ + 5) ^ r3 * Complex.sqrt (12 * ↑τ₀ + 5) ^ r6 *
            (12 * ↑τ₀ + 5) ^ (-2 : ℤ)) *
          (ModularForm.eta ↑τ₀ ^ r1 * ModularForm.eta (2 * ↑τ₀) ^ r2 *
            ModularForm.eta (3 * ↑τ₀) ^ r3 * ModularForm.eta (6 * ↑τ₀) ^ r6) := by ring
      _ = _ := by rw [hexp, hsq_pow, one_mul, one_mul]
  exact (SlashInvariantForm.slash_action_generators G06_eq_closure).mpr fun g hg ↦ by
    rcases hg with rfl | rfl | rfl | rfl
    · exact hslash_neg1
    · exact hslash_T
    · exact hslash_A
    · exact hslash_B

/-- Boundedness at all cusps of `Γ₀(6)` for an `η`-quotient with non-negative cusp valuations. -/
lemma etaQuotFun_bdd_at_cusps (r1 r2 r3 r6 : ℤ)
    (hwt : r1 + r2 + r3 + r6 = 4)
    (hc0 : 0 ≤ r1 + 2 * r2 + 3 * r3 + 6 * r6)
    (hc1 : 0 ≤ 6 * r1 + 3 * r2 + 2 * r3 + r6)
    (hc2 : 0 ≤ 6 * r1 + 12 * r2 + 2 * r3 + 4 * r6)
    (hc3 : 0 ≤ 6 * r1 + 3 * r2 + 18 * r3 + 9 * r6) :
    ∀ {c : OnePoint ℝ}, IsCusp c G06 → c.IsBoundedAt (etaQuotFun r1 r2 r3 r6) 2 := by
  intro c hc
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
  rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
  intro γ _
  -- Use `exists_SL2Z_mul_upperTri` for `m ∈ {1, 2, 3, 6}`
  obtain ⟨c₁, c₂, hc₁, hc₂, heta_bd⟩ := eta_norm_asymp
  have hfactor : ∀ (m : ℕ) (hm : 0 < m) (r : ℤ),
      let g : ℕ := Int.gcd (m : ℤ) (γ 1 0)
      ∃ C > (0 : ℝ), ∀ᶠ τ : ℍ in atImInfty,
        ‖ModularForm.eta ((m : ℂ) * (γ • τ : ℍ)) ^ r‖ ≤
          C * ‖denom γ τ‖ ^ ((r : ℝ) / 2) *
            Real.exp (-π * (r : ℝ) * ((g : ℝ) ^ 2 / m) * τ.im / 12) := by
    intro m hm r g
    obtain ⟨β, h, hg_pos, hgm, hgc, hrel10, hβ⟩ := exists_SL2Z_mul_upperTri m hm γ
    set m' : ℕ := m / g
    have hm'_pos : 0 < m' := Nat.div_pos (Nat.le_of_dvd hm hgm) hg_pos
    have hm'_eq : (m' : ℝ) * g = m := by
      have : m' * g = m := Nat.div_mul_cancel hgm
      exact_mod_cast this
    let wFun : ℍ → ℍ := fun τ ↦ ⟨((g : ℂ) * τ + h) / (m' : ℂ), by
      have hden_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'_pos
      rw [show ((g : ℂ) * ↑τ + ↑h) / (m' : ℂ) =
          (((g : ℝ) / (m' : ℝ) : ℝ) : ℂ) * ↑τ + (h : ℂ) / (m' : ℂ) by
        push_cast; field_simp [hden_pos.ne']]
      simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, div_im, intCast_im,
        natCast_re, intCast_re, natCast_im, mul_zero, sub_zero, zero_div]
      exact mul_pos (div_pos (Nat.cast_pos.mpr hg_pos) hden_pos) τ.im_pos⟩
    have hw_im : ∀ τ : ℍ, (wFun τ).im = ((g : ℝ) ^ 2 / m) * τ.im := by
      intro τ
      have hden_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'_pos
      have h1 : (wFun τ).im = ((g : ℝ) / (m' : ℝ)) * τ.im := by
        change (((g : ℂ) * ↑τ + ↑h) / (m' : ℂ)).im = _
        rw [show ((g : ℂ) * ↑τ + ↑h) / (m' : ℂ) =
            (((g : ℝ) / (m' : ℝ) : ℝ) : ℂ) * ↑τ + (h : ℂ) / (m' : ℂ) by
          push_cast; field_simp [hden_pos.ne']]
        simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, div_im, intCast_im,
          natCast_re, intCast_re, natCast_im, mul_zero, sub_zero, zero_div]
        rfl
      rw [h1]
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      field_simp [hden_pos.ne', hm_pos.ne']
      nlinarith [hm'_eq]
    have hw_tend : Tendsto wFun atImInfty atImInfty := by
      refine Filter.tendsto_comap_iff.mpr (Filter.tendsto_atTop.mpr fun A ↦ ?_)
      rw [Filter.eventually_iff, UpperHalfPlane.atImInfty_mem]
      have hpos : 0 < (g : ℝ) ^ 2 / m := div_pos (by positivity) (Nat.cast_pos.mpr hm)
      refine ⟨A / ((g : ℝ) ^ 2 / m), fun τ hτ ↦ ?_⟩
      change A ≤ (wFun τ).im
      rw [hw_im τ]
      exact (div_le_iff₀' hpos).mp hτ
    have hC_pos : 0 < ((g : ℝ) / m) ^ ((r : ℝ) / 2) * max (c₁ ^ r) (c₂ ^ r) :=
      mul_pos (Real.rpow_pos_of_pos (div_pos (Nat.cast_pos.mpr hg_pos) (Nat.cast_pos.mpr hm)) _)
        (lt_of_lt_of_le (zpow_pos hc₁ r) (le_max_left _ _))
    refine ⟨((g : ℝ) / m) ^ ((r : ℝ) / 2) * max (c₁ ^ r) (c₂ ^ r), hC_pos, ?_⟩
    filter_upwards [hw_tend.eventually heta_bd] with τ hτ
    obtain ⟨hact, hden_eq⟩ := hβ τ
    -- Relate `‖η (m * (γ • τ))‖` to `‖denom β (wFun τ)‖^(1/2) * ‖η (wFun τ)‖` via `Δ`
    have hnorm_eta : ‖ModularForm.eta ((m : ℂ) * (γ • τ : ℍ))‖ =
        ((g : ℝ) / m) ^ (1 / 2 : ℝ) * ‖denom γ τ‖ ^ (1 / 2 : ℝ) *
          ‖ModularForm.eta (wFun τ)‖ := by
      have hΔinv := congrFun (CuspForm.discriminant.slash_action_eq' (mapGL ℝ β) ⟨β, rfl⟩)
        (wFun τ)
      rw [CuspForm.toFun_eq_coe, CuspForm.coe_discriminant] at hΔinv
      rw [slash_mapGL_eq, SL_slash_apply] at hΔinv
      have hΔeq : ModularForm.discriminant (β • wFun τ) =
          denom β (wFun τ) ^ (12 : ℤ) * ModularForm.discriminant (wFun τ) := by
        have hdβ := denom_ne_zero β (wFun τ)
        calc ModularForm.discriminant (β • wFun τ)
            = ModularForm.discriminant (β • wFun τ) * denom β (wFun τ) ^ (-12 : ℤ) *
                denom β (wFun τ) ^ (12 : ℤ) := by
              rw [mul_assoc, ← zpow_add₀ hdβ]; simp
          _ = denom β (wFun τ) ^ (12 : ℤ) * ModularForm.discriminant (wFun τ) := by
              rw [hΔinv, mul_comm]
      have h24 : ‖ModularForm.eta ((m : ℂ) * (γ • τ : ℍ))‖ ^ 24 =
          (((g : ℝ) / m) ^ (1 / 2 : ℝ) * ‖denom γ τ‖ ^ (1 / 2 : ℝ) *
            ‖ModularForm.eta (wFun τ)‖) ^ 24 := by
        have h1 : ‖ModularForm.eta ((m : ℂ) * (γ • τ : ℍ))‖ ^ 24 =
            ‖ModularForm.discriminant (β • wFun τ)‖ := by
          rw [ModularForm.discriminant, norm_pow, hact]
        rw [h1, hΔeq, norm_mul, norm_zpow, zpow_ofNat, ModularForm.discriminant, norm_pow,
          hden_eq, norm_mul, Complex.norm_div, Complex.norm_natCast, Complex.norm_natCast,
          mul_pow, mul_pow, mul_pow]
        congr 1
        congr 1
        · symm
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num; rfl
        · symm
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
          norm_num
      exact (pow_left_inj₀ (norm_nonneg _) (by positivity) (by decide : 24 ≠ 0)).mp h24
    rw [norm_zpow, hnorm_eta, mul_zpow, mul_zpow,
      ← Real.rpow_intCast _ r, ← Real.rpow_intCast _ r,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (norm_nonneg _),
      one_div_mul_eq_div]
    have hηr : ‖ModularForm.eta (wFun τ)‖ ^ r ≤
        max (c₁ ^ r) (c₂ ^ r) * Real.exp (-π * (r : ℝ) * ((g : ℝ) ^ 2 / m) * τ.im / 12) := by
      have hpos_η : 0 < ‖ModularForm.eta (wFun τ)‖ :=
        norm_pos_iff.mpr (ModularForm.eta_ne_zero (wFun τ).2)
      have hexp_r : (Real.exp (-π * (wFun τ).im / 12)) ^ r =
          Real.exp (-π * (r : ℝ) * ((g : ℝ) ^ 2 / m) * τ.im / 12) := by
        rw [← Real.rpow_intCast, ← Real.exp_mul, hw_im τ]
        congr 1; ring
      rcases le_or_gt 0 r with hr | hr
      · lift r to ℕ using hr
        calc ‖ModularForm.eta (wFun τ)‖ ^ (r : ℤ)
            ≤ (c₂ * Real.exp (-π * (wFun τ).im / 12)) ^ (r : ℤ) := by
              simpa only [zpow_natCast] using pow_le_pow_left₀ hpos_η.le hτ.2 r
          _ = c₂ ^ (r : ℤ) * Real.exp (-π * ((r : ℕ) : ℝ) * ((g : ℝ) ^ 2 / m) * τ.im / 12) := by
              rw [mul_zpow, hexp_r]; push_cast; rfl
          _ ≤ max (c₁ ^ (r : ℤ)) (c₂ ^ (r : ℤ)) * _ :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
      · have hneg : 0 ≤ -r := by omega
        lift (-r) to ℕ using hneg with k hk
        have hrk : r = -(k : ℤ) := by omega
        rw [hrk]
        have hinv : ‖ModularForm.eta (wFun τ)‖ ^ (-(k : ℤ)) ≤
            (c₁ * Real.exp (-π * (wFun τ).im / 12)) ^ (-(k : ℤ)) := by
          simp only [zpow_neg, zpow_natCast]
          exact inv_anti₀ (pow_pos (mul_pos hc₁ (Real.exp_pos _)) k)
            (pow_le_pow_left₀ (mul_pos hc₁ (Real.exp_pos _)).le hτ.1 k)
        calc ‖ModularForm.eta (wFun τ)‖ ^ (-(k : ℤ))
            ≤ (c₁ * Real.exp (-π * (wFun τ).im / 12)) ^ (-(k : ℤ)) := hinv
          _ = c₁ ^ (-(k : ℤ)) * Real.exp (-π * ((-(k : ℤ) : ℤ) : ℝ) *
                ((g : ℝ) ^ 2 / m) * τ.im / 12) := by
              rw [mul_zpow, ← hrk, hexp_r, hrk]
          _ ≤ max (c₁ ^ (-(k : ℤ))) (c₂ ^ (-(k : ℤ))) * _ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    calc ((g : ℝ) / m) ^ ((r : ℝ) / 2) * ‖denom γ τ‖ ^ ((r : ℝ) / 2) *
            ‖ModularForm.eta (wFun τ)‖ ^ r
        ≤ ((g : ℝ) / m) ^ ((r : ℝ) / 2) * ‖denom γ τ‖ ^ ((r : ℝ) / 2) *
            (max (c₁ ^ r) (c₂ ^ r) * Real.exp (-π * (r : ℝ) * ((g : ℝ) ^ 2 / m) * τ.im / 12)) :=
          mul_le_mul_of_nonneg_left hηr (by positivity)
      _ = ((g : ℝ) / m) ^ ((r : ℝ) / 2) * max (c₁ ^ r) (c₂ ^ r) *
            ‖denom γ τ‖ ^ ((r : ℝ) / 2) *
            Real.exp (-π * (r : ℝ) * ((g : ℝ) ^ 2 / m) * τ.im / 12) := by ring
  obtain ⟨C1, hC1, hf1⟩ := hfactor 1 (by decide) r1
  obtain ⟨C2, hC2, hf2⟩ := hfactor 2 (by decide) r2
  obtain ⟨C3, hC3, hf3⟩ := hfactor 3 (by decide) r3
  obtain ⟨C6, hC6, hf6⟩ := hfactor 6 (by decide) r6
  rw [IsBoundedAtImInfty, Filter.BoundedAtFilter]
  refine Asymptotics.IsBigO.of_bound (C1 * C2 * C3 * C6) ?_
  filter_upwards [hf1, hf2, hf3, hf6] with τ h1 h2 h3 h6
  simp only [Pi.one_apply, norm_one, mul_one, SL_slash_apply, norm_mul, etaQuotFun, norm_zpow]
  have hd_pos : 0 < ‖denom γ τ‖ := norm_pos_iff.mpr (denom_ne_zero γ τ)
  -- Combine the `‖denom γ τ‖` powers (sum to `2 - 2 = 0`)
  have hden_cancel :
      ‖denom γ τ‖ ^ ((r1 : ℝ) / 2) * ‖denom γ τ‖ ^ ((r2 : ℝ) / 2) *
      ‖denom γ τ‖ ^ ((r3 : ℝ) / 2) * ‖denom γ τ‖ ^ ((r6 : ℝ) / 2) *
      ‖denom γ τ‖ ^ (-2 : ℤ) = 1 := by
    rw [← Real.rpow_intCast ‖denom γ τ‖ (-2), ← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos,
      ← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos]
    have hsum :
        (r1 : ℝ) / 2 + (r2 : ℝ) / 2 + (r3 : ℝ) / 2 + (r6 : ℝ) / 2 + ((-2 : ℤ) : ℝ) = 0 := by
      have hwt' : (r1 : ℝ) + r2 + r3 + r6 = 4 := by exact_mod_cast hwt
      push_cast; linarith
    rw [hsum, Real.rpow_zero]
  -- Show the combined cusp valuation exponent is `≥ 0`
  have hval_nn :
      0 ≤ (r1 : ℝ) * ((Int.gcd (1 : ℤ) (γ 1 0) : ℝ) ^ 2 / 1) +
          (r2 : ℝ) * ((Int.gcd (2 : ℤ) (γ 1 0) : ℝ) ^ 2 / 2) +
          (r3 : ℝ) * ((Int.gcd (3 : ℤ) (γ 1 0) : ℝ) ^ 2 / 3) +
          (r6 : ℝ) * ((Int.gcd (6 : ℤ) (γ 1 0) : ℝ) ^ 2 / 6) := by
    set c := γ 1 0
    have hgcd1 : Int.gcd (1 : ℤ) c = 1 := by simp
    have hgcd2 : Int.gcd (2 : ℤ) c = 1 ∨ Int.gcd (2 : ℤ) c = 2 := by
      have hd : Int.gcd (2 : ℤ) c ∣ 2 := Int.ofNat_dvd.mp (Int.gcd_dvd_left 2 c)
      have hpos : 0 < Int.gcd (2 : ℤ) c := Nat.pos_of_dvd_of_pos hd (by decide)
      have hle : Int.gcd (2 : ℤ) c ≤ 2 := Nat.le_of_dvd (by decide) hd
      omega
    have hgcd3 : Int.gcd (3 : ℤ) c = 1 ∨ Int.gcd (3 : ℤ) c = 3 := by
      have hd : Int.gcd (3 : ℤ) c ∣ 3 := Int.ofNat_dvd.mp (Int.gcd_dvd_left 3 c)
      have hpos : 0 < Int.gcd (3 : ℤ) c := Nat.pos_of_dvd_of_pos hd (by decide)
      have hle : Int.gcd (3 : ℤ) c ≤ 3 := Nat.le_of_dvd (by decide) hd
      interval_cases h : Int.gcd (3 : ℤ) c
      · exact Or.inl rfl
      · exfalso; revert hd; decide
      · exact Or.inr rfl
    have hgcd6 : Int.gcd (6 : ℤ) c = Int.gcd (2 : ℤ) c * Int.gcd (3 : ℤ) c := by
      have h1 : Int.gcd (6 : ℤ) c = Nat.gcd 6 c.natAbs := rfl
      have h2 : Int.gcd (2 : ℤ) c = Nat.gcd 2 c.natAbs := rfl
      have h3 : Int.gcd (3 : ℤ) c = Nat.gcd 3 c.natAbs := rfl
      rw [h1, h2, h3, Nat.gcd_rec 6, Nat.gcd_rec 2, Nat.gcd_rec 3]
      have hm2 : c.natAbs % 2 = (c.natAbs % 6) % 2 :=
        (Nat.mod_mod_of_dvd c.natAbs (by decide : 2 ∣ 6)).symm
      have hm3 : c.natAbs % 3 = (c.natAbs % 6) % 3 :=
        (Nat.mod_mod_of_dvd c.natAbs (by decide : 3 ∣ 6)).symm
      rw [hm2, hm3]
      have hr : c.natAbs % 6 < 6 := Nat.mod_lt _ (by decide)
      interval_cases h : c.natAbs % 6 <;> decide
    rw [hgcd1, hgcd6]
    rcases hgcd2 with h2' | h2' <;> rcases hgcd3 with h3' | h3' <;> rw [h2', h3']
    · have : (0 : ℝ) ≤ 6 * r1 + 3 * r2 + 2 * r3 + r6 := by exact_mod_cast hc1
      push_cast; linarith
    · have : (0 : ℝ) ≤ 6 * r1 + 3 * r2 + 18 * r3 + 9 * r6 := by exact_mod_cast hc3
      push_cast; linarith
    · have : (0 : ℝ) ≤ 6 * r1 + 12 * r2 + 2 * r3 + 4 * r6 := by exact_mod_cast hc2
      push_cast; linarith
    · have : (0 : ℝ) ≤ r1 + 2 * r2 + 3 * r3 + 6 * r6 := by exact_mod_cast hc0
      push_cast; linarith
  have hexp_le :
      Real.exp (-π * (r1 : ℝ) * ((Int.gcd (1 : ℤ) (γ 1 0) : ℝ) ^ 2 / 1) * τ.im / 12) *
      Real.exp (-π * (r2 : ℝ) * ((Int.gcd (2 : ℤ) (γ 1 0) : ℝ) ^ 2 / 2) * τ.im / 12) *
      Real.exp (-π * (r3 : ℝ) * ((Int.gcd (3 : ℤ) (γ 1 0) : ℝ) ^ 2 / 3) * τ.im / 12) *
      Real.exp (-π * (r6 : ℝ) * ((Int.gcd (6 : ℤ) (γ 1 0) : ℝ) ^ 2 / 6) * τ.im / 12) ≤ 1 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
    have hτim : 0 < τ.im := τ.im_pos
    have : -π * (r1 : ℝ) * ((Int.gcd (1 : ℤ) (γ 1 0) : ℝ) ^ 2 / 1) * τ.im / 12 +
        -π * (r2 : ℝ) * ((Int.gcd (2 : ℤ) (γ 1 0) : ℝ) ^ 2 / 2) * τ.im / 12 +
        -π * (r3 : ℝ) * ((Int.gcd (3 : ℤ) (γ 1 0) : ℝ) ^ 2 / 3) * τ.im / 12 +
        -π * (r6 : ℝ) * ((Int.gcd (6 : ℤ) (γ 1 0) : ℝ) ^ 2 / 6) * τ.im / 12 =
        -(π * τ.im / 12) *
          ((r1 : ℝ) * ((Int.gcd (1 : ℤ) (γ 1 0) : ℝ) ^ 2 / 1) +
           (r2 : ℝ) * ((Int.gcd (2 : ℤ) (γ 1 0) : ℝ) ^ 2 / 2) +
           (r3 : ℝ) * ((Int.gcd (3 : ℤ) (γ 1 0) : ℝ) ^ 2 / 3) +
           (r6 : ℝ) * ((Int.gcd (6 : ℤ) (γ 1 0) : ℝ) ^ 2 / 6)) := by ring
    rw [this]
    have hfac : 0 < π * τ.im / 12 := by positivity
    nlinarith
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at h1 h2 h3 h6
  have hmul4 :
      ‖ModularForm.eta ↑(γ • τ) ^ r1‖ * ‖ModularForm.eta (2 * ↑(γ • τ)) ^ r2‖ *
      ‖ModularForm.eta (3 * ↑(γ • τ)) ^ r3‖ * ‖ModularForm.eta (6 * ↑(γ • τ)) ^ r6‖ *
      ‖denom γ τ‖ ^ (-2 : ℤ) ≤
      (C1 * C2 * C3 * C6) *
      (‖denom γ τ‖ ^ ((r1 : ℝ) / 2) * ‖denom γ τ‖ ^ ((r2 : ℝ) / 2) *
        ‖denom γ τ‖ ^ ((r3 : ℝ) / 2) * ‖denom γ τ‖ ^ ((r6 : ℝ) / 2) *
        ‖denom γ τ‖ ^ (-2 : ℤ)) *
      (Real.exp (-π * (r1 : ℝ) * ((Int.gcd (1 : ℤ) (γ 1 0) : ℝ) ^ 2 / 1) * τ.im / 12) *
       Real.exp (-π * (r2 : ℝ) * ((Int.gcd (2 : ℤ) (γ 1 0) : ℝ) ^ 2 / 2) * τ.im / 12) *
       Real.exp (-π * (r3 : ℝ) * ((Int.gcd (3 : ℤ) (γ 1 0) : ℝ) ^ 2 / 3) * τ.im / 12) *
       Real.exp (-π * (r6 : ℝ) * ((Int.gcd (6 : ℤ) (γ 1 0) : ℝ) ^ 2 / 6) * τ.im / 12)) := by
    have hm12 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    have hm123 := mul_le_mul hm12 h3 (norm_nonneg _) (by positivity)
    have hm1236 := mul_le_mul hm123 h6 (norm_nonneg _) (by positivity)
    have hm_all := mul_le_mul_of_nonneg_right hm1236
      (zpow_nonneg (norm_nonneg (denom γ τ)) (-2 : ℤ))
    refine hm_all.trans_eq ?_
    ring
  rw [hden_cancel, mul_one] at hmul4
  have hbd := hmul4.trans (mul_le_of_le_one_right (by positivity) hexp_le)
  simp only [norm_zpow] at hbd
  exact hbd

/-- Construct a weight-2 modular form on `Γ₀(6)` from any `η`-quotient satisfying the 8 integer
conditions. -/
noncomputable def mkEtaQuotForm (r1 r2 r3 r6 : ℤ)
    (hwt : r1 + r2 + r3 + r6 = 4)
    (hT : (24 : ℤ) ∣ r1 + 2 * r2 + 3 * r3 + 6 * r6)
    (hA : (24 : ℤ) ∣ 6 * r1 + 3 * r2 + 2 * r3 + r6)
    (hB : (24 : ℤ) ∣ -2 * r1 + 2 * r2 - 2 * r3 + 2 * r6)
    (hc0 : 0 ≤ r1 + 2 * r2 + 3 * r3 + 6 * r6)
    (hc1 : 0 ≤ 6 * r1 + 3 * r2 + 2 * r3 + r6)
    (hc2 : 0 ≤ 6 * r1 + 12 * r2 + 2 * r3 + 4 * r6)
    (hc3 : 0 ≤ 6 * r1 + 3 * r2 + 18 * r3 + 9 * r6) : ModularForm G06 2 where
  toFun := etaQuotFun r1 r2 r3 r6
  slash_action_eq' := etaQuotFun_slash_G06 r1 r2 r3 r6 hwt hT hA hB
  holo' := etaQuotFun_mdiff r1 r2 r3 r6
  bdd_at_cusps' := etaQuotFun_bdd_at_cusps r1 r2 r3 r6 hwt hc0 hc1 hc2 hc3

lemma mkEtaQuotForm_apply (r1 r2 r3 r6 : ℤ)
    (hwt : r1 + r2 + r3 + r6 = 4)
    (hT : (24 : ℤ) ∣ r1 + 2 * r2 + 3 * r3 + 6 * r6)
    (hA : (24 : ℤ) ∣ 6 * r1 + 3 * r2 + 2 * r3 + r6)
    (hB : (24 : ℤ) ∣ -2 * r1 + 2 * r2 - 2 * r3 + 2 * r6)
    (hc0 : 0 ≤ r1 + 2 * r2 + 3 * r3 + 6 * r6)
    (hc1 : 0 ≤ 6 * r1 + 3 * r2 + 2 * r3 + r6)
    (hc2 : 0 ≤ 6 * r1 + 12 * r2 + 2 * r3 + 4 * r6)
    (hc3 : 0 ≤ 6 * r1 + 3 * r2 + 18 * r3 + 9 * r6) (τ : ℍ) :
    mkEtaQuotForm r1 r2 r3 r6 hwt hT hA hB hc0 hc1 hc2 hc3 τ = etaQuotFun r1 r2 r3 r6 τ := rfl

/-- The four weight-2 `η`-quotients `u², uv, v², H²` on `Γ₀(6)`. -/
noncomputable def u2Form : ModularForm G06 2 :=
  mkEtaQuotForm 12 (-6) (-4) 2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

noncomputable def uvForm : ModularForm G06 2 :=
  mkEtaQuotForm 7 (-5) (-5) 7 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

noncomputable def v2Form : ModularForm G06 2 :=
  mkEtaQuotForm 2 (-4) (-6) 12 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

noncomputable def H2Form : ModularForm G06 2 :=
  mkEtaQuotForm (-5) 7 7 (-5) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

lemma u2Form_apply (τ : ℍ) : u2Form τ = etaQuotFun 12 (-6) (-4) 2 τ :=
  mkEtaQuotForm_apply ..

lemma uvForm_apply (τ : ℍ) : uvForm τ = etaQuotFun 7 (-5) (-5) 7 τ :=
  mkEtaQuotForm_apply ..

lemma v2Form_apply (τ : ℍ) : v2Form τ = etaQuotFun 2 (-4) (-6) 12 τ :=
  mkEtaQuotForm_apply ..

lemma H2Form_apply (τ : ℍ) : H2Form τ = etaQuotFun (-5) 7 7 (-5) τ :=
  mkEtaQuotForm_apply ..

/-! #### Weight-2 Eisenstein combinations `P_m(τ) = m E₂(mτ) - E₂(τ)` on `Γ₀(6)` -/

noncomputable def PmFun (m : ℕ) (hm : 0 < m) (τ : ℍ) : ℂ :=
  (m : ℂ) * E2 (smulH m hm τ) - E2 τ

/-- Exact `SL(2, ℤ)` slash transformation of `P_m(τ) = m E₂(mτ) - E₂(τ)` (anomaly cancels!). -/
lemma PmFun_slash_eq (m : ℕ) (hm : 0 < m) (γ : SL(2, ℤ)) :
    let g : ℕ := Int.gcd (m : ℤ) (γ 1 0)
    ∃ h : ℤ, ∀ τ : ℍ,
      (PmFun m hm ∣[(2 : ℤ)] γ) τ =
        ((g : ℂ) ^ 2 / m) * E2 ⟨((g : ℂ) * τ + h) / ((m / g : ℕ) : ℂ), by
          have hg0 : 0 < g := Nat.pos_of_dvd_of_pos (Int.ofNat_dvd.mp (Int.gcd_dvd_left _ _)) hm
          have hmg0 : 0 < m / g :=
            Nat.div_pos (Nat.le_of_dvd hm (Int.ofNat_dvd.mp (Int.gcd_dvd_left _ _))) hg0
          have hden_pos : (0 : ℝ) < ((m / g : ℕ) : ℝ) := Nat.cast_pos.mpr hmg0
          rw [show ((g : ℂ) * ↑τ + ↑h) / ((m / g : ℕ) : ℂ) =
              (((g : ℝ) / ((m / g : ℕ) : ℝ) : ℝ) : ℂ) * ↑τ + (h : ℂ) / ((m / g : ℕ) : ℂ) by
            push_cast; field_simp [hden_pos.ne']]
          simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, div_im, intCast_im,
            natCast_re, intCast_re, natCast_im, mul_zero, sub_zero, zero_div]
          exact mul_pos (div_pos (Nat.cast_pos.mpr hg0) hden_pos) τ.im_pos⟩ - E2 τ := by
  intro g
  obtain ⟨β, h, hg_pos, hgm, hgc, hrel10, hβ⟩ := exists_SL2Z_mul_upperTri m hm γ
  refine ⟨h, fun τ ↦ ?_⟩
  obtain ⟨hact, hden_eq⟩ := hβ τ
  set m' : ℕ := m / g
  have hm'_pos : 0 < m' := Nat.div_pos (Nat.le_of_dvd hm hgm) hg_pos
  set w : ℍ := ⟨((g : ℂ) * τ + h) / (m' : ℂ), by
    have hden_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'_pos
    rw [show ((g : ℂ) * ↑τ + ↑h) / (m' : ℂ) =
        (((g : ℝ) / (m' : ℝ) : ℝ) : ℂ) * ↑τ + (h : ℂ) / (m' : ℂ) by
      push_cast; field_simp [hden_pos.ne']]
    simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, div_im, intCast_im,
      natCast_re, intCast_re, natCast_im, mul_zero, sub_zero, zero_div]
    exact mul_pos (div_pos (Nat.cast_pos.mpr hg_pos) hden_pos) τ.im_pos⟩
  have hsmul : smulH m hm (γ • τ) = β • w := UpperHalfPlane.ext hact
  have hE2β := congrFun (E2_slash_action β) w
  have hE2γ := congrFun (E2_slash_action γ) τ
  simp only [SL_slash_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, D2] at hE2β hE2γ ⊢
  have hdenγ : denom γ τ ≠ 0 := denom_ne_zero γ τ
  have hdenβ : denom β w ≠ 0 := denom_ne_zero β w
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hg_ne : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hβ10 : (β 1 0 : ℂ) * (g : ℂ) = (γ 1 0 : ℂ) := by exact_mod_cast hrel10
  have hE2_m : E2 (smulH m hm (γ • τ)) * denom γ τ ^ (-2 : ℤ) =
      ((g : ℂ) / m) ^ 2 * (E2 w - 1 / (2 * riemannZeta 2) *
        (2 * π * I * β 1 0 / (((g : ℂ) / m) * denom γ τ))) := by
    rw [hsmul]
    have h1 : E2 (β • w) = denom β w ^ (2 : ℤ) *
        (E2 w - 1 / (2 * riemannZeta 2) * (2 * π * I * β 1 0 / denom β w)) := by
      rw [← hE2β, mul_comm, mul_assoc, ← zpow_add₀ hdenβ]; simp
    rw [h1, hden_eq, mul_zpow]
    have hcancel_d : denom γ τ ^ (2 : ℤ) * denom γ τ ^ (-2 : ℤ) = 1 := by
      rw [← zpow_add₀ hdenγ]; simp
    calc ((g : ℂ) / m) ^ (2 : ℤ) * denom γ τ ^ (2 : ℤ) *
            (E2 w - 1 / (2 * riemannZeta 2) *
              (2 * π * I * β 1 0 / (((g : ℂ) / m) * denom γ τ))) *
            denom γ τ ^ (-2 : ℤ)
        = ((g : ℂ) / m) ^ 2 * (denom γ τ ^ (2 : ℤ) * denom γ τ ^ (-2 : ℤ)) *
            (E2 w - 1 / (2 * riemannZeta 2) *
              (2 * π * I * β 1 0 / (((g : ℂ) / m) * denom γ τ))) := by
          rw [zpow_two, sq]; ring
      _ = ((g : ℂ) / m) ^ 2 * (E2 w - 1 / (2 * riemannZeta 2) *
            (2 * π * I * β 1 0 / (((g : ℂ) / m) * denom γ τ))) := by
          rw [hcancel_d, mul_one]
  unfold PmFun
  rw [sub_mul, mul_assoc, hE2_m, hE2γ]
  have hz2 : riemannZeta 2 ≠ 0 := by
    rw [riemannZeta_two]
    exact div_ne_zero (pow_ne_zero 2 (ofReal_ne_zero.mpr Real.pi_ne_zero)) (by norm_num)
  have hcancel :
      (m : ℂ) * (((g : ℂ) / m) ^ 2 * (1 / (2 * riemannZeta 2) *
        (2 * π * I * β 1 0 / (((g : ℂ) / m) * denom γ τ)))) =
      1 / (2 * riemannZeta 2) * (2 * π * I * γ 1 0 / denom γ τ) := by
    rw [← hβ10]
    field_simp [hm_ne, hg_ne, hdenγ, hz2]
  have hcoef : (m : ℂ) * ((g : ℂ) / m) ^ 2 = (g : ℂ) ^ 2 / m := by
    field_simp [hm_ne]
  linear_combination -hcancel + E2 w * hcoef

lemma PmFun_slash_G06 (m : ℕ) (hm : 0 < m) (hmd : m ∣ 6) :
    ∀ γ ∈ G06, PmFun m hm ∣[(2 : ℤ)] γ = PmFun m hm := by
  rintro _ ⟨γ, hγ, rfl⟩
  rw [slash_mapGL_eq]
  ext τ
  obtain ⟨h, hform⟩ := PmFun_slash_eq m hm γ
  rw [hform τ]
  have hc6 : (6 : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp (CongruenceSubgroup.Gamma0_mem.mp hγ)
  have hcm : (m : ℤ) ∣ γ 1 0 := dvd_trans (Int.ofNat_dvd.mpr hmd) hc6
  have hg_eq : Int.gcd (m : ℤ) (γ 1 0) = m := by
    have h1 : Int.gcd (m : ℤ) (γ 1 0) = Nat.gcd m (γ 1 0).natAbs := rfl
    rw [h1]
    exact Nat.gcd_eq_left (Int.ofNat_dvd_left.mp hcm)
  have hmg_eq : m / Int.gcd (m : ℤ) (γ 1 0) = 1 := by rw [hg_eq, Nat.div_self hm]
  have hE2_per : ∀ z : ℍ, E2 ⟨(z : ℂ) + h, by simp [z.im_pos]⟩ = E2 z := by
    intro z
    have hT := congrFun (E2_slash_action (ModularGroup.T ^ h)) z
    have hD : D2 (ModularGroup.T ^ h) z = 0 := by
      simp [D2, ModularGroup.coe_T_zpow]
    have hact : ModularGroup.T ^ h • z = ⟨(z : ℂ) + h, by simp [z.im_pos]⟩ := by
      rw [modular_T_zpow_smul]; ext; simp [add_comm]
    have hden : denom ((ModularGroup.T ^ h : SL(2, ℤ))) z = 1 := by
      rw [denom_SL_eq]; simp [ModularGroup.coe_T_zpow]
    simp only [SL_slash_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hT
    rw [hact, hden, hD, mul_zero, sub_zero, one_zpow, mul_one] at hT
    exact hT
  have hw_eq : ∀ hpos,
      (⟨((Int.gcd (m : ℤ) (γ 1 0) : ℂ) * τ + h) /
        ((m / Int.gcd (m : ℤ) (γ 1 0) : ℕ) : ℂ), hpos⟩ : ℍ) =
      ⟨(smulH m hm τ : ℂ) + h, by
        simp only [add_im, intCast_im, add_zero]
        exact (smulH m hm τ).im_pos⟩ := fun _ ↦ by
    ext
    change ((Int.gcd (m : ℤ) (γ 1 0) : ℂ) * τ + h) /
        ((m / Int.gcd (m : ℤ) (γ 1 0) : ℕ) : ℂ) = (m : ℂ) * τ + h
    rw [hmg_eq, hg_eq]
    simp
  rw [hw_eq, hE2_per]
  have hcoeff : ((Int.gcd (m : ℤ) (γ 1 0) : ℂ) ^ 2 / m) = (m : ℂ) := by
    rw [hg_eq]
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp [hm_ne]
  rw [hcoeff]; rfl

lemma PmFun_mdiff (m : ℕ) (hm : 0 < m) : MDiff (PmFun m hm) := by
  have hm_diff : MDiff (fun τ : ℍ ↦ (m : ℂ) * E2 (smulH m hm τ)) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have hE2 := UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable
    intro z hz
    have hzim : 0 < z.im := hz
    have hmz : (m : ℂ) * z ∈ upperHalfPlaneSet := by
      change 0 < ((m : ℂ) * z).im
      simp [mul_pos (Nat.cast_pos.mpr hm) hzim]
    have hcomp :
        DifferentiableAt ℂ (fun w : ℂ ↦ (m : ℂ) * (E2 ∘ ofComplex) ((m : ℂ) * w)) z :=
      ((hE2.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hmz)).comp z
        (by fun_prop)).const_mul _
    refine hcomp.differentiableWithinAt.congr (fun w hw ↦ ?_) ?_
    · have hwim : 0 < w.im := hw
      have hmw : 0 < ((m : ℂ) * w).im := by simp [mul_pos (Nat.cast_pos.mpr hm) hwim]
      simp [ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos hmw, smulH]
    · simp [ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hmz, smulH]
  exact hm_diff.sub E2_mdifferentiable

lemma PmFun_bdd_at_cusps (m : ℕ) (hm : 0 < m) :
    ∀ {c : OnePoint ℝ}, IsCusp c G06 → c.IsBoundedAt (PmFun m hm) 2 := by
  intro c hc
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
  rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
  intro γ _
  obtain ⟨h, hform⟩ := PmFun_slash_eq m hm γ
  set g : ℕ := Int.gcd (m : ℤ) (γ 1 0)
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos (Int.ofNat_dvd.mp (Int.gcd_dvd_left _ _)) hm
  have hmg_pos : 0 < m / g :=
    Nat.div_pos (Nat.le_of_dvd hm (Int.ofNat_dvd.mp (Int.gcd_dvd_left _ _))) hg_pos
  let wFun : ℍ → ℍ := fun τ ↦ ⟨((g : ℂ) * τ + h) / ((m / g : ℕ) : ℂ), by
    have hden_pos : (0 : ℝ) < ((m / g : ℕ) : ℝ) := Nat.cast_pos.mpr hmg_pos
    rw [show ((g : ℂ) * ↑τ + ↑h) / ((m / g : ℕ) : ℂ) =
        (((g : ℝ) / ((m / g : ℕ) : ℝ) : ℝ) : ℂ) * ↑τ + (h : ℂ) / ((m / g : ℕ) : ℂ) by
      push_cast; field_simp [hden_pos.ne']]
    simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, div_im, intCast_im,
      natCast_re, intCast_re, natCast_im, mul_zero, sub_zero, zero_div]
    exact mul_pos (div_pos (Nat.cast_pos.mpr hg_pos) hden_pos) τ.im_pos⟩
  have hw_tend : Tendsto wFun atImInfty atImInfty := by
    refine Filter.tendsto_comap_iff.mpr (Filter.tendsto_atTop.mpr fun A ↦ ?_)
    rw [Filter.eventually_iff, UpperHalfPlane.atImInfty_mem]
    have hden_pos : (0 : ℝ) < ((m / g : ℕ) : ℝ) := Nat.cast_pos.mpr hmg_pos
    have hpos : 0 < (g : ℝ) / ((m / g : ℕ) : ℝ) := div_pos (Nat.cast_pos.mpr hg_pos) hden_pos
    refine ⟨A / ((g : ℝ) / ((m / g : ℕ) : ℝ)), fun τ hτ ↦ ?_⟩
    change A ≤ (wFun τ).im
    have him : (wFun τ).im = ((g : ℝ) / ((m / g : ℕ) : ℝ)) * τ.im := by
      change (((g : ℂ) * ↑τ + ↑h) / ((m / g : ℕ) : ℂ)).im = _
      rw [show ((g : ℂ) * ↑τ + ↑h) / ((m / g : ℕ) : ℂ) =
          (((g : ℝ) / ((m / g : ℕ) : ℝ) : ℝ) : ℂ) * ↑τ + (h : ℂ) / ((m / g : ℕ) : ℂ) by
        push_cast; field_simp [hden_pos.ne']]
      simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, div_im, intCast_im,
        natCast_re, intCast_re, natCast_im, mul_zero, sub_zero, zero_div]
      rfl
    rw [him]
    exact (div_le_iff₀' hpos).mp hτ
  have h1 : (fun τ : ℍ ↦ ((g : ℂ) ^ 2 / m) * E2 (wFun τ)) =O[atImInfty] (1 : ℍ → ℝ) :=
    (isBoundedAtImInfty_E2.comp_tendsto hw_tend).const_mul_left _
  have h2 : E2 =O[atImInfty] (1 : ℍ → ℝ) := isBoundedAtImInfty_E2
  have hsub := h1.sub h2
  rw [IsBoundedAtImInfty, Filter.BoundedAtFilter]
  refine hsub.congr' (Eventually.of_forall fun τ ↦ ?_) EventuallyEq.rfl
  simpa [SL_slash] using (hform τ).symm

noncomputable def mkPmForm (m : ℕ) (hm : 0 < m) (hmd : m ∣ 6) : ModularForm G06 2 where
  toFun := PmFun m hm
  slash_action_eq' := PmFun_slash_G06 m hm hmd
  holo' := PmFun_mdiff m hm
  bdd_at_cusps' := PmFun_bdd_at_cusps m hm

noncomputable def P2Form : ModularForm G06 2 := mkPmForm 2 (by decide) (by decide)
noncomputable def P3Form : ModularForm G06 2 := mkPmForm 3 (by decide) (by decide)
noncomputable def P6Form : ModularForm G06 2 := mkPmForm 6 (by decide) (by decide)

/-! #### Normalized derivative boundedness, Ramanujan's `D E₂`, and Serre derivative on `Γ₀(6)` -/

/-- If `f : ℍ → ℂ` is `h`-periodic (`h > 0`), holomorphic, and bounded at `∞`, then `D f` equals
`(1/h) q F'(q)` and vanishes at `∞`. -/
lemma normalizedDeriv_eq_qParam_mul_deriv {f : ℍ → ℂ} {h : ℝ} (hh : 0 < h)
    (hfper : Function.Periodic (f ∘ ofComplex) h) (hfhol : MDiff f)
    (hfbdd : IsBoundedAtImInfty f) (τ : ℍ) :
    normalizedDerivOfComplex f τ =
      (1 / (h : ℂ)) * Function.Periodic.qParam h τ *
        deriv (cuspFunction h f) (Function.Periodic.qParam h τ) := by
  have hcomp : (f ∘ ofComplex) =ᶠ[nhds (τ : ℂ)]
      (cuspFunction h f ∘ Function.Periodic.qParam h) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.2] with z hz
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz]
    exact (eq_cuspFunction (⟨z, hz⟩ : ℍ) hh.ne' hfper).symm
  have hd_F : HasDerivAt (cuspFunction h f)
      (deriv (cuspFunction h f) (Function.Periodic.qParam h τ))
      (Function.Periodic.qParam h τ) :=
    (differentiableAt_cuspFunction hh hfper hfhol hfbdd
      (Function.Periodic.norm_qParam_lt_one hh τ.2)).hasDerivAt
  have hd_q : HasDerivAt (Function.Periodic.qParam h)
      ((2 * π * I / h) * Function.Periodic.qParam h τ) (τ : ℂ) := by
    have hq_eq : Function.Periodic.qParam h = fun z ↦ Complex.exp ((2 * π * I / h) * z) := by
      ext z; simp [Function.Periodic.qParam]; ring_nf
    rw [hq_eq]
    have hd := ((hasDerivAt_id (τ : ℂ)).const_mul (2 * π * I / (h : ℂ))).cexp
    simpa [mul_comm] using hd
  have hd := (hd_F.comp (τ : ℂ) hd_q).congr_of_eventuallyEq hcomp
  unfold normalizedDerivOfComplex
  rw [hd.deriv]
  have hpi : (2 * π * I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  field_simp [hpi, ofReal_ne_zero.mpr hh.ne']

lemma isZeroAtImInfty_normalizedDeriv {f : ℍ → ℂ} {h : ℝ} (hh : 0 < h)
    (hfper : Function.Periodic (f ∘ ofComplex) h) (hfhol : MDiff f)
    (hfbdd : IsBoundedAtImInfty f) :
    IsZeroAtImInfty (normalizedDerivOfComplex f) := by
  have hdiff_on := differentiableOn_cuspFunction_ball hh hfper hfhol hfbdd
  have hderiv_cont : ContinuousAt (deriv (cuspFunction h f)) 0 :=
    ((hdiff_on.deriv Metric.isOpen_ball).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).continuousAt
  have hlim : Tendsto (fun τ : ℍ ↦
      (1 / (h : ℂ)) * Function.Periodic.qParam h τ *
        deriv (cuspFunction h f) (Function.Periodic.qParam h τ)) atImInfty (nhds 0) := by
    have hq := qParam_tendsto_atImInfty hh
    have hd := hderiv_cont.tendsto.comp hq
    simpa using (hq.const_mul (1 / (h : ℂ))).mul hd
  exact hlim.congr fun τ ↦ (normalizedDeriv_eq_qParam_mul_deriv hh hfper hfhol hfbdd τ).symm

/-- Slash invariance of `D E₂ - (1/12) E₂²` at weight 4 under `SL(2, ℤ)`. -/
lemma ramanujan_ramFun_slash (γ : SL(2, ℤ)) :
    (fun z : ℍ ↦ normalizedDerivOfComplex E2 z - (1 / 12 : ℂ) * E2 z ^ 2) ∣[(4 : ℤ)] γ =
      fun z : ℍ ↦ normalizedDerivOfComplex E2 z - (1 / 12 : ℂ) * E2 z ^ 2 := by
  ext z
  have hDE2 :=
    congrFun (normalizedDerivOfComplex_SL_slash (k := 2) E2_mdifferentiable (γ := γ)) z
  rw [show (2 : ℤ) + 2 = 4 by norm_num] at hDE2
  have hE2γ := congrFun (E2_slash_action γ) z
  simp only [SL_slash_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    D2, riemannZeta_two] at hDE2 hE2γ ⊢
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hD_rhs : (normalizedDerivOfComplex (E2 ∣[(2 : ℤ)] γ)) z =
      normalizedDerivOfComplex E2 z +
        3 * (γ 1 0 : ℂ) ^ 2 / ((π : ℂ) ^ 2 * denom γ z ^ 2) := by
    have hfn : (E2 ∣[(2 : ℤ)] γ) =
        E2 - fun w : ℍ ↦ (6 * I / π) * ((γ 1 0 : ℂ) / denom γ w) := by
      ext w
      have hw := congrFun (E2_slash_action γ) w
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, D2, riemannZeta_two] at hw ⊢
      rw [hw]
      field_simp [hpi, denom_ne_zero γ w]
    rw [hfn]
    have hsub_d : MDiff (fun w : ℍ ↦ (6 * I / π) * ((γ 1 0 : ℂ) / denom γ w)) := by
      rw [UpperHalfPlane.mdifferentiable_iff]
      intro w hw
      have hne : (γ 1 0 : ℂ) * w + (γ 1 1 : ℂ) ≠ 0 := by
        have hdw := denom_ne_zero γ (⟨w, hw⟩ : ℍ)
        rw [denom_SL_eq] at hdw
        exact hdw
      have hd : DifferentiableAt ℂ
          (fun u : ℂ ↦ (6 * I / π) * ((γ 1 0 : ℂ) / ((γ 1 0 : ℂ) * u + (γ 1 1 : ℂ)))) w := by
        fun_prop (disch := exact hne)
      refine hd.differentiableWithinAt.congr (fun u hu ↦ ?_) ?_
      · simp [ofComplex_apply_of_im_pos hu, denom_SL_eq]
      · simp [ofComplex_apply_of_im_pos hw, denom_SL_eq]
    have hlin := congrFun (normalizedDerivOfComplex_sub E2 _ E2_mdifferentiable hsub_d) z
    simp only [Pi.sub_apply] at hlin
    rw [hlin, sub_eq_add_neg]
    congr 1
    unfold normalizedDerivOfComplex
    have hcomp :
        ((fun w : ℍ ↦ (6 * I / π) * ((γ 1 0 : ℂ) / denom γ w)) ∘ ofComplex) =ᶠ[nhds (z : ℂ)]
          fun u : ℂ ↦ (6 * I / π) * ((γ 1 0 : ℂ) / ((γ 1 0 : ℂ) * u + (γ 1 1 : ℂ))) := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.2] with u hu
      simp [ofComplex_apply_of_im_pos hu, denom_SL_eq]
    rw [hcomp.deriv_eq]
    have hne : (γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ) ≠ 0 := by
      have hdz := denom_ne_zero γ z
      rw [denom_SL_eq] at hdz
      exact hdz
    have hd_den :
        HasDerivAt (fun u : ℂ ↦ (γ 1 0 : ℂ) * u + (γ 1 1 : ℂ)) (γ 1 0 : ℂ) (z : ℂ) := by
      simpa using ((hasDerivAt_id (z : ℂ)).const_mul (γ 1 0 : ℂ)).add_const (γ 1 1 : ℂ)
    have hd_inv : HasDerivAt
        (fun u : ℂ ↦ ((6 * I / π) * (γ 1 0 : ℂ)) * ((γ 1 0 : ℂ) * u + (γ 1 1 : ℂ))⁻¹)
        (((6 * I / π) * (γ 1 0 : ℂ)) * (-(γ 1 0 : ℂ) / ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) ^ 2))
        (z : ℂ) :=
      (hd_den.inv hne).const_mul ((6 * I / π) * (γ 1 0 : ℂ))
    have hfun_eq :
        (fun u : ℂ ↦ (6 * I / π) * ((γ 1 0 : ℂ) / ((γ 1 0 : ℂ) * u + (γ 1 1 : ℂ)))) =
          fun u ↦ ((6 * I / π) * (γ 1 0 : ℂ)) * ((γ 1 0 : ℂ) * u + (γ 1 1 : ℂ))⁻¹ := by
      ext u; ring
    rw [hfun_eq, hd_inv.deriv, denom_SL_eq]
    field_simp [hpi, I_ne_zero, hne]
    ring
  have hdenz : denom γ z ≠ 0 := denom_ne_zero γ z
  have hsq : E2 (γ • z) ^ 2 * denom γ z ^ (-4 : ℤ) =
      (E2 (γ • z) * denom γ z ^ (-2 : ℤ)) ^ 2 := by
    rw [mul_pow, ← zpow_natCast (denom γ z ^ (-2 : ℤ)), ← zpow_mul]; norm_num
  rw [sub_mul, mul_assoc, hsq, hE2γ]
  have hD_sl : normalizedDerivOfComplex E2 (γ • z) * denom γ z ^ (-4 : ℤ) =
      normalizedDerivOfComplex (E2 ∣[(2 : ℤ)] γ) z +
        2 * (2 * π * I)⁻¹ * ((γ 1 0 : ℂ) / denom γ z) *
          (E2 z - 1 / (2 * (π ^ 2 / 6)) * (2 * π * I * (γ 1 0 : ℂ) / denom γ z)) := by
    rw [← hE2γ]
    linear_combination -hDE2
  rw [hD_sl, hD_rhs]
  field_simp [hpi, I_ne_zero, hdenz]
  ring_nf
  have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  simp only [hI3, I_sq]
  ring

lemma E2_periodic_one : Function.Periodic (E2 ∘ ofComplex) 1 := by
  intro w
  by_cases hw : 0 < w.im
  · have hw1 : 0 < (w + 1).im := by simp [hw]
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos hw1]
    have hT := congrFun (E2_slash_action ModularGroup.T) (⟨w, hw⟩ : ℍ)
    rw [SL_slash_apply, modular_T_smul, D2_T, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
      smul_zero, sub_zero] at hT
    have hden : denom ModularGroup.T (⟨w, hw⟩ : ℍ) = 1 := by
      rw [denom_SL_eq]; simp [ModularGroup.T]
    rw [hden, one_zpow, mul_one] at hT
    have hadd : ((1 : ℝ) +ᵥ (⟨w, hw⟩ : ℍ)) = ⟨w + 1, hw1⟩ := by ext; simp [add_comm]
    rwa [hadd] at hT
  · have hw1 : ¬ 0 < (w + 1).im := by simp [hw]
    simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos (not_lt.mp hw),
      ofComplex_apply_of_im_nonpos (not_lt.mp hw1)]

lemma ramanujanForm_slash :
    ∀ γ ∈ (𝒮ℒ : Subgroup _),
      (fun z : ℍ ↦ normalizedDerivOfComplex E2 z - (1 / 12 : ℂ) * E2 z ^ 2) ∣[(4 : ℤ)] γ =
        fun z : ℍ ↦ normalizedDerivOfComplex E2 z - (1 / 12 : ℂ) * E2 z ^ 2 := by
  rintro _ ⟨γ, rfl⟩
  rw [slash_mapGL_eq]
  exact ramanujan_ramFun_slash γ

lemma ramanujanForm_bdd_at_cusps :
    ∀ {c : OnePoint ℝ}, IsCusp c 𝒮ℒ →
      c.IsBoundedAt (fun z : ℍ ↦ normalizedDerivOfComplex E2 z - (1 / 12 : ℂ) * E2 z ^ 2) 4 := by
  intro c hc
  rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
  intro γ _
  rw [ramanujan_ramFun_slash γ]
  have h1 : IsBoundedAtImInfty (normalizedDerivOfComplex E2) :=
    (isZeroAtImInfty_normalizedDeriv one_pos E2_periodic_one E2_mdifferentiable
      isBoundedAtImInfty_E2).isBoundedAtImInfty
  have h2 : IsBoundedAtImInfty (fun z : ℍ ↦ (1 / 12 : ℂ) * E2 z ^ 2) := by
    have hsq_eq : (fun z : ℍ ↦ E2 z ^ 2) = E2 * E2 := by ext z; simp [pow_two]
    have hsq : IsBoundedAtImInfty (fun z : ℍ ↦ E2 z ^ 2) := by
      rw [hsq_eq]; exact isBoundedAtImInfty_E2.mul isBoundedAtImInfty_E2
    exact hsq.const_mul_left _
  exact h1.sub h2

/-- The level-1 weight-4 modular form `D E₂ - (1/12) E₂²`. -/
noncomputable def ramanujanForm : ModularForm 𝒮ℒ 4 where
  toFun z := normalizedDerivOfComplex E2 z - (1 / 12 : ℂ) * E2 z ^ 2
  slash_action_eq' := ramanujanForm_slash
  holo' := (normalizedDerivOfComplex_mdifferentiable E2_mdifferentiable).sub
    (mdifferentiable_const.mul (E2_mdifferentiable.pow 2))
  bdd_at_cusps' := ramanujanForm_bdd_at_cusps

lemma ramanujanForm_apply (τ : ℍ) :
    ramanujanForm τ = normalizedDerivOfComplex E2 τ - (1 / 12 : ℂ) * E2 τ ^ 2 := rfl

lemma serreDeriv2Form_slash (f : ModularForm G06 2) :
    ∀ γ ∈ G06, serreDerivative 2 (f : ℍ → ℂ) ∣[(4 : ℤ)] γ = serreDerivative 2 f := by
  rintro _ ⟨γ, hγ, rfl⟩
  rw [slash_mapGL_eq]
  have hinv : (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f := by
    rw [← slash_mapGL_eq]; exact f.slash_action_eq' (mapGL ℝ γ) ⟨γ, hγ, rfl⟩
  exact serreDerivative_slash_invariant (k := 2) f.holo' hinv

lemma serreDeriv2Form_bdd_at_cusps (f : ModularForm G06 2) :
    ∀ {c : OnePoint ℝ}, IsCusp c G06 → c.IsBoundedAt (serreDerivative 2 (f : ℍ → ℂ)) 4 := by
  intro c hc
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
  rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
  intro γ _
  have heq : serreDerivative 2 (f : ℍ → ℂ) ∣[(4 : ℤ)] γ =
      serreDerivative 2 ((f : ℍ → ℂ) ∣[(2 : ℤ)] γ) := by
    simpa using serreDerivative_slash_equivariant (k := 2) f.holo' (γ := γ)
  rw [heq]
  set g : ℍ → ℂ := (f : ℍ → ℂ) ∣[(2 : ℤ)] γ
  have hg_holo : MDiff g := f.holo'.slash 2 (mapGL ℝ γ)
  have hg_bdd : IsBoundedAtImInfty g := by
    have hcusp : IsCusp (mapGL ℝ γ • OnePoint.infty) G06 := by
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff']
      exact ⟨γ, rfl⟩
    exact f.bdd_at_cusps' hcusp (mapGL ℝ γ) rfl
  have hg_per : Function.Periodic (g ∘ ofComplex) 6 := by
    intro w
    by_cases hw : 0 < w.im
    · have hw6 : 0 < (w + 6).im := by simp [hw]
      simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos hw6]
      have hT6 : ModularGroup.T ^ (6 : ℤ) ∈ CongruenceSubgroup.Gamma 6 :=
        CongruenceSubgroup.ModularGroup_T_pow_mem_Gamma 6 6 dvd_rfl
      have hconj : γ * ModularGroup.T ^ (6 : ℤ) * γ⁻¹ ∈ CongruenceSubgroup.Gamma 6 :=
        (CongruenceSubgroup.Gamma_normal 6).conj_mem _ hT6 γ
      have hG06 : γ * ModularGroup.T ^ (6 : ℤ) * γ⁻¹ ∈ G06SL := by
        simp only [G06SL, CongruenceSubgroup.Gamma0_mem]
        exact (CongruenceSubgroup.Gamma_mem.mp hconj).2.2.1
      have hslash : g ∣[(2 : ℤ)] (ModularGroup.T ^ (6 : ℤ)) = g := by
        dsimp only [g]
        rw [← SlashAction.slash_mul,
          show γ * ModularGroup.T ^ (6 : ℤ) =
            (γ * ModularGroup.T ^ (6 : ℤ) * γ⁻¹) * γ by group,
          SlashAction.slash_mul]
        have hf0 : (f : ℍ → ℂ) ∣[(2 : ℤ)] (γ * ModularGroup.T ^ (6 : ℤ) * γ⁻¹) = f := by
          rw [← slash_mapGL_eq]; exact f.slash_action_eq' _ ⟨_, hG06, rfl⟩
        rw [hf0]
      have hpt := congrFun hslash (⟨w, hw⟩ : ℍ)
      rw [SL_slash_apply, modular_T_zpow_smul] at hpt
      have hT6val : ((ModularGroup.T ^ (6 : ℤ) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
          !![1, 6; 0, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> decide
      have hden : denom ((ModularGroup.T ^ (6 : ℤ) : SL(2, ℤ))) (⟨w, hw⟩ : ℍ) = 1 := by
        rw [denom_SL_eq, hT6val]; simp
      rw [hden, one_zpow, mul_one] at hpt
      have hadd : (((6 : ℤ) : ℝ) +ᵥ (⟨w, hw⟩ : ℍ)) = ⟨w + 6, hw6⟩ := by
        ext; simp [add_comm]
      rwa [hadd] at hpt
    · have hw6 : ¬ 0 < (w + 6).im := by simp [hw]
      simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos (not_lt.mp hw),
        ofComplex_apply_of_im_nonpos (not_lt.mp hw6)]
  have hDg : IsBoundedAtImInfty (normalizedDerivOfComplex g) :=
    (isZeroAtImInfty_normalizedDeriv (by norm_num : (0 : ℝ) < 6) hg_per hg_holo
      hg_bdd).isBoundedAtImInfty
  have hE2g : IsBoundedAtImInfty (fun z : ℍ ↦ (2 : ℂ) * 12⁻¹ * E2 z * g z) := by
    have hm : IsBoundedAtImInfty (E2 * g) := isBoundedAtImInfty_E2.mul hg_bdd
    have hfun : (fun z : ℍ ↦ (2 : ℂ) * 12⁻¹ * E2 z * g z) =
        fun z : ℍ ↦ ((2 : ℂ) * 12⁻¹) * (E2 * g) z := by
      ext z; simp [Pi.mul_apply, mul_assoc]
    rw [hfun]
    exact hm.const_mul_left ((2 : ℂ) * 12⁻¹)
  exact hDg.sub hE2g

/-- Serre derivative `∂₂ : ModularForm G06 2 → ModularForm G06 4`. -/
noncomputable def serreDeriv2Form (f : ModularForm G06 2) : ModularForm G06 4 where
  toFun := serreDerivative 2 f
  slash_action_eq' := serreDeriv2Form_slash f
  holo' := serreDerivative_mdifferentiable 2 f.holo'
  bdd_at_cusps' := serreDeriv2Form_bdd_at_cusps f

lemma serreDeriv2Form_apply (f : ModularForm G06 2) (τ : ℍ) :
    serreDeriv2Form f τ = serreDerivative 2 f τ := rfl

/-! #### Section 4B: `q`-expansions mod `q^5` and the three level-6 modular identities -/

/-- Imaginary-axis point `y * I ∈ ℍ` for `y > 0`. -/
noncomputable def iyH (y : ℝ) (hy : 0 < y) : ℍ :=
  ⟨(y : ℂ) * I, by simp [hy]⟩

/-- Real nome `q(y) = exp (-2πy)` on the imaginary axis. -/
noncomputable def qReal (y : ℝ) : ℝ := Real.exp (-2 * π * y)

/-- Complex cast of the real nome `q(y) = exp (-2πy)`. -/
noncomputable def qC (y : ℝ) : ℂ := (qReal y : ℂ)

lemma qReal_pos (y : ℝ) : 0 < qReal y := Real.exp_pos _

lemma qReal_pow (y : ℝ) (n : ℕ) : qReal y ^ n = Real.exp (-2 * π * (n : ℝ) * y) := by
  rw [qReal, ← Real.exp_nat_mul]
  congr 1; ring

lemma qReal_tendsto_zero : Tendsto qReal atTop (nhds 0) := by
  have hpos : 0 < 2 * π := by positivity
  have h1 := Real.tendsto_exp_atBot.comp
    (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hpos) tendsto_id)
  refine h1.congr fun y ↦ ?_
  simp only [Function.comp_apply, id_eq, qReal]
  congr 1; ring

lemma qReal_eventually_le_half : ∀ᶠ y : ℝ in atTop, qReal y ≤ 1 / 2 :=
  qReal_tendsto_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))

lemma qParam_iyH {y : ℝ} (hy : 0 < y) : Function.Periodic.qParam 1 (iyH y hy) = qC y := by
  simp only [Function.Periodic.qParam, ofReal_one, div_one, iyH, qC, qReal, Complex.ofReal_exp]
  congr 1
  have hI2 := I_sq
  push_cast
  linear_combination (2 * (π : ℂ) * (y : ℂ)) * hI2

lemma qParam_24_smul_iyH (d : ℕ) {y : ℝ} (hy : 0 < y) :
    Function.Periodic.qParam 24 ((d : ℂ) * (iyH y hy : ℍ)) =
      (Real.exp (-2 * π * (d : ℝ) * y / 24) : ℂ) := by
  simp only [Function.Periodic.qParam, iyH, Complex.ofReal_exp]
  congr 1
  push_cast
  have hrew : 2 * (π : ℂ) * I * ((d : ℂ) * ((y : ℂ) * I)) / 24 =
      2 * (π : ℂ) * (d : ℂ) * (y : ℂ) * I ^ 2 / 24 := by ring
  rw [hrew, I_sq]
  ring

lemma eta_q_smul_iyH (d n : ℕ) {y : ℝ} (hy : 0 < y) :
    ModularForm.eta_q n ((d : ℂ) * (iyH y hy : ℍ)) = qC y ^ (d * (n + 1)) := by
  rw [ModularForm.eta_q_eq_pow, qC, qReal, Complex.ofReal_exp, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul]
  congr 1
  simp only [iyH]
  have hI2 := I_sq
  push_cast
  linear_combination (2 * (π : ℂ) * (d : ℂ) * (y : ℂ) * ((n : ℂ) + 1)) * hI2

/-- Degree-4 polynomial approximation mod `q^5` along the imaginary axis `τ = y * I`. -/
def HasQ5Approx (g : ℝ → ℂ) (c0 c1 c2 c3 c4 : ℂ) : Prop :=
  ∃ C : ℝ, ∀ᶠ y : ℝ in atTop,
    ‖g y - (c0 + c1 * qC y + c2 * qC y ^ 2 + c3 * qC y ^ 3 + c4 * qC y ^ 4)‖ ≤
      C * qReal y ^ 5

/-- Evaluation of a function `f : ℍ → ℂ` on the positive imaginary axis (0 for `y ≤ 0`). -/
noncomputable def evalImag (f : ℍ → ℂ) (y : ℝ) : ℂ :=
  if h : 0 < y then f (iyH y h) else 0

lemma evalImag_pos (f : ℍ → ℂ) {y : ℝ} (hy : 0 < y) : evalImag f y = f (iyH y hy) :=
  dif_pos hy

lemma HasQ5Approx.congr_eventually {g₁ g₂ : ℝ → ℂ} {c0 c1 c2 c3 c4 : ℂ}
    (hg : HasQ5Approx g₁ c0 c1 c2 c3 c4) (heq : g₁ =ᶠ[atTop] g₂) :
    HasQ5Approx g₂ c0 c1 c2 c3 c4 := by
  obtain ⟨C, hC⟩ := hg
  refine ⟨C, ?_⟩
  filter_upwards [hC, heq] with y hy h12
  rwa [← h12]

lemma HasQ5Approx.add {g₁ g₂ : ℝ → ℂ} {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℂ}
    (h1 : HasQ5Approx g₁ a0 a1 a2 a3 a4) (h2 : HasQ5Approx g₂ b0 b1 b2 b3 b4) :
    HasQ5Approx (fun y ↦ g₁ y + g₂ y) (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) := by
  obtain ⟨C1, hC1⟩ := h1
  obtain ⟨C2, hC2⟩ := h2
  refine ⟨C1 + C2, ?_⟩
  filter_upwards [hC1, hC2] with y hy1 hy2
  have hrew :
      g₁ y + g₂ y - ((a0 + b0) + (a1 + b1) * qC y + (a2 + b2) * qC y ^ 2 +
        (a3 + b3) * qC y ^ 3 + (a4 + b4) * qC y ^ 4) =
      (g₁ y - (a0 + a1 * qC y + a2 * qC y ^ 2 + a3 * qC y ^ 3 + a4 * qC y ^ 4)) +
      (g₂ y - (b0 + b1 * qC y + b2 * qC y ^ 2 + b3 * qC y ^ 3 + b4 * qC y ^ 4)) := by ring
  rw [hrew]
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ C1 * qReal y ^ 5 + C2 * qReal y ^ 5 := add_le_add hy1 hy2
    _ = (C1 + C2) * qReal y ^ 5 := by ring

lemma HasQ5Approx.const_mul {g : ℝ → ℂ} {a0 a1 a2 a3 a4 : ℂ} (c : ℂ)
    (h : HasQ5Approx g a0 a1 a2 a3 a4) :
    HasQ5Approx (fun y ↦ c * g y) (c * a0) (c * a1) (c * a2) (c * a3) (c * a4) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨‖c‖ * C, ?_⟩
  filter_upwards [hC] with y hy
  have hrew :
      c * g y - (c * a0 + c * a1 * qC y + c * a2 * qC y ^ 2 +
        c * a3 * qC y ^ 3 + c * a4 * qC y ^ 4) =
      c * (g y - (a0 + a1 * qC y + a2 * qC y ^ 2 + a3 * qC y ^ 3 + a4 * qC y ^ 4)) := by ring
  rw [hrew, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hy (norm_nonneg c)

lemma HasQ5Approx.sub {g₁ g₂ : ℝ → ℂ} {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℂ}
    (h1 : HasQ5Approx g₁ a0 a1 a2 a3 a4) (h2 : HasQ5Approx g₂ b0 b1 b2 b3 b4) :
    HasQ5Approx (fun y ↦ g₁ y - g₂ y) (a0 - b0) (a1 - b1) (a2 - b2) (a3 - b3) (a4 - b4) := by
  simpa [sub_eq_add_neg, neg_mul] using h1.add (h2.const_mul (-1))

lemma HasQ5Approx.mul_q {g : ℝ → ℂ} {a0 a1 a2 a3 a4 : ℂ}
    (h : HasQ5Approx g a0 a1 a2 a3 a4) :
    HasQ5Approx (fun y ↦ qC y * g y) 0 a0 a1 a2 a3 := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0 + ‖a4‖, ?_⟩
  filter_upwards [hC, qReal_eventually_le_half] with y hy hq
  have hq0 : 0 < qReal y := qReal_pos y
  have hqnorm : ‖qC y‖ = qReal y := by simp [qC, Real.norm_of_nonneg hq0.le]
  set P := a0 + a1 * qC y + a2 * qC y ^ 2 + a3 * qC y ^ 3 + a4 * qC y ^ 4
  have hrew :
      qC y * g y - (0 + a0 * qC y + a1 * qC y ^ 2 + a2 * qC y ^ 3 + a3 * qC y ^ 4) =
      qC y * (g y - P) + a4 * qC y ^ 5 := by simp only [P]; ring
  rw [hrew]
  have hC' : C * qReal y ^ 5 ≤ max C 0 * qReal y ^ 5 :=
    mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hq0.le 5)
  have hq1 : qReal y ≤ 1 := hq.trans (by norm_num)
  have h1 : qReal y * ‖g y - P‖ ≤ max C 0 * qReal y ^ 5 :=
    ((mul_le_mul_of_nonneg_left (hy.trans hC') hq0.le).trans
      (mul_le_mul_of_nonneg_right hq1 (by positivity))).trans_eq (one_mul _)
  calc ‖qC y * (g y - P) + a4 * qC y ^ 5‖
      ≤ ‖qC y * (g y - P)‖ + ‖a4 * qC y ^ 5‖ := norm_add_le _ _
    _ = qReal y * ‖g y - P‖ + ‖a4‖ * qReal y ^ 5 := by rw [norm_mul, norm_mul, norm_pow, hqnorm]
    _ ≤ max C 0 * qReal y ^ 5 + ‖a4‖ * qReal y ^ 5 := add_le_add h1 le_rfl
    _ = (max C 0 + ‖a4‖) * qReal y ^ 5 := by ring

lemma HasQ5Approx.mul {g₁ g₂ : ℝ → ℂ} {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℂ}
    (h1 : HasQ5Approx g₁ a0 a1 a2 a3 a4) (h2 : HasQ5Approx g₂ b0 b1 b2 b3 b4) :
    HasQ5Approx (fun y ↦ g₁ y * g₂ y)
      (a0 * b0)
      (a0 * b1 + a1 * b0)
      (a0 * b2 + a1 * b1 + a2 * b0)
      (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0)
      (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0) := by
  obtain ⟨C1, hC1⟩ := h1
  obtain ⟨C2, hC2⟩ := h2
  set C1' := max C1 0
  set C2' := max C2 0
  set Ma := ‖a0‖ + ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖a4‖
  set Mb := ‖b0‖ + ‖b1‖ + ‖b2‖ + ‖b3‖ + ‖b4‖
  set R5 := ‖a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1‖ +
    ‖a2 * b4 + a3 * b3 + a4 * b2‖ + ‖a3 * b4 + a4 * b3‖ + ‖a4 * b4‖
  refine ⟨C1' * (Mb + C2') + Ma * C2' + R5, ?_⟩
  filter_upwards [hC1, hC2, qReal_eventually_le_half] with y hy1 hy2 hq
  have hq0 : 0 < qReal y := qReal_pos y
  have hq1 : qReal y ≤ 1 := hq.trans (by norm_num)
  have hqnorm : ‖qC y‖ = qReal y := by simp [qC, Real.norm_of_nonneg hq0.le]
  have hqp : ∀ k : ℕ, ‖qC y ^ k‖ ≤ 1 := fun k ↦ by
    rw [norm_pow, hqnorm]; exact pow_le_one₀ hq0.le hq1
  set PA := a0 + a1 * qC y + a2 * qC y ^ 2 + a3 * qC y ^ 3 + a4 * qC y ^ 4
  set PB := b0 + b1 * qC y + b2 * qC y ^ 2 + b3 * qC y ^ 3 + b4 * qC y ^ 4
  have hPA : ‖PA‖ ≤ Ma := by
    have h4 : ‖a0 + a1 * qC y + a2 * qC y ^ 2 + a3 * qC y ^ 3 + a4 * qC y ^ 4‖ ≤
        ‖a0‖ + ‖a1 * qC y‖ + ‖a2 * qC y ^ 2‖ + ‖a3 * qC y ^ 3‖ + ‖a4 * qC y ^ 4‖ := by
      grw [norm_add_le, norm_add_le, norm_add_le, norm_add_le]
    have hmul : ∀ (c : ℂ) (k : ℕ), ‖c * qC y ^ k‖ ≤ ‖c‖ := fun c k ↦ by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg c) (hqp k)
    calc ‖PA‖ ≤ ‖a0‖ + ‖a1 * qC y‖ + ‖a2 * qC y ^ 2‖ + ‖a3 * qC y ^ 3‖ + ‖a4 * qC y ^ 4‖ := h4
      _ ≤ ‖a0‖ + ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖a4‖ := by
        have h1' : ‖a1 * qC y‖ ≤ ‖a1‖ := by simpa using hmul a1 1
        linarith [h1', hmul a2 2, hmul a3 3, hmul a4 4]
  have hPB : ‖PB‖ ≤ Mb := by
    have h4 : ‖b0 + b1 * qC y + b2 * qC y ^ 2 + b3 * qC y ^ 3 + b4 * qC y ^ 4‖ ≤
        ‖b0‖ + ‖b1 * qC y‖ + ‖b2 * qC y ^ 2‖ + ‖b3 * qC y ^ 3‖ + ‖b4 * qC y ^ 4‖ := by
      grw [norm_add_le, norm_add_le, norm_add_le, norm_add_le]
    have hmul : ∀ (c : ℂ) (k : ℕ), ‖c * qC y ^ k‖ ≤ ‖c‖ := fun c k ↦ by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg c) (hqp k)
    calc ‖PB‖ ≤ ‖b0‖ + ‖b1 * qC y‖ + ‖b2 * qC y ^ 2‖ + ‖b3 * qC y ^ 3‖ + ‖b4 * qC y ^ 4‖ := h4
      _ ≤ ‖b0‖ + ‖b1‖ + ‖b2‖ + ‖b3‖ + ‖b4‖ := by
        have h1' : ‖b1 * qC y‖ ≤ ‖b1‖ := by simpa using hmul b1 1
        linarith [h1', hmul b2 2, hmul b3 3, hmul b4 4]
  have h1' : ‖g₁ y - PA‖ ≤ C1' * qReal y ^ 5 :=
    hy1.trans (mul_le_mul_of_nonneg_right (le_max_left C1 0) (pow_nonneg hq0.le 5))
  have h2' : ‖g₂ y - PB‖ ≤ C2' * qReal y ^ 5 :=
    hy2.trans (mul_le_mul_of_nonneg_right (le_max_left C2 0) (pow_nonneg hq0.le 5))
  have hg2 : ‖g₂ y‖ ≤ Mb + C2' := by
    calc ‖g₂ y‖ = ‖PB + (g₂ y - PB)‖ := by congr 1; ring
      _ ≤ ‖PB‖ + ‖g₂ y - PB‖ := norm_add_le _ _
      _ ≤ Mb + C2' * qReal y ^ 5 := add_le_add hPB h2'
      _ ≤ Mb + C2' := by
        have : C2' * qReal y ^ 5 ≤ C2' :=
          mul_le_of_le_one_right (le_max_right C2 0) (pow_le_one₀ hq0.le hq1)
        linarith
  have hpoly :
      PA * PB - (a0 * b0 + (a0 * b1 + a1 * b0) * qC y +
        (a0 * b2 + a1 * b1 + a2 * b0) * qC y ^ 2 +
        (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) * qC y ^ 3 +
        (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0) * qC y ^ 4) =
      qC y ^ 5 * ((a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1) +
        (a2 * b4 + a3 * b3 + a4 * b2) * qC y +
        (a3 * b4 + a4 * b3) * qC y ^ 2 + (a4 * b4) * qC y ^ 3) := by
    simp only [PA, PB]; ring
  have hpoly_bd : ‖PA * PB - (a0 * b0 + (a0 * b1 + a1 * b0) * qC y +
        (a0 * b2 + a1 * b1 + a2 * b0) * qC y ^ 2 +
        (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) * qC y ^ 3 +
        (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0) * qC y ^ 4)‖ ≤ R5 * qReal y ^ 5 := by
    rw [hpoly, norm_mul, norm_pow, hqnorm, mul_comm (qReal y ^ 5)]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0.le 5)
    have hsum : ‖(a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1) +
        (a2 * b4 + a3 * b3 + a4 * b2) * qC y +
        (a3 * b4 + a4 * b3) * qC y ^ 2 + (a4 * b4) * qC y ^ 3‖ ≤
        ‖a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1‖ + ‖(a2 * b4 + a3 * b3 + a4 * b2) * qC y‖ +
        ‖(a3 * b4 + a4 * b3) * qC y ^ 2‖ + ‖(a4 * b4) * qC y ^ 3‖ := by
      grw [norm_add_le, norm_add_le, norm_add_le]
    have hmul : ∀ (c : ℂ) (k : ℕ), ‖c * qC y ^ k‖ ≤ ‖c‖ := fun c k ↦ by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg c) (hqp k)
    have h1'' : ‖(a2 * b4 + a3 * b3 + a4 * b2) * qC y‖ ≤ ‖a2 * b4 + a3 * b3 + a4 * b2‖ := by
      simpa using hmul (a2 * b4 + a3 * b3 + a4 * b2) 1
    linarith [hsum, h1'', hmul (a3 * b4 + a4 * b3) 2, hmul (a4 * b4) 3]
  have hsplit :
      g₁ y * g₂ y - (a0 * b0 + (a0 * b1 + a1 * b0) * qC y +
        (a0 * b2 + a1 * b1 + a2 * b0) * qC y ^ 2 +
        (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) * qC y ^ 3 +
        (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0) * qC y ^ 4) =
      (g₁ y - PA) * g₂ y + PA * (g₂ y - PB) +
      (PA * PB - (a0 * b0 + (a0 * b1 + a1 * b0) * qC y +
        (a0 * b2 + a1 * b1 + a2 * b0) * qC y ^ 2 +
        (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) * qC y ^ 3 +
        (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0) * qC y ^ 4)) := by ring
  rw [hsplit]
  have hterm1 : ‖(g₁ y - PA) * g₂ y‖ ≤ C1' * (Mb + C2') * qReal y ^ 5 := by
    rw [norm_mul]
    calc ‖g₁ y - PA‖ * ‖g₂ y‖ ≤ (C1' * qReal y ^ 5) * (Mb + C2') :=
          mul_le_mul h1' hg2 (norm_nonneg _) (by positivity)
      _ = C1' * (Mb + C2') * qReal y ^ 5 := by ring
  have hterm2 : ‖PA * (g₂ y - PB)‖ ≤ Ma * C2' * qReal y ^ 5 := by
    rw [norm_mul]
    calc ‖PA‖ * ‖g₂ y - PB‖ ≤ Ma * (C2' * qReal y ^ 5) :=
          mul_le_mul hPA h2' (norm_nonneg _) (by positivity)
      _ = Ma * C2' * qReal y ^ 5 := by ring
  have htri : ‖(g₁ y - PA) * g₂ y + PA * (g₂ y - PB) +
      (PA * PB - (a0 * b0 + (a0 * b1 + a1 * b0) * qC y +
        (a0 * b2 + a1 * b1 + a2 * b0) * qC y ^ 2 +
        (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) * qC y ^ 3 +
        (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0) * qC y ^ 4))‖ ≤
      ‖(g₁ y - PA) * g₂ y‖ + ‖PA * (g₂ y - PB)‖ +
      ‖PA * PB - (a0 * b0 + (a0 * b1 + a1 * b0) * qC y +
        (a0 * b2 + a1 * b1 + a2 * b0) * qC y ^ 2 +
        (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) * qC y ^ 3 +
        (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0) * qC y ^ 4)‖ := by
    grw [norm_add_le, norm_add_le]
  linarith

/-- Cleared-denominator `HasQ5Approx` deduction: if `f * denom = num` eventually, `denom` has
nonzero constant term `d0`, and `a * d ≡ n (mod q^5)`, then `f` has approximation `a`. -/
lemma HasQ5Approx.of_mul_eq {f denom num : ℝ → ℂ}
    {a0 a1 a2 a3 a4 d0 d1 d2 d3 d4 n0 n1 n2 n3 n4 : ℂ}
    (hd : HasQ5Approx denom d0 d1 d2 d3 d4) (hn : HasQ5Approx num n0 n1 n2 n3 n4)
    (hd0 : d0 ≠ 0) (heq : ∀ᶠ y : ℝ in atTop, f y * denom y = num y)
    (h0 : a0 * d0 = n0)
    (h1 : a0 * d1 + a1 * d0 = n1)
    (h2 : a0 * d2 + a1 * d1 + a2 * d0 = n2)
    (h3 : a0 * d3 + a1 * d2 + a2 * d1 + a3 * d0 = n3)
    (h4 : a0 * d4 + a1 * d3 + a2 * d2 + a3 * d1 + a4 * d0 = n4) :
    HasQ5Approx f a0 a1 a2 a3 a4 := by
  let polyA : ℝ → ℂ := fun y ↦ a0 + a1 * qC y + a2 * qC y ^ 2 + a3 * qC y ^ 3 + a4 * qC y ^ 4
  have hA : HasQ5Approx polyA a0 a1 a2 a3 a4 := ⟨0, Eventually.of_forall fun y ↦ by simp [polyA]⟩
  have hAd := hA.mul hd
  rw [h0, h1, h2, h3, h4] at hAd
  have hdiff := hn.sub hAd
  obtain ⟨Cd, hCd⟩ := hd
  obtain ⟨C, hC⟩ := hdiff
  have hd_tend : Tendsto denom atTop (nhds d0) := by
    have hpoly_tend : Tendsto (fun y ↦ d0 + d1 * qC y + d2 * qC y ^ 2 +
        d3 * qC y ^ 3 + d4 * qC y ^ 4) atTop (nhds d0) := by
      have hq : Tendsto qC atTop (nhds 0) :=
        (Complex.continuous_ofReal.tendsto 0).comp qReal_tendsto_zero
      simpa using ((((tendsto_const_nhds.add (hq.const_mul d1)).add
        ((hq.pow 2).const_mul d2)).add ((hq.pow 3).const_mul d3)).add
        ((hq.pow 4).const_mul d4))
    have herr_tend : Tendsto (fun y ↦ denom y - (d0 + d1 * qC y + d2 * qC y ^ 2 +
        d3 * qC y ^ 3 + d4 * qC y ^ 4)) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero_norm' ?_ ((qReal_tendsto_zero.pow 5).const_mul Cd |>.trans_eq (by simp))
      filter_upwards [hCd] with y hy
      simpa using hy
    simpa using herr_tend.add hpoly_tend
  have hd_lo : ∀ᶠ y : ℝ in atTop, ‖d0‖ / 2 ≤ ‖denom y‖ := by
    have hpos : 0 < ‖d0‖ / 2 := half_pos (norm_pos_iff.mpr hd0)
    filter_upwards [hd_tend.eventually (Metric.ball_mem_nhds d0 hpos)] with y hy
    have hlt : ‖denom y - d0‖ < ‖d0‖ / 2 := by simpa [Complex.dist_eq] using hy
    have hrev := norm_sub_norm_le d0 (denom y)
    rw [norm_sub_rev] at hrev
    linarith
  refine ⟨max C 0 / (‖d0‖ / 2), ?_⟩
  filter_upwards [heq, hC, hd_lo] with y hy_eq hy_C hy_d
  have hpos : 0 < ‖d0‖ / 2 := half_pos (norm_pos_iff.mpr hd0)
  have hden_pos : 0 < ‖denom y‖ := lt_of_lt_of_le hpos hy_d
  have hmul_eq : (f y - polyA y) * denom y = num y - polyA y * denom y := by
    rw [sub_mul, hy_eq]
  have hnorm_mul : ‖f y - polyA y‖ * ‖denom y‖ ≤ max C 0 * qReal y ^ 5 := by
    rw [← norm_mul, hmul_eq]
    have h0sub : (n0 - n0) + (n1 - n1) * qC y + (n2 - n2) * qC y ^ 2 +
        (n3 - n3) * qC y ^ 3 + (n4 - n4) * qC y ^ 4 = 0 := by ring
    rw [h0sub, sub_zero] at hy_C
    exact hy_C.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (qReal_pos y).le 5))
  have h1 : ‖f y - polyA y‖ * (‖d0‖ / 2) ≤ max C 0 * qReal y ^ 5 :=
    (mul_le_mul_of_nonneg_left hy_d (norm_nonneg _)).trans hnorm_mul
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  exact h1

/-- Uniqueness of degree-`N` polynomial in `q(y) = exp (-2πy)` up to `O(q^{N+1})`. -/
lemma coeff_eq_zero_of_sum_mul_qReal_bound {N : ℕ} {a : ℕ → ℂ}
    (h : ∃ C : ℝ, ∀ᶠ y : ℝ in atTop,
      ‖∑ j ∈ Finset.range (N + 1), a j * qC y ^ j‖ ≤ C * qReal y ^ (N + 1)) :
    ∀ j ≤ N, a j = 0 := by
  obtain ⟨C, hC⟩ := h
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hjN
    have hsplit : ∀ y : ℝ,
        ∑ i ∈ Finset.range (N + 1), a i * qC y ^ i =
          a j * qC y ^ j + ∑ i ∈ Finset.Ioo j (N + 1), a i * qC y ^ i := by
      intro y
      have h1 : Finset.range (N + 1) =
          Finset.range j ∪ ({j} ∪ Finset.Ioo j (N + 1)) := by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioo]
        omega
      rw [h1, Finset.sum_union (by
        rw [Finset.disjoint_left]; intro i hi; simp at hi ⊢; omega),
        Finset.sum_union (by
          rw [Finset.disjoint_left]; intro i hi; simp at hi ⊢; omega)]
      have hlow : ∑ i ∈ Finset.range j, a i * qC y ^ i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [ih i (Finset.mem_range.mp hi) ((Finset.mem_range.mp hi).le.trans hjN), zero_mul]
      rw [hlow, zero_add, Finset.sum_singleton]
    have hbound : ∀ᶠ y : ℝ in atTop,
        ‖a j‖ ≤ (∑ i ∈ Finset.Ioo j (N + 1), ‖a i‖ * qReal y ^ (i - j)) +
          max C 0 * qReal y ^ (N + 1 - j) := by
      filter_upwards [hC] with y hy
      have hq0 : 0 < qReal y := qReal_pos y
      have hqnorm : ‖qC y‖ = qReal y := by simp [qC, Real.norm_of_nonneg hq0.le]
      have hsub : a j * qC y ^ j =
          (∑ i ∈ Finset.range (N + 1), a i * qC y ^ i) -
            ∑ i ∈ Finset.Ioo j (N + 1), a i * qC y ^ i := by
        rw [hsplit y]; ring
      have hle1 : ‖a j‖ * qReal y ^ j ≤
          max C 0 * qReal y ^ (N + 1) + ∑ i ∈ Finset.Ioo j (N + 1), ‖a i‖ * qReal y ^ i := by
        have hlhs : ‖a j‖ * qReal y ^ j = ‖a j * qC y ^ j‖ := by
          rw [norm_mul, norm_pow, hqnorm]
        rw [hlhs, hsub]
        have htri := norm_sub_le (∑ i ∈ Finset.range (N + 1), a i * qC y ^ i)
          (∑ i ∈ Finset.Ioo j (N + 1), a i * qC y ^ i)
        have hsum_le : ‖∑ i ∈ Finset.Ioo j (N + 1), a i * qC y ^ i‖ ≤
            ∑ i ∈ Finset.Ioo j (N + 1), ‖a i‖ * qReal y ^ i := by
          refine (norm_sum_le _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_mul, norm_pow, hqnorm]
        have hC' : C * qReal y ^ (N + 1) ≤ max C 0 * qReal y ^ (N + 1) :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hq0.le _)
        linarith
      have hqj_pos : 0 < qReal y ^ j := pow_pos hq0 j
      have hrhs : (∑ i ∈ Finset.Ioo j (N + 1), ‖a i‖ * qReal y ^ i) +
          max C 0 * qReal y ^ (N + 1) =
          ((∑ i ∈ Finset.Ioo j (N + 1), ‖a i‖ * qReal y ^ (i - j)) +
            max C 0 * qReal y ^ (N + 1 - j)) * qReal y ^ j := by
        rw [add_mul, Finset.sum_mul]
        congr 1
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (Finset.mem_Ioo.mp hi).1.le]
        · rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
      have hle2 : ‖a j‖ * qReal y ^ j ≤
          ((∑ i ∈ Finset.Ioo j (N + 1), ‖a i‖ * qReal y ^ (i - j)) +
            max C 0 * qReal y ^ (N + 1 - j)) * qReal y ^ j := by linarith
      exact le_of_mul_le_mul_right hle2 hqj_pos
    have htend : Tendsto (fun y : ℝ ↦
        (∑ i ∈ Finset.Ioo j (N + 1), ‖a i‖ * qReal y ^ (i - j)) +
          max C 0 * qReal y ^ (N + 1 - j)) atTop (nhds 0) := by
      have hsum_t : Tendsto (fun y : ℝ ↦
          ∑ i ∈ Finset.Ioo j (N + 1), ‖a i‖ * qReal y ^ (i - j)) atTop (nhds 0) := by
        have h0 : (0 : ℝ) = ∑ _i ∈ Finset.Ioo j (N + 1), (0 : ℝ) := by simp
        rw [h0]
        refine tendsto_finsetSum _ fun i hi ↦ ?_
        have hpos : 0 < i - j := Nat.sub_pos_of_lt (Finset.mem_Ioo.mp hi).1
        have hp := qReal_tendsto_zero.pow (i - j)
        rw [zero_pow hpos.ne'] at hp
        simpa using hp.const_mul ‖a i‖
      have hlast : Tendsto (fun y : ℝ ↦ max C 0 * qReal y ^ (N + 1 - j)) atTop (nhds 0) := by
        have hpos : 0 < N + 1 - j := by omega
        have hp := qReal_tendsto_zero.pow (N + 1 - j)
        rw [zero_pow hpos.ne'] at hp
        simpa using hp.const_mul (max C 0)
      simpa using hsum_t.add hlast
    have hle0 : ‖a j‖ ≤ 0 := ge_of_tendsto htend hbound
    exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))

/-- Auxiliary geometric bound on the `q`-expansion coefficients of a `Γ₀(6)` modular form. -/
lemma modularForm_qCoeff_bound {k : ℤ} (f : ModularForm G06 k) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ, ‖(qExpansion 1 f).coeff m‖ * (3 / 4 : ℝ) ^ m ≤ M := by
  have : Fact (IsCusp OnePoint.infty G06) :=
    ⟨G06.isCusp_of_mem_strictPeriods one_pos one_mem_strictPeriods_G06⟩
  set c : ℕ → ℂ := fun m ↦ (qExpansion 1 f).coeff m
  have hfper := SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_G06
  have hfhol := ModularFormClass.holo f
  have hfbdd := ModularFormClass.bdd_at_infty f
  have hfp := hasFPowerSeriesOnBall_cuspFunction one_pos
    (analyticAt_cuspFunction_zero one_pos hfper hfhol hfbdd)
    (fun τ ↦ by simpa [smul_eq_mul] using
      τ.hasSum_qExpansion one_pos hfper hfhol hfbdd)
  have h34_norm : ‖(3 / 4 : ℂ)‖ = (3 / 4 : ℝ) := by
    rw [show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by norm_num)]
  have hball34 : (3 / 4 : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, h34_norm]
    exact ENNReal.ofReal_lt_one.mpr (by norm_num)
  have hhs34 : HasSum (fun m : ℕ ↦ c m * (3 / 4 : ℂ) ^ m) (cuspFunction 1 f (3 / 4 : ℂ)) := by
    have h := hfp.hasSum hball34
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] at h
    exact h
  have ht0 : Tendsto (fun m : ℕ ↦ ‖c m‖ * (3 / 4 : ℝ) ^ m) atTop (nhds 0) := by
    have h := hhs34.summable.tendsto_cofinite_zero.norm
    rw [Nat.cofinite_eq_atTop, norm_zero] at h
    refine h.congr fun m ↦ ?_
    rw [norm_mul, norm_pow, h34_norm]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht0.eventually (Metric.ball_mem_nhds (0 : ℝ) one_pos))
  refine ⟨max 1 (∑ m ∈ Finset.range N, ‖c m‖ * (3 / 4 : ℝ) ^ m), by positivity, fun m ↦ ?_⟩
  by_cases hm : N ≤ m
  · have h1 := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact h1.le.trans (le_max_left _ _)
  · exact (Finset.single_le_sum (f := fun i ↦ ‖c i‖ * (3 / 4 : ℝ) ^ i)
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)

/-- Any modular form `f : ModularForm G06 k` satisfies `HasQ5Approx` with its own first five
`q`-expansion coefficients. -/
lemma modularForm_hasQ5Approx {k : ℤ} (f : ModularForm G06 k) :
    HasQ5Approx (evalImag f)
      ((qExpansion 1 f).coeff 0) ((qExpansion 1 f).coeff 1)
      ((qExpansion 1 f).coeff 2) ((qExpansion 1 f).coeff 3)
      ((qExpansion 1 f).coeff 4) := by
  have : Fact (IsCusp OnePoint.infty G06) :=
    ⟨G06.isCusp_of_mem_strictPeriods one_pos one_mem_strictPeriods_G06⟩
  set c : ℕ → ℂ := fun m ↦ (qExpansion 1 f).coeff m
  obtain ⟨M', hM'0, hM'⟩ := modularForm_qCoeff_bound f
  refine ⟨M' * (4 / 3 : ℝ) ^ 5 * 3, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), qReal_eventually_le_half] with y hy0 hqle
  rw [evalImag_pos f hy0]
  have hhs := ModularForm.hasSum_qExpansion (f := f) one_pos one_mem_strictPeriods_G06 (iyH y hy0)
  rw [qParam_iyH hy0] at hhs
  have hsumm_norm : Summable (fun m : ℕ ↦ ‖c m * qC y ^ m‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)).mul_left M')
    rw [norm_mul, norm_pow,
      show ‖qC y‖ = qReal y by simp [qC, Real.norm_of_nonneg (qReal_pos y).le]]
    have hq_pow : qReal y ^ m ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (qReal_pos y).le hqle m
    calc ‖c m‖ * qReal y ^ m ≤ ‖c m‖ * (1 / 2 : ℝ) ^ m := by gcongr
      _ = (‖c m‖ * (3 / 4 : ℝ) ^ m) * (2 / 3 : ℝ) ^ m := by
        rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ M' * (2 / 3 : ℝ) ^ m := by gcongr; exact hM' m
  have htail : HasSum (fun j : ℕ ↦ c (j + 5) * qC y ^ (j + 5))
      (f (iyH y hy0) - ∑ j ∈ Finset.range 5, c j * qC y ^ j) :=
    (hasSum_nat_add_iff' 5).mpr hhs
  have hsum5 : ∑ j ∈ Finset.range 5, c j * qC y ^ j =
      c 0 + c 1 * qC y + c 2 * qC y ^ 2 + c 3 * qC y ^ 3 + c 4 * qC y ^ 4 := by
    simp [Finset.sum_range_succ]
  rw [← hsum5]
  have hnorm_le : ‖f (iyH y hy0) - ∑ j ∈ Finset.range 5, c j * qC y ^ j‖ ≤
      ∑' j : ℕ, ‖c (j + 5) * qC y ^ (j + 5)‖ := by
    rw [← htail.tsum_eq]
    exact norm_tsum_le_tsum_norm ((summable_nat_add_iff 5).mpr hsumm_norm)
  have hq0 : 0 < qReal y := qReal_pos y
  have hterm : ∀ j : ℕ, ‖c (j + 5) * qC y ^ (j + 5)‖ ≤
      (M' * (4 / 3 : ℝ) ^ 5 * qReal y ^ 5) * (2 / 3 : ℝ) ^ j := by
    intro j
    rw [norm_mul, norm_pow,
      show ‖qC y‖ = qReal y by simp [qC, Real.norm_of_nonneg hq0.le],
      pow_add]
    have hq_pow : qReal y ^ j ≤ (1 / 2 : ℝ) ^ j := pow_le_pow_left₀ hq0.le hqle j
    have h34 : (3 / 4 : ℝ) ^ (j + 5) * ((4 / 3 : ℝ) ^ 5 * (2 / 3 : ℝ) ^ j) = (1 / 2 : ℝ) ^ j := by
      rw [pow_add]
      calc (3 / 4 : ℝ) ^ j * (3 / 4 : ℝ) ^ 5 * ((4 / 3 : ℝ) ^ 5 * (2 / 3 : ℝ) ^ j)
          = ((3 / 4 : ℝ) * (2 / 3 : ℝ)) ^ j * ((3 / 4 : ℝ) * (4 / 3 : ℝ)) ^ 5 := by
            rw [mul_pow, mul_pow]; ring
        _ = (1 / 2 : ℝ) ^ j := by norm_num
    calc ‖c (j + 5)‖ * (qReal y ^ j * qReal y ^ 5)
        ≤ ‖c (j + 5)‖ * ((1 / 2 : ℝ) ^ j * qReal y ^ 5) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq_pow (pow_nonneg hq0.le 5))
            (norm_nonneg _)
      _ = (‖c (j + 5)‖ * (3 / 4 : ℝ) ^ (j + 5)) *
            ((4 / 3 : ℝ) ^ 5 * qReal y ^ 5 * (2 / 3 : ℝ) ^ j) := by
          rw [← h34]; ring
      _ ≤ M' * ((4 / 3 : ℝ) ^ 5 * qReal y ^ 5 * (2 / 3 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_right (hM' (j + 5)) (by positivity)
      _ = (M' * (4 / 3 : ℝ) ^ 5 * qReal y ^ 5) * (2 / 3 : ℝ) ^ j := by ring
  have hgeom : HasSum (fun j : ℕ ↦ (M' * (4 / 3 : ℝ) ^ 5 * qReal y ^ 5) * (2 / 3 : ℝ) ^ j)
      ((M' * (4 / 3 : ℝ) ^ 5 * qReal y ^ 5) * (1 - 2 / 3 : ℝ)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hts_le := ((summable_nat_add_iff 5).mpr hsumm_norm).tsum_le_tsum hterm hgeom.summable
  rw [hgeom.tsum_eq] at hts_le
  calc ‖f (iyH y hy0) - ∑ j ∈ Finset.range 5, c j * qC y ^ j‖
      ≤ (M' * (4 / 3 : ℝ) ^ 5 * qReal y ^ 5) * (1 - 2 / 3 : ℝ)⁻¹ := hnorm_le.trans hts_le
    _ = M' * (4 / 3 : ℝ) ^ 5 * 3 * qReal y ^ 5 := by ring

/-- Extract exact `q`-expansion coefficients `0..4` of `f : ModularForm G06 k` from
`HasQ5Approx (evalImag f)`. -/
lemma HasQ5Approx.qExpansion_coeffs {k : ℤ} {f : ModularForm G06 k} {c0 c1 c2 c3 c4 : ℂ}
    (h : HasQ5Approx (evalImag f) c0 c1 c2 c3 c4) :
    (qExpansion 1 f).coeff 0 = c0 ∧ (qExpansion 1 f).coeff 1 = c1 ∧
    (qExpansion 1 f).coeff 2 = c2 ∧ (qExpansion 1 f).coeff 3 = c3 ∧
    (qExpansion 1 f).coeff 4 = c4 := by
  have hdiff := (modularForm_hasQ5Approx f).sub h
  obtain ⟨C, hC⟩ := hdiff
  let a : ℕ → ℂ := fun j ↦ match j with
    | 0 => (qExpansion 1 f).coeff 0 - c0
    | 1 => (qExpansion 1 f).coeff 1 - c1
    | 2 => (qExpansion 1 f).coeff 2 - c2
    | 3 => (qExpansion 1 f).coeff 3 - c3
    | 4 => (qExpansion 1 f).coeff 4 - c4
    | _ => 0
  have ha0 : ∀ j ≤ 4, a j = 0 := by
    refine coeff_eq_zero_of_sum_mul_qReal_bound (N := 4) (a := a) ⟨C, ?_⟩
    filter_upwards [hC] with y hy
    have hsum : ∑ j ∈ Finset.range 5, a j * qC y ^ j =
        a 0 + a 1 * qC y + a 2 * qC y ^ 2 + a 3 * qC y ^ 3 + a 4 * qC y ^ 4 := by
      simp [Finset.sum_range_succ]
    rw [hsum]
    have hrew : evalImag f y - evalImag f y -
        (a 0 + a 1 * qC y + a 2 * qC y ^ 2 + a 3 * qC y ^ 3 + a 4 * qC y ^ 4) =
        -(a 0 + a 1 * qC y + a 2 * qC y ^ 2 + a 3 * qC y ^ 3 + a 4 * qC y ^ 4) := by ring
    have hy' : ‖evalImag f y - evalImag f y -
        (a 0 + a 1 * qC y + a 2 * qC y ^ 2 + a 3 * qC y ^ 3 + a 4 * qC y ^ 4)‖ ≤
        C * qReal y ^ 5 := by
      simpa only [a] using hy
    rwa [hrew, norm_neg] at hy'
  exact ⟨sub_eq_zero.mp (ha0 0 (by decide)), sub_eq_zero.mp (ha0 1 (by decide)),
    sub_eq_zero.mp (ha0 2 (by decide)), sub_eq_zero.mp (ha0 3 (by decide)),
    sub_eq_zero.mp (ha0 4 (by decide))⟩

/-! #### Infinite product `∏ (1 - q^{d(n+1)})` approximations mod `q^5` -/

lemma finset_prod_one_add_sub_one_norm_le {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    ‖(∏ i ∈ s, (1 + z i)) - 1‖ ≤ (∏ i ∈ s, (1 + ‖z i‖)) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hrew : (1 + z a) * (∏ i ∈ s, (1 + z i)) - 1 =
        (1 + z a) * ((∏ i ∈ s, (1 + z i)) - 1) + z a := by ring
    rw [hrew]
    have h1a : ‖1 + z a‖ ≤ 1 + ‖z a‖ := by simpa using norm_add_le (1 : ℂ) (z a)
    calc ‖(1 + z a) * ((∏ i ∈ s, (1 + z i)) - 1) + z a‖
        ≤ ‖1 + z a‖ * ‖(∏ i ∈ s, (1 + z i)) - 1‖ + ‖z a‖ := by
          grw [norm_add_le, norm_mul]
      _ ≤ (1 + ‖z a‖) * ((∏ i ∈ s, (1 + ‖z i‖)) - 1) + ‖z a‖ := by
          gcongr
      _ = (1 + ‖z a‖) * (∏ i ∈ s, (1 + ‖z i‖)) - 1 := by ring

lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpos : 0 < 1 - x := by linarith
  rw [Real.exp_neg] at h1
  have h2 : Real.exp x ≤ (1 - x)⁻¹ := by
    have := inv_anti₀ hpos h1
    rwa [inv_inv] at this
  have h3 : (1 - x)⁻¹ - 1 ≤ 2 * x := by
    rw [inv_eq_one_div, div_sub_one hpos.ne', div_le_iff₀ hpos]
    nlinarith
  linarith

/-- Infinite product `∏' n, (1 - q^{d(n+1)})` on the imaginary axis. -/
noncomputable def etaProd (d : ℕ) (y : ℝ) : ℂ :=
  ∏' n : ℕ, (1 - qC y ^ (d * (n + 1)))

lemma eta_smul_iyH (d : ℕ) {y : ℝ} (hy : 0 < y) :
    ModularForm.eta ((d : ℂ) * (iyH y hy : ℍ)) =
      (Real.exp (-2 * π * (d : ℝ) * y / 24) : ℂ) * etaProd d y := by
  unfold ModularForm.eta etaProd
  rw [qParam_24_smul_iyH d hy]
  congr 1
  refine tprod_congr fun n ↦ ?_
  rw [eta_q_smul_iyH d n hy]

/-- Truncation error bound for `etaProd d y` after `N` factors. -/
lemma etaProd_sub_range_norm_le {d N : ℕ} (hd : 1 ≤ d) {y : ℝ} (hq : qReal y ≤ 1 / 2) :
    ‖etaProd d y - ∏ n ∈ Finset.range N, (1 - qC y ^ (d * (n + 1)))‖ ≤
      (2 : ℝ) ^ N * (Real.exp (2 * qReal y ^ (d * (N + 1))) - 1) := by
  have hq0 : 0 < qReal y := qReal_pos y
  have hqd_lt : ‖qC y ^ d‖ < 1 := by
    rw [norm_pow, show ‖qC y‖ = qReal y by simp [qC, Real.norm_of_nonneg hq0.le]]
    exact lt_of_le_of_lt (pow_le_pow_left₀ hq0.le hq d)
      (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
  have hmult : Multipliable (fun n : ℕ ↦ 1 - qC y ^ (d * (n + 1))) := by
    have h := ModularForm.multipliable_one_sub_pow hqd_lt
    exact h.congr fun n ↦ by rw [pow_mul]
  have hhas := hmult.hasProd
  have hlim : Tendsto (fun m : ℕ ↦ ∏ n ∈ Finset.range m, (1 - qC y ^ (d * (n + 1))))
      atTop (nhds (etaProd d y)) := by
    have hrange : Tendsto Finset.range atTop atTop :=
      Filter.tendsto_atTop.mpr fun s ↦ Filter.eventually_atTop.mpr ⟨s.sup id + 1,
        fun m hm x hx ↦
          Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hx) (by omega))⟩
    exact hhas.comp hrange
  have hnorm_lim : Tendsto (fun m : ℕ ↦
      ‖(∏ n ∈ Finset.range m, (1 - qC y ^ (d * (n + 1)))) -
        ∏ n ∈ Finset.range N, (1 - qC y ^ (d * (n + 1)))‖)
      atTop (nhds ‖etaProd d y - ∏ n ∈ Finset.range N, (1 - qC y ^ (d * (n + 1)))‖) :=
    (hlim.sub tendsto_const_nhds).norm
  refine le_of_tendsto hnorm_lim (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
  have hsub : Finset.range N ⊆ Finset.range m := Finset.range_mono hm
  have hsplit : ∏ n ∈ Finset.range m, (1 - qC y ^ (d * (n + 1))) =
      (∏ n ∈ Finset.range N, (1 - qC y ^ (d * (n + 1)))) *
        ∏ n ∈ Finset.range m \ Finset.range N, (1 - qC y ^ (d * (n + 1))) := by
    rw [mul_comm, Finset.prod_sdiff hsub]
  rw [hsplit, ← mul_sub_one, norm_mul]
  have hfront : ‖∏ n ∈ Finset.range N, (1 - qC y ^ (d * (n + 1)))‖ ≤ (2 : ℝ) ^ N := by
    rw [norm_prod]
    calc ∏ n ∈ Finset.range N, ‖1 - qC y ^ (d * (n + 1))‖
        ≤ ∏ _n ∈ Finset.range N, (2 : ℝ) := Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _)
          fun n _ ↦ by
            have h1 : ‖qC y ^ (d * (n + 1))‖ ≤ 1 := by
              rw [norm_pow, show ‖qC y‖ = qReal y by simp [qC, Real.norm_of_nonneg hq0.le]]
              exact pow_le_one₀ hq0.le (hq.trans (by norm_num))
            calc ‖1 - qC y ^ (d * (n + 1))‖ ≤ ‖(1 : ℂ)‖ + ‖qC y ^ (d * (n + 1))‖ :=
                  norm_sub_le _ _
              _ ≤ 2 := by rw [norm_one]; linarith
      _ = (2 : ℝ) ^ N := by simp
  have htail : ‖(∏ n ∈ Finset.range m \ Finset.range N, (1 - qC y ^ (d * (n + 1)))) - 1‖ ≤
      Real.exp (2 * qReal y ^ (d * (N + 1))) - 1 := by
    have h1 := finset_prod_one_add_sub_one_norm_le (Finset.range m \ Finset.range N)
      (fun n ↦ -(qC y ^ (d * (n + 1))))
    have hrew : (fun n : ℕ ↦ (1 : ℂ) + -(qC y ^ (d * (n + 1)))) =
        fun n ↦ 1 - qC y ^ (d * (n + 1)) := by ext n; ring
    rw [hrew] at h1
    refine h1.trans (sub_le_sub_right ?_ 1)
    have h2 : ∏ n ∈ Finset.range m \ Finset.range N, (1 + ‖-(qC y ^ (d * (n + 1)))‖) ≤
        Real.exp (∑ n ∈ Finset.range m \ Finset.range N, qReal y ^ (d * (n + 1))) := by
      rw [Real.exp_sum]
      refine Finset.prod_le_prod (fun _ _ ↦ by positivity) fun n _ ↦ ?_
      rw [norm_neg, norm_pow, show ‖qC y‖ = qReal y by simp [qC, Real.norm_of_nonneg hq0.le],
        add_comm]
      exact Real.add_one_le_exp _
    refine h2.trans (Real.exp_le_exp.mpr ?_)
    have hgeom : Summable (fun k : ℕ ↦ qReal y ^ (d * (N + 1)) * (qReal y ^ d) ^ k) :=
      (summable_geometric_of_lt_one (by positivity)
        (lt_of_le_of_lt (pow_le_pow_left₀ hq0.le hq d)
          (pow_lt_one₀ (by norm_num) (by norm_num) (by omega)))).mul_left _
    have hsum_le : ∑ n ∈ Finset.range m \ Finset.range N, qReal y ^ (d * (n + 1)) ≤
        ∑' k : ℕ, qReal y ^ (d * (N + 1)) * (qReal y ^ d) ^ k := by
      have hbij : ∑ n ∈ Finset.range m \ Finset.range N, qReal y ^ (d * (n + 1)) =
          ∑ k ∈ Finset.range (m - N), qReal y ^ (d * (N + 1)) * (qReal y ^ d) ^ k := by
        refine Finset.sum_bij (fun n _ ↦ n - N) ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_sdiff, Finset.mem_range] at hn ⊢; omega
        · intro a ha b hb hab; simp only [Finset.mem_sdiff, Finset.mem_range] at ha hb; omega
        · intro k hk; refine ⟨k + N, ?_, by omega⟩
          simp only [Finset.mem_sdiff, Finset.mem_range] at hk ⊢; omega
        · intro n hn
          simp only [Finset.mem_sdiff, Finset.mem_range] at hn
          rw [← pow_mul, ← pow_add]
          congr 1; have : N ≤ n := by omega
          calc d * (n + 1) = d * ((N + 1) + (n - N)) := by congr 1; omega
            _ = d * (N + 1) + d * (n - N) := mul_add _ _ _
      rw [hbij]
      exact hgeom.sum_le_tsum _ fun _ _ ↦ by positivity
    refine hsum_le.trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity)
      (lt_of_le_of_lt (pow_le_pow_left₀ hq0.le hq d)
        (pow_lt_one₀ (by norm_num) (by norm_num) (by omega)))]
    have hqd : qReal y ^ d ≤ 1 / 2 :=
      (pow_le_pow_left₀ hq0.le hq d).trans (pow_le_of_le_one (by norm_num) (by norm_num) (by omega))
    have hden : (1 / 2 : ℝ) ≤ 1 - qReal y ^ d := by linarith
    have hinv : (1 - qReal y ^ d)⁻¹ ≤ 2 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hden
      simpa using this
    calc qReal y ^ (d * (N + 1)) * (1 - qReal y ^ d)⁻¹
        ≤ qReal y ^ (d * (N + 1)) * 2 := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 2 * qReal y ^ (d * (N + 1)) := by ring
  exact mul_le_mul hfront htail (norm_nonneg _) (by positivity)

lemma etaProd_q5_from_range {d N : ℕ} (hd : 1 ≤ d) (hdN : 5 ≤ d * (N + 1))
    {c0 c1 c2 c3 c4 : ℂ} (R : ℂ → ℂ) (CR : ℝ)
    (hpoly : ∀ q : ℂ, ∏ n ∈ Finset.range N, (1 - q ^ (d * (n + 1))) =
      c0 + c1 * q + c2 * q ^ 2 + c3 * q ^ 3 + c4 * q ^ 4 + q ^ 5 * R q)
    (hR : ∀ q : ℂ, ‖q‖ ≤ 1 / 2 → ‖R q‖ ≤ CR) :
    HasQ5Approx (etaProd d) c0 c1 c2 c3 c4 := by
  refine ⟨(2 : ℝ) ^ N * 4 + max CR 0, ?_⟩
  filter_upwards [qReal_eventually_le_half] with y hq
  have hq0 : 0 < qReal y := qReal_pos y
  have hqnorm : ‖qC y‖ = qReal y := by simp [qC, Real.norm_of_nonneg hq0.le]
  have htail := etaProd_sub_range_norm_le (N := N) hd hq
  have hq_exp : qReal y ^ (d * (N + 1)) ≤ qReal y ^ 5 :=
    pow_le_pow_of_le_one hq0.le (hq.trans (by norm_num)) hdN
  have h2q : 2 * qReal y ^ (d * (N + 1)) ≤ 1 / 2 := by
    have h5 : qReal y ^ 5 ≤ (1 / 2 : ℝ) ^ 5 := pow_le_pow_left₀ hq0.le hq 5
    linarith [hq_exp, show (1 / 2 : ℝ) ^ 5 = 1 / 32 by norm_num]
  have hexp := exp_sub_one_le_two_mul (by positivity) h2q
  have htail2 : ‖etaProd d y - ∏ n ∈ Finset.range N, (1 - qC y ^ (d * (n + 1)))‖ ≤
      (2 : ℝ) ^ N * 4 * qReal y ^ 5 := by
    calc ‖etaProd d y - ∏ n ∈ Finset.range N, (1 - qC y ^ (d * (n + 1)))‖
        ≤ (2 : ℝ) ^ N * (Real.exp (2 * qReal y ^ (d * (N + 1))) - 1) := htail
      _ ≤ (2 : ℝ) ^ N * (2 * (2 * qReal y ^ (d * (N + 1)))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ (2 : ℝ) ^ N * (2 * (2 * qReal y ^ 5)) := by gcongr
      _ = (2 : ℝ) ^ N * 4 * qReal y ^ 5 := by ring
  have hRbd : ‖qC y ^ 5 * R (qC y)‖ ≤ max CR 0 * qReal y ^ 5 := by
    rw [norm_mul, norm_pow, hqnorm, mul_comm (qReal y ^ 5)]
    exact mul_le_mul_of_nonneg_right
      ((hR (qC y) (by rwa [hqnorm])).trans (le_max_left CR 0)) (pow_nonneg hq0.le 5)
  have hrew :
      etaProd d y - (c0 + c1 * qC y + c2 * qC y ^ 2 + c3 * qC y ^ 3 + c4 * qC y ^ 4) =
      (etaProd d y - ∏ n ∈ Finset.range N, (1 - qC y ^ (d * (n + 1)))) +
        qC y ^ 5 * R (qC y) := by
    rw [hpoly (qC y)]; ring
  rw [hrew]
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ (2 : ℝ) ^ N * 4 * qReal y ^ 5 + max CR 0 * qReal y ^ 5 := add_le_add htail2 hRbd
    _ = ((2 : ℝ) ^ N * 4 + max CR 0) * qReal y ^ 5 := by ring

lemma etaProd_1_q5 : HasQ5Approx (etaProd 1) 1 (-1) (-1) 0 0 := by
  refine etaProd_q5_from_range (d := 1) (N := 4) (by decide) (by decide)
    (fun q ↦ 2 - q ^ 3 - q ^ 4 + q ^ 5) 5 (fun q ↦ ?_) (fun q hq ↦ ?_)
  · simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; ring
  · have hqp : ∀ k : ℕ, ‖q ^ k‖ ≤ 1 := fun k ↦ by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) (hq.trans (by norm_num))
    calc ‖2 - q ^ 3 - q ^ 4 + q ^ 5‖
        ≤ ‖(2 : ℂ)‖ + ‖q ^ 3‖ + ‖q ^ 4‖ + ‖q ^ 5‖ := by
          grw [norm_add_le, norm_sub_le, norm_sub_le]
      _ ≤ 5 := by
          rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
          linarith [hqp 3, hqp 4, hqp 5]

lemma etaProd_2_q5 : HasQ5Approx (etaProd 2) 1 0 (-1) 0 (-1) := by
  refine etaProd_q5_from_range (d := 2) (N := 2) (by decide) (by decide)
    (fun q ↦ q) 1 (fun q ↦ ?_) (fun q hq ↦ by linarith)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; ring

lemma etaProd_3_q5 : HasQ5Approx (etaProd 3) 1 0 0 (-1) 0 := by
  refine etaProd_q5_from_range (d := 3) (N := 1) (by decide) (by decide)
    (fun _ ↦ 0) 0 (fun q ↦ ?_) (fun _ _ ↦ by simp)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; ring

lemma etaProd_6_q5 : HasQ5Approx (etaProd 6) 1 0 0 0 0 := by
  refine etaProd_q5_from_range (d := 6) (N := 0) (by decide) (by decide)
    (fun _ ↦ 0) 0 (fun q ↦ ?_) (fun _ _ ↦ by simp)
  simp

/-! #### `q`-expansions mod `q^5` of `u2Form, uvForm, v2Form, H2Form` -/

lemma etaQuot_cleared_eq (r1 r2 r3 r6 : ℤ) (v : ℕ)
    (hv : r1 + 2 * r2 + 3 * r3 + 6 * r6 = 24 * (v : ℤ))
    {y : ℝ} (hy : 0 < y) :
    etaQuotFun r1 r2 r3 r6 (iyH y hy) =
      qC y ^ v * etaProd 1 y ^ r1 * etaProd 2 y ^ r2 * etaProd 3 y ^ r3 * etaProd 6 y ^ r6 := by
  unfold etaQuotFun
  have h1 : ModularForm.eta (iyH y hy : ℍ) =
      (Real.exp (-2 * π * (1 : ℝ) * y / 24) : ℂ) * etaProd 1 y := by
    simpa using eta_smul_iyH 1 hy
  have h2 := eta_smul_iyH 2 hy
  have h3 := eta_smul_iyH 3 hy
  have h6 := eta_smul_iyH 6 hy
  simp only [Nat.cast_ofNat] at h2 h3 h6
  rw [h1, h2, h3, h6, mul_zpow, mul_zpow, mul_zpow, mul_zpow]
  have hexp :
      (Real.exp (-2 * π * 1 * y / 24) : ℂ) ^ r1 * (Real.exp (-2 * π * 2 * y / 24) : ℂ) ^ r2 *
      (Real.exp (-2 * π * 3 * y / 24) : ℂ) ^ r3 * (Real.exp (-2 * π * 6 * y / 24) : ℂ) ^ r6 =
      qC y ^ v := by
    simp only [qC, qReal, Complex.ofReal_exp, ← Complex.exp_int_mul, ← Complex.exp_add,
      ← Complex.exp_nat_mul]
    congr 1
    have hv' : (r1 : ℂ) + 2 * r2 + 3 * r3 + 6 * r6 = 24 * (v : ℂ) := by exact_mod_cast hv
    push_cast
    linear_combination (-(2 * (π : ℂ) * (y : ℂ)) / 24) * hv'
  calc ((Real.exp (-2 * π * 1 * y / 24) : ℂ) ^ r1 * etaProd 1 y ^ r1) *
          ((Real.exp (-2 * π * 2 * y / 24) : ℂ) ^ r2 * etaProd 2 y ^ r2) *
          ((Real.exp (-2 * π * 3 * y / 24) : ℂ) ^ r3 * etaProd 3 y ^ r3) *
          ((Real.exp (-2 * π * 6 * y / 24) : ℂ) ^ r6 * etaProd 6 y ^ r6)
      = ((Real.exp (-2 * π * 1 * y / 24) : ℂ) ^ r1 * (Real.exp (-2 * π * 2 * y / 24) : ℂ) ^ r2 *
          (Real.exp (-2 * π * 3 * y / 24) : ℂ) ^ r3 * (Real.exp (-2 * π * 6 * y / 24) : ℂ) ^ r6) *
        (etaProd 1 y ^ r1 * etaProd 2 y ^ r2 * etaProd 3 y ^ r3 * etaProd 6 y ^ r6) := by ring
    _ = qC y ^ v * etaProd 1 y ^ r1 * etaProd 2 y ^ r2 * etaProd 3 y ^ r3 * etaProd 6 y ^ r6 := by
        rw [hexp]; ring

lemma etaProd_ne_zero (d : ℕ) (hd : 0 < d) {y : ℝ} (hy : 0 < y) : etaProd d y ≠ 0 := by
  have h := ModularForm.eta_ne_zero (smulH d hd (iyH y hy)).2
  rw [coe_smulH, eta_smul_iyH d hy] at h
  exact right_ne_zero_of_mul h

lemma u2Form_q5 : HasQ5Approx (evalImag u2Form) 1 (-12) 60 (-156) 204 := by
  have he1_2 := etaProd_1_q5.mul etaProd_1_q5
  have he1_4 := he1_2.mul he1_2
  have he1_6 := he1_4.mul he1_2
  have he1_12 := he1_6.mul he1_6
  have he2_2 := etaProd_2_q5.mul etaProd_2_q5
  have he2_4 := he2_2.mul he2_2
  have he2_6 := he2_4.mul he2_2
  have he3_2 := etaProd_3_q5.mul etaProd_3_q5
  have he3_4 := he3_2.mul he3_2
  have he6_2 := etaProd_6_q5.mul etaProd_6_q5
  have hden := he2_6.mul he3_4
  have hnum := he1_12.mul he6_2
  refine HasQ5Approx.of_mul_eq hden hnum (by norm_num) ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  rw [evalImag_pos u2Form hy, u2Form_apply, etaQuot_cleared_eq 12 (-6) (-4) 2 0 (by decide) hy]
  have h2ne := etaProd_ne_zero 2 (by decide) hy
  have h3ne := etaProd_ne_zero 3 (by decide) hy
  simp only [pow_zero, one_mul, zpow_neg, zpow_ofNat]
  field_simp [h2ne, h3ne]

lemma uvForm_q5 : HasQ5Approx (evalImag uvForm) 0 1 (-7) 19 (-23) := by
  have he1_2 := etaProd_1_q5.mul etaProd_1_q5
  have he1_4 := he1_2.mul he1_2
  have he1_7 := (he1_4.mul he1_2).mul etaProd_1_q5
  have he2_2 := etaProd_2_q5.mul etaProd_2_q5
  have he2_5 := (he2_2.mul he2_2).mul etaProd_2_q5
  have he3_2 := etaProd_3_q5.mul etaProd_3_q5
  have he3_5 := (he3_2.mul he3_2).mul etaProd_3_q5
  have he6_2 := etaProd_6_q5.mul etaProd_6_q5
  have he6_7 := ((he6_2.mul he6_2).mul he6_2).mul etaProd_6_q5
  have hden := he2_5.mul he3_5
  have hnum := (he1_7.mul he6_7).mul_q
  refine HasQ5Approx.of_mul_eq hden hnum (by norm_num) ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  rw [evalImag_pos uvForm hy, uvForm_apply, etaQuot_cleared_eq 7 (-5) (-5) 7 1 (by decide) hy]
  have h2ne := etaProd_ne_zero 2 (by decide) hy
  have h3ne := etaProd_ne_zero 3 (by decide) hy
  simp only [pow_one, zpow_neg, zpow_ofNat]
  field_simp [h2ne, h3ne]

lemma v2Form_q5 : HasQ5Approx (evalImag v2Form) 0 0 1 (-2) 3 := by
  have he1_2 := etaProd_1_q5.mul etaProd_1_q5
  have he2_2 := etaProd_2_q5.mul etaProd_2_q5
  have he2_4 := he2_2.mul he2_2
  have he3_2 := etaProd_3_q5.mul etaProd_3_q5
  have he3_6 := (he3_2.mul he3_2).mul he3_2
  have he6_2 := etaProd_6_q5.mul etaProd_6_q5
  have he6_4 := he6_2.mul he6_2
  have he6_12 := (he6_4.mul he6_4).mul he6_4
  have hden := he2_4.mul he3_6
  have hnum := ((he1_2.mul he6_12).mul_q).mul_q
  refine HasQ5Approx.of_mul_eq hden hnum (by norm_num) ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  rw [evalImag_pos v2Form hy, v2Form_apply, etaQuot_cleared_eq 2 (-4) (-6) 12 2 (by decide) hy]
  have h2ne := etaProd_ne_zero 2 (by decide) hy
  have h3ne := etaProd_ne_zero 3 (by decide) hy
  simp only [zpow_neg, zpow_ofNat]
  field_simp [h2ne, h3ne]

lemma H2Form_q5 : HasQ5Approx (evalImag H2Form) 1 5 13 23 29 := by
  have he1_2 := etaProd_1_q5.mul etaProd_1_q5
  have he1_5 := (he1_2.mul he1_2).mul etaProd_1_q5
  have he2_2 := etaProd_2_q5.mul etaProd_2_q5
  have he2_7 := ((he2_2.mul he2_2).mul he2_2).mul etaProd_2_q5
  have he3_2 := etaProd_3_q5.mul etaProd_3_q5
  have he3_7 := ((he3_2.mul he3_2).mul he3_2).mul etaProd_3_q5
  have he6_2 := etaProd_6_q5.mul etaProd_6_q5
  have he6_5 := (he6_2.mul he6_2).mul etaProd_6_q5
  have hden := he1_5.mul he6_5
  have hnum := he2_7.mul he3_7
  refine HasQ5Approx.of_mul_eq hden hnum (by norm_num) ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  rw [evalImag_pos H2Form hy, H2Form_apply, etaQuot_cleared_eq (-5) 7 7 (-5) 0 (by decide) hy]
  have h1ne := etaProd_ne_zero 1 (by decide) hy
  have h6ne := etaProd_ne_zero 6 (by decide) hy
  simp only [pow_zero, one_mul, zpow_neg, zpow_ofNat]
  field_simp [h1ne, h6ne]

/-! #### `q`-expansions mod `q^5` of `E₂`, `P₂`, `P₃`, `P₆`, `g₁`, `∂₂ g₁`, `E₄` -/

lemma sigma1_vals :
    ArithmeticFunction.sigma 1 1 = 1 ∧ ArithmeticFunction.sigma 1 2 = 3 ∧
    ArithmeticFunction.sigma 1 3 = 4 ∧ ArithmeticFunction.sigma 1 4 = 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

lemma E2_q5 : HasQ5Approx (evalImag E2) 1 (-24) (-72) (-96) (-168) := by
  refine ⟨864 * (4 / 3 : ℝ) ^ 5 * 3, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), qReal_eventually_le_half] with y hy0 hqle
  rw [evalImag_pos E2 hy0]
  have hhs := hasSum_qExpansion_E2 (z := iyH y hy0)
  have hcexp : Complex.exp (2 * π * I * (iyH y hy0 : ℍ)) = qC y := by
    simpa [Function.Periodic.qParam] using qParam_iyH hy0
  have hhs' : HasSum
      (fun m : ℕ ↦ (if m = 0 then (1 : ℂ) else -24 * (ArithmeticFunction.sigma 1 m : ℂ)) * qC y ^ m)
      (E2 (iyH y hy0)) := by
    simpa only [smul_eq_mul, hcexp] using hhs
  have htail := (hasSum_nat_add_iff' 5).mpr hhs'
  have hsum5 : ∑ j ∈ Finset.range 5,
      (if j = 0 then (1 : ℂ) else -24 * (ArithmeticFunction.sigma 1 j : ℂ)) * qC y ^ j =
      1 + (-24) * qC y + (-72) * qC y ^ 2 + (-96) * qC y ^ 3 + (-168) * qC y ^ 4 := by
    have ⟨s1, s2, s3, s4⟩ := sigma1_vals
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ite_true,
      Nat.succ_ne_zero, ite_false, s1, s2, s3, s4]
    push_cast; ring
  have hsub : E2 (iyH y hy0) -
      (1 + (-24) * qC y + (-72) * qC y ^ 2 + (-96) * qC y ^ 3 + (-168) * qC y ^ 4) =
      ∑' j : ℕ, (-24 * (ArithmeticFunction.sigma 1 (j + 5) : ℂ)) * qC y ^ (j + 5) := by
    rw [← hsum5, ← htail.tsum_eq]
    refine tsum_congr fun j ↦ ?_
    simp
  rw [hsub]
  have hq0 : 0 < qReal y := qReal_pos y
  have hqnorm : ‖qC y‖ = qReal y := by simp [qC, Real.norm_of_nonneg hq0.le]
  have hterm : ∀ j : ℕ, ‖(-24 * (ArithmeticFunction.sigma 1 (j + 5) : ℂ)) * qC y ^ (j + 5)‖ ≤
      24 * ((j + 5 : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (j + 5)) *
        ((4 / 3 : ℝ) ^ 5 * qReal y ^ 5 * (2 / 3 : ℝ) ^ j) := by
    intro j
    rw [norm_mul, norm_mul, norm_pow, hqnorm, Complex.norm_natCast,
      show ‖(-24 : ℂ)‖ = 24 by norm_num, pow_add]
    have hsig : (ArithmeticFunction.sigma 1 (j + 5) : ℝ) ≤ ((j + 5 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast (ArithmeticFunction.sigma_le_pow_succ 1 (j + 5))
    have hq_pow : qReal y ^ j ≤ (1 / 2 : ℝ) ^ j := pow_le_pow_left₀ hq0.le hqle j
    have h34 : (3 / 4 : ℝ) ^ (j + 5) * ((4 / 3 : ℝ) ^ 5 * (2 / 3 : ℝ) ^ j) = (1 / 2 : ℝ) ^ j := by
      rw [pow_add]
      calc (3 / 4 : ℝ) ^ j * (3 / 4 : ℝ) ^ 5 * ((4 / 3 : ℝ) ^ 5 * (2 / 3 : ℝ) ^ j)
          = ((3 / 4 : ℝ) * (2 / 3 : ℝ)) ^ j * ((3 / 4 : ℝ) * (4 / 3 : ℝ)) ^ 5 := by
            rw [mul_pow, mul_pow]; ring
        _ = (1 / 2 : ℝ) ^ j := by norm_num
    calc 24 * (ArithmeticFunction.sigma 1 (j + 5) : ℝ) * (qReal y ^ j * qReal y ^ 5)
        ≤ 24 * ((j + 5 : ℝ) ^ 2) * ((1 / 2 : ℝ) ^ j * qReal y ^ 5) := by
          gcongr
          simpa [Nat.cast_add] using hsig
      _ = 24 * ((j + 5 : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (j + 5)) *
            ((4 / 3 : ℝ) ^ 5 * qReal y ^ 5 * (2 / 3 : ℝ) ^ j) := by
          rw [← h34]; ring
  have hpoly_bd : ∀ n : ℕ, (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ n ≤ 36 := by
    intro n
    have h1 : (n : ℝ) ≤ 6 * (4 / 3 : ℝ) ^ (n / 2) := by
      have hpow : (1 + (n / 2 : ℕ) * (1 / 3 : ℝ)) ≤ (4 / 3 : ℝ) ^ (n / 2) := by
        have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 3) (n / 2)
        rwa [show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num] at h
      have hdiv : (n : ℝ) ≤ 2 * (n / 2 : ℕ) + 1 := by
        exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
      nlinarith
    have hsq : (n : ℝ) ^ 2 ≤ 36 * (4 / 3 : ℝ) ^ n := by
      have hge : (4 / 3 : ℝ) ^ (2 * (n / 2)) ≤ (4 / 3 : ℝ) ^ n :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      calc (n : ℝ) ^ 2 ≤ (6 * (4 / 3 : ℝ) ^ (n / 2)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg n) h1 2
        _ = 36 * (4 / 3 : ℝ) ^ (2 * (n / 2)) := by rw [mul_pow, ← pow_mul, mul_comm (n / 2) 2]; ring
        _ ≤ 36 * (4 / 3 : ℝ) ^ n := by gcongr
    calc (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ n
        ≤ (36 * (4 / 3 : ℝ) ^ n) * (3 / 4 : ℝ) ^ n := by gcongr
      _ = 36 * ((4 / 3 : ℝ) * (3 / 4 : ℝ)) ^ n := by rw [mul_assoc, ← mul_pow]
      _ = 36 := by norm_num
  have hterm2 : ∀ j : ℕ, ‖(-24 * (ArithmeticFunction.sigma 1 (j + 5) : ℂ)) * qC y ^ (j + 5)‖ ≤
      (864 * (4 / 3 : ℝ) ^ 5 * qReal y ^ 5) * (2 / 3 : ℝ) ^ j := by
    intro j
    have hb := hpoly_bd (j + 5)
    push_cast at hb
    calc ‖(-24 * (ArithmeticFunction.sigma 1 (j + 5) : ℂ)) * qC y ^ (j + 5)‖
        ≤ 24 * ((j + 5 : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (j + 5)) *
            ((4 / 3 : ℝ) ^ 5 * qReal y ^ 5 * (2 / 3 : ℝ) ^ j) := hterm j
      _ ≤ 24 * 36 * ((4 / 3 : ℝ) ^ 5 * qReal y ^ 5 * (2 / 3 : ℝ) ^ j) := by gcongr
      _ = (864 * (4 / 3 : ℝ) ^ 5 * qReal y ^ 5) * (2 / 3 : ℝ) ^ j := by ring
  have hgeom : HasSum (fun j : ℕ ↦ (864 * (4 / 3 : ℝ) ^ 5 * qReal y ^ 5) * (2 / 3 : ℝ) ^ j)
      ((864 * (4 / 3 : ℝ) ^ 5 * qReal y ^ 5) * (1 - 2 / 3 : ℝ)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsumm :
      Summable (fun j : ℕ ↦ ‖(-24 * (ArithmeticFunction.sigma 1 (j + 5) : ℂ)) * qC y ^ (j + 5)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm2 hgeom.summable
  calc ‖∑' j : ℕ, (-24 * (ArithmeticFunction.sigma 1 (j + 5) : ℂ)) * qC y ^ (j + 5)‖
      ≤ ∑' j : ℕ, ‖(-24 * (ArithmeticFunction.sigma 1 (j + 5) : ℂ)) * qC y ^ (j + 5)‖ :=
        norm_tsum_le_tsum_norm hsumm
    _ ≤ (864 * (4 / 3 : ℝ) ^ 5 * qReal y ^ 5) * (1 - 2 / 3 : ℝ)⁻¹ :=
        (hsumm.tsum_le_tsum hterm2 hgeom.summable).trans_eq hgeom.tsum_eq
    _ = 864 * (4 / 3 : ℝ) ^ 5 * 3 * qReal y ^ 5 := by ring

/-- Ramanujan's differential identity: `D E₂ - (1/12) E₂² = -(1/12) E₄`. -/
lemma ramanujan_DE2 (τ : ℍ) :
    normalizedDerivOfComplex E2 τ - (1 / 12 : ℂ) * E2 τ ^ 2 =
      -(1 / 12 : ℂ) * E (k := 4) (by norm_num) τ := by
  let diffForm : ModularForm 𝒮ℒ 4 := ramanujanForm + (1 / 12 : ℂ) • E (k := 4) (by norm_num)
  have hDE2_0 : Tendsto (normalizedDerivOfComplex E2) atImInfty (nhds 0) :=
    isZeroAtImInfty_normalizedDeriv one_pos E2_periodic_one E2_mdifferentiable
      isBoundedAtImInfty_E2
  have hE2_1 : Tendsto E2 atImInfty (nhds 1) := by
    have hana := analyticAt_cuspFunction_zero one_pos E2_periodic_one E2_mdifferentiable
      isBoundedAtImInfty_E2
    have hlim_inf := (hana.continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)).congr
      (fun z ↦ eq_cuspFunction z one_ne_zero E2_periodic_one)
    have hiy_tend : Tendsto (fun y : ℝ ↦ if h : 0 < y then iyH y h else ⟨I, by simp⟩)
        atTop atImInfty := by
      refine Filter.tendsto_comap_iff.mpr (Filter.tendsto_atTop.mpr fun A ↦ ?_)
      filter_upwards [eventually_gt_atTop (max A 0)] with y hy
      have hy0 : 0 < y := lt_of_le_of_lt (le_max_right A 0) hy
      simp only [Function.comp_apply, dif_pos hy0, iyH, UpperHalfPlane.im]
      simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
      exact (le_max_left A 0).trans hy.le
    have hlim1 : Tendsto (evalImag E2) atTop (nhds (cuspFunction 1 E2 0)) := by
      refine (hlim_inf.comp hiy_tend).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      simp [evalImag_pos E2 hy, dif_pos hy]
    have hlim2 : Tendsto (evalImag E2) atTop (nhds 1) := by
      obtain ⟨C, hC⟩ := E2_q5
      have hq : Tendsto qC atTop (nhds 0) :=
        (Complex.continuous_ofReal.tendsto 0).comp qReal_tendsto_zero
      have hpoly : Tendsto (fun y ↦ (1 : ℂ) + (-24) * qC y + (-72) * qC y ^ 2 +
          (-96) * qC y ^ 3 + (-168) * qC y ^ 4) atTop (nhds 1) := by
        simpa using ((((tendsto_const_nhds.add (hq.const_mul (-24))).add
          ((hq.pow 2).const_mul (-72))).add ((hq.pow 3).const_mul (-96))).add
          ((hq.pow 4).const_mul (-168)))
      have herr : Tendsto (fun y ↦ evalImag E2 y - ((1 : ℂ) + (-24) * qC y + (-72) * qC y ^ 2 +
          (-96) * qC y ^ 3 + (-168) * qC y ^ 4)) atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero_norm' ?_ ((qReal_tendsto_zero.pow 5).const_mul C |>.trans_eq (by simp))
        filter_upwards [hC] with y hy
        simpa using hy
      simpa using herr.add hpoly
    have hc0 : cuspFunction 1 E2 0 = 1 := tendsto_nhds_unique hlim1 hlim2
    rwa [hc0] at hlim_inf
  have hE4_1 :
      Tendsto (fun z : ℍ ↦ (E (k := 4) (by norm_num) : ℍ → ℂ) z) atImInfty (nhds 1) := by
    have h1 := ModularFormClass.analyticAt_cuspFunction_zero
      (E (k := 4) (by norm_num)) one_pos one_mem_strictPeriods_SL
    have h0 : cuspFunction 1 (E (k := 4) (by norm_num)) 0 = 1 := by
      have := E_qExpansion_coeff_zero (k := 4) (by norm_num) ⟨2, rfl⟩
      simpa [qExpansion_coeff] using this
    have hlim := (h1.continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)).congr
      (fun z ↦ SlashInvariantFormClass.eq_cuspFunction _ z one_mem_strictPeriods_SL one_ne_zero)
    rwa [h0] at hlim
  have hlim_diff : Tendsto (fun z : ℍ ↦ (diffForm : ℍ → ℂ) z) atImInfty (nhds 0) := by
    have h := (hDE2_0.sub ((hE2_1.pow 2).const_mul (1 / 12 : ℂ))).add (hE4_1.const_mul (1 / 12 : ℂ))
    have h0 : (0 : ℂ) - (1 / 12 : ℂ) * 1 ^ 2 + (1 / 12 : ℂ) * 1 = 0 := by ring
    rw [h0] at h
    exact h
  have hcoeff0 : (qExpansion 1 diffForm).coeff 0 = 0 := by
    have hana := ModularFormClass.analyticAt_cuspFunction_zero diffForm one_pos
      one_mem_strictPeriods_SL
    have hlim2 := (hana.continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)).congr
      (fun z ↦ SlashInvariantFormClass.eq_cuspFunction diffForm z one_mem_strictPeriods_SL
        one_ne_zero)
    have hc0 : cuspFunction 1 diffForm 0 = 0 := tendsto_nhds_unique hlim2 hlim_diff
    simpa [qExpansion_coeff] using hc0
  have hord : (((4 : ℕ) / 12 : ℕ) : ℕ∞) < (qExpansion 1 diffForm).order := by
    rcases h : (qExpansion 1 diffForm).order with _ | n
    · exact WithTop.coe_lt_top _
    · have hne : (qExpansion 1 diffForm).coeff n ≠ 0 := (PowerSeries.order_eq_nat.mp h).1
      have hn0 : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ hne (h0 ▸ hcoeff0)
      exact WithTop.coe_lt_coe.mpr (by omega)
  have hdiff0 : diffForm = 0 := ModularForm.sturm_bound_levelOne_nat (k := 4) hord
  have hτ := congrFun (congrArg DFunLike.coe hdiff0) τ
  have hτ' : normalizedDerivOfComplex E2 τ - (1 / 12 : ℂ) * E2 τ ^ 2 +
      (1 / 12 : ℂ) * E (k := 4) (by norm_num) τ = 0 := by
    simpa [diffForm, ramanujanForm_apply] using hτ
  linear_combination hτ'

lemma HasQ5Approx.comp_mul_nat {g : ℝ → ℂ} {c0 c1 c2 c3 c4 : ℂ}
    (hg : HasQ5Approx g c0 c1 c2 c3 c4) (m : ℕ) (hm : 1 ≤ m) :
    HasQ5Approx (fun y ↦ g ((m : ℝ) * y))
      c0 (if m = 1 then c1 else 0)
      (if m = 1 then c2 else if m = 2 then c1 else 0)
      (if m = 1 then c3 else if m = 3 then c1 else 0)
      (if m = 1 then c4 else if m = 2 then c2 else if m = 4 then c1 else 0) := by
  obtain ⟨C, hC⟩ := hg
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmul_tend : Tendsto (fun y : ℝ ↦ (m : ℝ) * y) atTop atTop :=
    Tendsto.const_mul_atTop hm_pos tendsto_id
  have hq_mul : ∀ y : ℝ, qReal ((m : ℝ) * y) = qReal y ^ m := fun y ↦ by
    rw [qReal_pow]; simp only [qReal]; congr 1; ring
  have hqC_mul : ∀ y : ℝ, qC ((m : ℝ) * y) = qC y ^ m := fun y ↦ by
    simp only [qC, hq_mul, Complex.ofReal_pow]
  refine ⟨max C 0 + ‖c1‖ + ‖c2‖ + ‖c3‖ + ‖c4‖, ?_⟩
  filter_upwards [hmul_tend.eventually hC, qReal_eventually_le_half] with y hy hq
  have hq0 : 0 < qReal y := qReal_pos y
  have hq1 : qReal y ≤ 1 := hq.trans (by norm_num)
  have hqnorm : ‖qC y‖ = qReal y := by simp [qC, Real.norm_of_nonneg hq0.le]
  rw [hqC_mul, hq_mul] at hy
  have hpow_le : ∀ k : ℕ, 5 ≤ k → ‖qC y ^ k‖ ≤ qReal y ^ 5 := fun k hk ↦ by
    rw [norm_pow, hqnorm]; exact pow_le_pow_of_le_one hq0.le hq1 hk
  have h5m : (qReal y ^ m) ^ 5 ≤ qReal y ^ 5 := by
    rw [← pow_mul]; exact pow_le_pow_of_le_one hq0.le hq1 (by nlinarith)
  have hy' : ‖g ((m : ℝ) * y) - (c0 + c1 * qC y ^ m + c2 * (qC y ^ m) ^ 2 +
      c3 * (qC y ^ m) ^ 3 + c4 * (qC y ^ m) ^ 4)‖ ≤ max C 0 * qReal y ^ 5 :=
    hy.trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)).trans
      (mul_le_mul_of_nonneg_left h5m (le_max_right C 0)))
  by_cases hm1 : m = 1
  · subst hm1; simp only [Nat.cast_one, one_mul, pow_one, ite_true] at hy' ⊢
    refine hy'.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0.le 5))
    linarith [norm_nonneg c1, norm_nonneg c2, norm_nonneg c3, norm_nonneg c4]
  · by_cases hm2 : m = 2
    · subst hm2
      simp only [Nat.cast_ofNat, OfNat.ofNat_ne_one, show (2 : ℕ) ≠ 3 by decide,
        ite_false, ite_true] at hy' ⊢
      set err := g (2 * y) - (c0 + c1 * qC y ^ 2 + c2 * (qC y ^ 2) ^ 2 +
        c3 * (qC y ^ 2) ^ 3 + c4 * (qC y ^ 2) ^ 4)
      have hrew : g (2 * y) - (c0 + 0 * qC y + c1 * qC y ^ 2 + 0 * qC y ^ 3 + c2 * qC y ^ 4) =
          err + c3 * qC y ^ 6 + c4 * qC y ^ 8 := by simp only [err]; ring
      rw [hrew]
      have htri : ‖err + c3 * qC y ^ 6 + c4 * qC y ^ 8‖ ≤
          ‖err‖ + ‖c3 * qC y ^ 6‖ + ‖c4 * qC y ^ 8‖ := by grw [norm_add_le, norm_add_le]
      have h6 : ‖c3 * qC y ^ 6‖ ≤ ‖c3‖ * qReal y ^ 5 := by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hpow_le 6 (by decide)) (norm_nonneg _)
      have h8 : ‖c4 * qC y ^ 8‖ ≤ ‖c4‖ * qReal y ^ 5 := by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hpow_le 8 (by decide)) (norm_nonneg _)
      have : (‖c1‖ + ‖c2‖) * qReal y ^ 5 ≥ 0 := by positivity
      linarith
    · by_cases hm3 : m = 3
      · subst hm3; simp only [Nat.cast_ofNat, show (3 : ℕ) ≠ 1 by decide,
          show (3 : ℕ) ≠ 2 by decide, show (3 : ℕ) ≠ 4 by decide, ite_false, ite_true] at hy' ⊢
        set err := g (3 * y) - (c0 + c1 * qC y ^ 3 + c2 * (qC y ^ 3) ^ 2 +
          c3 * (qC y ^ 3) ^ 3 + c4 * (qC y ^ 3) ^ 4)
        have hrew : g (3 * y) - (c0 + 0 * qC y + 0 * qC y ^ 2 + c1 * qC y ^ 3 + 0 * qC y ^ 4) =
            err + c2 * qC y ^ 6 + c3 * qC y ^ 9 + c4 * qC y ^ 12 := by simp only [err]; ring
        rw [hrew]
        have htri : ‖err + c2 * qC y ^ 6 + c3 * qC y ^ 9 + c4 * qC y ^ 12‖ ≤
            ‖err‖ + ‖c2 * qC y ^ 6‖ + ‖c3 * qC y ^ 9‖ + ‖c4 * qC y ^ 12‖ := by
          grw [norm_add_le, norm_add_le, norm_add_le]
        have h6 : ‖c2 * qC y ^ 6‖ ≤ ‖c2‖ * qReal y ^ 5 := by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hpow_le 6 (by decide)) (norm_nonneg _)
        have h9 : ‖c3 * qC y ^ 9‖ ≤ ‖c3‖ * qReal y ^ 5 := by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hpow_le 9 (by decide)) (norm_nonneg _)
        have h12 : ‖c4 * qC y ^ 12‖ ≤ ‖c4‖ * qReal y ^ 5 := by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hpow_le 12 (by decide)) (norm_nonneg _)
        have : ‖c1‖ * qReal y ^ 5 ≥ 0 := by positivity
        linarith
      · by_cases hm4 : m = 4
        · subst hm4; simp only [Nat.cast_ofNat, show (4 : ℕ) ≠ 1 by decide,
            show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ite_false, ite_true] at hy' ⊢
          set err := g (4 * y) - (c0 + c1 * qC y ^ 4 + c2 * (qC y ^ 4) ^ 2 +
            c3 * (qC y ^ 4) ^ 3 + c4 * (qC y ^ 4) ^ 4)
          have hrew : g (4 * y) - (c0 + 0 * qC y + 0 * qC y ^ 2 + 0 * qC y ^ 3 + c1 * qC y ^ 4) =
              err + c2 * qC y ^ 8 + c3 * qC y ^ 12 + c4 * qC y ^ 16 := by simp only [err]; ring
          rw [hrew]
          have htri : ‖err + c2 * qC y ^ 8 + c3 * qC y ^ 12 + c4 * qC y ^ 16‖ ≤
              ‖err‖ + ‖c2 * qC y ^ 8‖ + ‖c3 * qC y ^ 12‖ + ‖c4 * qC y ^ 16‖ := by
            grw [norm_add_le, norm_add_le, norm_add_le]
          have h8 : ‖c2 * qC y ^ 8‖ ≤ ‖c2‖ * qReal y ^ 5 := by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hpow_le 8 (by decide)) (norm_nonneg _)
          have h12 : ‖c3 * qC y ^ 12‖ ≤ ‖c3‖ * qReal y ^ 5 := by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hpow_le 12 (by decide)) (norm_nonneg _)
          have h16 : ‖c4 * qC y ^ 16‖ ≤ ‖c4‖ * qReal y ^ 5 := by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hpow_le 16 (by decide)) (norm_nonneg _)
          have : ‖c1‖ * qReal y ^ 5 ≥ 0 := by positivity
          linarith
        · have hm5 : 5 ≤ m := by omega
          simp only [hm1, hm2, hm3, hm4, ite_false]
          set err := g ((m : ℝ) * y) - (c0 + c1 * qC y ^ m + c2 * (qC y ^ m) ^ 2 +
            c3 * (qC y ^ m) ^ 3 + c4 * (qC y ^ m) ^ 4)
          have hrew :
              g ((m : ℝ) * y) - (c0 + 0 * qC y + 0 * qC y ^ 2 + 0 * qC y ^ 3 + 0 * qC y ^ 4) =
              err + c1 * qC y ^ m + c2 * qC y ^ (2 * m) + c3 * qC y ^ (3 * m) +
                c4 * qC y ^ (4 * m) := by
            simp only [err]
            rw [← pow_mul, ← pow_mul, ← pow_mul, mul_comm m 2, mul_comm m 3, mul_comm m 4]; ring
          rw [hrew]
          have htri : ‖err + c1 * qC y ^ m + c2 * qC y ^ (2 * m) +
              c3 * qC y ^ (3 * m) + c4 * qC y ^ (4 * m)‖ ≤
              ‖err‖ + ‖c1 * qC y ^ m‖ + ‖c2 * qC y ^ (2 * m)‖ +
              ‖c3 * qC y ^ (3 * m)‖ + ‖c4 * qC y ^ (4 * m)‖ := by
            grw [norm_add_le, norm_add_le, norm_add_le, norm_add_le]
          have hb1 : ‖c1 * qC y ^ m‖ ≤ ‖c1‖ * qReal y ^ 5 := by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hpow_le m hm5) (norm_nonneg _)
          have hb2 : ‖c2 * qC y ^ (2 * m)‖ ≤ ‖c2‖ * qReal y ^ 5 := by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hpow_le (2 * m) (by omega)) (norm_nonneg _)
          have hb3 : ‖c3 * qC y ^ (3 * m)‖ ≤ ‖c3‖ * qReal y ^ 5 := by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hpow_le (3 * m) (by omega)) (norm_nonneg _)
          have hb4 : ‖c4 * qC y ^ (4 * m)‖ ≤ ‖c4‖ * qReal y ^ 5 := by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hpow_le (4 * m) (by omega)) (norm_nonneg _)
          linarith

lemma P2Form_q5 : HasQ5Approx (evalImag P2Form) 1 24 24 96 24 := by
  have h2 := (E2_q5.comp_mul_nat 2 (by decide)).const_mul (2 : ℂ)
  have hsub := h2.sub E2_q5
  norm_num at hsub
  refine hsub.congr_eventually ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hy2 : 0 < 2 * y := by linarith
  rw [evalImag_pos E2 hy2, evalImag_pos E2 hy, evalImag_pos P2Form hy]
  have hpt : iyH (2 * y) hy2 = smulH 2 (by decide) (iyH y hy) := by
    ext; simp [iyH, smulH, mul_assoc]
  rw [hpt]; rfl

lemma P3Form_q5 : HasQ5Approx (evalImag P3Form) 2 24 72 24 168 := by
  have h3 := (E2_q5.comp_mul_nat 3 (by decide)).const_mul (3 : ℂ)
  have hsub := h3.sub E2_q5
  norm_num at hsub
  refine hsub.congr_eventually ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hy3 : 0 < 3 * y := by linarith
  rw [evalImag_pos E2 hy3, evalImag_pos E2 hy, evalImag_pos P3Form hy]
  have hpt : iyH (3 * y) hy3 = smulH 3 (by decide) (iyH y hy) := by
    ext; simp [iyH, smulH, mul_assoc]
  rw [hpt]; rfl

lemma P6Form_q5 : HasQ5Approx (evalImag P6Form) 5 24 72 96 168 := by
  have h6 := (E2_q5.comp_mul_nat 6 (by decide)).const_mul (6 : ℂ)
  have hsub := h6.sub E2_q5
  norm_num at hsub
  refine hsub.congr_eventually ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hy6 : 0 < 6 * y := by linarith
  rw [evalImag_pos E2 hy6, evalImag_pos E2 hy, evalImag_pos P6Form hy]
  have hpt : iyH (6 * y) hy6 = smulH 6 (by decide) (iyH y hy) := by
    ext; simp [iyH, smulH, mul_assoc]
  rw [hpt]; rfl

/-- The weight-2 `Γ₀(6)` form `g₁ = DH/H - (1/12) E₂ = (1/48)(7 P₂ + 7 P₃ - 5 P₆)`. -/
noncomputable def g1Form : ModularForm G06 2 :=
  (1 / 48 : ℂ) • ((7 : ℂ) • P2Form + (7 : ℂ) • P3Form - (5 : ℂ) • P6Form)

lemma g1Form_q5 :
    HasQ5Approx (evalImag g1Form) (-(1 / 12 : ℂ)) (9 / 2) (13 / 2) (15 / 2) (21 / 2) := by
  have h := (((P2Form_q5.const_mul 7).add (P3Form_q5.const_mul 7)).sub
    (P6Form_q5.const_mul 5)).const_mul (1 / 48 : ℂ)
  norm_num at h
  refine h.congr_eventually ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  simp only [evalImag_pos _ hy, g1Form, FunLike.coe_smul, FunLike.coe_sub,
    FunLike.coe_add, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]

/-- The `q`-expansion of `D f` for `f : ModularForm G06 k` has coefficients `m * c_m`, yielding
its `HasQ5Approx`. -/
lemma normalizedDeriv_q5 {k : ℤ} (f : ModularForm G06 k) {c0 c1 c2 c3 c4 : ℂ}
    (hf : HasQ5Approx (evalImag f) c0 c1 c2 c3 c4) :
    HasQ5Approx (evalImag (normalizedDerivOfComplex f)) 0 c1 (2 * c2) (3 * c3) (4 * c4) := by
  have ⟨hc0, hc1, hc2, hc3, hc4⟩ := hf.qExpansion_coeffs
  set c : ℕ → ℂ := fun m ↦ (qExpansion 1 f).coeff m
  have : Fact (IsCusp OnePoint.infty G06) :=
    ⟨G06.isCusp_of_mem_strictPeriods one_pos one_mem_strictPeriods_G06⟩
  have hfper := SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_G06
  have hfhol := ModularFormClass.holo f
  have hfbdd := ModularFormClass.bdd_at_infty f
  have hfp := hasFPowerSeriesOnBall_cuspFunction one_pos
    (analyticAt_cuspFunction_zero one_pos hfper hfhol hfbdd)
    (fun τ ↦ by simpa [smul_eq_mul] using
      τ.hasSum_qExpansion one_pos hfper hfhol hfbdd)
  obtain ⟨M, hM0, hM⟩ := modularForm_qCoeff_bound f
  have hderiv_tsum : ∀ z ∈ Metric.ball (0 : ℂ) (5 / 8 : ℝ),
      HasDerivAt (cuspFunction 1 f) (∑' m : ℕ, (m : ℂ) * c m * z ^ (m - 1)) z := by
    intro z hz
    have hbound : Summable (fun m : ℕ ↦ (M * (8 / 5 : ℝ)) * ((m : ℝ) * (5 / 6 : ℝ) ^ m)) := by
      have hs := (summable_pow_mul_geometric_real 1 (by norm_num : (0 : ℝ) ≤ 5 / 6)
        (by norm_num : (5 / 6 : ℝ) < 1)).mul_left (M * (8 / 5 : ℝ))
      simpa only [pow_one] using hs
    have hd_sum := hasDerivAt_tsum_of_isPreconnected (α := ℕ)
      (g := fun (m : ℕ) (w : ℂ) ↦ c m * w ^ m)
      (g' := fun (m : ℕ) (w : ℂ) ↦ (m : ℂ) * c m * w ^ (m - 1))
      (u := fun m ↦ (M * (8 / 5 : ℝ)) * ((m : ℝ) * (5 / 6 : ℝ) ^ m))
      (t := Metric.ball (0 : ℂ) (5 / 8 : ℝ)) (y₀ := (0 : ℂ))
      hbound Metric.isOpen_ball (convex_ball 0 (5 / 8 : ℝ)).isPreconnected
      (fun m w _ ↦ by
        rcases m with _ | m
        · simpa using hasDerivAt_const w (c 0)
        · simpa [Nat.add_sub_cancel, mul_assoc, mul_left_comm, mul_comm] using
            (hasDerivAt_pow (m + 1) w).const_mul (c (m + 1)))
      (fun m w hw ↦ by
        have hw' : ‖w‖ < 5 / 8 := by simpa [Metric.mem_ball] using hw
        rcases m with _ | m
        · simp
        · rw [Nat.add_sub_cancel, norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
          have h1 : ((m + 1 : ℕ) : ℝ) * ‖c (m + 1)‖ * ‖w‖ ^ m ≤
              ((m + 1 : ℕ) : ℝ) * ‖c (m + 1)‖ * (5 / 8 : ℝ) ^ m := by gcongr
          have h56 : (3 / 4 : ℝ) ^ (m + 1) * ((8 / 5 : ℝ) * (5 / 6 : ℝ) ^ (m + 1)) =
              (5 / 8 : ℝ) ^ m := by
            rw [pow_succ, pow_succ]
            calc (3 / 4 : ℝ) ^ m * (3 / 4) * ((8 / 5) * ((5 / 6 : ℝ) ^ m * (5 / 6)))
                = ((3 / 4 : ℝ) * (5 / 6 : ℝ)) ^ m * ((3 / 4) * (8 / 5) * (5 / 6)) := by
                  rw [mul_pow]; ring
              _ = (5 / 8 : ℝ) ^ m := by norm_num
          calc ((m + 1 : ℕ) : ℝ) * ‖c (m + 1)‖ * ‖w‖ ^ m
              ≤ ((m + 1 : ℕ) : ℝ) * ‖c (m + 1)‖ * (5 / 8 : ℝ) ^ m := h1
            _ = (‖c (m + 1)‖ * (3 / 4 : ℝ) ^ (m + 1)) *
                  ((8 / 5 : ℝ) * (((m + 1 : ℕ) : ℝ) * (5 / 6 : ℝ) ^ (m + 1))) := by
                rw [← h56]; ring
            _ ≤ M * ((8 / 5 : ℝ) * (((m + 1 : ℕ) : ℝ) * (5 / 6 : ℝ) ^ (m + 1))) := by
                gcongr; exact hM (m + 1)
            _ = (M * (8 / 5 : ℝ)) * (((m + 1 : ℕ) : ℝ) * (5 / 6 : ℝ) ^ (m + 1)) := by ring)
      (Metric.mem_ball_self (by norm_num))
      (by
        have h0 := hfp.hasSum (y := (0 : ℂ)) (by simp)
        have h0' : HasSum (fun n : ℕ ↦ c n * (0 : ℂ) ^ n) (cuspFunction 1 f 0) := by
          simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] at h0
          exact h0
        exact h0'.summable)
      hz
    refine hd_sum.congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    have hw1 : w ∈ Metric.eball (0 : ℂ) 1 := by
      have hw' : ‖w‖ < 5 / 8 := by simpa [Metric.mem_ball] using hw
      rw [Metric.mem_eball, edist_dist, dist_zero_right]
      exact ENNReal.ofReal_lt_one.mpr (by linarith)
    have hsum := hfp.hasSum hw1
    have hsum' : HasSum (fun n : ℕ ↦ c n * w ^ n) (cuspFunction 1 f w) := by
      simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] at hsum
      exact hsum
    exact hsum'.tsum_eq.symm
  have hpoly_bd : ∀ n : ℕ, (n : ℝ) * (5 / 6 : ℝ) ^ n ≤ 6 := by
    intro n
    have h1 : (1 + (n : ℝ) * (1 / 5 : ℝ)) ≤ (6 / 5 : ℝ) ^ n := by
      have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 5) n
      rwa [show (1 : ℝ) + 1 / 5 = 6 / 5 by norm_num] at h
    calc (n : ℝ) * (5 / 6 : ℝ) ^ n ≤ (5 * (6 / 5 : ℝ) ^ n) * (5 / 6 : ℝ) ^ n := by
          gcongr; linarith
      _ = 5 * ((6 / 5 : ℝ) * (5 / 6 : ℝ)) ^ n := by rw [mul_assoc, ← mul_pow]
      _ = 5 := by norm_num
      _ ≤ 6 := by norm_num
  refine ⟨6 * M * (8 / 5 : ℝ) ^ 5 * 5, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), qReal_eventually_le_half] with y hy0 hqle
  rw [evalImag_pos _ hy0, normalizedDeriv_eq_qParam_mul_deriv one_pos hfper hfhol hfbdd (iyH y hy0),
    qParam_iyH hy0]
  have hq0 : 0 < qReal y := qReal_pos y
  have hqnorm : ‖qC y‖ = qReal y := by simp [qC, Real.norm_of_nonneg hq0.le]
  have hball : qC y ∈ Metric.ball (0 : ℂ) (5 / 8 : ℝ) := by
    simp only [Metric.mem_ball, dist_zero_right, hqnorm]; linarith
  rw [(hderiv_tsum (qC y) hball).deriv, ofReal_one, div_one, one_mul, ← tsum_mul_left]
  have hterm_eq : ∀ m : ℕ, qC y * ((m : ℂ) * c m * qC y ^ (m - 1)) = (m : ℂ) * c m * qC y ^ m := by
    intro m
    rcases m with _ | m
    · simp
    · simp [pow_succ]; ring
  simp_rw [hterm_eq]
  have hterm_bd : ∀ j : ℕ, ‖((j + 5 : ℕ) : ℂ) * c (j + 5) * qC y ^ (j + 5)‖ ≤
      (6 * M * (8 / 5 : ℝ) ^ 5 * qReal y ^ 5) * (4 / 5 : ℝ) ^ j := by
    intro j
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, hqnorm, pow_add]
    have hq_pow : qReal y ^ j ≤ (1 / 2 : ℝ) ^ j := pow_le_pow_left₀ hq0.le hqle j
    have hfac : (3 / 4 : ℝ) ^ (j + 5) * (5 / 6 : ℝ) ^ (j + 5) *
        ((8 / 5 : ℝ) ^ 5 * (4 / 5 : ℝ) ^ j) = (1 / 2 : ℝ) ^ j := by
      rw [← mul_pow, pow_add]
      calc ((3 / 4 : ℝ) * (5 / 6)) ^ j * ((3 / 4 : ℝ) * (5 / 6)) ^ 5 *
            ((8 / 5 : ℝ) ^ 5 * (4 / 5 : ℝ) ^ j)
          = ((3 / 4 : ℝ) * (5 / 6) * (4 / 5)) ^ j * ((3 / 4 : ℝ) * (5 / 6) * (8 / 5)) ^ 5 := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow]; ring
        _ = (1 / 2 : ℝ) ^ j := by norm_num
    calc ((j + 5 : ℕ) : ℝ) * ‖c (j + 5)‖ * (qReal y ^ j * qReal y ^ 5)
        ≤ ((j + 5 : ℕ) : ℝ) * ‖c (j + 5)‖ * ((1 / 2 : ℝ) ^ j * qReal y ^ 5) := by gcongr
      _ = (((j + 5 : ℕ) : ℝ) * (5 / 6 : ℝ) ^ (j + 5)) * (‖c (j + 5)‖ * (3 / 4 : ℝ) ^ (j + 5)) *
            ((8 / 5 : ℝ) ^ 5 * qReal y ^ 5 * (4 / 5 : ℝ) ^ j) := by
          rw [← hfac]; ring
      _ ≤ 6 * M * ((8 / 5 : ℝ) ^ 5 * qReal y ^ 5 * (4 / 5 : ℝ) ^ j) := by
          have hb1 := hpoly_bd (j + 5)
          have hb2 := hM (j + 5)
          have h12 : (((j + 5 : ℕ) : ℝ) * (5 / 6 : ℝ) ^ (j + 5)) *
              (‖c (j + 5)‖ * (3 / 4 : ℝ) ^ (j + 5)) ≤ 6 * M :=
            mul_le_mul hb1 hb2 (by positivity) (by norm_num)
          exact mul_le_mul_of_nonneg_right h12 (by positivity)
      _ = (6 * M * (8 / 5 : ℝ) ^ 5 * qReal y ^ 5) * (4 / 5 : ℝ) ^ j := by ring
  have hgeom : HasSum (fun j : ℕ ↦ (6 * M * (8 / 5 : ℝ) ^ 5 * qReal y ^ 5) * (4 / 5 : ℝ) ^ j)
      ((6 * M * (8 / 5 : ℝ) ^ 5 * qReal y ^ 5) * (1 - 4 / 5 : ℝ)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsumm_tail : Summable (fun j : ℕ ↦ ‖((j + 5 : ℕ) : ℂ) * c (j + 5) * qC y ^ (j + 5)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd hgeom.summable
  have hsumm_all : Summable (fun m : ℕ ↦ (m : ℂ) * c m * qC y ^ m) :=
    (summable_nat_add_iff 5).mp hsumm_tail.of_norm
  have hsplit := hsumm_all.sum_add_tsum_nat_add 5
  have hsum5 : ∑ m ∈ Finset.range 5, (m : ℂ) * c m * qC y ^ m =
      0 + c1 * qC y + 2 * c2 * qC y ^ 2 + 3 * c3 * qC y ^ 3 + 4 * c4 * qC y ^ 4 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, zero_mul,
      Nat.cast_one, one_mul, pow_one, Nat.cast_ofNat, c, hc1, hc2, hc3, hc4]
  rw [← hsplit, hsum5, add_sub_cancel_left]
  calc ‖∑' j : ℕ, ((j + 5 : ℕ) : ℂ) * c (j + 5) * qC y ^ (j + 5)‖
      ≤ ∑' j : ℕ, ‖((j + 5 : ℕ) : ℂ) * c (j + 5) * qC y ^ (j + 5)‖ :=
        norm_tsum_le_tsum_norm hsumm_tail
    _ ≤ (6 * M * (8 / 5 : ℝ) ^ 5 * qReal y ^ 5) * (1 - 4 / 5 : ℝ)⁻¹ :=
        (hsumm_tail.tsum_le_tsum hterm_bd hgeom.summable).trans_eq hgeom.tsum_eq
    _ = 6 * M * (8 / 5 : ℝ) ^ 5 * 5 * qReal y ^ 5 := by ring

lemma serreDeriv2_g1Form_q5 :
    HasQ5Approx (evalImag (serreDeriv2Form g1Form))
      (1 / 72) (41 / 12) (347 / 12) (1199 / 12) (2615 / 12) := by
  have hDg1 := normalizedDeriv_q5 g1Form g1Form_q5
  have hE2g1 := (E2_q5.mul g1Form_q5).const_mul ((2 : ℂ) * 12⁻¹)
  have hsub := hDg1.sub hE2g1
  norm_num at hsub
  refine hsub.congr_eventually ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  simp only [evalImag_pos _ hy, serreDeriv2Form_apply, serreDerivative_apply]
  ring

/-- Restriction of the level-1 Eisenstein series `E₄` to `Γ₀(6)`. -/
noncomputable def E4G06 : ModularForm G06 4 where
  toFun := E (k := 4) (by norm_num)
  slash_action_eq' := by
    rintro _ ⟨γ, _, rfl⟩
    exact (E (k := 4) (by norm_num)).slash_action_eq' _ ⟨γ, rfl⟩
  holo' := (E (k := 4) (by norm_num)).holo'
  bdd_at_cusps' hc := (E (k := 4) (by norm_num)).bdd_at_cusps'
    ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc)

lemma E4G06_apply (τ : ℍ) : E4G06 τ = E (k := 4) (by norm_num) τ := rfl

lemma E4G06_qExpansion_coeffs :
    (qExpansion 1 E4G06).coeff 0 = 1 ∧ (qExpansion 1 E4G06).coeff 1 = 240 ∧
    (qExpansion 1 E4G06).coeff 2 = 2160 ∧ (qExpansion 1 E4G06).coeff 3 = 6720 ∧
    (qExpansion 1 E4G06).coeff 4 = 17520 := by
  have hcoe : (E4G06 : ℍ → ℂ) = (E (k := 4) (by norm_num) : ℍ → ℂ) := rfl
  have hB4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  have hs : ArithmeticFunction.sigma 3 1 = 1 ∧ ArithmeticFunction.sigma 3 2 = 9 ∧
      ArithmeticFunction.sigma 3 3 = 28 ∧ ArithmeticFunction.sigma 3 4 = 73 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
  rw [hcoe]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using E_qExpansion_coeff (k := 4) (by norm_num) ⟨2, rfl⟩ 0
  · rw [E_qExpansion_coeff (k := 4) (by norm_num) ⟨2, rfl⟩ 1, hB4, hs.1]; norm_num
  · rw [E_qExpansion_coeff (k := 4) (by norm_num) ⟨2, rfl⟩ 2, hB4, hs.2.1]; norm_num
  · rw [E_qExpansion_coeff (k := 4) (by norm_num) ⟨2, rfl⟩ 3, hB4, hs.2.2.1]; norm_num
  · rw [E_qExpansion_coeff (k := 4) (by norm_num) ⟨2, rfl⟩ 4, hB4, hs.2.2.2]; norm_num

/-! #### The three level-6 modular identities via `sturm_bound_G06` -/

/-- **Level-6 Identity 1 (weight 2):** `H² = u² + 17 uv + 72 v²`. -/
theorem H2_eq (τ : ℍ) : H2Form τ = u2Form τ + 17 * uvForm τ + 72 * v2Form τ := by
  let F : ModularForm G06 2 := H2Form - (u2Form + (17 : ℂ) • uvForm + (72 : ℂ) • v2Form)
  have hq : HasQ5Approx (evalImag F) 0 0 0 0 0 := by
    have h := H2Form_q5.sub ((u2Form_q5.add (uvForm_q5.const_mul 17)).add
      (v2Form_q5.const_mul 72))
    norm_num at h
    refine h.congr_eventually ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    simp only [evalImag_pos _ hy, F, FunLike.coe_sub, FunLike.coe_add,
      FunLike.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have ⟨c0, c1, c2, _, _⟩ := hq.qExpansion_coeffs
  have hF0 : F = 0 := sturm_bound_G06 (k := 2) F fun j hj ↦ by
    interval_cases j <;> assumption
  have hτ := congrFun (congrArg DFunLike.coe hF0) τ
  have hτ' : H2Form τ - (u2Form τ + 17 * uvForm τ + 72 * v2Form τ) = 0 := by
    simpa [F] using hτ
  exact sub_eq_zero.mp hτ'

/-- **Level-6 Identity 2 (weight 2):** `(1/2)(P₆ - P₂ - P₃) = u² - 72 v²`. -/
theorem Dt_div_t_eq (τ : ℍ) :
    (1 / 2 : ℂ) * (P6Form τ - P2Form τ - P3Form τ) = u2Form τ - 72 * v2Form τ := by
  let F : ModularForm G06 2 :=
    (1 / 2 : ℂ) • (P6Form - P2Form - P3Form) - (u2Form - (72 : ℂ) • v2Form)
  have hq : HasQ5Approx (evalImag F) 0 0 0 0 0 := by
    have h := ((P6Form_q5.sub P2Form_q5).sub P3Form_q5).const_mul (1 / 2 : ℂ) |>.sub
      (u2Form_q5.sub (v2Form_q5.const_mul 72))
    norm_num at h
    refine h.congr_eventually ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    simp only [evalImag_pos _ hy, F, FunLike.coe_sub, FunLike.coe_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have ⟨c0, c1, c2, _, _⟩ := hq.qExpansion_coeffs
  have hF0 : F = 0 := sturm_bound_G06 (k := 2) F fun j hj ↦ by
    interval_cases j <;> assumption
  have hτ := congrFun (congrArg DFunLike.coe hF0) τ
  have hτ' : (1 / 2 : ℂ) * (P6Form τ - P2Form τ - P3Form τ) - (u2Form τ - 72 * v2Form τ) = 0 := by
    simpa [F] using hτ
  exact sub_eq_zero.mp hτ'

/-- **Level-6 Identity 2b (weight 2):** `(1/24)(5 P₆ + P₂ - P₃) = H²` (gives `(v/u)' < 0`). -/
theorem H2_eq_P_comb (τ : ℍ) :
    (1 / 24 : ℂ) * (5 * P6Form τ + P2Form τ - P3Form τ) = H2Form τ := by
  let F : ModularForm G06 2 :=
    (1 / 24 : ℂ) • ((5 : ℂ) • P6Form + P2Form - P3Form) - H2Form
  have hq : HasQ5Approx (evalImag F) 0 0 0 0 0 := by
    have h := (((P6Form_q5.const_mul 5).add P2Form_q5).sub P3Form_q5).const_mul (1 / 24 : ℂ) |>.sub
      H2Form_q5
    norm_num at h
    refine h.congr_eventually ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    simp only [evalImag_pos _ hy, F, FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have ⟨c0, c1, c2, _, _⟩ := hq.qExpansion_coeffs
  have hF0 : F = 0 := sturm_bound_G06 (k := 2) F fun j hj ↦ by
    interval_cases j <;> assumption
  have hτ := congrFun (congrArg DFunLike.coe hF0) τ
  have hτ' : (1 / 24 : ℂ) * (5 * P6Form τ + P2Form τ - P3Form τ) - H2Form τ = 0 := by
    simpa [F] using hτ
  exact sub_eq_zero.mp hτ'

/-- **Level-6 Identity 3 (weight 4 Picard-Fuchs identity):**
`-(1/144) E₄ + ∂₂ g₁ - g₁² + (1/4) uv (uv - 10 H²) = 0`. -/
theorem picard_fuchs_weight4 (τ : ℍ) :
    -(1 / 144 : ℂ) * E (k := 4) (by norm_num) τ + serreDerivative 2 g1Form τ - g1Form τ ^ 2 +
      (1 / 4 : ℂ) * uvForm τ * (uvForm τ - 10 * H2Form τ) = 0 := by
  let g1Sq : ModularForm G06 4 := ModularForm.mcast (by norm_num) (g1Form.mul g1Form)
  let uvTerm : ModularForm G06 4 :=
    ModularForm.mcast (by norm_num) (uvForm.mul (uvForm - (10 : ℂ) • H2Form))
  let F : ModularForm G06 4 :=
    (-(1 / 144 : ℂ)) • E4G06 + serreDeriv2Form g1Form - g1Sq + (1 / 4 : ℂ) • uvTerm
  have hE4_q5 : HasQ5Approx (evalImag E4G06) 1 240 2160 6720 17520 := by
    have h := modularForm_hasQ5Approx E4G06
    have ⟨e0, e1, e2, e3, e4⟩ := E4G06_qExpansion_coeffs
    rwa [e0, e1, e2, e3, e4] at h
  have hg1Sq_q5 : HasQ5Approx (evalImag g1Sq) (1 / 144) (-(3 / 4)) (115 / 6) (229 / 4) 108 := by
    have h := g1Form_q5.mul g1Form_q5
    norm_num at h
    refine h.congr_eventually ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    simp only [evalImag_pos _ hy, g1Sq, ModularForm.coe_mcast, ModularForm.coe_mul, Pi.mul_apply]
  have huvT_q5 : HasQ5Approx (evalImag uvTerm) 0 (-10) 21 16 47 := by
    have h := uvForm_q5.mul (uvForm_q5.sub (H2Form_q5.const_mul 10))
    norm_num at h
    refine h.congr_eventually ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    simp only [evalImag_pos _ hy, uvTerm, ModularForm.coe_mcast, ModularForm.coe_mul,
      FunLike.coe_sub, FunLike.coe_smul, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
  have hq : HasQ5Approx (evalImag F) 0 0 0 0 0 := by
    have h := (((hE4_q5.const_mul (-(1 / 144 : ℂ))).add serreDeriv2_g1Form_q5).sub
      hg1Sq_q5).add (huvT_q5.const_mul (1 / 4 : ℂ))
    norm_num at h
    refine h.congr_eventually ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    simp only [evalImag_pos _ hy, F, FunLike.coe_add, FunLike.coe_sub,
      FunLike.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have ⟨c0, c1, c2, c3, c4⟩ := hq.qExpansion_coeffs
  have hF0 : F = 0 := sturm_bound_G06 (k := 4) F fun j hj ↦ by
    interval_cases j <;> assumption
  have hτ := congrFun (congrArg DFunLike.coe hF0) τ
  have hmul : ∀ {k₁ k₂ : ℤ} (f : ModularForm G06 k₁) (g : ModularForm G06 k₂) (z : ℍ),
      (f.mul g) z = f z * g z := fun _ _ _ ↦ rfl
  have hτ' : -(1 / 144 : ℂ) * E (k := 4) (by norm_num) τ + serreDerivative 2 g1Form τ -
      (g1Form τ * g1Form τ) + (1 / 4 : ℂ) * (uvForm τ * (uvForm τ - 10 * H2Form τ)) = 0 := by
    simpa [F, E4G06_apply, serreDeriv2Form_apply, g1Sq, uvTerm, ModularForm.coe_mcast,
      hmul, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] using hτ
  linear_combination hτ'

end LevelSixForms

/-! ### Section 5: Real-axis Fricke involution, integrability, positivity, and ODE identification -/

section RealAxisAndODE

open Matrix.SpecialLinearGroup ModularForm EisensteinSeries Derivative Complex
open MeasureTheory Set
open UpperHalfPlane hiding I I_re I_im
open scoped Real Manifold

/-- Real infinite product `∏' n, (1 - qReal y ^ (d * (n + 1)))`. -/
noncomputable def etaProdR (d : ℕ) (y : ℝ) : ℝ :=
  ∏' n : ℕ, (1 - qReal y ^ (d * (n + 1)))

lemma qReal_lt_one {y : ℝ} (hy : 0 < y) : qReal y < 1 := by
  rw [qReal, Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos]

lemma multipliable_etaProdR {d : ℕ} (hd : 1 ≤ d) {y : ℝ} (hy : 0 < y) :
    Multipliable (fun n : ℕ ↦ 1 - qReal y ^ (d * (n + 1))) := by
  have hqd_nn : 0 ≤ qReal y ^ d := pow_nonneg (qReal_pos y).le d
  have hqd_lt : qReal y ^ d < 1 := pow_lt_one₀ (qReal_pos y).le (qReal_lt_one hy) (by omega)
  have hsum : Summable (fun n : ℕ ↦ -(qReal y ^ (d * (n + 1)))) := by
    have hg := ((summable_nat_add_iff 1).mpr
      (summable_geometric_of_lt_one hqd_nn hqd_lt)).neg
    exact hg.congr fun n ↦ by rw [← pow_mul]
  have h := Real.multipliable_one_add_of_summable hsum
  exact h.congr fun n ↦ by ring

lemma etaProd_eq_ofReal {d : ℕ} (hd : 1 ≤ d) {y : ℝ} (hy : 0 < y) :
    etaProd d y = (etaProdR d y : ℂ) := by
  have hmult := multipliable_etaProdR hd hy
  have hmap : HasProd (fun n : ℕ ↦ ((1 - qReal y ^ (d * (n + 1)) : ℝ) : ℂ)) (etaProdR d y : ℂ) :=
    hmult.hasProd.map Complex.ofRealHom Complex.continuous_ofReal
  have hfun : (fun n : ℕ ↦ ((1 - qReal y ^ (d * (n + 1)) : ℝ) : ℂ)) =
      fun n ↦ 1 - qC y ^ (d * (n + 1)) := by
    ext n; simp [qC]
  rw [hfun] at hmap
  exact hmap.tprod_eq

lemma eta_iyH_eq_ofReal {y : ℝ} (hy : 0 < y) :
    ModularForm.eta ((y : ℂ) * I) = (etaImag y : ℂ) := by
  have h1 : ModularForm.eta ((y : ℂ) * I) =
      (Real.exp (-2 * π * (1 : ℝ) * y / 24) : ℂ) * etaProd 1 y := by
    simpa [iyH] using eta_smul_iyH 1 hy
  rw [h1, etaProd_eq_ofReal (by decide) hy, ← Complex.ofReal_mul]
  have hre : etaImag y = Real.exp (-2 * π * (1 : ℝ) * y / 24) * etaProdR 1 y := by
    unfold etaImag
    rw [h1, etaProd_eq_ofReal (by decide) hy, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre]

lemma etaProdR_nonneg {d : ℕ} (hd : 1 ≤ d) {y : ℝ} (hy : 0 < y) : 0 ≤ etaProdR d y := by
  have hhas := (multipliable_etaProdR hd hy).hasProd
  have hrange : Tendsto Finset.range atTop atTop :=
    Filter.tendsto_atTop.mpr fun s ↦ Filter.eventually_atTop.mpr ⟨s.sup id + 1,
      fun m hm x hx ↦
        Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hx) (by omega))⟩
  have hlim := hhas.comp hrange
  refine ge_of_tendsto hlim (Eventually.of_forall fun m ↦ Finset.prod_nonneg fun n _ ↦ ?_)
  have hlt : qReal y ^ (d * (n + 1)) < 1 :=
    pow_lt_one₀ (qReal_pos y).le (qReal_lt_one hy) (by positivity)
  linarith

lemma etaImag_pos {y : ℝ} (hy : 0 < y) : 0 < etaImag y := by
  have h1 : ModularForm.eta ((y : ℂ) * I) =
      ((Real.exp (-2 * π * (1 : ℝ) * y / 24) * etaProdR 1 y : ℝ) : ℂ) := by
    have := eta_smul_iyH 1 hy
    simp only [Nat.cast_one, one_mul, iyH] at this
    rw [this, etaProd_eq_ofReal (by decide) hy, ← Complex.ofReal_mul]
  have hnn : 0 ≤ etaImag y := by
    unfold etaImag
    rw [h1, Complex.ofReal_re]
    exact mul_nonneg (Real.exp_pos _).le (etaProdR_nonneg (by decide) hy)
  have hne : etaImag y ≠ 0 := by
    intro h0
    have h := ModularForm.eta_ne_zero (iyH y hy).2
    simp only [iyH] at h
    rw [eta_iyH_eq_ofReal hy, h0, Complex.ofReal_zero] at h
    exact h rfl
  exact lt_of_le_of_ne hnn hne.symm

lemma csqrt_ofReal_of_pos {y : ℝ} (hy : 0 < y) : Complex.sqrt (y : ℂ) = (Real.sqrt y : ℂ) := by
  rw [sqrt_eq_exp (ofReal_ne_zero.mpr hy.ne'), ← Complex.ofReal_log hy.le,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_exp,
    Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]
  congr 2; ring

/-- Real-axis Fricke transformation for Dedekind's `η`: `η(i/y) = √y · η(iy)`. -/
lemma etaImag_inv {y : ℝ} (hy : 0 < y) : etaImag (1 / y) = Real.sqrt y * etaImag y := by
  have hz : (y : ℂ) * I ∈ upperHalfPlaneSet := by
    change 0 < ((y : ℂ) * I).im
    simpa using hy
  have hS := ModularForm.eta_comp_eq_csqrt_I_inv hz
  simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at hS
  have harg : -1 / ((y : ℂ) * I) = (((1 / y : ℝ) : ℂ) * I) := by
    have hyc : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
    push_cast
    field_simp [hyc, I_ne_zero]
    rw [I_sq]
  have hsq : Complex.sqrt ((y : ℂ) * I) = Complex.sqrt I * (Real.sqrt y : ℂ) := by
    rw [mul_comm, sqrt_I_mul_of_re_pos (by simpa using hy), csqrt_ofReal_of_pos hy]
  rw [harg, hsq, eta_iyH_eq_ofReal (one_div_pos.mpr hy), eta_iyH_eq_ofReal hy] at hS
  have hsI := sqrt_I_ne_zero
  have heq : (etaImag (1 / y) : ℂ) = ((Real.sqrt y * etaImag y : ℝ) : ℂ) := by
    rw [hS, Complex.ofReal_mul]
    field_simp [hsI]
  exact Complex.ofReal_injective heq

/-- `E₂(iy)` is real for `y > 0`. -/
lemma E2_iyH_eq_ofReal {y : ℝ} (hy : 0 < y) : E2 (iyH y hy) = ((E2 (iyH y hy)).re : ℂ) := by
  have hq : Complex.exp (2 * π * I * (iyH y hy : ℍ)) = qC y := by
    simpa [Function.Periodic.qParam] using qParam_iyH hy
  have hE2 := E2_eq_tsum_cexp (z := iyH y hy)
  simp only [hq] at hE2
  have hsum_R : Summable (fun n : ℕ+ ↦
      (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) * qReal y ^ (n : ℕ)) := by
    have hs := (summable_nat_add_iff 1).mpr
      (EisensteinSeries.summable_sigma_mul_cexp_pow (k := 2) (by decide) (iyH y hy))
    have hnorm := hs.norm
    have hpnat : Summable (fun n : ℕ+ ↦
        ‖(ArithmeticFunction.sigma 1 (n : ℕ) : ℂ) * qC y ^ (n : ℕ)‖) := by
      have heq : (fun n : ℕ ↦ ‖(ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
          Complex.exp (2 * π * I * (iyH y hy : ℍ)) ^ (n + 1)‖) =
          fun n : ℕ ↦ ‖(ArithmeticFunction.sigma 1 (n + 1) : ℂ) * qC y ^ (n + 1)‖ := by
        ext n; rw [hq]
      rw [heq] at hnorm
      exact (Equiv.pnatEquivNat.symm.summable_iff).mp hnorm
    refine hpnat.congr fun n ↦ ?_
    rw [norm_mul, Complex.norm_natCast, norm_pow,
      show ‖qC y‖ = qReal y by simp [qC, Real.norm_of_nonneg (qReal_pos y).le]]
  have hmap : HasSum (fun n : ℕ+ ↦
      (((ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) * qReal y ^ (n : ℕ) : ℝ) : ℂ))
      ((∑' n : ℕ+, (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) * qReal y ^ (n : ℕ) : ℝ) : ℂ) :=
    hsum_R.hasSum.map Complex.ofRealHom Complex.continuous_ofReal
  have hts : (∑' n : ℕ+, (ArithmeticFunction.sigma 1 (n : ℕ) : ℂ) * qC y ^ (n : ℕ)) =
      ((∑' n : ℕ+, (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) * qReal y ^ (n : ℕ) : ℝ) : ℂ) := by
    have hfun : (fun n : ℕ+ ↦
        (((ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) * qReal y ^ (n : ℕ) : ℝ) : ℂ)) =
        fun n : ℕ+ ↦ (ArithmeticFunction.sigma 1 (n : ℕ) : ℂ) * qC y ^ (n : ℕ) := by
      ext n; simp [qC]
    rw [hfun] at hmap
    exact hmap.tsum_eq
  rw [hE2, hts]
  set S : ℝ := ∑' n : ℕ+, (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) * qReal y ^ (n : ℕ)
  rw [show (1 : ℂ) - 24 * (S : ℂ) = ((1 - 24 * S : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]

/-- Real value of `E₂(iy)` for `y > 0`. -/
noncomputable def E2R (y : ℝ) : ℝ :=
  if h : 0 < y then (E2 (iyH y h)).re else 0

lemma E2R_pos {y : ℝ} (hy : 0 < y) : (E2R y : ℂ) = E2 (iyH y hy) := by
  simp only [E2R, dif_pos hy]
  exact (E2_iyH_eq_ofReal hy).symm

/-- Chain-rule derivative of a holomorphic function `f : ℍ → ℂ` restricted to the positive
imaginary axis. -/
lemma hasDerivAt_comp_iyH {f : ℍ → ℂ} (hf : MDiff f) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (evalImag f) (-(2 * π : ℂ) * normalizedDerivOfComplex f (iyH y hy)) y := by
  have hd_f : HasDerivAt (f ∘ ofComplex) (deriv (f ∘ ofComplex) ((y : ℂ) * I)) ((y : ℂ) * I) := by
    have hmem : (y : ℂ) * I ∈ upperHalfPlaneSet := by
      change 0 < ((y : ℂ) * I).im; simpa using hy
    exact (UpperHalfPlane.mdifferentiable_iff.mp hf |>.differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds hmem)).hasDerivAt
  have hd_line : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * I) I y := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
    simpa using h1.mul_const I
  have hd_comp : HasDerivAt (fun s : ℝ ↦ (f ∘ ofComplex) ((s : ℂ) * I))
      (deriv (f ∘ ofComplex) ((y : ℂ) * I) * I) y :=
    hd_f.comp y hd_line
  have heq : evalImag f =ᶠ[nhds y] (fun s : ℝ ↦ (f ∘ ofComplex) ((s : ℂ) * I)) := by
    filter_upwards [Ioi_mem_nhds hy] with s hs
    have hsim : 0 < ((s : ℂ) * I).im := by simpa using hs
    simp only [evalImag_pos f hs, Function.comp_apply, ofComplex_apply_of_im_pos hsim, iyH]
  have hd_eval := hd_comp.congr_of_eventuallyEq heq
  refine hd_eval.congr_deriv ?_
  unfold normalizedDerivOfComplex
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  change deriv (f ∘ ofComplex) ↑(iyH y hy) * I =
    -(2 * (π : ℂ)) * ((2 * (π : ℂ) * I)⁻¹ * deriv (f ∘ ofComplex) ↑(iyH y hy))
  field_simp [hpi, I_ne_zero]
  rw [I_sq]; ring

lemma hasDerivAt_re_comp_iyH {f : ℍ → ℂ} (hf : MDiff f)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun s : ℝ ↦ (evalImag f s).re)
      (-(2 * π) * (normalizedDerivOfComplex f (iyH y hy)).re) y := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_comp_iyH hf hy)
  refine h.congr_deriv ?_
  change (-(2 * (π : ℂ)) * normalizedDerivOfComplex f (iyH y hy)).re = _
  rw [neg_mul, neg_re]
  have h2pi : (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) := by push_cast; rfl
  rw [h2pi, Complex.re_ofReal_mul]
  ring

lemma hasDerivAt_E2R {y : ℝ} (hy : 0 < y) :
    HasDerivAt E2R (-(2 * π) * (normalizedDerivOfComplex E2 (iyH y hy)).re) y := by
  have heq : E2R =ᶠ[nhds y] fun u ↦ (evalImag E2 u).re := by
    filter_upwards [Ioi_mem_nhds hy] with u hu
    have hu0 : 0 < u := hu
    simp [E2R, dif_pos hu0, evalImag_pos E2 hu0]
  exact (hasDerivAt_re_comp_iyH E2_mdifferentiable hy).congr_of_eventuallyEq heq

/-- Derivative of `etaImag` on `(0, ∞)`: `η'(iy) = -(π/12) E₂(iy) η(iy)`. -/
lemma hasDerivAt_etaImag {y : ℝ} (hy : 0 < y) :
    HasDerivAt etaImag (-(π / 12) * E2R y * etaImag y) y := by
  have hz : (y : ℂ) * I ∈ upperHalfPlaneSet := by
    change 0 < ((y : ℂ) * I).im; simpa using hy
  have hd_eta : HasDerivAt ModularForm.eta (deriv ModularForm.eta ((y : ℂ) * I)) ((y : ℂ) * I) :=
    (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).hasDerivAt
  have hd_line : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * I) I y := by
    simpa using Complex.ofRealCLM.hasDerivAt.mul_const I
  have hd_re := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hd_eta.comp y hd_line)
  refine hd_re.congr_deriv ?_
  have hld := ModularForm.logDeriv_eta_eq_E2 (iyH y hy)
  simp only [logDeriv_apply, iyH] at hld
  have hne : ModularForm.eta ((y : ℂ) * I) ≠ 0 := ModularForm.eta_ne_zero hz
  have hd_val : deriv ModularForm.eta ((y : ℂ) * I) =
      (π * I / 12) * E2 (iyH y hy) * ModularForm.eta ((y : ℂ) * I) :=
    (div_eq_iff hne).mp hld
  rw [Complex.reCLM_apply, hd_val, ← E2R_pos hy, eta_iyH_eq_ofReal hy]
  have hrew : ((π : ℂ) * I / 12) * (E2R y : ℂ) * (etaImag y : ℂ) * I =
      ((-(π / 12) * E2R y * etaImag y : ℝ) : ℂ) := by
    have : ((π : ℂ) * I / 12) * (E2R y : ℂ) * (etaImag y : ℂ) * I =
        ((π : ℂ) / 12) * (E2R y : ℂ) * (etaImag y : ℂ) * I ^ 2 := by ring
    rw [this, I_sq]; push_cast; ring
  rw [hrew, Complex.ofReal_re]

lemma hasDerivAt_etaImag_mul (d : ℕ) (hd : 0 < d) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun s : ℝ ↦ etaImag ((d : ℝ) * s))
      (-(π * (d : ℝ) / 12) * E2R ((d : ℝ) * y) * etaImag ((d : ℝ) * y)) y := by
  have hdy : 0 < (d : ℝ) * y := mul_pos (Nat.cast_pos.mpr hd) hy
  have h1 := (hasDerivAt_etaImag hdy).comp y ((hasDerivAt_id y).const_mul (d : ℝ))
  refine h1.congr_deriv ?_
  ring

/-! #### Real-axis definitions `uR, vR, HR, rR, tR, FR` and their algebraic/Fricke laws -/

noncomputable def uR (y : ℝ) : ℝ :=
  etaImag y ^ 6 * etaImag (6 * y) / (etaImag (2 * y) ^ 3 * etaImag (3 * y) ^ 2)

noncomputable def vR (y : ℝ) : ℝ :=
  etaImag y * etaImag (6 * y) ^ 6 / (etaImag (2 * y) ^ 2 * etaImag (3 * y) ^ 3)

noncomputable def HR (y : ℝ) : ℝ :=
  Real.sqrt (etaImag (2 * y) ^ 7 * etaImag (3 * y) ^ 7 / (etaImag y ^ 5 * etaImag (6 * y) ^ 5))

noncomputable def rR (y : ℝ) : ℝ := vR y / uR y

noncomputable def tR (y : ℝ) : ℝ := uR y * vR y / HR y ^ 2

noncomputable def FR (y : ℝ) : ℝ := uR y * vR y * HR y

lemma uR_pos {y : ℝ} (hy : 0 < y) : 0 < uR y := by
  unfold uR
  have h1 := etaImag_pos hy
  have h2 := etaImag_pos (by linarith : 0 < 2 * y)
  have h3 := etaImag_pos (by linarith : 0 < 3 * y)
  have h6 := etaImag_pos (by linarith : 0 < 6 * y)
  positivity

lemma vR_pos {y : ℝ} (hy : 0 < y) : 0 < vR y := by
  unfold vR
  have h1 := etaImag_pos hy
  have h2 := etaImag_pos (by linarith : 0 < 2 * y)
  have h3 := etaImag_pos (by linarith : 0 < 3 * y)
  have h6 := etaImag_pos (by linarith : 0 < 6 * y)
  positivity

lemma HR_pos {y : ℝ} (hy : 0 < y) : 0 < HR y := by
  unfold HR
  have h1 := etaImag_pos hy
  have h2 := etaImag_pos (by linarith : 0 < 2 * y)
  have h3 := etaImag_pos (by linarith : 0 < 3 * y)
  have h6 := etaImag_pos (by linarith : 0 < 6 * y)
  exact Real.sqrt_pos.mpr (by positivity)

lemma HR_sq {y : ℝ} (hy : 0 < y) :
    HR y ^ 2 = etaImag (2 * y) ^ 7 * etaImag (3 * y) ^ 7 /
      (etaImag y ^ 5 * etaImag (6 * y) ^ 5) := by
  unfold HR
  have h1 := etaImag_pos hy
  have h2 := etaImag_pos (by linarith : 0 < 2 * y)
  have h3 := etaImag_pos (by linarith : 0 < 3 * y)
  have h6 := etaImag_pos (by linarith : 0 < 6 * y)
  exact Real.sq_sqrt (by positivity)

lemma rR_pos {y : ℝ} (hy : 0 < y) : 0 < rR y := div_pos (vR_pos hy) (uR_pos hy)

lemma tR_pos {y : ℝ} (hy : 0 < y) : 0 < tR y :=
  div_pos (mul_pos (uR_pos hy) (vR_pos hy)) (pow_pos (HR_pos hy) 2)

lemma FR_pos {y : ℝ} (hy : 0 < y) : 0 < FR y :=
  mul_pos (mul_pos (uR_pos hy) (vR_pos hy)) (HR_pos hy)

lemma periodKernel_eq {y : ℝ} (hy : 0 < y) : periodKernel y = 4 * π ^ 2 * y * FR y := by
  unfold periodKernel FR uR vR HR
  have h1 := etaImag_pos hy
  have h2 := etaImag_pos (by linarith : 0 < 2 * y)
  have h3 := etaImag_pos (by linarith : 0 < 3 * y)
  have h6 := etaImag_pos (by linarith : 0 < 6 * y)
  congr 1
  have hnn : 0 ≤ (etaImag y ^ 6 * etaImag (6 * y) / (etaImag (2 * y) ^ 3 * etaImag (3 * y) ^ 2)) *
      (etaImag y * etaImag (6 * y) ^ 6 / (etaImag (2 * y) ^ 2 * etaImag (3 * y) ^ 3)) := by
    positivity
  rw [← Real.sqrt_sq hnn, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  field_simp [h1.ne', h2.ne', h3.ne', h6.ne']

lemma u2Form_iyH {y : ℝ} (hy : 0 < y) : u2Form (iyH y hy) = ((uR y ^ 2 : ℝ) : ℂ) := by
  rw [u2Form_apply]
  unfold etaQuotFun uR
  have h1 := eta_iyH_eq_ofReal hy
  have h2 : ModularForm.eta (2 * (iyH y hy : ℍ)) = (etaImag (2 * y) : ℂ) := by
    have := eta_iyH_eq_ofReal (by linarith : 0 < 2 * y)
    simpa [iyH, mul_assoc] using this
  have h3 : ModularForm.eta (3 * (iyH y hy : ℍ)) = (etaImag (3 * y) : ℂ) := by
    have := eta_iyH_eq_ofReal (by linarith : 0 < 3 * y)
    simpa [iyH, mul_assoc] using this
  have h6 : ModularForm.eta (6 * (iyH y hy : ℍ)) = (etaImag (6 * y) : ℂ) := by
    have := eta_iyH_eq_ofReal (by linarith : 0 < 6 * y)
    simpa [iyH, mul_assoc] using this
  have he1 : (etaImag y : ℂ) ≠ 0 := ofReal_ne_zero.mpr (etaImag_pos hy).ne'
  have he2 : (etaImag (2 * y) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (etaImag_pos (by linarith)).ne'
  have he3 : (etaImag (3 * y) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (etaImag_pos (by linarith)).ne'
  have he6 : (etaImag (6 * y) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (etaImag_pos (by linarith)).ne'
  simp only [iyH] at h1 h2 h3 h6 ⊢
  rw [h1, h2, h3, h6]
  simp only [zpow_neg, zpow_ofNat]
  push_cast
  field_simp [he2, he3]

lemma uvForm_iyH {y : ℝ} (hy : 0 < y) : uvForm (iyH y hy) = ((uR y * vR y : ℝ) : ℂ) := by
  rw [uvForm_apply]
  unfold etaQuotFun uR vR
  have h1 := eta_iyH_eq_ofReal hy
  have h2 : ModularForm.eta (2 * (iyH y hy : ℍ)) = (etaImag (2 * y) : ℂ) := by
    simpa [iyH, mul_assoc] using eta_iyH_eq_ofReal (by linarith : 0 < 2 * y)
  have h3 : ModularForm.eta (3 * (iyH y hy : ℍ)) = (etaImag (3 * y) : ℂ) := by
    simpa [iyH, mul_assoc] using eta_iyH_eq_ofReal (by linarith : 0 < 3 * y)
  have h6 : ModularForm.eta (6 * (iyH y hy : ℍ)) = (etaImag (6 * y) : ℂ) := by
    simpa [iyH, mul_assoc] using eta_iyH_eq_ofReal (by linarith : 0 < 6 * y)
  have he2 : (etaImag (2 * y) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (etaImag_pos (by linarith)).ne'
  have he3 : (etaImag (3 * y) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (etaImag_pos (by linarith)).ne'
  simp only [iyH] at h1 h2 h3 h6 ⊢
  rw [h1, h2, h3, h6]
  simp only [zpow_neg, zpow_ofNat]
  push_cast
  field_simp [he2, he3]

lemma v2Form_iyH {y : ℝ} (hy : 0 < y) : v2Form (iyH y hy) = ((vR y ^ 2 : ℝ) : ℂ) := by
  rw [v2Form_apply]
  unfold etaQuotFun vR
  have h1 := eta_iyH_eq_ofReal hy
  have h2 : ModularForm.eta (2 * (iyH y hy : ℍ)) = (etaImag (2 * y) : ℂ) := by
    simpa [iyH, mul_assoc] using eta_iyH_eq_ofReal (by linarith : 0 < 2 * y)
  have h3 : ModularForm.eta (3 * (iyH y hy : ℍ)) = (etaImag (3 * y) : ℂ) := by
    simpa [iyH, mul_assoc] using eta_iyH_eq_ofReal (by linarith : 0 < 3 * y)
  have h6 : ModularForm.eta (6 * (iyH y hy : ℍ)) = (etaImag (6 * y) : ℂ) := by
    simpa [iyH, mul_assoc] using eta_iyH_eq_ofReal (by linarith : 0 < 6 * y)
  have he2 : (etaImag (2 * y) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (etaImag_pos (by linarith)).ne'
  have he3 : (etaImag (3 * y) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (etaImag_pos (by linarith)).ne'
  simp only [iyH] at h1 h2 h3 h6 ⊢
  rw [h1, h2, h3, h6]
  simp only [zpow_neg, zpow_ofNat]
  push_cast
  field_simp [he2, he3]

lemma H2Form_iyH {y : ℝ} (hy : 0 < y) : H2Form (iyH y hy) = ((HR y ^ 2 : ℝ) : ℂ) := by
  rw [H2Form_apply, HR_sq hy]
  unfold etaQuotFun
  have h1 := eta_iyH_eq_ofReal hy
  have h2 : ModularForm.eta (2 * (iyH y hy : ℍ)) = (etaImag (2 * y) : ℂ) := by
    simpa [iyH, mul_assoc] using eta_iyH_eq_ofReal (by linarith : 0 < 2 * y)
  have h3 : ModularForm.eta (3 * (iyH y hy : ℍ)) = (etaImag (3 * y) : ℂ) := by
    simpa [iyH, mul_assoc] using eta_iyH_eq_ofReal (by linarith : 0 < 3 * y)
  have h6 : ModularForm.eta (6 * (iyH y hy : ℍ)) = (etaImag (6 * y) : ℂ) := by
    simpa [iyH, mul_assoc] using eta_iyH_eq_ofReal (by linarith : 0 < 6 * y)
  have he1 : (etaImag y : ℂ) ≠ 0 := ofReal_ne_zero.mpr (etaImag_pos hy).ne'
  have he6 : (etaImag (6 * y) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (etaImag_pos (by linarith)).ne'
  simp only [iyH] at h1 h2 h3 h6 ⊢
  rw [h1, h2, h3, h6]
  simp only [zpow_neg, zpow_ofNat]
  push_cast
  field_simp [he1, he6]

/-- Real-axis Identity 1: `H(y)² = u(y)² + 17 u(y) v(y) + 72 v(y)²`. -/
lemma HR_sq_eq {y : ℝ} (hy : 0 < y) :
    HR y ^ 2 = uR y ^ 2 + 17 * (uR y * vR y) + 72 * vR y ^ 2 := by
  have h := H2_eq (iyH y hy)
  rw [H2Form_iyH hy, u2Form_iyH hy, uvForm_iyH hy, v2Form_iyH hy] at h
  exact Complex.ofReal_injective (by simpa using h)

lemma tR_eq_rR {y : ℝ} (hy : 0 < y) :
    tR y = rR y / (1 + 17 * rR y + 72 * rR y ^ 2) := by
  unfold tR rR
  rw [HR_sq_eq hy]
  have hu : uR y ≠ 0 := (uR_pos hy).ne'
  field_simp [hu]

lemma one_sub_34t_add_tsq_eq {y : ℝ} (hy : 0 < y) :
    1 - 34 * tR y + tR y ^ 2 = ((uR y ^ 2 - 72 * vR y ^ 2) / HR y ^ 2) ^ 2 := by
  unfold tR
  have hH : HR y ≠ 0 := (HR_pos hy).ne'
  have hH2 := HR_sq_eq hy
  field_simp [hH]
  linear_combination (HR y ^ 2 + uR y ^ 2 - 17 * uR y * vR y + 72 * vR y ^ 2) * hH2

/-- Fricke involution laws for `uR, vR, HR, tR, FR` under `y ↦ 1 / (6 * y)`. -/
lemma uR_fricke {y : ℝ} (hy : 0 < y) : uR (1 / (6 * y)) = 12 * Real.sqrt 3 * y * vR y := by
  unfold uR vR
  have h1 : etaImag (1 / (6 * y)) = Real.sqrt (6 * y) * etaImag (6 * y) :=
    etaImag_inv (by positivity)
  have h2 : etaImag (2 * (1 / (6 * y))) = Real.sqrt (3 * y) * etaImag (3 * y) := by
    rw [show 2 * (1 / (6 * y)) = 1 / (3 * y) by field_simp [hy.ne']; ring]
    exact etaImag_inv (by positivity)
  have h3 : etaImag (3 * (1 / (6 * y))) = Real.sqrt (2 * y) * etaImag (2 * y) := by
    rw [show 3 * (1 / (6 * y)) = 1 / (2 * y) by field_simp [hy.ne']; ring]
    exact etaImag_inv (by positivity)
  have h6 : etaImag (6 * (1 / (6 * y))) = Real.sqrt y * etaImag y := by
    rw [show 6 * (1 / (6 * y)) = 1 / y by field_simp [hy.ne']]
    exact etaImag_inv hy
  rw [h1, h2, h3, h6, mul_pow, mul_pow, mul_pow]
  have hs6 : Real.sqrt (6 * y) ^ 6 = 216 * y ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, Real.sq_sqrt (by positivity)]; ring
  have hs2 : Real.sqrt (2 * y) ^ 2 = 2 * y := Real.sq_sqrt (by positivity)
  have hs3 : Real.sqrt (3 * y) ^ 3 = 3 * y * Real.sqrt 3 * Real.sqrt y := by
    rw [pow_succ, Real.sq_sqrt (by positivity), Real.sqrt_mul (by norm_num)]; ring
  rw [hs6, hs2, hs3]
  have he2 := (etaImag_pos (by linarith : 0 < 2 * y)).ne'
  have he3 := (etaImag_pos (by linarith : 0 < 3 * y)).ne'
  have hs3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsyne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  field_simp [he2, he3, hs3ne, hsyne, hy.ne']
  rw [show Real.sqrt 3 ^ 2 = 3 by exact Real.sq_sqrt (by norm_num)]
  ring

lemma vR_fricke {y : ℝ} (hy : 0 < y) :
    vR (1 / (6 * y)) = (1 / (2 * Real.sqrt 3)) * y * uR y := by
  have hy' : 0 < 1 / (6 * y) := by positivity
  have h := uR_fricke hy'
  rw [show 1 / (6 * (1 / (6 * y))) = y by field_simp [hy.ne']] at h
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hs3, hy.ne'] at h ⊢
  linarith

lemma HR_fricke {y : ℝ} (hy : 0 < y) : HR (1 / (6 * y)) = Real.sqrt 6 * y * HR y := by
  have hsq : HR (1 / (6 * y)) ^ 2 = (Real.sqrt 6 * y * HR y) ^ 2 := by
    rw [HR_sq_eq (by positivity), uR_fricke hy, vR_fricke hy]
    have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hs3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs6sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hu2 : (12 * Real.sqrt 3 * y * vR y) ^ 2 = 432 * y ^ 2 * vR y ^ 2 := by
      linear_combination (144 * y ^ 2 * vR y ^ 2) * hs3sq
    have huv : 12 * Real.sqrt 3 * y * vR y * (1 / (2 * Real.sqrt 3) * y * uR y) =
        6 * y ^ 2 * (uR y * vR y) := by
      field_simp [hs3]; ring
    have hv2 : (1 / (2 * Real.sqrt 3) * y * uR y) ^ 2 = y ^ 2 * uR y ^ 2 / 12 := by
      rw [mul_pow, mul_pow, one_div, inv_pow, mul_pow, hs3sq]; ring
    have hR : (Real.sqrt 6 * y * HR y) ^ 2 =
        6 * y ^ 2 * (uR y ^ 2 + 17 * (uR y * vR y) + 72 * vR y ^ 2) := by
      rw [mul_pow, mul_pow, HR_sq_eq hy]
      linear_combination (y ^ 2 * (uR y ^ 2 + 17 * (uR y * vR y) + 72 * vR y ^ 2)) * hs6sq
    rw [hu2, huv, hv2, hR]
    ring
  have hpos1 := HR_pos (by positivity : 0 < 1 / (6 * y))
  have hpos2 : 0 < Real.sqrt 6 * y * HR y := mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hy)
    (HR_pos hy)
  exact (sq_eq_sq₀ hpos1.le hpos2.le).mp hsq

lemma tR_fricke {y : ℝ} (hy : 0 < y) : tR (1 / (6 * y)) = tR y := by
  unfold tR
  rw [uR_fricke hy, vR_fricke hy, HR_fricke hy]
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hH : HR y ≠ 0 := (HR_pos hy).ne'
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  field_simp [hs3, hH, hy.ne']
  ring

lemma FR_fricke {y : ℝ} (hy : 0 < y) : FR (1 / (6 * y)) = 6 * Real.sqrt 6 * y ^ 3 * FR y := by
  unfold FR
  rw [uR_fricke hy, vR_fricke hy, HR_fricke hy]
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hs3]
  ring

/-- The Fricke fixed point `y₀ = 1 / √6`. -/
noncomputable def y0 : ℝ := 1 / Real.sqrt 6

lemma y0_pos : 0 < y0 := one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))

lemma inv_six_y0 : 1 / (6 * y0) = y0 := by
  unfold y0
  have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hs6]
  exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)

lemma rR_y0 : rR y0 = 1 / (6 * Real.sqrt 2) := by
  have h := uR_fricke y0_pos
  rw [inv_six_y0] at h
  unfold rR
  have hu : uR y0 ≠ 0 := (uR_pos y0_pos).ne'
  have hv : vR y0 ≠ 0 := (vR_pos y0_pos).ne'
  have hratio : uR y0 = 6 * Real.sqrt 2 * vR y0 := by
    rw [h, y0]
    have hs6 : Real.sqrt 6 = Real.sqrt 3 * Real.sqrt 2 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [hs6]
    field_simp [hs3, hs2]
    rw [Real.sq_sqrt (by norm_num)]
    ring
  rw [hratio]
  field_simp [hv, (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']

lemma tR_y0 : tR y0 = tMax := by
  rw [tR_eq_rR y0_pos, rR_y0, tMax]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : 72 * (1 / (6 * Real.sqrt 2)) ^ 2 = 1 := by
    field_simp [hs2]; linear_combination -36 * hs2sq
  rw [hsq]
  have hden : (17 + 12 * Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  have hden2 : 1 + 17 * (1 / (6 * Real.sqrt 2)) + 1 =
      (17 + 12 * Real.sqrt 2) / (6 * Real.sqrt 2) := by
    field_simp [hs2]; ring
  rw [hden2, div_div_div_cancel_right₀ (by positivity : (6 : ℝ) * Real.sqrt 2 ≠ 0)]
  rw [div_eq_iff hden]
  linear_combination 144 * hs2sq

/-! #### Real-axis derivatives of `rR, tR, HR` and monotonicity of `tR` -/

noncomputable def P2R (y : ℝ) : ℝ := 2 * E2R (2 * y) - E2R y
noncomputable def P3R (y : ℝ) : ℝ := 3 * E2R (3 * y) - E2R y
noncomputable def P6R (y : ℝ) : ℝ := 6 * E2R (6 * y) - E2R y
noncomputable def g1R (y : ℝ) : ℝ := (1 / 48) * (7 * P2R y + 7 * P3R y - 5 * P6R y)

lemma P2Form_iyH {y : ℝ} (hy : 0 < y) : P2Form (iyH y hy) = (P2R y : ℂ) := by
  change (2 : ℂ) * E2 (smulH 2 (by decide) (iyH y hy)) - E2 (iyH y hy) = _
  have hpt : smulH 2 (by decide) (iyH y hy) = iyH (2 * y) (by linarith) := by
    ext; simp [smulH, iyH, mul_assoc]
  rw [hpt, ← E2R_pos (by linarith : 0 < 2 * y), ← E2R_pos hy]
  simp [P2R]

lemma P3Form_iyH {y : ℝ} (hy : 0 < y) : P3Form (iyH y hy) = (P3R y : ℂ) := by
  change (3 : ℂ) * E2 (smulH 3 (by decide) (iyH y hy)) - E2 (iyH y hy) = _
  have hpt : smulH 3 (by decide) (iyH y hy) = iyH (3 * y) (by linarith) := by
    ext; simp [smulH, iyH, mul_assoc]
  rw [hpt, ← E2R_pos (by linarith : 0 < 3 * y), ← E2R_pos hy]
  simp [P3R]

lemma P6Form_iyH {y : ℝ} (hy : 0 < y) : P6Form (iyH y hy) = (P6R y : ℂ) := by
  change (6 : ℂ) * E2 (smulH 6 (by decide) (iyH y hy)) - E2 (iyH y hy) = _
  have hpt : smulH 6 (by decide) (iyH y hy) = iyH (6 * y) (by linarith) := by
    ext; simp [smulH, iyH, mul_assoc]
  rw [hpt, ← E2R_pos (by linarith : 0 < 6 * y), ← E2R_pos hy]
  simp [P6R]

lemma g1Form_iyH {y : ℝ} (hy : 0 < y) : g1Form (iyH y hy) = (g1R y : ℂ) := by
  simp only [g1Form, FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_add, Pi.smul_apply,
    Pi.sub_apply, Pi.add_apply, smul_eq_mul, P2Form_iyH hy, P3Form_iyH hy, P6Form_iyH hy, g1R]
  push_cast; rfl

lemma hasDerivAt_g1R {y : ℝ} (hy : 0 < y) :
    HasDerivAt g1R (-(2 * π) * (normalizedDerivOfComplex g1Form (iyH y hy)).re) y := by
  have heq : g1R =ᶠ[nhds y] fun u ↦ (evalImag g1Form u).re := by
    filter_upwards [Ioi_mem_nhds hy] with u hu
    simp [evalImag_pos g1Form hu, g1Form_iyH hu]
  exact (hasDerivAt_re_comp_iyH g1Form.holo' hy).congr_of_eventuallyEq heq

lemma hasDerivAt_etaQuot_log {y : ℝ} (hy : 0 < y) (a1 a2 a3 a6 : ℤ) :
    HasDerivAt (fun s : ℝ ↦ etaImag s ^ a1 * etaImag (2 * s) ^ a2 *
        etaImag (3 * s) ^ a3 * etaImag (6 * s) ^ a6)
      (-(π / 12) * ((a1 : ℝ) * E2R y + 2 * a2 * E2R (2 * y) + 3 * a3 * E2R (3 * y) +
        6 * a6 * E2R (6 * y)) *
        (etaImag y ^ a1 * etaImag (2 * y) ^ a2 *
          etaImag (3 * y) ^ a3 * etaImag (6 * y) ^ a6)) y := by
  have hd_pow : ∀ (d : ℕ) (hd : 0 < d) (a : ℤ),
      HasDerivAt (fun s : ℝ ↦ etaImag ((d : ℝ) * s) ^ a)
        (-(π * (d : ℝ) / 12) * (a : ℝ) * E2R ((d : ℝ) * y) * etaImag ((d : ℝ) * y) ^ a) y := by
    intro d hd a
    have hdy : 0 < (d : ℝ) * y := mul_pos (Nat.cast_pos.mpr hd) hy
    have hη := etaImag_pos hdy
    have h1 := (hasDerivAt_zpow a _ (Or.inl hη.ne')).comp y (hasDerivAt_etaImag_mul d hd hy)
    refine h1.congr_deriv ?_
    have hz : etaImag ((d : ℝ) * y) ^ (a - 1) * etaImag ((d : ℝ) * y) =
        etaImag ((d : ℝ) * y) ^ a := by
      rw [← zpow_add_one₀ hη.ne', sub_add_cancel]
    calc (a : ℝ) * etaImag ((d : ℝ) * y) ^ (a - 1) *
            (-(π * (d : ℝ) / 12) * E2R ((d : ℝ) * y) * etaImag ((d : ℝ) * y))
        = -(π * (d : ℝ) / 12) * (a : ℝ) * E2R ((d : ℝ) * y) *
            (etaImag ((d : ℝ) * y) ^ (a - 1) * etaImag ((d : ℝ) * y)) := by ring
      _ = _ := by rw [hz]
  have h1 : HasDerivAt (fun s : ℝ ↦ etaImag s ^ a1)
      (-(π / 12) * (a1 : ℝ) * E2R y * etaImag y ^ a1) y := by
    simpa using hd_pow 1 (by decide) a1
  have h2 := hd_pow 2 (by decide) a2
  have h3 := hd_pow 3 (by decide) a3
  have h6 := hd_pow 6 (by decide) a6
  simp only [Nat.cast_ofNat] at h2 h3 h6
  have hall := ((h1.mul h2).mul h3).mul h6
  refine hall.congr_deriv ?_
  dsimp only [Pi.mul_apply]
  ring

lemma hasDerivAt_rR {y : ℝ} (hy : 0 < y) :
    HasDerivAt rR (-2 * π * rR y * HR y ^ 2) y := by
  have heq : rR =ᶠ[nhds y] fun s ↦ etaImag s ^ (-5 : ℤ) * etaImag (2 * s) ^ (1 : ℤ) *
      etaImag (3 * s) ^ (-1 : ℤ) * etaImag (6 * s) ^ (5 : ℤ) := by
    filter_upwards [Ioi_mem_nhds hy] with s hs
    have hs0 : 0 < s := hs
    unfold rR uR vR
    have h1 := (etaImag_pos hs0).ne'
    have h2 := (etaImag_pos (by linarith : 0 < 2 * s)).ne'
    have h3 := (etaImag_pos (by linarith : 0 < 3 * s)).ne'
    have h6 := (etaImag_pos (by linarith : 0 < 6 * s)).ne'
    simp only [zpow_neg, zpow_ofNat]
    field_simp [h1, h2, h3, h6]
  have hd := (hasDerivAt_etaQuot_log hy (-5) 1 (-1) 5).congr_of_eventuallyEq heq
  refine hd.congr_deriv ?_
  have hy_eq : rR y = etaImag y ^ (-5 : ℤ) * etaImag (2 * y) ^ (1 : ℤ) *
      etaImag (3 * y) ^ (-1 : ℤ) * etaImag (6 * y) ^ (5 : ℤ) := heq.self_of_nhds
  rw [← hy_eq]
  have hP := H2_eq_P_comb (iyH y hy)
  rw [P2Form_iyH hy, P3Form_iyH hy, P6Form_iyH hy, H2Form_iyH hy] at hP
  have hPR : (1 / 24 : ℝ) * (5 * P6R y + P2R y - P3R y) = HR y ^ 2 :=
    Complex.ofReal_injective (by simpa using hP)
  have hcomb : ((-5 : ℤ) : ℝ) * E2R y + 2 * (1 : ℤ) * E2R (2 * y) +
      3 * (-1 : ℤ) * E2R (3 * y) + 6 * (5 : ℤ) * E2R (6 * y) =
      24 * HR y ^ 2 := by
    unfold P2R P3R P6R at hPR
    push_cast; linarith
  rw [hcomb]
  ring

lemma hasDerivAt_tR {y : ℝ} (hy : 0 < y) :
    HasDerivAt tR (-2 * π * tR y * (uR y ^ 2 - 72 * vR y ^ 2)) y := by
  have heq : tR =ᶠ[nhds y] fun s ↦ etaImag s ^ (12 : ℤ) * etaImag (2 * s) ^ (-12 : ℤ) *
      etaImag (3 * s) ^ (-12 : ℤ) * etaImag (6 * s) ^ (12 : ℤ) := by
    filter_upwards [Ioi_mem_nhds hy] with s hs
    have hs0 : 0 < s := hs
    unfold tR uR vR
    rw [HR_sq hs0]
    have h1 := (etaImag_pos hs0).ne'
    have h2 := (etaImag_pos (by linarith : 0 < 2 * s)).ne'
    have h3 := (etaImag_pos (by linarith : 0 < 3 * s)).ne'
    have h6 := (etaImag_pos (by linarith : 0 < 6 * s)).ne'
    simp only [zpow_neg, zpow_ofNat]
    field_simp [h1, h2, h3, h6]
  have hd := (hasDerivAt_etaQuot_log hy 12 (-12) (-12) 12).congr_of_eventuallyEq heq
  refine hd.congr_deriv ?_
  have hy_eq : tR y = etaImag y ^ (12 : ℤ) * etaImag (2 * y) ^ (-12 : ℤ) *
      etaImag (3 * y) ^ (-12 : ℤ) * etaImag (6 * y) ^ (12 : ℤ) := heq.self_of_nhds
  rw [← hy_eq]
  have hDt := Dt_div_t_eq (iyH y hy)
  rw [P2Form_iyH hy, P3Form_iyH hy, P6Form_iyH hy, u2Form_iyH hy, v2Form_iyH hy] at hDt
  have hDtR : (1 / 2 : ℝ) * (P6R y - P2R y - P3R y) = uR y ^ 2 - 72 * vR y ^ 2 :=
    Complex.ofReal_injective (by simpa using hDt)
  have hcomb : ((12 : ℤ) : ℝ) * E2R y + 2 * (-12 : ℤ) * E2R (2 * y) +
      3 * (-12 : ℤ) * E2R (3 * y) + 6 * (12 : ℤ) * E2R (6 * y) =
      24 * (uR y ^ 2 - 72 * vR y ^ 2) := by
    unfold P2R P3R P6R at hDtR
    push_cast; linarith
  rw [hcomb]
  ring

lemma hasDerivAt_HR {y : ℝ} (hy : 0 < y) :
    HasDerivAt HR (-2 * π * HR y * (g1R y + (1 / 12) * E2R y)) y := by
  have heq : (fun s ↦ HR s ^ 2) =ᶠ[nhds y] fun s ↦
      etaImag s ^ (-5 : ℤ) * etaImag (2 * s) ^ (7 : ℤ) *
      etaImag (3 * s) ^ (7 : ℤ) * etaImag (6 * s) ^ (-5 : ℤ) := by
    filter_upwards [Ioi_mem_nhds hy] with s hs
    have hs0 : 0 < s := hs
    rw [HR_sq hs0]
    have h1 := (etaImag_pos hs0).ne'
    have h6 := (etaImag_pos (by linarith : 0 < 6 * s)).ne'
    simp only [zpow_neg, zpow_ofNat]
    field_simp [h1, h6]
  have hd_sq := (hasDerivAt_etaQuot_log hy (-5) 7 7 (-5)).congr_of_eventuallyEq heq
  have hHR_eq : HR =ᶠ[nhds y] fun s ↦ Real.sqrt (HR s ^ 2) := by
    filter_upwards [Ioi_mem_nhds hy] with s hs
    exact (Real.sqrt_sq (HR_pos hs).le).symm
  have hd_sqrt := (hd_sq.sqrt (pow_pos (HR_pos hy) 2).ne').congr_of_eventuallyEq hHR_eq
  refine hd_sqrt.congr_deriv ?_
  have hy_eq : HR y ^ 2 = etaImag y ^ (-5 : ℤ) * etaImag (2 * y) ^ (7 : ℤ) *
      etaImag (3 * y) ^ (7 : ℤ) * etaImag (6 * y) ^ (-5 : ℤ) := heq.self_of_nhds
  rw [← hy_eq, Real.sqrt_sq (HR_pos hy).le]
  have hcomb : ((-5 : ℤ) : ℝ) * E2R y + 2 * (7 : ℤ) * E2R (2 * y) +
      3 * (7 : ℤ) * E2R (3 * y) + 6 * (-5 : ℤ) * E2R (6 * y) =
      48 * (g1R y + (1 / 12) * E2R y) := by
    unfold g1R P2R P3R P6R
    push_cast; ring
  rw [hcomb]
  have hHne : HR y ≠ 0 := (HR_pos hy).ne'
  field_simp [hHne]
  ring

lemma rR_strictAntiOn : StrictAntiOn rR (Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun y hy ↦ (hasDerivAt_rR hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ by
      rw [interior_Ioi] at hy
      rw [(hasDerivAt_rR hy).deriv]
      have h1 : 0 < 2 * π * rR y * HR y ^ 2 :=
        mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) (rR_pos hy)) (pow_pos (HR_pos hy) 2)
      linarith)

lemma uR_sq_gt_72_vR_sq {y : ℝ} (hy : y0 < y) : 72 * vR y ^ 2 < uR y ^ 2 := by
  have hy0 : 0 < y := y0_pos.trans hy
  have hrlt : rR y < rR y0 := rR_strictAntiOn y0_pos hy0 hy
  rw [rR_y0] at hrlt
  have hr2 : rR y ^ 2 < (1 / (6 * Real.sqrt 2)) ^ 2 :=
    sq_lt_sq' (by linarith [rR_pos hy0]) hrlt
  have hval : (1 / (6 * Real.sqrt 2)) ^ 2 = 1 / 72 := by
    rw [one_div, inv_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [hval, rR, div_pow] at hr2
  have hu2 : 0 < uR y ^ 2 := pow_pos (uR_pos hy0) 2
  rw [div_lt_iff₀ hu2] at hr2
  linarith

lemma deriv_tR_neg {y : ℝ} (hy : y0 < y) : deriv tR y < 0 := by
  have hy0 : 0 < y := y0_pos.trans hy
  rw [(hasDerivAt_tR hy0).deriv]
  have h1 : 0 < 2 * π * tR y * (uR y ^ 2 - 72 * vR y ^ 2) :=
    mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) (tR_pos hy0))
      (sub_pos.mpr (uR_sq_gt_72_vR_sq hy))
  linarith

lemma tR_strictAntiOn : StrictAntiOn tR (Ici y0) :=
  strictAntiOn_of_deriv_neg (convex_Ici y0)
    (fun y hy ↦ (hasDerivAt_tR (y0_pos.trans_le hy)).continuousAt.continuousWithinAt)
    (fun y hy ↦ by rw [interior_Ici] at hy; exact deriv_tR_neg hy)

lemma H2R_tendsto_one : Tendsto (fun y ↦ HR y ^ 2) atTop (nhds 1) := by
  obtain ⟨C, hC⟩ := H2Form_q5
  have hq : Tendsto qC atTop (nhds 0) :=
    (Complex.continuous_ofReal.tendsto 0).comp qReal_tendsto_zero
  have hpoly : Tendsto (fun y ↦ (1 : ℂ) + 5 * qC y + 13 * qC y ^ 2 + 23 * qC y ^ 3 +
      29 * qC y ^ 4) atTop (nhds 1) := by
    simpa using ((((tendsto_const_nhds (x := (1 : ℂ)).add (hq.const_mul 5)).add
      ((hq.pow 2).const_mul 13)).add ((hq.pow 3).const_mul 23)).add
      ((hq.pow 4).const_mul 29))
  have herr : Tendsto (fun y ↦ evalImag H2Form y - ((1 : ℂ) + 5 * qC y + 13 * qC y ^ 2 +
      23 * qC y ^ 3 + 29 * qC y ^ 4)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' ?_ ((qReal_tendsto_zero.pow 5).const_mul C |>.trans_eq (by simp))
    filter_upwards [hC] with y hy; simpa using hy
  have hlimC : Tendsto (evalImag H2Form) atTop (nhds 1) := by simpa using herr.add hpoly
  have hlimR : Tendsto (fun y ↦ (evalImag H2Form y).re) atTop (nhds 1) := by
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto 1).comp hlimC
  refine hlimR.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  rw [evalImag_pos H2Form hy, H2Form_iyH hy, Complex.ofReal_re]

lemma tR_tendsto_zero : Tendsto tR atTop (nhds 0) := by
  have huv_lim : Tendsto (fun y ↦ uR y * vR y) atTop (nhds 0) := by
    obtain ⟨C, hC⟩ := uvForm_q5
    have hq : Tendsto qC atTop (nhds 0) :=
      (Complex.continuous_ofReal.tendsto 0).comp qReal_tendsto_zero
    have hpoly : Tendsto (fun y ↦ (0 : ℂ) + 1 * qC y + (-7) * qC y ^ 2 + 19 * qC y ^ 3 +
        (-23) * qC y ^ 4) atTop (nhds 0) := by
      simpa using ((((tendsto_const_nhds (x := (0 : ℂ)).add (hq.const_mul 1)).add
        ((hq.pow 2).const_mul (-7))).add ((hq.pow 3).const_mul 19)).add
        ((hq.pow 4).const_mul (-23)))
    have herr : Tendsto (fun y ↦ evalImag uvForm y - ((0 : ℂ) + 1 * qC y + (-7) * qC y ^ 2 +
        19 * qC y ^ 3 + (-23) * qC y ^ 4)) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero_norm' ?_ ((qReal_tendsto_zero.pow 5).const_mul C |>.trans_eq (by simp))
      filter_upwards [hC] with y hy; simpa using hy
    have hlimC : Tendsto (evalImag uvForm) atTop (nhds 0) := by simpa using herr.add hpoly
    have hlimR : Tendsto (fun y ↦ (evalImag uvForm y).re) atTop (nhds 0) := by
      simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp hlimC
    refine hlimR.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [evalImag_pos uvForm hy, uvForm_iyH hy, Complex.ofReal_re]
  have hdiv : Tendsto tR atTop (nhds (0 / 1)) :=
    huv_lim.div H2R_tendsto_one one_ne_zero
  rwa [zero_div] at hdiv

lemma HR_tendsto_one : Tendsto HR atTop (nhds 1) := by
  have hsq := (Real.continuous_sqrt.tendsto 1).comp H2R_tendsto_one
  rw [Real.sqrt_one] at hsq
  refine hsq.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  exact Real.sqrt_sq (HR_pos hy).le

/-! #### Integrability and positivity of `period` (Conjuncts 1 and 2) -/

lemma FR_continuousOn : ContinuousOn FR (Ioi 0) := by
  have hη_c : ContinuousOn etaImag (Ioi 0) := fun s hs ↦
    (hasDerivAt_etaImag hs).continuousAt.continuousWithinAt
  have hmul_maps : ∀ c : ℝ, 0 < c → MapsTo (fun s : ℝ ↦ c * s) (Ioi 0) (Ioi 0) :=
    fun c hc s hs ↦ mul_pos hc hs
  have hu_c : ContinuousOn uR (Ioi 0) := by
    unfold uR
    refine (((hη_c.pow 6).mul (hη_c.comp (continuous_const.mul continuous_id).continuousOn
      (hmul_maps 6 (by norm_num)))).div
      (((hη_c.comp (continuous_const.mul continuous_id).continuousOn
        (hmul_maps 2 (by norm_num))).pow 3).mul
      ((hη_c.comp (continuous_const.mul continuous_id).continuousOn
        (hmul_maps 3 (by norm_num))).pow 2)) fun s hs ↦ ?_)
    have hs0 : 0 < s := hs
    exact mul_ne_zero (pow_ne_zero 3 (etaImag_pos (by linarith)).ne')
      (pow_ne_zero 2 (etaImag_pos (by linarith)).ne')
  have hv_c : ContinuousOn vR (Ioi 0) := by
    unfold vR
    refine ((hη_c.mul ((hη_c.comp (continuous_const.mul continuous_id).continuousOn
      (hmul_maps 6 (by norm_num))).pow 6)).div
      (((hη_c.comp (continuous_const.mul continuous_id).continuousOn
        (hmul_maps 2 (by norm_num))).pow 2).mul
      ((hη_c.comp (continuous_const.mul continuous_id).continuousOn
        (hmul_maps 3 (by norm_num))).pow 3)) fun s hs ↦ ?_)
    have hs0 : 0 < s := hs
    exact mul_ne_zero (pow_ne_zero 2 (etaImag_pos (by linarith)).ne')
      (pow_ne_zero 3 (etaImag_pos (by linarith)).ne')
  have hH_c : ContinuousOn HR (Ioi 0) := fun s hs ↦
    (hasDerivAt_HR hs).continuousAt.continuousWithinAt
  exact (hu_c.mul hv_c).mul hH_c

lemma FR_isBigO_qReal : ∃ C : ℝ, 0 < C ∧ ∀ y ∈ Ici y0, FR y ≤ C * qReal y := by
  obtain ⟨C1, hC1⟩ := uvForm_q5
  obtain ⟨C2, hC2⟩ := H2Form_q5
  have htail : ∃ Y : ℝ, y0 ≤ Y ∧ ∃ K : ℝ, 0 < K ∧ ∀ y : ℝ, Y ≤ y → FR y ≤ K * qReal y := by
    have hev : ∀ᶠ y : ℝ in atTop,
        ‖evalImag uvForm y - ((0 : ℂ) + 1 * qC y + (-7) * qC y ^ 2 + 19 * qC y ^ 3 +
          (-23) * qC y ^ 4)‖ ≤ C1 * qReal y ^ 5 ∧
        ‖evalImag H2Form y - ((1 : ℂ) + 5 * qC y + 13 * qC y ^ 2 + 23 * qC y ^ 3 +
          29 * qC y ^ 4)‖ ≤ C2 * qReal y ^ 5 ∧
        qReal y ≤ 1 / 2 ∧ y0 ≤ y :=
      hC1.and (hC2.and (qReal_eventually_le_half.and (eventually_ge_atTop y0)))
    obtain ⟨Y, hY⟩ := eventually_atTop.mp hev
    refine ⟨max Y y0, le_max_right Y y0, (50 + max C1 0) * Real.sqrt (71 + max C2 0) + 1,
      by positivity, fun y hy ↦ ?_⟩
    obtain ⟨h1, h2, hq, hy0'⟩ := hY y ((le_max_left Y y0).trans hy)
    have hypos : 0 < y := y0_pos.trans_le hy0'
    have hq0 : 0 < qReal y := qReal_pos y
    have hq1 : qReal y ≤ 1 := hq.trans (by norm_num)
    have hqnorm : ‖qC y‖ = qReal y := by simp [qC, Real.norm_of_nonneg hq0.le]
    have huv_le : uR y * vR y ≤ (50 + max C1 0) * qReal y := by
      have hnorm : ‖evalImag uvForm y‖ = uR y * vR y := by
        rw [evalImag_pos uvForm hypos, uvForm_iyH hypos,
          Complex.norm_of_nonneg (mul_pos (uR_pos hypos) (vR_pos hypos)).le]
      rw [← hnorm]
      have htri := norm_le_norm_add_norm_sub' (evalImag uvForm y)
        ((0 : ℂ) + 1 * qC y + (-7) * qC y ^ 2 + 19 * qC y ^ 3 + (-23) * qC y ^ 4)
      have hq5 : qReal y ^ 5 ≤ qReal y := by
        simpa using pow_le_pow_of_le_one hq0.le hq1 (by decide : 1 ≤ 5)
      have hP : ‖(0 : ℂ) + 1 * qC y + (-7) * qC y ^ 2 + 19 * qC y ^ 3 + (-23) * qC y ^ 4‖ ≤
          50 * qReal y := by
        have hqp : ∀ k : ℕ, 1 ≤ k → ‖qC y ^ k‖ ≤ qReal y := fun k hk ↦ by
          rw [norm_pow, hqnorm]; simpa using pow_le_pow_of_le_one hq0.le hq1 hk
        calc ‖(0 : ℂ) + 1 * qC y + (-7) * qC y ^ 2 + 19 * qC y ^ 3 + (-23) * qC y ^ 4‖
            ≤ ‖(1 : ℂ) * qC y‖ + ‖(-7 : ℂ) * qC y ^ 2‖ + ‖(19 : ℂ) * qC y ^ 3‖ +
              ‖(-23 : ℂ) * qC y ^ 4‖ := by
              rw [zero_add]; grw [norm_add_le, norm_add_le, norm_add_le]
          _ = qReal y + 7 * ‖qC y ^ 2‖ + 19 * ‖qC y ^ 3‖ + 23 * ‖qC y ^ 4‖ := by
              rw [one_mul, hqnorm, norm_mul, norm_mul, norm_mul]
              norm_num
          _ ≤ 50 * qReal y := by linarith [hqp 2 (by decide), hqp 3 (by decide), hqp 4 (by decide)]
      have h1' : ‖evalImag uvForm y - _‖ ≤ max C1 0 * qReal y :=
        h1.trans ((mul_le_mul_of_nonneg_right (le_max_left C1 0) (by positivity)).trans
          (mul_le_mul_of_nonneg_left hq5 (le_max_right C1 0)))
      linarith
    have hH_le : HR y ≤ Real.sqrt (71 + max C2 0) := by
      have hH2_le : HR y ^ 2 ≤ 71 + max C2 0 := by
        have hnorm : ‖evalImag H2Form y‖ = HR y ^ 2 := by
          rw [evalImag_pos H2Form hypos, H2Form_iyH hypos,
            Complex.norm_of_nonneg (pow_nonneg (HR_pos hypos).le 2)]
        rw [← hnorm]
        have htri := norm_le_norm_add_norm_sub' (evalImag H2Form y)
          ((1 : ℂ) + 5 * qC y + 13 * qC y ^ 2 + 23 * qC y ^ 3 + 29 * qC y ^ 4)
        have hP : ‖(1 : ℂ) + 5 * qC y + 13 * qC y ^ 2 + 23 * qC y ^ 3 + 29 * qC y ^ 4‖ ≤ 71 := by
          have hqp : ∀ k : ℕ, ‖qC y‖ ^ k ≤ 1 := fun k ↦ by
            rw [hqnorm]; exact pow_le_one₀ hq0.le hq1
          calc ‖(1 : ℂ) + 5 * qC y + 13 * qC y ^ 2 + 23 * qC y ^ 3 + 29 * qC y ^ 4‖
              ≤ ‖(1 : ℂ)‖ + ‖(5 : ℂ) * qC y‖ + ‖(13 : ℂ) * qC y ^ 2‖ +
                ‖(23 : ℂ) * qC y ^ 3‖ + ‖(29 : ℂ) * qC y ^ 4‖ := by
                grw [norm_add_le, norm_add_le, norm_add_le, norm_add_le]
            _ ≤ 71 := by
                rw [norm_one, norm_mul, norm_mul, norm_mul, norm_mul, hqnorm]
                norm_num
                linarith [hq1, hqp 2, hqp 3, hqp 4]
        have h2' : ‖evalImag H2Form y - _‖ ≤ max C2 0 :=
          h2.trans ((mul_le_mul_of_nonneg_right (le_max_left C2 0) (by positivity)).trans
            (mul_le_of_le_one_right (le_max_right C2 0) (pow_le_one₀ hq0.le hq1)))
        linarith
      rw [← Real.sqrt_sq (HR_pos hypos).le]
      exact Real.sqrt_le_sqrt hH2_le
    unfold FR
    have hmul := mul_le_mul huv_le hH_le (HR_pos hypos).le (by positivity)
    calc uR y * vR y * HR y ≤ (50 + max C1 0) * qReal y * Real.sqrt (71 + max C2 0) := hmul
      _ ≤ ((50 + max C1 0) * Real.sqrt (71 + max C2 0) + 1) * qReal y := by
          nlinarith [hq0]
  obtain ⟨Y, hY0, K, hK, hKY⟩ := htail
  have hcont : ContinuousOn (fun y ↦ FR y / qReal y) (Icc y0 Y) := by
    refine (FR_continuousOn.mono fun s hs ↦ y0_pos.trans_le hs.1).div ?_
      (fun s _ ↦ (qReal_pos s).ne')
    unfold qReal; fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max K (max M 1), by positivity, fun y hy ↦ ?_⟩
  by_cases hle : Y ≤ y
  · exact (hKY y hle).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (qReal_pos y).le)
  · have hmem : y ∈ Icc y0 Y := ⟨hy, le_of_not_ge hle⟩
    have h1 := hM y hmem
    rw [Real.norm_of_nonneg (div_nonneg (FR_pos (y0_pos.trans_le hy)).le (qReal_pos y).le),
      div_le_iff₀ (qReal_pos y)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((le_max_left M 1).trans (le_max_right K _)) (qReal_pos y).le)

lemma integrableOn_FR_Ioi_y0 : IntegrableOn FR (Ioi y0) := by
  obtain ⟨C, hC, hbd⟩ := FR_isBigO_qReal
  have hint : IntegrableOn (fun y : ℝ ↦ C * Real.exp ((-2 * π) * y)) (Ioi y0) :=
    (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) y0).const_mul C
  refine hint.mono' ((FR_continuousOn.mono (Ioi_subset_Ioi y0_pos.le)).aestronglyMeasurable
    measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [Real.norm_of_nonneg (FR_pos (y0_pos.trans hy)).le]
  simpa [qReal] using hbd y (mem_Ici.mpr (mem_Ioi.mp hy).le)

lemma integrableOn_mul_FR_Ioi_y0 : IntegrableOn (fun y : ℝ ↦ y * FR y) (Ioi y0) := by
  obtain ⟨C, hC, hbd⟩ := FR_isBigO_qReal
  have hint : IntegrableOn (fun y : ℝ ↦ C * Real.exp ((-π) * y)) (Ioi y0) :=
    (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) y0).const_mul C
  refine hint.mono' (((continuousOn_id.mul FR_continuousOn).mono
    (Ioi_subset_Ioi y0_pos.le)).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy0 : 0 < y := y0_pos.trans hy
  rw [Real.norm_of_nonneg (mul_pos hy0 (FR_pos hy0)).le]
  have hy_exp : y ≤ Real.exp (π * y) := by
    have h1 := Real.add_one_le_exp (π * y)
    nlinarith [Real.pi_gt_three]
  calc y * FR y ≤ y * (C * Real.exp (-2 * π * y)) :=
        mul_le_mul_of_nonneg_left (hbd y (mem_Ici.mpr (mem_Ioi.mp hy).le)) hy0.le
    _ ≤ Real.exp (π * y) * (C * Real.exp (-2 * π * y)) := by gcongr
    _ = C * Real.exp ((-π) * y) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

lemma fricke_image_Ioi (a : ℝ) (ha : 0 < a) :
    (fun s : ℝ ↦ 1 / (6 * s)) '' Ioi a = Ioo 0 (1 / (6 * a)) := by
  ext x
  simp only [mem_image, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hs0 : 0 < s := ha.trans hs
    exact ⟨by positivity, one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩
  · rintro ⟨hx0, hxlt⟩
    refine ⟨1 / (6 * x), ?_, by field_simp [hx0.ne']⟩
    have h1 : 6 * x < 1 / a := by
      rw [lt_div_iff₀ ha]; rw [lt_div_iff₀ (by positivity)] at hxlt; linarith
    rw [lt_div_iff₀ (by positivity)]
    rw [lt_div_iff₀ ha] at h1
    linarith

lemma fricke_image_Ioi_zero : (fun s : ℝ ↦ 1 / (6 * s)) '' Ioi (0 : ℝ) = Ioi 0 := by
  ext x
  simp only [mem_image, mem_Ioi]
  constructor
  · rintro ⟨s, hs, rfl⟩; positivity
  · intro hx; exact ⟨1 / (6 * x), by positivity, by field_simp [hx.ne']⟩

lemma fricke_hasDerivWithinAt {s : ℝ} (hs : 0 < s) (S : Set ℝ) :
    HasDerivWithinAt (fun u : ℝ ↦ 1 / (6 * u)) (-1 / (6 * s ^ 2)) S s := by
  have hd : HasDerivAt (fun u : ℝ ↦ 6 * u) 6 s := by
    simpa using (hasDerivAt_id s).const_mul (6 : ℝ)
  have h1 := (hd.inv (by positivity : (6 : ℝ) * s ≠ 0)).hasDerivWithinAt (s := S)
  have hfun : (fun u : ℝ ↦ 1 / (6 * u)) = (fun u : ℝ ↦ (6 * u)⁻¹) := by ext u; simp [one_div]
  rw [hfun]
  refine h1.congr_deriv ?_
  field_simp [hs.ne']

lemma fricke_injOn (S : Set ℝ) (hS : S ⊆ Ioi 0) : InjOn (fun u : ℝ ↦ 1 / (6 * u)) S := by
  intro a ha b hb hab
  have ha0 : 0 < a := hS ha
  have hb0 : 0 < b := hS hb
  have h1 : 6 * a = 6 * b := by
    have := congrArg (fun z ↦ z⁻¹) hab
    simpa [one_div] using this
  linarith

lemma Ioi_zero_ae_eq_Ioo_union_Ioi {a : ℝ} (ha : 0 < a) :
    Ioi (0 : ℝ) =ᵐ[volume] (Ioo 0 a ∪ Ioi a : Set ℝ) := by
  have hdiff : Ioi (0 : ℝ) \ (Ioo 0 a ∪ Ioi a : Set ℝ) = {a} := by
    ext x; simp only [Set.mem_sdiff, mem_Ioi, mem_union, mem_Ioo, mem_singleton_iff]
    constructor
    · rintro ⟨hx0, hnot⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hnot (Or.inl ⟨hx0, hlt⟩)
      · exact hnot (Or.inr hgt)
    · rintro rfl; exact ⟨ha, by simp⟩
  have hsub : (Ioo 0 a ∪ Ioi a : Set ℝ) ⊆ Ioi (0 : ℝ) :=
    union_subset (fun _ hx ↦ hx.1) (Ioi_subset_Ioi ha.le)
  exact Filter.EventuallyEq.symm (ae_eq_set.mpr
    ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty],
     by rw [hdiff]; exact measure_singleton a⟩)

/-- **Conjunct 1:** `IntegrableOn periodKernel (Ioi 0)` (together with `IntegrableOn FR (Ioi 0)`
and the Fricke integral identity `4π² ∫_0^∞ FR = √6 · period`). -/
lemma integrableOn_FR_and_periodKernel :
    IntegrableOn FR (Ioi 0) ∧ IntegrableOn periodKernel (Ioi 0) ∧
    4 * π ^ 2 * ∫ u in Ioi (0 : ℝ), FR u = Real.sqrt 6 * period := by
  have hFR_lo : IntegrableOn FR (Ioo 0 y0) := by
    have himg : (fun s : ℝ ↦ 1 / (6 * s)) '' Ioi y0 = Ioo 0 y0 := by
      rw [fricke_image_Ioi y0 y0_pos, inv_six_y0]
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun s hs ↦ fricke_hasDerivWithinAt (y0_pos.trans hs) _)
      (fricke_injOn _ (Ioi_subset_Ioi y0_pos.le))]
    have hcongr : EqOn (fun s ↦ Real.sqrt 6 * (s * FR s))
        (fun s ↦ |-1 / (6 * s ^ 2)| • FR (1 / (6 * s))) (Ioi y0) := by
      intro s hs
      dsimp only
      have hs0 : 0 < s := y0_pos.trans hs
      rw [smul_eq_mul, abs_div, abs_neg, abs_one, abs_of_pos (by positivity : 0 < 6 * s ^ 2),
        FR_fricke hs0]
      field_simp [hs0.ne']
    exact IntegrableOn.congr_fun (integrableOn_mul_FR_Ioi_y0.const_mul (Real.sqrt 6)) hcongr
      measurableSet_Ioi
  have hFR_all : IntegrableOn FR (Ioi 0) := by
    rw [integrableOn_congr_set_ae (Ioi_zero_ae_eq_Ioo_union_Ioi y0_pos)]
    exact hFR_lo.union integrableOn_FR_Ioi_y0
  have hPK_hi : IntegrableOn periodKernel (Ioi y0) :=
    IntegrableOn.congr_fun (integrableOn_mul_FR_Ioi_y0.const_mul (4 * π ^ 2))
      (fun y hy ↦ by rw [periodKernel_eq (y0_pos.trans hy)]; ring) measurableSet_Ioi
  have hPK_lo : IntegrableOn periodKernel (Ioo 0 y0) := by
    have himg : (fun s : ℝ ↦ 1 / (6 * s)) '' Ioi y0 = Ioo 0 y0 := by
      rw [fricke_image_Ioi y0 y0_pos, inv_six_y0]
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun s hs ↦ fricke_hasDerivWithinAt (y0_pos.trans hs) _)
      (fricke_injOn _ (Ioi_subset_Ioi y0_pos.le))]
    have hcongr : EqOn (fun s ↦ (4 * π ^ 2 / Real.sqrt 6) * FR s)
        (fun s ↦ |-1 / (6 * s ^ 2)| • periodKernel (1 / (6 * s))) (Ioi y0) := by
      intro s hs
      dsimp only
      have hs0 : 0 < s := y0_pos.trans hs
      rw [smul_eq_mul, abs_div, abs_neg, abs_one, abs_of_pos (by positivity : 0 < 6 * s ^ 2),
        periodKernel_eq (by positivity), FR_fricke hs0]
      have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs0.ne', hs6]
      rw [Real.sq_sqrt (by norm_num)]; ring
    exact IntegrableOn.congr_fun (integrableOn_FR_Ioi_y0.const_mul (4 * π ^ 2 / Real.sqrt 6))
      hcongr measurableSet_Ioi
  have hPK_all : IntegrableOn periodKernel (Ioi 0) := by
    rw [integrableOn_congr_set_ae (Ioi_zero_ae_eq_Ioo_union_Ioi y0_pos)]
    exact hPK_lo.union hPK_hi
  have hid : 4 * π ^ 2 * ∫ u in Ioi (0 : ℝ), FR u = Real.sqrt 6 * period := by
    unfold period
    conv_rhs => rw [← fricke_image_Ioi_zero]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun s hs ↦ fricke_hasDerivWithinAt hs _) (fricke_injOn _ subset_rfl)]
    have hcongr : EqOn (fun s ↦ |-1 / (6 * s ^ 2)| • periodKernel (1 / (6 * s)))
        (fun s ↦ (4 * π ^ 2 / Real.sqrt 6) * FR s) (Ioi 0) := by
      intro s hs
      dsimp only
      have hs0 : 0 < s := hs
      rw [smul_eq_mul, abs_div, abs_neg, abs_one, abs_of_pos (by positivity : 0 < 6 * s ^ 2),
        periodKernel_eq (by positivity), FR_fricke hs0]
      have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs0.ne', hs6]
      rw [Real.sq_sqrt (by norm_num)]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
    have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs6]
  exact ⟨hFR_all, hPK_all, hid⟩

lemma integrableOn_periodKernel : IntegrableOn periodKernel (Ioi 0) :=
  integrableOn_FR_and_periodKernel.2.1

lemma integrableOn_FR : IntegrableOn FR (Ioi 0) :=
  integrableOn_FR_and_periodKernel.1

lemma integrableOn_mul_FR : IntegrableOn (fun y : ℝ ↦ y * FR y) (Ioi 0) := by
  have h : IntegrableOn (fun y : ℝ ↦ (4 * π ^ 2)⁻¹ * periodKernel y) (Ioi 0) :=
    integrableOn_periodKernel.const_mul (4 * π ^ 2)⁻¹
  refine IntegrableOn.congr_fun h (fun y hy ↦ ?_) measurableSet_Ioi
  rw [periodKernel_eq hy]
  field_simp [Real.pi_ne_zero]

/-- **Conjunct 2:** `0 < period`. -/
lemma period_pos : 0 < period := by
  unfold period
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioi (0 : ℝ) ⊆ Function.support periodKernel := fun y hy ↦ by
      rw [Function.mem_support, periodKernel_eq hy]
      exact (mul_pos (mul_pos (by positivity) hy) (FR_pos hy)).ne'
    have hinter : Function.support periodKernel ∩ Ioi 0 = Ioi 0 :=
      Set.inter_eq_right.mpr hsub
    rw [hinter, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [periodKernel_eq hy]
    exact (mul_pos (mul_pos (by positivity) hy) (FR_pos hy)).le
  · exact integrableOn_periodKernel

/-! #### Double integral `ER y = 4π² ∫_y^∞ (s - y) F(s) ds` and its derivatives -/

noncomputable def IR (y : ℝ) : ℝ := ∫ s in Ioi y, FR s
noncomputable def JR (y : ℝ) : ℝ := ∫ s in Ioi y, s * FR s
noncomputable def ER (y : ℝ) : ℝ := 4 * π ^ 2 * (JR y - y * IR y)

lemma hasDerivAt_integral_Ioi {g : ℝ → ℝ} {y : ℝ} (hy : 0 < y)
    (hg_cont : ContinuousOn g (Ioi 0)) (hg_int : IntegrableOn g (Ioi 0)) :
    HasDerivAt (fun x ↦ ∫ s in Ioi x, g s) (-g y) y := by
  have ha : 0 < y / 2 := half_pos hy
  have hsplit : (fun x ↦ ∫ s in Ioi x, g s) =ᶠ[nhds y]
      fun x ↦ (∫ s in Ioi (y / 2), g s) - ∫ s in (y / 2)..x, g s := by
    filter_upwards [Ioi_mem_nhds (half_lt_self hy)] with x hx
    have hu : Ioi (y / 2) = Ioc (y / 2) x ∪ Ioi x := (Ioc_union_Ioi_eq_Ioi hx.le).symm
    have hdisj : Disjoint (Ioc (y / 2) x) (Ioi x) := by
      rw [Set.disjoint_left]; intro s hs1 hs2; exact not_lt_of_ge hs1.2 hs2
    have h1 : IntegrableOn g (Ioc (y / 2) x) :=
      hg_int.mono_set (fun s hs ↦ ha.trans hs.1)
    have h2 : IntegrableOn g (Ioi x) :=
      hg_int.mono_set (Ioi_subset_Ioi (ha.trans hx).le)
    have hadd : ∫ s in Ioi (y / 2), g s = (∫ s in Ioc (y / 2) x, g s) + ∫ s in Ioi x, g s := by
      rw [hu, setIntegral_union hdisj measurableSet_Ioi h1 h2]
    rw [intervalIntegral.integral_of_le hx.le]
    linarith
  have hd_int : HasDerivAt (fun x ↦ ∫ s in (y / 2)..x, g s) (g y) y := by
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (hg_cont.continuousAt (Ioi_mem_nhds hy))
    · exact (hg_cont.mono fun s hs ↦ ha.trans_le hs.1).intervalIntegrable_of_Icc
        (half_lt_self hy).le
    · exact hg_cont.stronglyMeasurableAtFilter isOpen_Ioi y hy
  have hd := (hasDerivAt_const y (∫ s in Ioi (y / 2), g s)).sub hd_int
  simpa using hd.congr_of_eventuallyEq hsplit

lemma hasDerivAt_IR {y : ℝ} (hy : 0 < y) : HasDerivAt IR (-FR y) y :=
  hasDerivAt_integral_Ioi hy FR_continuousOn integrableOn_FR

lemma hasDerivAt_JR {y : ℝ} (hy : 0 < y) : HasDerivAt JR (-y * FR y) y := by
  unfold JR
  simpa [neg_mul] using
    hasDerivAt_integral_Ioi hy (continuousOn_id.mul FR_continuousOn) integrableOn_mul_FR

lemma hasDerivAt_ER {y : ℝ} (hy : 0 < y) : HasDerivAt ER (-4 * π ^ 2 * IR y) y := by
  unfold ER
  have hd := ((hasDerivAt_JR hy).sub ((hasDerivAt_id y).mul (hasDerivAt_IR hy))).const_mul
    (4 * π ^ 2)
  refine hd.congr_deriv ?_
  dsimp only [id_eq]
  ring

lemma hasDerivAt_deriv_ER {y : ℝ} (hy : 0 < y) :
    HasDerivAt (deriv ER) (4 * π ^ 2 * FR y) y := by
  have heq : deriv ER =ᶠ[nhds y] fun s ↦ -4 * π ^ 2 * IR s := by
    filter_upwards [Ioi_mem_nhds hy] with s hs
    exact (hasDerivAt_ER hs).deriv
  have hd := ((hasDerivAt_IR hy).const_mul (-4 * π ^ 2)).congr_of_eventuallyEq heq
  refine hd.congr_deriv ?_
  ring

lemma ER_eq_integral {y : ℝ} (hy : 0 < y) :
    ER y = 4 * π ^ 2 * ∫ s in Ioi y, (s - y) * FR s := by
  unfold ER JR IR
  have h1 : IntegrableOn (fun s ↦ s * FR s) (Ioi y) :=
    integrableOn_mul_FR.mono_set (Ioi_subset_Ioi hy.le)
  have h2 : IntegrableOn (fun s ↦ y * FR s) (Ioi y) :=
    (integrableOn_FR.mono_set (Ioi_subset_Ioi hy.le)).const_mul y
  rw [← integral_const_mul, ← integral_sub h1 h2]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  ring

lemma IR_tendsto_zero : Tendsto IR atTop (nhds 0) := by
  obtain ⟨C, hC, hbd⟩ := FR_isBigO_qReal
  have hbound : ∀ᶠ y : ℝ in atTop, 0 ≤ IR y ∧ IR y ≤ (C / (2 * π)) * qReal y := by
    filter_upwards [eventually_ge_atTop y0] with y hy
    have hy0 : 0 < y := y0_pos.trans_le hy
    have hFR_i : IntegrableOn FR (Ioi y) := integrableOn_FR.mono_set (Ioi_subset_Ioi hy0.le)
    have hexp_i : IntegrableOn (fun s ↦ C * Real.exp ((-2 * π) * s)) (Ioi y) :=
      (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) y).const_mul C
    constructor
    · exact setIntegral_nonneg measurableSet_Ioi fun s hs ↦ (FR_pos (hy0.trans hs)).le
    · have hle : ∫ s in Ioi y, FR s ≤ ∫ s in Ioi y, C * Real.exp ((-2 * π) * s) :=
        setIntegral_mono_on hFR_i hexp_i measurableSet_Ioi fun s hs ↦ by
          simpa [qReal] using hbd s (hy.trans hs.le)
      rw [integral_const_mul, integral_exp_mul_Ioi (by linarith [Real.pi_pos]) y] at hle
      refine hle.trans_eq ?_
      rw [qReal]
      have hpi : π ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]
  exact squeeze_zero' (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
    (by simpa using qReal_tendsto_zero.const_mul (C / (2 * π)))

/-- Exact improper integral `∫_y^∞ (s - y) exp (-a s) ds = exp (-a y) / a²` for `a > 0, y ≥ 0`. -/
lemma integral_sub_mul_exp_Ioi_nonneg {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) :
    ∫ s in Ioi y, (s - y) * Real.exp (-a * s) = Real.exp (-a * y) / a ^ 2 := by
  let F : ℝ → ℝ := fun s ↦ -(((s - y) / a + 1 / a ^ 2) * Real.exp (-a * s))
  have hd : ∀ s ∈ Ici y, HasDerivAt F ((s - y) * Real.exp (-a * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun u ↦ (u - y) / a + 1 / a ^ 2) (1 / a) s := by
      have := (((hasDerivAt_id s).sub_const y).div_const a).add_const (1 / a ^ 2)
      exact this.congr_deriv (by simp)
    have h2 : HasDerivAt (fun u ↦ Real.exp (-a * u)) (-a * Real.exp (-a * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-a)).exp
    have h3 := (h1.mul h2).neg
    refine h3.congr_deriv ?_
    field_simp [ha.ne']; ring
  have hlim : Tendsto F atTop (nhds 0) := by
    have h0 : Tendsto (fun s : ℝ ↦ Real.exp (-(a / 2) * s)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (by linarith : -(a / 2) < 0) tendsto_id)
    refine squeeze_zero_norm' ?_ (h0.const_mul (2 / a ^ 2 + (y / a + 1 / a ^ 2)) |>.trans_eq
      (by simp))
    filter_upwards [eventually_ge_atTop y] with s hs
    have hs0 : 0 ≤ s := hy.trans hs
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hs_exp : s ≤ (2 / a) * Real.exp ((a / 2) * s) := by
      have := Real.add_one_le_exp ((a / 2) * s)
      have ha2 : 0 < a / 2 := half_pos ha
      rw [← mul_le_mul_iff_left₀ ha2]
      calc s * (a / 2) ≤ (a / 2) * s + 1 := by linarith
        _ ≤ Real.exp ((a / 2) * s) := by linarith
        _ = (2 / a) * Real.exp ((a / 2) * s) * (a / 2) := by field_simp [ha.ne']
    have h1 : |(s - y) / a + 1 / a ^ 2| ≤ s / a + (y / a + 1 / a ^ 2) := by
      rw [abs_of_nonneg (by positivity : 0 ≤ (s - y) / a + 1 / a ^ 2)]
      have hle : (s - y) / a ≤ s / a + y / a := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) ha.le
      linarith
    have hprod : Real.exp ((a / 2) * s) * Real.exp (-a * s) = Real.exp (-(a / 2) * s) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_le : Real.exp (-a * s) ≤ Real.exp (-(a / 2) * s) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc |(s - y) / a + 1 / a ^ 2| * Real.exp (-a * s)
        ≤ (s / a + (y / a + 1 / a ^ 2)) * Real.exp (-a * s) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ ((2 / a) * Real.exp ((a / 2) * s) / a + (y / a + 1 / a ^ 2)) * Real.exp (-a * s) := by
          gcongr
      _ = (2 / a ^ 2) * (Real.exp ((a / 2) * s) * Real.exp (-a * s)) +
            (y / a + 1 / a ^ 2) * Real.exp (-a * s) := by ring
      _ ≤ (2 / a ^ 2) * Real.exp (-(a / 2) * s) +
            (y / a + 1 / a ^ 2) * Real.exp (-(a / 2) * s) := by
          rw [hprod]; gcongr
      _ = (2 / a ^ 2 + (y / a + 1 / a ^ 2)) * Real.exp (-(a / 2) * s) := by ring
  have hint : IntegrableOn (fun s ↦ (s - y) * Real.exp (-a * s)) (Ioi y) := by
    have h1 : IntegrableOn (fun s ↦ (2 / a) * Real.exp (-(a / 2) * s)) (Ioi y) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(a / 2) < 0) y).const_mul _
    refine h1.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 ≤ s := hy.trans hs.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (sub_pos.mpr hs), abs_of_pos (Real.exp_pos _)]
    have hs_exp : s - y ≤ (2 / a) * Real.exp ((a / 2) * s) := by
      have := Real.add_one_le_exp ((a / 2) * s)
      have ha2 : 0 < a / 2 := half_pos ha
      rw [← mul_le_mul_iff_left₀ ha2]
      calc (s - y) * (a / 2) ≤ (a / 2) * s + 1 := by nlinarith
        _ ≤ Real.exp ((a / 2) * s) := by linarith
        _ = (2 / a) * Real.exp ((a / 2) * s) * (a / 2) := by field_simp [ha.ne']
    have hprod : Real.exp ((a / 2) * s) * Real.exp (-a * s) = Real.exp (-(a / 2) * s) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (s - y) * Real.exp (-a * s) ≤ (2 / a) * Real.exp ((a / 2) * s) * Real.exp (-a * s) := by
          gcongr
      _ = (2 / a) * Real.exp (-(a / 2) * s) := by rw [mul_assoc, hprod]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim
  simp only [F, sub_self, zero_div, zero_add, zero_sub, neg_neg] at hftc
  simpa [one_div, inv_mul_eq_div] using hftc

lemma ER_tendsto_zero : Tendsto ER atTop (nhds 0) := by
  obtain ⟨C, hC, hbd⟩ := FR_isBigO_qReal
  have hbound : ∀ᶠ y : ℝ in atTop, 0 ≤ ER y ∧ ER y ≤ C * qReal y := by
    filter_upwards [eventually_ge_atTop y0] with y hy
    have hy0 : 0 < y := y0_pos.trans_le hy
    rw [ER_eq_integral hy0]
    have hint1 : IntegrableOn (fun s ↦ (s - y) * FR s) (Ioi y) := by
      have h1 := integrableOn_mul_FR.mono_set (Ioi_subset_Ioi hy0.le)
      have h2 := (integrableOn_FR.mono_set (Ioi_subset_Ioi hy0.le)).const_mul y
      exact IntegrableOn.congr_fun (h1.sub h2) (fun s _ ↦ by dsimp only [Pi.sub_apply]; ring)
        measurableSet_Ioi
    have hint2 : IntegrableOn (fun s ↦ C * ((s - y) * Real.exp (-(2 * π) * s))) (Ioi y) := by
      have h1 : IntegrableOn (fun s ↦ (2 / (2 * π)) * Real.exp (-π * s)) (Ioi y) :=
        (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) y).const_mul _
      refine (h1.const_mul C).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hsy : 0 < s - y := sub_pos.mpr hs
      rw [Real.norm_of_nonneg (by positivity)]
      have hse : s - y ≤ (2 / (2 * π)) * Real.exp (π * s) := by
        have := Real.add_one_le_exp (π * s)
        have hpi : 0 < π := Real.pi_pos
        rw [← mul_le_mul_iff_left₀ hpi]
        calc (s - y) * π ≤ π * s + 1 := by nlinarith
          _ ≤ Real.exp (π * s) := by linarith
          _ = (2 / (2 * π)) * Real.exp (π * s) * π := by field_simp [hpi.ne']
      have hprod : Real.exp (π * s) * Real.exp (-(2 * π) * s) = Real.exp (-π * s) := by
        rw [← Real.exp_add]; congr 1; ring
      calc C * ((s - y) * Real.exp (-(2 * π) * s))
          ≤ C * ((2 / (2 * π)) * Real.exp (π * s) * Real.exp (-(2 * π) * s)) := by gcongr
        _ = C * ((2 / (2 * π)) * Real.exp (-π * s)) := by rw [mul_assoc, hprod]
    constructor
    · exact mul_nonneg (by positivity)
        (setIntegral_nonneg measurableSet_Ioi fun s hs ↦
          mul_nonneg (sub_pos.mpr hs).le (FR_pos (hy0.trans hs)).le)
    · have hle : ∫ s in Ioi y, (s - y) * FR s ≤
          ∫ s in Ioi y, C * ((s - y) * Real.exp (-(2 * π) * s)) :=
        setIntegral_mono_on hint1 hint2 measurableSet_Ioi fun s hs ↦ by
          have := hbd s (hy.trans hs.le)
          rw [qReal] at this
          have hsy : 0 ≤ s - y := (sub_pos.mpr hs).le
          have harg : -2 * π * s = -(2 * π) * s := by ring
          calc (s - y) * FR s ≤ (s - y) * (C * Real.exp (-2 * π * s)) :=
                mul_le_mul_of_nonneg_left this hsy
            _ = C * ((s - y) * Real.exp (-(2 * π) * s)) := by rw [harg]; ring
      rw [integral_const_mul, integral_sub_mul_exp_Ioi_nonneg (by positivity) hy0.le] at hle
      have hpi : π ≠ 0 := Real.pi_ne_zero
      have hexp_eq : Real.exp (-(2 * π) * y) = qReal y := by rw [qReal]; congr 1; ring
      calc 4 * π ^ 2 * ∫ s in Ioi y, (s - y) * FR s
          ≤ 4 * π ^ 2 * (C * (Real.exp (-(2 * π) * y) / (2 * π) ^ 2)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = C * qReal y := by rw [hexp_eq]; field_simp [hpi]; ring
  exact squeeze_zero' (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
    (by simpa using qReal_tendsto_zero.const_mul C)

/-! #### Inverse `yOfT : (0, tMax) → (y₀, ∞)` and Sturm-Liouville ODE identification -/

lemma tR_image_Ioi_y0 : tR '' Ioi y0 = Ioo 0 tMax := by
  ext x
  simp only [mem_image, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨tR_pos (y0_pos.trans hy), by
      rw [← tR_y0]; exact tR_strictAntiOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy.le) hy⟩
  · rintro ⟨hx0, hxt⟩
    have hev : ∀ᶠ y : ℝ in atTop, tR y < x :=
      tR_tendsto_zero.eventually (Iio_mem_nhds hx0)
    obtain ⟨b, hb1, hb2⟩ := (hev.and (eventually_gt_atTop y0)).exists
    have hcont : ContinuousOn tR (Icc y0 b) := fun s hs ↦
      (hasDerivAt_tR (y0_pos.trans_le hs.1)).continuousAt.continuousWithinAt
    have hmem : x ∈ Icc (tR b) (tR y0) := ⟨hb1.le, by rw [tR_y0]; exact hxt.le⟩
    obtain ⟨y, hyIcc, hyx⟩ := intermediate_value_Icc' hb2.le hcont hmem
    refine ⟨y, ?_, hyx⟩
    rcases eq_or_lt_of_le hyIcc.1 with rfl | hlt
    · exfalso; rw [tR_y0] at hyx; linarith
    · exact hlt

/-- Smooth inverse `yOfT : ℝ → ℝ` of `tR` mapping `(0, tMax)` onto `(y₀, ∞)`. -/
noncomputable def yOfT (x : ℝ) : ℝ :=
  if h : x ∈ Ioo 0 tMax then
    Classical.choose ((tR_image_Ioi_y0 ▸ h : x ∈ tR '' Ioi y0))
  else y0 + 1

lemma yOfT_spec {x : ℝ} (hx : x ∈ Ioo 0 tMax) : y0 < yOfT x ∧ tR (yOfT x) = x := by
  simp only [yOfT, dif_pos hx]
  exact Classical.choose_spec (tR_image_Ioi_y0 ▸ hx : x ∈ tR '' Ioi y0)

lemma yOfT_tR {y : ℝ} (hy : y0 < y) : yOfT (tR y) = y := by
  have hx : tR y ∈ Ioo 0 tMax := by
    rw [← tR_image_Ioi_y0]; exact ⟨y, hy, rfl⟩
  obtain ⟨hy', heq⟩ := yOfT_spec hx
  exact tR_strictAntiOn.injOn hy'.le hy.le heq

lemma yOfT_strictAntiOn : StrictAntiOn yOfT (Ioo 0 tMax) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  obtain ⟨hy₁, ht₁⟩ := yOfT_spec hx₁
  obtain ⟨hy₂, ht₂⟩ := yOfT_spec hx₂
  by_contra hle
  have hge : tR (yOfT x₂) ≤ tR (yOfT x₁) := by
    rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt'
    · rw [heq]
    · exact (tR_strictAntiOn hy₁.le hy₂.le hlt').le
  linarith

lemma yOfT_continuousAt {x : ℝ} (hx : x ∈ Ioo 0 tMax) : ContinuousAt yOfT x := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨hy, hty⟩ := yOfT_spec hx
  set yL := max ((y0 + yOfT x) / 2) (yOfT x - ε / 2)
  set yR := yOfT x + ε / 2
  have hyL0 : y0 < yL := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hyL_lt : yL < yOfT x := max_lt (by linarith) (by linarith)
  have hyR_gt : yOfT x < yR := lt_add_of_pos_right _ (half_pos hε)
  have htL : x < tR yL := by rw [← hty]; exact tR_strictAntiOn hyL0.le hy.le hyL_lt
  have htR : tR yR < x := by rw [← hty]; exact tR_strictAntiOn hy.le (hy.trans hyR_gt).le hyR_gt
  set δ := min (min (tR yL - x) (x - tR yR)) (min x (tMax - x))
  have hδ : 0 < δ := lt_min (lt_min (sub_pos.mpr htL) (sub_pos.mpr htR))
    (lt_min hx.1 (sub_pos.mpr hx.2))
  refine ⟨δ, hδ, fun z hz ↦ ?_⟩
  rw [Real.dist_eq] at hz ⊢
  have hz_mem : z ∈ Ioo 0 tMax := by
    have h1 : |z - x| < x := hz.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : |z - x| < tMax - x := hz.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [abs_lt] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hztL : z < tR yL := by
    have : |z - x| < tR yL - x := hz.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    rw [abs_lt] at this; linarith
  have hztR : tR yR < z := by
    have : |z - x| < x - tR yR := hz.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    rw [abs_lt] at this; linarith
  have hlo : yL < yOfT z := by
    rw [← yOfT_tR hyL0]
    exact yOfT_strictAntiOn hz_mem (tR_image_Ioi_y0 ▸ ⟨yL, hyL0, rfl⟩) hztL
  have hhi : yOfT z < yR := by
    rw [← yOfT_tR (hy.trans hyR_gt)]
    exact yOfT_strictAntiOn (tR_image_Ioi_y0 ▸ ⟨yR, hy.trans hyR_gt, rfl⟩) hz_mem hztR
  have hlo' : yOfT x - ε / 2 < yOfT z := lt_of_le_of_lt (le_max_right _ _) hlo
  have hhi' : yOfT z < yOfT x + ε / 2 := hhi
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

lemma yOfT_tendsto_atTop : Tendsto yOfT (nhdsWithin 0 (Ioi 0)) atTop := by
  rw [Filter.tendsto_atTop]
  intro A
  set yA := max A y0 + 1
  have hyA : y0 < yA := by linarith [le_max_right A y0]
  have htA_pos : 0 < tR yA := tR_pos (y0_pos.trans hyA)
  have htA_lt : tR yA < tMax := by
    rw [← tR_y0]; exact tR_strictAntiOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hyA.le) hyA
  have hmem : Ioo 0 (tR yA) ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
    Ioo_mem_nhdsGT htA_pos
  filter_upwards [hmem] with x hx
  have hx_mem : x ∈ Ioo 0 tMax := ⟨hx.1, hx.2.trans htA_lt⟩
  have hlt : yA < yOfT x := by
    rw [← yOfT_tR hyA]
    exact yOfT_strictAntiOn hx_mem ⟨htA_pos, htA_lt⟩ hx.2
  linarith [le_max_left A y0]

lemma hasDerivAt_yOfT {x : ℝ} (hx : x ∈ Ioo 0 tMax) :
    HasDerivAt yOfT (deriv tR (yOfT x))⁻¹ x := by
  obtain ⟨hy, hty⟩ := yOfT_spec hx
  have hdt : HasDerivAt tR (deriv tR (yOfT x)) (yOfT x) :=
    (hasDerivAt_tR (y0_pos.trans hy)).differentiableAt.hasDerivAt
  have hne : deriv tR (yOfT x) ≠ 0 := (deriv_tR_neg hy).ne
  have hinv : ∀ᶠ z in nhds x, tR (yOfT z) = z := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
    exact (yOfT_spec hz).2
  exact hdt.of_local_left_inverse (yOfT_continuousAt hx) hne hinv

/-- Key Sturm-Liouville transfer formula: if `W` is `C^2` on `(0, ∞)` and `w = W ∘ yOfT`, then
`SLOp w x = (4 / H(y)²) * D_y ((1 / H(y)²) * D_y W)(y) + t(y) * (t(y) - 10) * W(y)`
where `y = yOfT x` and `D_y f s = -(1 / (2π)) * deriv f s`. -/
lemma SLOp_comp_yOfT {W : ℝ → ℝ} {x : ℝ} (hx : x ∈ Ioo 0 tMax)
    (hW1 : ∀ s ∈ Ioi 0, DifferentiableAt ℝ W s)
    (hW2 : ∀ s ∈ Ioi 0, DifferentiableAt ℝ (deriv W) s) :
    let y := yOfT x
    let DyW : ℝ → ℝ := fun s ↦ -(1 / (2 * π)) * deriv W s
    let Q : ℝ → ℝ := fun s ↦ (1 / HR s ^ 2) * DyW s
    DifferentiableAt ℝ (W ∘ yOfT) x ∧
    DifferentiableAt ℝ (deriv (W ∘ yOfT)) x ∧
    x * Real.sqrt (1 - 34 * x + x ^ 2) * deriv (W ∘ yOfT) x = Q y ∧
    SLOp (W ∘ yOfT) x = (4 / HR y ^ 2) * (-(1 / (2 * π)) * deriv Q y) + x * (x - 10) * W y := by
  intro y DyW Q
  obtain ⟨hy, hty⟩ := yOfT_spec hx
  have hy0 : 0 < y := y0_pos.trans hy
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hH_pos := HR_pos hy0
  have hH2_ne : HR y ^ 2 ≠ 0 := (pow_pos hH_pos 2).ne'
  have hsqrt_t : ∀ s ∈ Ioi y0,
      Real.sqrt (1 - 34 * tR s + tR s ^ 2) = (uR s ^ 2 - 72 * vR s ^ 2) / HR s ^ 2 := fun s hs ↦ by
    have hs0 : 0 < s := y0_pos.trans hs
    rw [one_sub_34t_add_tsq_eq hs0]
    have hnn : 0 ≤ (uR s ^ 2 - 72 * vR s ^ 2) / HR s ^ 2 :=
      div_nonneg (sub_pos.mpr (uR_sq_gt_72_vR_sq hs)).le (pow_nonneg (HR_pos hs0).le 2)
    exact Real.sqrt_sq hnn
  have hfirst : ∀ z ∈ Ioo 0 tMax,
      HasDerivAt (W ∘ yOfT) (deriv W (yOfT z) * (deriv tR (yOfT z))⁻¹) z ∧
      z * Real.sqrt (1 - 34 * z + z ^ 2) * (deriv W (yOfT z) * (deriv tR (yOfT z))⁻¹) =
        Q (yOfT z) := by
    intro z hz
    obtain ⟨hyz, htz⟩ := yOfT_spec hz
    set u := yOfT z
    have hyz0 : 0 < u := y0_pos.trans hyz
    have hd := (hW1 u hyz0).hasDerivAt.comp z (hasDerivAt_yOfT hz)
    refine ⟨hd, ?_⟩
    have hz_eq : z = tR u := htz.symm
    rw [hz_eq, hsqrt_t u hyz, (hasDerivAt_tR hyz0).deriv]
    have htne : tR u ≠ 0 := (tR_pos hyz0).ne'
    have hune : uR u ^ 2 - 72 * vR u ^ 2 ≠ 0 :=
      (sub_pos.mpr (uR_sq_gt_72_vR_sq hyz)).ne'
    have hH2z : HR u ^ 2 ≠ 0 := (pow_pos (HR_pos hyz0) 2).ne'
    dsimp only [Q, DyW]
    field_simp [hpi, htne, hune, hH2z]
  have hd_w : DifferentiableAt ℝ (W ∘ yOfT) x := (hfirst x hx).1.differentiableAt
  have hQ_diff : ∀ s ∈ Ioi 0, DifferentiableAt ℝ Q s := by
    intro s hs
    have hH_d : DifferentiableAt ℝ (fun u ↦ (1 / HR u ^ 2)) s :=
      (differentiableAt_const (1 : ℝ)).div ((hasDerivAt_HR hs).differentiableAt.pow 2)
        (pow_pos (HR_pos hs) 2).ne'
    have hDy_d : DifferentiableAt ℝ DyW s := (hW2 s hs).const_mul _
    exact hH_d.mul hDy_d
  have hq_pos : 0 < 1 - 34 * x + x ^ 2 := one_sub_34x_add_xsq_pos hx.1 hx.2
  have hp_pos : 0 < x * Real.sqrt (1 - 34 * x + x ^ 2) :=
    mul_pos hx.1 (Real.sqrt_pos.mpr hq_pos)
  have hderiv_eq : deriv (W ∘ yOfT) =ᶠ[nhds x]
      fun z ↦ Q (yOfT z) / (z * Real.sqrt (1 - 34 * z + z ^ 2)) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
    have h1 := hfirst z hz
    have hpz : z * Real.sqrt (1 - 34 * z + z ^ 2) ≠ 0 :=
      (mul_pos hz.1 (Real.sqrt_pos.mpr (one_sub_34x_add_xsq_pos hz.1 hz.2))).ne'
    rw [h1.1.deriv, eq_div_iff hpz, mul_comm, h1.2]
  have hd_p : HasDerivAt (fun z ↦ z * Real.sqrt (1 - 34 * z + z ^ 2))
      (Real.sqrt (1 - 34 * x + x ^ 2) +
        x * ((-34 + 2 * x) / (2 * Real.sqrt (1 - 34 * x + x ^ 2)))) x := by
    have hq_d : HasDerivAt (fun z ↦ 1 - 34 * z + z ^ 2) (-34 + 2 * x) x := by
      have := ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul 34)).add
        (hasDerivAt_pow 2 x)
      exact this.congr_deriv (by ring)
    have h1 := (hasDerivAt_id x).mul (hq_d.sqrt hq_pos.ne')
    exact h1.congr_deriv (by dsimp only [id_eq]; ring)
  have hd_Qy : HasDerivAt (Q ∘ yOfT) (deriv Q y * (deriv tR y)⁻¹) x :=
    (hQ_diff y hy0).hasDerivAt.comp x (hasDerivAt_yOfT hx)
  have hd_w2 : HasDerivAt (deriv (W ∘ yOfT))
      (((deriv Q y * (deriv tR y)⁻¹) * (x * Real.sqrt (1 - 34 * x + x ^ 2)) -
        Q y * (Real.sqrt (1 - 34 * x + x ^ 2) +
          x * ((-34 + 2 * x) / (2 * Real.sqrt (1 - 34 * x + x ^ 2))))) /
        (x * Real.sqrt (1 - 34 * x + x ^ 2)) ^ 2) x :=
    (hd_Qy.div hd_p hp_pos.ne').congr_of_eventuallyEq hderiv_eq
  refine ⟨hd_w, hd_w2.differentiableAt, ?_, ?_⟩
  · rw [(hfirst x hx).1.deriv]; exact (hfirst x hx).2
  · unfold SLOp
    have hw1_val : deriv (W ∘ yOfT) x = Q y / (x * Real.sqrt (1 - 34 * x + x ^ 2)) :=
      hderiv_eq.self_of_nhds
    rw [hd_w2.deriv, hw1_val]
    have hsq_eq : Real.sqrt (1 - 34 * x + x ^ 2) ^ 2 = 1 - 34 * x + x ^ 2 :=
      Real.sq_sqrt hq_pos.le
    have hsq_ne : Real.sqrt (1 - 34 * x + x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
    have hfactor : 4 * x * Real.sqrt (1 - 34 * x + x ^ 2) * (deriv Q y * (deriv tR y)⁻¹) =
        (4 / HR y ^ 2) * (-(1 / (2 * π)) * deriv Q y) := by
      have hx_eq : x = tR y := hty.symm
      rw [hx_eq, hsqrt_t y hy, (hasDerivAt_tR hy0).deriv]
      have htne : tR y ≠ 0 := (tR_pos hy0).ne'
      have hune : uR y ^ 2 - 72 * vR y ^ 2 ≠ 0 := (sub_pos.mpr (uR_sq_gt_72_vR_sq hy)).ne'
      field_simp [hpi, htne, hune, hH2_ne]
    rw [← hfactor]
    have hx_ne : x ≠ 0 := hx.1.ne'
    have hnum : Real.sqrt (1 - 34 * x + x ^ 2) +
        x * ((-34 + 2 * x) / (2 * Real.sqrt (1 - 34 * x + x ^ 2))) =
        (1 - 51 * x + 2 * x ^ 2) / Real.sqrt (1 - 34 * x + x ^ 2) := by
      field_simp [hsq_ne]
      linear_combination 2 * hsq_eq
    rw [hnum]
    dsimp only [Function.comp_apply]
    change 4 * x ^ 2 * (1 - 34 * x + x ^ 2) *
        ((deriv Q y * (deriv tR y)⁻¹ * (x * Real.sqrt (1 - 34 * x + x ^ 2)) -
          Q y * ((1 - 51 * x + 2 * x ^ 2) / Real.sqrt (1 - 34 * x + x ^ 2))) /
          (x * Real.sqrt (1 - 34 * x + x ^ 2)) ^ 2) +
      4 * x * (1 - 51 * x + 2 * x ^ 2) * (Q y / (x * Real.sqrt (1 - 34 * x + x ^ 2))) +
      x * (x - 10) * W y =
      4 * x * Real.sqrt (1 - 34 * x + x ^ 2) * (deriv Q y * (deriv tR y)⁻¹) +
      x * (x - 10) * W y
    set sq := Real.sqrt (1 - 34 * x + x ^ 2)
    set qv := Q y
    set dQ := deriv Q y * (deriv tR y)⁻¹
    have hsq2 : 1 - 34 * x + x ^ 2 = sq ^ 2 := hsq_eq.symm
    rw [hsq2]
    field_simp [hx_ne, hsq_ne]
    ring

lemma SLOp_HR_comp_yOfT {x : ℝ} (hx : x ∈ Ioo 0 tMax) :
    DifferentiableAt ℝ (HR ∘ yOfT) x ∧
    DifferentiableAt ℝ (deriv (HR ∘ yOfT)) x ∧
    SLOp (HR ∘ yOfT) x = 0 := by
  have hH1 : ∀ s ∈ Ioi 0, DifferentiableAt ℝ HR s := fun s hs ↦
    (hasDerivAt_HR hs).differentiableAt
  have hH2 : ∀ s ∈ Ioi 0, DifferentiableAt ℝ (deriv HR) s := fun s hs ↦ by
    have heq : deriv HR =ᶠ[nhds s] fun u ↦ -2 * π * HR u * (g1R u + (1 / 12) * E2R u) := by
      filter_upwards [Ioi_mem_nhds hs] with u hu
      exact (hasDerivAt_HR hu).deriv
    exact ((((hH1 s hs).const_mul _).mul
      ((hasDerivAt_g1R hs).differentiableAt.add
        ((hasDerivAt_E2R hs).differentiableAt.const_mul _)))).congr_of_eventuallyEq heq
  obtain ⟨hd1, hd2, _, hSL⟩ := SLOp_comp_yOfT (W := HR) hx hH1 hH2
  refine ⟨hd1, hd2, ?_⟩
  rw [hSL]
  set y := yOfT x
  obtain ⟨hy, hty⟩ := yOfT_spec hx
  have hy0 : 0 < y := y0_pos.trans hy
  have hQ_eq : (fun s ↦ 1 / HR s ^ 2 * (-(1 / (2 * π)) * deriv HR s)) =ᶠ[nhds y]
      fun s ↦ (g1R s + (1 / 12) * E2R s) / HR s := by
    filter_upwards [Ioi_mem_nhds hy0] with s hs
    rw [(hasDerivAt_HR hs).deriv]
    have hHne : HR s ≠ 0 := (HR_pos hs).ne'
    have hpi : π ≠ 0 := Real.pi_ne_zero
    field_simp [hHne, hpi]
  have hd_num : HasDerivAt (fun s ↦ g1R s + (1 / 12) * E2R s)
      (-(2 * π) * ((normalizedDerivOfComplex g1Form (iyH y hy0)).re +
        (1 / 12) * (normalizedDerivOfComplex E2 (iyH y hy0)).re)) y := by
    have := (hasDerivAt_g1R hy0).add ((hasDerivAt_E2R hy0).const_mul (1 / 12))
    refine this.congr_deriv ?_; ring
  have hd_Q := (hd_num.div (hasDerivAt_HR hy0) (HR_pos hy0).ne').congr_of_eventuallyEq hQ_eq
  rw [hd_Q.deriv]
  -- Evaluate `-(1/(2π)) * deriv Q y` via `ramanujan_DE2` and `picard_fuchs_weight4`
  have hpf := congrArg Complex.re (picard_fuchs_weight4 (iyH y hy0))
  have hserre : (serreDerivative 2 g1Form (iyH y hy0)).re =
      (normalizedDerivOfComplex g1Form (iyH y hy0)).re - (1 / 6) * E2R y * g1R y := by
    have h212 : (2 : ℂ) * 12⁻¹ = ((1 / 6 : ℝ) : ℂ) := by push_cast; norm_num
    rw [serreDerivative_apply, ← E2R_pos hy0, g1Form_iyH hy0, h212,
      mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, sub_re, Complex.ofReal_re]
    ring
  have hpfR : -(1 / 144 : ℝ) * (E (k := 4) (by norm_num) (iyH y hy0)).re +
      (serreDerivative 2 g1Form (iyH y hy0)).re - g1R y ^ 2 +
      (1 / 4 : ℝ) * (uR y * vR y) * (uR y * vR y - 10 * HR y ^ 2) = 0 := by
    rw [g1Form_iyH hy0, uvForm_iyH hy0, H2Form_iyH hy0] at hpf
    have hE4_re : (-(1 / 144 : ℂ) * E (k := 4) (by norm_num) (iyH y hy0)).re =
        -(1 / 144 : ℝ) * (E (k := 4) (by norm_num) (iyH y hy0)).re := by
      have : -(1 / 144 : ℂ) = ((-(1 / 144 : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.re_ofReal_mul]
    have huv_re : ((1 / 4 : ℂ) * ((uR y * vR y : ℝ) : ℂ) *
        (((uR y * vR y : ℝ) : ℂ) - 10 * ((HR y ^ 2 : ℝ) : ℂ))).re =
        (1 / 4 : ℝ) * (uR y * vR y) * (uR y * vR y - 10 * HR y ^ 2) := by
      have : (1 / 4 : ℂ) * ((uR y * vR y : ℝ) : ℂ) *
          (((uR y * vR y : ℝ) : ℂ) - 10 * ((HR y ^ 2 : ℝ) : ℂ)) =
          (((1 / 4 : ℝ) * (uR y * vR y) * (uR y * vR y - 10 * HR y ^ 2) : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, Complex.ofReal_re]
    have hg1_sq : (((g1R y : ℂ)) ^ 2).re = g1R y ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    simp only [add_re, sub_re, zero_re, hE4_re, huv_re, hg1_sq] at hpf
    exact hpf
  have hramR : (normalizedDerivOfComplex E2 (iyH y hy0)).re - (1 / 12) * E2R y ^ 2 =
      -(1 / 12) * (E (k := 4) (by norm_num) (iyH y hy0)).re := by
    have h1 := congrArg Complex.re (ramanujan_DE2 (iyH y hy0))
    have hL : (normalizedDerivOfComplex E2 (iyH y hy0) - (1 / 12 : ℂ) * E2 (iyH y hy0) ^ 2).re =
        (normalizedDerivOfComplex E2 (iyH y hy0)).re - (1 / 12 : ℝ) * E2R y ^ 2 := by
      rw [← E2R_pos hy0, ← Complex.ofReal_pow,
        show (1 / 12 : ℂ) = ((1 / 12 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_mul, sub_re, Complex.ofReal_re]
    have hR : (-(1 / 12 : ℂ) * E (k := 4) (by norm_num) (iyH y hy0)).re =
        -(1 / 12 : ℝ) * (E (k := 4) (by norm_num) (iyH y hy0)).re := by
      rw [show -(1 / 12 : ℂ) = ((-(1 / 12 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul]
    rw [hL, hR] at h1
    exact h1
  have hcomb : (normalizedDerivOfComplex g1Form (iyH y hy0)).re +
      (1 / 12 : ℝ) * (normalizedDerivOfComplex E2 (iyH y hy0)).re -
      (g1R y + (1 / 12) * E2R y) ^ 2 =
      -(1 / 4 : ℝ) * (uR y * vR y) * (uR y * vR y - 10 * HR y ^ 2) := by
    linear_combination hpfR - hserre + (1 / 12 : ℝ) * hramR
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hHne : HR y ≠ 0 := (HR_pos hy0).ne'
  have hx_eq : x = uR y * vR y / HR y ^ 2 := by rw [← hty]; rfl
  have hstep : 4 / HR y ^ 2 * (-(1 / (2 * π)) *
      ((-(2 * π) * ((normalizedDerivOfComplex g1Form (iyH y hy0)).re +
        1 / 12 * (normalizedDerivOfComplex E2 (iyH y hy0)).re) * HR y -
        (g1R y + 1 / 12 * E2R y) * (-2 * π * HR y * (g1R y + 1 / 12 * E2R y))) /
      HR y ^ 2)) =
      (4 / HR y ^ 3) * ((normalizedDerivOfComplex g1Form (iyH y hy0)).re +
        (1 / 12 : ℝ) * (normalizedDerivOfComplex E2 (iyH y hy0)).re -
        (g1R y + (1 / 12) * E2R y) ^ 2) := by
    field_simp [hpi, hHne]
    ring
  rw [hstep, hcomb, hx_eq]
  field_simp [hHne]
  ring

lemma E2R_tendsto_one : Tendsto E2R atTop (nhds 1) := by
  obtain ⟨C, hC⟩ := E2_q5
  have hq : Tendsto qC atTop (nhds 0) :=
    (Complex.continuous_ofReal.tendsto 0).comp qReal_tendsto_zero
  have hpoly : Tendsto (fun y ↦ (1 : ℂ) + (-24) * qC y + (-72) * qC y ^ 2 +
      (-96) * qC y ^ 3 + (-168) * qC y ^ 4) atTop (nhds 1) := by
    simpa using ((((tendsto_const_nhds.add (hq.const_mul (-24))).add
      ((hq.pow 2).const_mul (-72))).add ((hq.pow 3).const_mul (-96))).add
      ((hq.pow 4).const_mul (-168)))
  have herr : Tendsto (fun y ↦ evalImag E2 y - ((1 : ℂ) + (-24) * qC y + (-72) * qC y ^ 2 +
      (-96) * qC y ^ 3 + (-168) * qC y ^ 4)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' ?_ ((qReal_tendsto_zero.pow 5).const_mul C |>.trans_eq (by simp))
    filter_upwards [hC] with y hy; simpa using hy
  have hlimR : Tendsto (fun y ↦ (evalImag E2 y).re) atTop (nhds 1) := by
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto 1).comp
      (by simpa using herr.add hpoly)
  refine hlimR.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  simp [evalImag_pos E2 hy, E2R, dif_pos hy]

lemma g1R_tendsto : Tendsto g1R atTop (nhds (-(1 / 12))) := by
  obtain ⟨C, hC⟩ := g1Form_q5
  have hq : Tendsto qC atTop (nhds 0) :=
    (Complex.continuous_ofReal.tendsto 0).comp qReal_tendsto_zero
  have hpoly : Tendsto (fun y ↦ (-(1 / 12 : ℂ)) + (9 / 2) * qC y + (13 / 2) * qC y ^ 2 +
      (15 / 2) * qC y ^ 3 + (21 / 2) * qC y ^ 4) atTop (nhds (-(1 / 12 : ℂ))) := by
    simpa using ((((tendsto_const_nhds.add (hq.const_mul (9 / 2))).add
      ((hq.pow 2).const_mul (13 / 2))).add ((hq.pow 3).const_mul (15 / 2))).add
      ((hq.pow 4).const_mul (21 / 2)))
  have herr : Tendsto (fun y ↦ evalImag g1Form y - ((-(1 / 12 : ℂ)) + (9 / 2) * qC y +
      (13 / 2) * qC y ^ 2 + (15 / 2) * qC y ^ 3 + (21 / 2) * qC y ^ 4)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' ?_ ((qReal_tendsto_zero.pow 5).const_mul C |>.trans_eq (by simp))
    filter_upwards [hC] with y hy; simpa using hy
  have hlimR : Tendsto (fun y ↦ (evalImag g1Form y).re) atTop (nhds (-(1 / 12 : ℝ))) := by
    have h := (Complex.continuous_re.tendsto (-(1 / 12 : ℂ))).comp (by simpa using herr.add hpoly)
    have hre : (-(1 / 12 : ℂ)).re = -(1 / 12 : ℝ) := by norm_num
    rw [hre] at h
    exact h
  refine hlimR.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  simp [evalImag_pos g1Form hy, g1Form_iyH hy]

/-- **Power-series identification 1:** `H(y) = SA(t(y))` for all `y > y₀`. -/
theorem HR_eq_SA_tR {y : ℝ} (hy : y0 < y) : HR y = SA (tR y) := by
  have hx : tR y ∈ Ioo 0 tMax := by
    rw [← tR_image_Ioi_y0]; exact ⟨y, hy, rfl⟩
  suffices h : ∀ z ∈ Ioo 0 tMax, HR (yOfT z) - SA z = 0 by
    have := h (tR y) hx
    rw [yOfT_tR hy] at this
    exact sub_eq_zero.mp this
  refine SLOp_uniqueness (f := fun z ↦ HR (yOfT z) - SA z) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    have hSA1 := (hasDerivAt_powerSeries (f := fun n ↦ (A n : ℝ)) (C := 1)
      (fun n ↦ by rw [abs_of_pos (A_pos n), one_mul]; exact A_le_Rval_pow n)
      (by rw [abs_of_pos hz.1]; exact hz.2)).differentiableAt
    exact (SLOp_HR_comp_yOfT hz).1.sub hSA1
  · intro z hz
    have hSA1 : ∀ u ∈ Ioo 0 tMax, DifferentiableAt ℝ SA u := fun u hu ↦
      (hasDerivAt_powerSeries (f := fun n ↦ (A n : ℝ)) (C := 1)
        (fun n ↦ by rw [abs_of_pos (A_pos n), one_mul]; exact A_le_Rval_pow n)
        (by rw [abs_of_pos hu.1]; exact hu.2)).differentiableAt
    have hSA2 : DifferentiableAt ℝ (deriv SA) z := by
      have heq : deriv SA =ᶠ[nhds z] (fun u ↦ ∑' n : ℕ, (n : ℝ) * (A n : ℝ) * u ^ (n - 1)) := by
        filter_upwards [Ioo_mem_nhds hz.1 hz.2] with u hu
        exact (hasDerivAt_powerSeries (f := fun n ↦ (A n : ℝ)) (C := 1)
          (fun n ↦ by rw [abs_of_pos (A_pos n), one_mul]; exact A_le_Rval_pow n)
          (by rw [abs_of_pos hu.1]; exact hu.2)).deriv
      exact ((hasDerivAt_powerSeries_deriv (f := fun n ↦ (A n : ℝ)) (C := 1) zero_le_one
        (fun n ↦ by rw [abs_of_pos (A_pos n), one_mul]; exact A_le_Rval_pow n)
        (by rw [abs_of_pos hz.1]; exact hz.2)).congr_of_eventuallyEq heq).differentiableAt
    have hderiv_sub : deriv (fun u ↦ HR (yOfT u) - SA u) =ᶠ[nhds z]
        fun u ↦ deriv (HR ∘ yOfT) u - deriv SA u := by
      filter_upwards [Ioo_mem_nhds hz.1 hz.2] with u hu
      exact deriv_sub (SLOp_HR_comp_yOfT hu).1 (hSA1 u hu)
    exact ((SLOp_HR_comp_yOfT hz).2.1.sub hSA2).congr_of_eventuallyEq hderiv_sub
  · intro z hz
    have hSA1 : ∀ u ∈ Ioo 0 tMax, DifferentiableAt ℝ SA u := fun u hu ↦
      (hasDerivAt_powerSeries (f := fun n ↦ (A n : ℝ)) (C := 1)
        (fun n ↦ by rw [abs_of_pos (A_pos n), one_mul]; exact A_le_Rval_pow n)
        (by rw [abs_of_pos hu.1]; exact hu.2)).differentiableAt
    have hSA2 : DifferentiableAt ℝ (deriv SA) z := by
      have heq : deriv SA =ᶠ[nhds z] (fun u ↦ ∑' n : ℕ, (n : ℝ) * (A n : ℝ) * u ^ (n - 1)) := by
        filter_upwards [Ioo_mem_nhds hz.1 hz.2] with u hu
        exact (hasDerivAt_powerSeries (f := fun n ↦ (A n : ℝ)) (C := 1)
          (fun n ↦ by rw [abs_of_pos (A_pos n), one_mul]; exact A_le_Rval_pow n)
          (by rw [abs_of_pos hu.1]; exact hu.2)).deriv
      exact ((hasDerivAt_powerSeries_deriv (f := fun n ↦ (A n : ℝ)) (C := 1) zero_le_one
        (fun n ↦ by rw [abs_of_pos (A_pos n), one_mul]; exact A_le_Rval_pow n)
        (by rw [abs_of_pos hz.1]; exact hz.2)).congr_of_eventuallyEq heq).differentiableAt
    have hd1 : deriv (fun u ↦ HR (yOfT u) - SA u) z = deriv (HR ∘ yOfT) z - deriv SA z :=
      deriv_sub (SLOp_HR_comp_yOfT hz).1 (hSA1 z hz)
    have hd2 : deriv (deriv (fun u ↦ HR (yOfT u) - SA u)) z =
        deriv (deriv (HR ∘ yOfT)) z - deriv (deriv SA) z := by
      have heq : deriv (fun u ↦ HR (yOfT u) - SA u) =ᶠ[nhds z]
          fun u ↦ deriv (HR ∘ yOfT) u - deriv SA u := by
        filter_upwards [Ioo_mem_nhds hz.1 hz.2] with u hu
        exact deriv_sub (SLOp_HR_comp_yOfT hu).1 (hSA1 u hu)
      rw [heq.deriv_eq]
      exact deriv_sub (SLOp_HR_comp_yOfT hz).2.1 hSA2
    have h1 := (SLOp_HR_comp_yOfT hz).2.2
    have h2 := SLOp_SA (x := z) (by rw [abs_of_pos hz.1]; exact hz.2)
    unfold SLOp at h1 h2 ⊢
    dsimp only [Function.comp_apply] at h1
    rw [hd1, hd2]
    linear_combination h1 - h2
  · have hSA_cont : ContinuousAt SA 0 :=
      (hasDerivAt_powerSeries (f := fun n ↦ (A n : ℝ)) (C := 1)
        (fun n ↦ by rw [abs_of_pos (A_pos n), one_mul]; exact A_le_Rval_pow n)
        (by simpa using tMax_pos)).continuousAt
    have hSA0 : SA 0 = 1 := by
      unfold SA
      rw [tsum_eq_single 0]
      · simp [A_zero]
      · intro n hn; simp [zero_pow hn]
    have h1 : Tendsto (HR ∘ yOfT) (nhdsWithin 0 (Ioi 0)) (nhds 1) :=
      HR_tendsto_one.comp yOfT_tendsto_atTop
    have h2 : Tendsto SA (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      rw [← hSA0]; exact hSA_cont.tendsto.mono_left nhdsWithin_le_nhds
    simpa using h1.sub h2
  · -- Show `z * deriv (HR ∘ yOfT - SA) z → 0` as `z → 0⁺`
    have hSA_d0 : ContinuousAt (deriv SA) 0 := by
      have heq : deriv SA =ᶠ[nhds 0] (fun u ↦ ∑' n : ℕ, (n : ℝ) * (A n : ℝ) * u ^ (n - 1)) := by
        filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr tMax_pos) tMax_pos] with u hu
        exact (hasDerivAt_powerSeries (f := fun n ↦ (A n : ℝ)) (C := 1)
          (fun n ↦ by rw [abs_of_pos (A_pos n), one_mul]; exact A_le_Rval_pow n)
          (abs_lt.mpr hu)).deriv
      exact ((hasDerivAt_powerSeries_deriv (f := fun n ↦ (A n : ℝ)) (C := 1) zero_le_one
        (fun n ↦ by rw [abs_of_pos (A_pos n), one_mul]; exact A_le_Rval_pow n)
        (by simpa using tMax_pos)).continuousAt.congr heq.symm)
    have hSA_lim : Tendsto (fun z ↦ z * deriv SA z) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul
        (hSA_d0.tendsto.mono_left nhdsWithin_le_nhds)
    have hQ_lim : Tendsto (fun y ↦ (g1R y + (1 / 12) * E2R y) / HR y) atTop (nhds 0) := by
      have hnum : Tendsto (fun y ↦ g1R y + (1 / 12) * E2R y) atTop (nhds 0) := by
        have := g1R_tendsto.add (E2R_tendsto_one.const_mul (1 / 12))
        simpa using this
      have hdiv : Tendsto (fun y ↦ (g1R y + (1 / 12) * E2R y) / HR y) atTop (nhds (0 / 1)) :=
        hnum.div HR_tendsto_one one_ne_zero
      rwa [zero_div] at hdiv
    have hsqrt_lim : Tendsto (fun z : ℝ ↦ Real.sqrt (1 - 34 * z + z ^ 2))
        (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      have hcont : ContinuousAt (fun z : ℝ ↦ Real.sqrt (1 - 34 * z + z ^ 2)) 0 := by fun_prop
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hHR_lim : Tendsto (fun z ↦ z * deriv (HR ∘ yOfT) z) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hdiv := (hQ_lim.comp yOfT_tendsto_atTop).div hsqrt_lim one_ne_zero
      rw [zero_div] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT tMax_pos] with z hz
      obtain ⟨hyz, htz⟩ := yOfT_spec hz
      set u := yOfT z
      have hyz0 : 0 < u := y0_pos.trans hyz
      have hd_z : HasDerivAt (HR ∘ yOfT)
          (-2 * π * HR u * (g1R u + (1 / 12) * E2R u) * (deriv tR u)⁻¹) z :=
        (hasDerivAt_HR hyz0).comp z (hasDerivAt_yOfT hz)
      have hsq_pos := Real.sqrt_pos.mpr (one_sub_34x_add_xsq_pos hz.1 hz.2)
      have hfirst : z * Real.sqrt (1 - 34 * z + z ^ 2) * deriv (HR ∘ yOfT) z =
          (g1R u + (1 / 12) * E2R u) / HR u := by
        have hz_eq : z = tR u := htz.symm
        rw [hd_z.deriv, hz_eq, one_sub_34t_add_tsq_eq hyz0,
          Real.sqrt_sq (div_nonneg (sub_pos.mpr (uR_sq_gt_72_vR_sq hyz)).le
            (pow_nonneg (HR_pos hyz0).le 2)), (hasDerivAt_tR hyz0).deriv]
        have hpi : π ≠ 0 := Real.pi_ne_zero
        have htne : tR u ≠ 0 := (tR_pos hyz0).ne'
        have hune : uR u ^ 2 - 72 * vR u ^ 2 ≠ 0 :=
          (sub_pos.mpr (uR_sq_gt_72_vR_sq hyz)).ne'
        have hHne : HR u ≠ 0 := (HR_pos hyz0).ne'
        field_simp [hpi, htne, hune, hHne]
      dsimp only [Pi.div_apply, Function.comp_apply]
      rw [div_eq_iff hsq_pos.ne']
      linarith
    have hsub_lim := hHR_lim.sub hSA_lim
    rw [sub_self] at hsub_lim
    refine hsub_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT tMax_pos] with z hz
    have hSA1 : DifferentiableAt ℝ SA z :=
      (hasDerivAt_powerSeries (f := fun n ↦ (A n : ℝ)) (C := 1)
        (fun n ↦ by rw [abs_of_pos (A_pos n), one_mul]; exact A_le_Rval_pow n)
        (by rw [abs_of_pos hz.1]; exact hz.2)).differentiableAt
    have hds : deriv (fun u ↦ HR (yOfT u) - SA u) z = deriv (HR ∘ yOfT) z - deriv SA z :=
      deriv_sub (SLOp_HR_comp_yOfT hz).1 hSA1
    rw [hds]
    ring

lemma SLOp_HR_mul_ER_comp_yOfT {x : ℝ} (hx : x ∈ Ioo 0 tMax) :
    DifferentiableAt ℝ ((fun s ↦ HR s * ER s) ∘ yOfT) x ∧
    DifferentiableAt ℝ (deriv ((fun s ↦ HR s * ER s) ∘ yOfT)) x ∧
    SLOp ((fun s ↦ HR s * ER s) ∘ yOfT) x = 4 * x := by
  have hH1 : ∀ s ∈ Ioi 0, DifferentiableAt ℝ HR s := fun s hs ↦
    (hasDerivAt_HR hs).differentiableAt
  have hE1 : ∀ s ∈ Ioi 0, DifferentiableAt ℝ ER s := fun s hs ↦
    (hasDerivAt_ER hs).differentiableAt
  have hH2 : ∀ s ∈ Ioi 0, DifferentiableAt ℝ (deriv HR) s := fun s hs ↦ by
    have heq : deriv HR =ᶠ[nhds s] fun u ↦ -2 * π * HR u * (g1R u + (1 / 12) * E2R u) := by
      filter_upwards [Ioi_mem_nhds hs] with u hu
      exact (hasDerivAt_HR hu).deriv
    exact (((hH1 s hs).const_mul _).mul
      ((hasDerivAt_g1R hs).differentiableAt.add
        ((hasDerivAt_E2R hs).differentiableAt.const_mul _))).congr_of_eventuallyEq heq
  have hW1 : ∀ s ∈ Ioi 0, DifferentiableAt ℝ (fun u ↦ HR u * ER u) s := fun s hs ↦
    (hH1 s hs).mul (hE1 s hs)
  have hW2 : ∀ s ∈ Ioi 0, DifferentiableAt ℝ (deriv (fun u ↦ HR u * ER u)) s := fun s hs ↦ by
    have heq : deriv (fun u ↦ HR u * ER u) =ᶠ[nhds s]
        fun u ↦ deriv HR u * ER u + HR u * (-4 * π ^ 2 * IR u) := by
      filter_upwards [Ioi_mem_nhds hs] with u hu
      exact (((hH1 u hu).hasDerivAt).mul (hasDerivAt_ER hu)).deriv
    exact (((hH2 s hs).mul (hE1 s hs)).add
      ((hH1 s hs).mul ((hasDerivAt_IR hs).differentiableAt.const_mul _))).congr_of_eventuallyEq heq
  obtain ⟨hd1, hd2, _, hSL⟩ := SLOp_comp_yOfT (W := fun s ↦ HR s * ER s) hx hW1 hW2
  obtain ⟨_, _, _, hSLH⟩ := SLOp_comp_yOfT (W := HR) hx hH1 hH2
  have hSLH0 := (SLOp_HR_comp_yOfT hx).2.2
  rw [hSLH] at hSLH0
  refine ⟨hd1, hd2, ?_⟩
  rw [hSL]
  set y := yOfT x
  obtain ⟨hy, hty⟩ := yOfT_spec hx
  have hy0 : 0 < y := y0_pos.trans hy
  let QH : ℝ → ℝ := fun s ↦ (1 / HR s ^ 2) * (-(1 / (2 * π)) * deriv HR s)
  have hQ_eq : (fun s ↦ 1 / HR s ^ 2 * (-(1 / (2 * π)) * deriv (fun u ↦ HR u * ER u) s)) =ᶠ[nhds y]
      fun s ↦ ER s * QH s + (2 * π) * IR s / HR s := by
    filter_upwards [Ioi_mem_nhds hy0] with s hs
    have hprod : deriv (fun u ↦ HR u * ER u) s =
        deriv HR s * ER s + HR s * (-4 * π ^ 2 * IR s) :=
      (((hH1 s hs).hasDerivAt).mul (hasDerivAt_ER hs)).deriv
    rw [hprod]
    dsimp only [QH]
    have hHne : HR s ≠ 0 := (HR_pos hs).ne'
    have hpi : π ≠ 0 := Real.pi_ne_zero
    field_simp [hHne, hpi]
    ring
  have hQH_d : DifferentiableAt ℝ QH y := by
    have h1 : DifferentiableAt ℝ (fun u ↦ 1 / HR u ^ 2) y :=
      (differentiableAt_const (1 : ℝ)).div ((hasDerivAt_HR hy0).differentiableAt.pow 2)
        (pow_pos (HR_pos hy0) 2).ne'
    exact h1.mul ((hH2 y hy0).const_mul _)
  have hd_term1 : HasDerivAt (fun s ↦ ER s * QH s)
      ((-4 * π ^ 2 * IR y) * QH y + ER y * deriv QH y) y :=
    (hasDerivAt_ER hy0).mul hQH_d.hasDerivAt
  have hd_term2 : HasDerivAt (fun s ↦ (2 * π) * IR s / HR s)
      (((2 * π) * (-FR y) * HR y - (2 * π) * IR y * deriv HR y) / HR y ^ 2) y :=
    ((hasDerivAt_IR hy0).const_mul (2 * π)).div (hH1 y hy0).hasDerivAt (HR_pos hy0).ne'
  have hd_Q := (hd_term1.add hd_term2).congr_of_eventuallyEq hQ_eq
  rw [hd_Q.deriv]
  have hHne : HR y ≠ 0 := (HR_pos hy0).ne'
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hFR_eq : FR y = x * HR y ^ 3 := by
    have hx_eq : x = tR y := hty.symm
    rw [hx_eq]; unfold FR tR; field_simp [hHne]
  rw [hFR_eq]
  dsimp only [QH]
  have hcancel :
      4 / HR y ^ 2 * (-(1 / (2 * π)) *
        (-4 * π ^ 2 * IR y * (1 / HR y ^ 2 * (-(1 / (2 * π)) * deriv HR y)) +
          ER y * deriv QH y +
          (2 * π * -(x * HR y ^ 3) * HR y - 2 * π * IR y * deriv HR y) / HR y ^ 2)) +
      x * (x - 10) * (HR y * ER y) =
      ER y * (4 / HR y ^ 2 * (-(1 / (2 * π)) * deriv QH y) + x * (x - 10) * HR y) + 4 * x := by
    field_simp [hHne, hpi]
    ring
  rw [hcancel, hSLH0, mul_zero, zero_add]

/-- **Power-series identification 2:** `H(y) · E(y) = SB(t(y))` for all `y > y₀`. -/
theorem HR_mul_ER_eq_SB_tR {y : ℝ} (hy : y0 < y) : HR y * ER y = SB (tR y) := by
  have hx : tR y ∈ Ioo 0 tMax := by
    rw [← tR_image_Ioi_y0]; exact ⟨y, hy, rfl⟩
  suffices h : ∀ z ∈ Ioo 0 tMax, HR (yOfT z) * ER (yOfT z) - SB z = 0 by
    have := h (tR y) hx
    rw [yOfT_tR hy] at this
    exact sub_eq_zero.mp this
  have hSB_bd : ∀ n : ℕ, |(B n : ℝ)| ≤ alpha * Rval ^ n := fun n ↦ by
    rw [abs_of_nonneg (B_nonneg n)]; exact B_le_alpha_mul_Rval_pow n
  refine SLOp_uniqueness (f := fun z ↦ HR (yOfT z) * ER (yOfT z) - SB z) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    have hSB1 := (hasDerivAt_powerSeries (f := fun n ↦ (B n : ℝ)) (C := alpha) hSB_bd
      (by rw [abs_of_pos hz.1]; exact hz.2)).differentiableAt
    exact (SLOp_HR_mul_ER_comp_yOfT hz).1.sub hSB1
  · intro z hz
    have hSB1 : ∀ u ∈ Ioo 0 tMax, DifferentiableAt ℝ SB u := fun u hu ↦
      (hasDerivAt_powerSeries (f := fun n ↦ (B n : ℝ)) (C := alpha) hSB_bd
        (by rw [abs_of_pos hu.1]; exact hu.2)).differentiableAt
    have hSB2 : DifferentiableAt ℝ (deriv SB) z := by
      have heq : deriv SB =ᶠ[nhds z] (fun u ↦ ∑' n : ℕ, (n : ℝ) * (B n : ℝ) * u ^ (n - 1)) := by
        filter_upwards [Ioo_mem_nhds hz.1 hz.2] with u hu
        exact (hasDerivAt_powerSeries (f := fun n ↦ (B n : ℝ)) (C := alpha) hSB_bd
          (by rw [abs_of_pos hu.1]; exact hu.2)).deriv
      exact ((hasDerivAt_powerSeries_deriv (f := fun n ↦ (B n : ℝ)) (C := alpha) alpha_pos.le
        hSB_bd (by rw [abs_of_pos hz.1]; exact hz.2)).congr_of_eventuallyEq heq).differentiableAt
    have hderiv_sub : deriv (fun u ↦ HR (yOfT u) * ER (yOfT u) - SB u) =ᶠ[nhds z]
        fun u ↦ deriv ((fun s ↦ HR s * ER s) ∘ yOfT) u - deriv SB u := by
      filter_upwards [Ioo_mem_nhds hz.1 hz.2] with u hu
      exact deriv_sub (SLOp_HR_mul_ER_comp_yOfT hu).1 (hSB1 u hu)
    exact ((SLOp_HR_mul_ER_comp_yOfT hz).2.1.sub hSB2).congr_of_eventuallyEq hderiv_sub
  · intro z hz
    have hSB1 : ∀ u ∈ Ioo 0 tMax, DifferentiableAt ℝ SB u := fun u hu ↦
      (hasDerivAt_powerSeries (f := fun n ↦ (B n : ℝ)) (C := alpha) hSB_bd
        (by rw [abs_of_pos hu.1]; exact hu.2)).differentiableAt
    have hSB2 : DifferentiableAt ℝ (deriv SB) z := by
      have heq : deriv SB =ᶠ[nhds z] (fun u ↦ ∑' n : ℕ, (n : ℝ) * (B n : ℝ) * u ^ (n - 1)) := by
        filter_upwards [Ioo_mem_nhds hz.1 hz.2] with u hu
        exact (hasDerivAt_powerSeries (f := fun n ↦ (B n : ℝ)) (C := alpha) hSB_bd
          (by rw [abs_of_pos hu.1]; exact hu.2)).deriv
      exact ((hasDerivAt_powerSeries_deriv (f := fun n ↦ (B n : ℝ)) (C := alpha) alpha_pos.le
        hSB_bd (by rw [abs_of_pos hz.1]; exact hz.2)).congr_of_eventuallyEq heq).differentiableAt
    have hd1 : deriv (fun u ↦ HR (yOfT u) * ER (yOfT u) - SB u) z =
        deriv ((fun s ↦ HR s * ER s) ∘ yOfT) z - deriv SB z :=
      deriv_sub (SLOp_HR_mul_ER_comp_yOfT hz).1 (hSB1 z hz)
    have hd2 : deriv (deriv (fun u ↦ HR (yOfT u) * ER (yOfT u) - SB u)) z =
        deriv (deriv ((fun s ↦ HR s * ER s) ∘ yOfT)) z - deriv (deriv SB) z := by
      have heq : deriv (fun u ↦ HR (yOfT u) * ER (yOfT u) - SB u) =ᶠ[nhds z]
          fun u ↦ deriv ((fun s ↦ HR s * ER s) ∘ yOfT) u - deriv SB u := by
        filter_upwards [Ioo_mem_nhds hz.1 hz.2] with u hu
        exact deriv_sub (SLOp_HR_mul_ER_comp_yOfT hu).1 (hSB1 u hu)
      rw [heq.deriv_eq]
      exact deriv_sub (SLOp_HR_mul_ER_comp_yOfT hz).2.1 hSB2
    have h1 := (SLOp_HR_mul_ER_comp_yOfT hz).2.2
    have h2 := SLOp_SB (x := z) (by rw [abs_of_pos hz.1]; exact hz.2)
    unfold SLOp at h1 h2 ⊢
    dsimp only [Function.comp_apply] at h1
    rw [hd1, hd2]
    linear_combination h1 - h2
  · have hSB_cont : ContinuousAt SB 0 :=
      (hasDerivAt_powerSeries (f := fun n ↦ (B n : ℝ)) (C := alpha) hSB_bd
        (by simpa using tMax_pos)).continuousAt
    have hSB0 : SB 0 = 0 := by
      unfold SB
      rw [tsum_eq_single 0]
      · simp [B_zero]
      · intro n hn; simp [zero_pow hn]
    have h1 : Tendsto (fun z ↦ HR (yOfT z) * ER (yOfT z)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using (HR_tendsto_one.comp yOfT_tendsto_atTop).mul
        (ER_tendsto_zero.comp yOfT_tendsto_atTop)
    have h2 : Tendsto SB (nhdsWithin 0 (Ioi 0)) (nhds (SB 0)) :=
      hSB_cont.tendsto.mono_left nhdsWithin_le_nhds
    rw [hSB0] at h2
    simpa using h1.sub h2
  · have hSB_d0 : ContinuousAt (deriv SB) 0 := by
      have heq : deriv SB =ᶠ[nhds 0] (fun u ↦ ∑' n : ℕ, (n : ℝ) * (B n : ℝ) * u ^ (n - 1)) := by
        filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr tMax_pos) tMax_pos] with u hu
        exact (hasDerivAt_powerSeries (f := fun n ↦ (B n : ℝ)) (C := alpha) hSB_bd
          (abs_lt.mpr hu)).deriv
      exact ((hasDerivAt_powerSeries_deriv (f := fun n ↦ (B n : ℝ)) (C := alpha) alpha_pos.le
        hSB_bd (by simpa using tMax_pos)).continuousAt.congr heq.symm)
    have hSB_lim : Tendsto (fun z ↦ z * deriv SB z) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul
        (hSB_d0.tendsto.mono_left nhdsWithin_le_nhds)
    have hQ_lim : Tendsto (fun y ↦
        ER y * (g1R y + (1 / 12) * E2R y) / HR y + (2 * π) * IR y / HR y) atTop (nhds 0) := by
      have h1 : Tendsto (fun y ↦ ER y * (g1R y + (1 / 12) * E2R y) / HR y) atTop (nhds 0) := by
        have hnum := ER_tendsto_zero.mul (g1R_tendsto.add (E2R_tendsto_one.const_mul (1 / 12)))
        rw [show (0 : ℝ) * (-(1 / 12) + 1 / 12 * 1) = 0 by ring] at hnum
        have hd : Tendsto (fun y ↦ ER y * (g1R y + (1 / 12) * E2R y) / HR y) atTop (nhds (0 / 1)) :=
          hnum.div HR_tendsto_one one_ne_zero
        rwa [zero_div] at hd
      have h2 : Tendsto (fun y ↦ (2 * π) * IR y / HR y) atTop (nhds 0) := by
        have hnum : Tendsto (fun y ↦ (2 * π) * IR y) atTop (nhds 0) := by
          simpa using IR_tendsto_zero.const_mul (2 * π)
        have hd : Tendsto (fun y ↦ (2 * π) * IR y / HR y) atTop (nhds (0 / 1)) :=
          hnum.div HR_tendsto_one one_ne_zero
        rwa [zero_div] at hd
      simpa using h1.add h2
    have hsqrt_lim : Tendsto (fun z : ℝ ↦ Real.sqrt (1 - 34 * z + z ^ 2))
        (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      have hcont : ContinuousAt (fun z : ℝ ↦ Real.sqrt (1 - 34 * z + z ^ 2)) 0 := by fun_prop
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hHE_lim : Tendsto (fun z ↦ z * deriv ((fun s ↦ HR s * ER s) ∘ yOfT) z)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hdiv := (hQ_lim.comp yOfT_tendsto_atTop).div hsqrt_lim one_ne_zero
      rw [zero_div] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT tMax_pos] with z hz
      obtain ⟨hyz, htz⟩ := yOfT_spec hz
      set u := yOfT z
      have hyz0 : 0 < u := y0_pos.trans hyz
      have hd_z : HasDerivAt ((fun s ↦ HR s * ER s) ∘ yOfT)
          ((-2 * π * HR u * (g1R u + (1 / 12) * E2R u) * ER u +
            HR u * (-4 * π ^ 2 * IR u)) * (deriv tR u)⁻¹) z :=
        ((hasDerivAt_HR hyz0).mul (hasDerivAt_ER hyz0)).comp z (hasDerivAt_yOfT hz)
      have hsq_pos := Real.sqrt_pos.mpr (one_sub_34x_add_xsq_pos hz.1 hz.2)
      have hfirst : z * Real.sqrt (1 - 34 * z + z ^ 2) * deriv ((fun s ↦ HR s * ER s) ∘ yOfT) z =
          ER u * (g1R u + (1 / 12) * E2R u) / HR u + (2 * π) * IR u / HR u := by
        have hz_eq : z = tR u := htz.symm
        rw [hd_z.deriv, hz_eq, one_sub_34t_add_tsq_eq hyz0,
          Real.sqrt_sq (div_nonneg (sub_pos.mpr (uR_sq_gt_72_vR_sq hyz)).le
            (pow_nonneg (HR_pos hyz0).le 2)), (hasDerivAt_tR hyz0).deriv]
        have hpi : π ≠ 0 := Real.pi_ne_zero
        have htne : tR u ≠ 0 := (tR_pos hyz0).ne'
        have hune : uR u ^ 2 - 72 * vR u ^ 2 ≠ 0 :=
          (sub_pos.mpr (uR_sq_gt_72_vR_sq hyz)).ne'
        have hHne : HR u ≠ 0 := (HR_pos hyz0).ne'
        field_simp [hpi, htne, hune, hHne]
        ring
      dsimp only [Pi.div_apply, Function.comp_apply]
      rw [div_eq_iff hsq_pos.ne']
      linarith
    have hsub_lim := hHE_lim.sub hSB_lim
    rw [sub_self] at hsub_lim
    refine hsub_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT tMax_pos] with z hz
    have hSB1 : DifferentiableAt ℝ SB z :=
      (hasDerivAt_powerSeries (f := fun n ↦ (B n : ℝ)) (C := alpha) hSB_bd
        (by rw [abs_of_pos hz.1]; exact hz.2)).differentiableAt
    have hds : deriv (fun u ↦ HR (yOfT u) * ER (yOfT u) - SB u) z =
        deriv ((fun s ↦ HR s * ER s) ∘ yOfT) z - deriv SB z :=
      deriv_sub (SLOp_HR_mul_ER_comp_yOfT hz).1 hSB1
    rw [hds]
    ring

/-! ### Section 6: Sheet-swap invariance (`α = period`) and Conjunct 4 -/

/-- The Fricke-invariant linear combination `L(y) = H(y) · (E(y) - period)`. -/
noncomputable def LR (y : ℝ) : ℝ := HR y * (ER y - period)

lemma ER_sub_period_fricke {y : ℝ} (hy : 0 < y) :
    ER (1 / (6 * y)) - period = (1 / (Real.sqrt 6 * y)) * (ER y - period) := by
  have hy' : 0 < 1 / (6 * y) := by positivity
  rw [ER_eq_integral hy', ER_eq_integral hy]
  have hfr_id := integrableOn_FR_and_periodKernel.2.2
  have hint_all : IntegrableOn (fun u ↦ (u - 1 / (6 * y)) * FR u) (Ioi 0) := by
    have h1 := integrableOn_mul_FR
    have h2 := integrableOn_FR.const_mul (1 / (6 * y))
    exact IntegrableOn.congr_fun (h1.sub h2) (fun u _ ↦ by dsimp only [Pi.sub_apply]; ring)
      measurableSet_Ioi
  have hsplit : ∫ u in Ioi (0 : ℝ), (u - 1 / (6 * y)) * FR u =
      (∫ u in Ioo 0 (1 / (6 * y)), (u - 1 / (6 * y)) * FR u) +
        ∫ u in Ioi (1 / (6 * y)), (u - 1 / (6 * y)) * FR u := by
    rw [setIntegral_congr_set (Ioi_zero_ae_eq_Ioo_union_Ioi hy')]
    have hdisj : Disjoint (Ioo 0 (1 / (6 * y))) (Ioi (1 / (6 * y))) := by
      rw [Set.disjoint_left]; intro u hu1 hu2; exact not_lt_of_ge hu1.2.le hu2
    exact setIntegral_union hdisj measurableSet_Ioi
      (hint_all.mono_set fun _ hu ↦ hu.1) (hint_all.mono_set (Ioi_subset_Ioi hy'.le))
  have hall_val : 4 * π ^ 2 * ∫ u in Ioi (0 : ℝ), (u - 1 / (6 * y)) * FR u =
      period - (1 / (Real.sqrt 6 * y)) * period := by
    have hsub_eq : ∫ u in Ioi (0 : ℝ), (u - 1 / (6 * y)) * FR u =
        (∫ u in Ioi (0 : ℝ), u * FR u) - (1 / (6 * y)) * ∫ u in Ioi (0 : ℝ), FR u := by
      rw [← integral_const_mul, ← integral_sub integrableOn_mul_FR
        (integrableOn_FR.const_mul (1 / (6 * y)))]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring
    have hper_eq : 4 * π ^ 2 * ∫ u in Ioi (0 : ℝ), u * FR u = period := by
      unfold period
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by rw [periodKernel_eq hu]; ring
    rw [hsub_eq, mul_sub, hper_eq, mul_left_comm, hfr_id]
    have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hs6sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    field_simp [hs6, hy.ne']
    linear_combination -period * hs6sq
  have hlo_val : - (4 * π ^ 2 * ∫ u in Ioo 0 (1 / (6 * y)), (u - 1 / (6 * y)) * FR u) =
      (1 / (Real.sqrt 6 * y)) * (4 * π ^ 2 * ∫ s in Ioi y, (s - y) * FR s) := by
    rw [← fricke_image_Ioi y hy, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun s hs ↦ fricke_hasDerivWithinAt (hy.trans hs) _)
      (fricke_injOn _ (Ioi_subset_Ioi hy.le))]
    have hcongr : EqOn
        (fun s ↦ |-1 / (6 * s ^ 2)| • ((1 / (6 * s) - 1 / (6 * y)) * FR (1 / (6 * s))))
        (fun s ↦ -(1 / (Real.sqrt 6 * y)) * ((s - y) * FR s)) (Ioi y) := by
      intro s hs
      dsimp only
      have hs0 : 0 < s := hy.trans hs
      rw [smul_eq_mul, abs_div, abs_neg, abs_one, abs_of_pos (by positivity : 0 < 6 * s ^ 2),
        FR_fricke hs0]
      have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs0.ne', hy.ne', hs6]
      rw [Real.sq_sqrt (by norm_num)]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
    ring
  linarith [congrArg (fun z ↦ 4 * π ^ 2 * z) hsplit]

/-- **Sheet-swap invariance:** `L(1 / (6y)) = L(y)` for all `y > 0`. -/
lemma LR_fricke {y : ℝ} (hy : 0 < y) : LR (1 / (6 * y)) = LR y := by
  unfold LR
  rw [HR_fricke hy, ER_sub_period_fricke hy]
  have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hs6, hy.ne']

lemma deriv_LR_y0 : deriv LR y0 = 0 := by
  have hdiff : DifferentiableAt ℝ LR y0 :=
    (hasDerivAt_HR y0_pos).differentiableAt.mul
      ((hasDerivAt_ER y0_pos).differentiableAt.sub (differentiableAt_const _))
  have hφ : HasDerivAt (fun y : ℝ ↦ 1 / (6 * y)) (-1) y0 := by
    have h1 := (fricke_hasDerivWithinAt y0_pos univ).hasDerivAt Filter.univ_mem
    refine h1.congr_deriv ?_
    unfold y0
    have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs6]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  have hd_at : HasDerivAt LR (deriv LR y0) (1 / (6 * y0)) := by
    rw [inv_six_y0]; exact hdiff.hasDerivAt
  have hcomp : HasDerivAt (LR ∘ fun y : ℝ ↦ 1 / (6 * y)) (deriv LR y0 * (-1)) y0 :=
    hd_at.comp y0 hφ
  have heq : LR =ᶠ[nhds y0] (LR ∘ fun y : ℝ ↦ 1 / (6 * y)) := by
    filter_upwards [Ioi_mem_nhds y0_pos] with y hy
    exact (LR_fricke hy).symm
  have hder := (hcomp.congr_of_eventuallyEq heq).deriv
  linarith

lemma deriv_HR_y0 : deriv HR y0 = -(Real.sqrt 6 / 2) * HR y0 := by
  have hdiff : DifferentiableAt ℝ HR y0 := (hasDerivAt_HR y0_pos).differentiableAt
  have hφ : HasDerivAt (fun y : ℝ ↦ 1 / (6 * y)) (-1) y0 := by
    have h1 := (fricke_hasDerivWithinAt y0_pos univ).hasDerivAt Filter.univ_mem
    refine h1.congr_deriv ?_
    unfold y0
    have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs6]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  have hd_at : HasDerivAt HR (deriv HR y0) (1 / (6 * y0)) := by
    rw [inv_six_y0]; exact hdiff.hasDerivAt
  have hL : HasDerivAt (HR ∘ fun y : ℝ ↦ 1 / (6 * y)) (deriv HR y0 * (-1)) y0 :=
    hd_at.comp y0 hφ
  have hR : HasDerivAt (fun y ↦ Real.sqrt 6 * y * HR y)
      (Real.sqrt 6 * HR y0 + Real.sqrt 6 * y0 * deriv HR y0) y0 := by
    have h1 := (((hasDerivAt_id y0).const_mul (Real.sqrt 6)).mul hdiff.hasDerivAt)
    exact h1.congr_deriv (by dsimp only [id_eq]; ring)
  have heq : (HR ∘ fun y : ℝ ↦ 1 / (6 * y)) =ᶠ[nhds y0] fun y ↦ Real.sqrt 6 * y * HR y := by
    filter_upwards [Ioi_mem_nhds y0_pos] with y hy
    exact HR_fricke hy
  have hval := hL.unique (hR.congr_of_eventuallyEq heq)
  have hs6y0 : Real.sqrt 6 * y0 = 1 := by
    unfold y0
    exact mul_one_div_cancel (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [hs6y0, one_mul] at hval
  linarith

lemma deriv_tR_y0 : deriv tR y0 = 0 := by
  rw [(hasDerivAt_tR y0_pos).deriv]
  have h := rR_y0
  unfold rR at h
  have hu : uR y0 ≠ 0 := (uR_pos y0_pos).ne'
  have h72 : uR y0 ^ 2 - 72 * vR y0 ^ 2 = 0 := by
    have h1 : vR y0 * (6 * Real.sqrt 2) = uR y0 := by
      have := (div_eq_div_iff hu (by positivity)).mp h
      linarith
    have h2 := congrArg (fun z ↦ z ^ 2) h1
    simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h2
    linarith
  rw [h72, mul_zero]

lemma hasDerivAt_deriv_tR_y0 :
    ∃ d2 : ℝ, d2 < 0 ∧ HasDerivAt (deriv tR) d2 y0 := by
  let ψ : ℝ → ℝ := fun r ↦ r / (1 + 17 * r + 72 * r ^ 2)
  have hψ_d : ∀ r > 0, HasDerivAt ψ ((1 - 72 * r ^ 2) / (1 + 17 * r + 72 * r ^ 2) ^ 2) r := by
    intro r hr
    have hden : 0 < 1 + 17 * r + 72 * r ^ 2 := by positivity
    have hd_den : HasDerivAt (fun u ↦ 1 + 17 * u + 72 * u ^ 2) (17 + 144 * r) r := by
      have := ((hasDerivAt_const r (1 : ℝ)).add ((hasDerivAt_id r).const_mul 17)).add
        ((hasDerivAt_pow 2 r).const_mul 72)
      exact this.congr_deriv (by ring)
    have h1 := (hasDerivAt_id r).div hd_den hden.ne'
    exact h1.congr_deriv (by dsimp only [id_eq]; field_simp [hden.ne']; ring)
  have ht_deriv_eq : deriv tR =ᶠ[nhds y0]
      fun s ↦ ((1 - 72 * rR s ^ 2) / (1 + 17 * rR s + 72 * rR s ^ 2) ^ 2) * deriv rR s := by
    filter_upwards [Ioi_mem_nhds y0_pos] with s hs
    have ht_eq : tR =ᶠ[nhds s] fun u ↦ ψ (rR u) := by
      filter_upwards [Ioi_mem_nhds hs] with u hu; exact tR_eq_rR hu
    have hd := ((hψ_d (rR s) (rR_pos hs)).comp s (hasDerivAt_rR hs)).congr_of_eventuallyEq ht_eq
    rw [hd.deriv, (hasDerivAt_rR hs).deriv]
  have hr0_sq : 1 - 72 * rR y0 ^ 2 = 0 := by
    rw [rR_y0, one_div, inv_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hden0 : 0 < 1 + 17 * rR y0 + 72 * rR y0 ^ 2 := by
    have := rR_pos y0_pos; positivity
  have hr_d0 : HasDerivAt rR (deriv rR y0) y0 := (hasDerivAt_rR y0_pos).differentiableAt.hasDerivAt
  have hr_neg : deriv rR y0 < 0 := by
    rw [(hasDerivAt_rR y0_pos).deriv]
    have h1 : 0 < 2 * π * rR y0 * HR y0 ^ 2 :=
      mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) (rR_pos y0_pos)) (pow_pos (HR_pos y0_pos) 2)
    linarith
  have hd_r_d : DifferentiableAt ℝ (deriv rR) y0 := by
    have heq : deriv rR =ᶠ[nhds y0] fun s ↦ -2 * π * rR s * HR s ^ 2 := by
      filter_upwards [Ioi_mem_nhds y0_pos] with s hs; exact (hasDerivAt_rR hs).deriv
    exact ((((hasDerivAt_rR y0_pos).differentiableAt.const_mul _).mul
      ((hasDerivAt_HR y0_pos).differentiableAt.pow 2))).congr_of_eventuallyEq heq
  have hd_num : HasDerivAt (fun s ↦ 1 - 72 * rR s ^ 2) (-144 * rR y0 * deriv rR y0) y0 := by
    have := (hasDerivAt_const y0 (1 : ℝ)).sub (((hr_d0.pow 2).const_mul 72))
    exact this.congr_deriv (by ring)
  have hd_den : DifferentiableAt ℝ (fun s ↦ (1 + 17 * rR s + 72 * rR s ^ 2) ^ 2) y0 := by
    have hd := hr_d0.differentiableAt
    exact (((differentiableAt_const _).add (hd.const_mul 17)).add ((hd.pow 2).const_mul 72)).pow 2
  have hd_quot : HasDerivAt (fun s ↦ (1 - 72 * rR s ^ 2) / (1 + 17 * rR s + 72 * rR s ^ 2) ^ 2)
      ((-144 * rR y0 * deriv rR y0) / (1 + 17 * rR y0 + 72 * rR y0 ^ 2) ^ 2) y0 := by
    have h := hd_num.div hd_den.hasDerivAt (pow_pos hden0 2).ne'
    refine h.congr_deriv ?_
    rw [hr0_sq, zero_mul, sub_zero]
    field_simp [hden0.ne']
  have hd_prod := (hd_quot.mul hd_r_d.hasDerivAt).congr_of_eventuallyEq ht_deriv_eq
  refine ⟨((-144 * rR y0 * deriv rR y0) / (1 + 17 * rR y0 + 72 * rR y0 ^ 2) ^ 2) * deriv rR y0,
    ?_, ?_⟩
  · have hrp := rR_pos y0_pos
    have hsq : 0 < deriv rR y0 ^ 2 := sq_pos_of_neg hr_neg
    have hnum_neg : -144 * rR y0 * deriv rR y0 ^ 2 < 0 := by nlinarith
    have heq_val : ((-144 * rR y0 * deriv rR y0) / (1 + 17 * rR y0 + 72 * rR y0 ^ 2) ^ 2) *
        deriv rR y0 = (-144 * rR y0 * deriv rR y0 ^ 2) / (1 + 17 * rR y0 + 72 * rR y0 ^ 2) ^ 2 := by
      ring
    rw [heq_val]
    exact div_neg_of_neg_of_pos hnum_neg (pow_pos hden0 2)
  · refine hd_prod.congr_deriv ?_
    rw [hr0_sq, zero_div, zero_mul, add_zero]

lemma differentiableAt_deriv_LR_y0 : DifferentiableAt ℝ (deriv LR) y0 := by
  have heq : deriv LR =ᶠ[nhds y0]
      fun s ↦ (-2 * π * HR s * (g1R s + (1 / 12) * E2R s)) * (ER s - period) +
        HR s * (-4 * π ^ 2 * IR s) := by
    filter_upwards [Ioi_mem_nhds y0_pos] with s hs
    have hd := (hasDerivAt_HR hs).mul ((hasDerivAt_ER hs).sub_const period)
    exact hd.deriv
  have hE2_d := (hasDerivAt_E2R y0_pos).differentiableAt
  have hg1_d := (hasDerivAt_g1R y0_pos).differentiableAt
  have hH_d := (hasDerivAt_HR y0_pos).differentiableAt
  have hE_d := (hasDerivAt_ER y0_pos).differentiableAt
  have hI_d := (hasDerivAt_IR y0_pos).differentiableAt
  exact (((((hH_d.const_mul _).mul (hg1_d.add (hE2_d.const_mul _))).mul
    (hE_d.sub (differentiableAt_const _))).add
    (hH_d.mul (hI_d.const_mul _)))).congr_of_eventuallyEq heq

/-- **Key identification:** `alpha = period` (via sheet-swap regularity at `y₀ = 1 / √6`). -/
theorem alpha_eq_period : alpha = period := by
  obtain ⟨t2, ht2_neg, ht2_d⟩ := hasDerivAt_deriv_tR_y0
  have hL2_d := differentiableAt_deriv_LR_y0.hasDerivAt
  -- `deriv LR y / deriv tR y → deriv (deriv LR) y0 / t2` as `y → y0⁺`
  have hL_ratio : Tendsto (fun y ↦ deriv LR y / deriv tR y)
      (nhdsWithin y0 (Ioi y0)) (nhds (deriv (deriv LR) y0 / t2)) := by
    have hL_sl : Tendsto (fun y ↦ (deriv LR y - deriv LR y0) / (y - y0))
        (nhdsWithin y0 (Ioi y0)) (nhds (deriv (deriv LR) y0)) :=
      ((hasDerivAt_iff_tendsto_slope.mp hL2_d).mono_left
        (nhdsWithin_mono y0 fun _ hx ↦ ne_of_gt hx)).congr fun y ↦ by rw [slope_def_field]
    have ht_sl : Tendsto (fun y ↦ (deriv tR y - deriv tR y0) / (y - y0))
        (nhdsWithin y0 (Ioi y0)) (nhds t2) :=
      ((hasDerivAt_iff_tendsto_slope.mp ht2_d).mono_left
        (nhdsWithin_mono y0 fun _ hx ↦ ne_of_gt hx)).congr fun y ↦ by rw [slope_def_field]
    have hdiv := hL_sl.div ht_sl ht2_neg.ne
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hne : y - y0 ≠ 0 := (sub_pos.mpr hy).ne'
    dsimp only [Pi.div_apply]
    rw [deriv_LR_y0, deriv_tR_y0, sub_zero, sub_zero]
    field_simp [hne]
  -- `deriv HR y / deriv tR y → +∞` as `y → y0⁺`
  have hH_ratio : Tendsto (fun y ↦ deriv HR y / deriv tR y) (nhdsWithin y0 (Ioi y0)) atTop := by
    have hH_cont : ContinuousAt (deriv HR) y0 := by
      have heq : deriv HR =ᶠ[nhds y0] fun s ↦ -2 * π * HR s * (g1R s + (1 / 12) * E2R s) := by
        filter_upwards [Ioi_mem_nhds y0_pos] with s hs; exact (hasDerivAt_HR hs).deriv
      have hE2_c := (hasDerivAt_E2R y0_pos).continuousAt
      have hg1_c := (hasDerivAt_g1R y0_pos).continuousAt
      exact (((((hasDerivAt_HR y0_pos).continuousAt.const_mul _).mul
        (hg1_c.add (hE2_c.const_mul _)))).congr heq.symm)
    have hH_neg : deriv HR y0 < 0 := by
      rw [deriv_HR_y0]
      have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)
      have := HR_pos y0_pos
      nlinarith
    have ht_zero : Tendsto (fun y ↦ -deriv tR y)
        (nhdsWithin y0 (Ioi y0)) (nhdsWithin 0 (Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h := ht2_d.continuousAt.tendsto.neg.mono_left (nhdsWithin_le_nhds (s := Ioi y0))
        simpa [deriv_tR_y0] using h
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact neg_pos.mpr (deriv_tR_neg hy)
    have hinv_top : Tendsto (fun y ↦ (-deriv tR y)⁻¹) (nhdsWithin y0 (Ioi y0)) atTop :=
      tendsto_inv_nhdsGT_zero.comp ht_zero
    have hpos_lim : Tendsto (fun y ↦ -deriv HR y) (nhdsWithin y0 (Ioi y0)) (nhds (-deriv HR y0)) :=
      hH_cont.tendsto.neg.mono_left nhdsWithin_le_nhds
    have hmul := Tendsto.pos_mul_atTop (neg_pos.mpr hH_neg) hpos_lim hinv_top
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y _
    simp [div_eq_mul_inv]
  -- Uniform bound on `|deriv SB x - alpha * deriv SA x|` for `x ∈ (0, tMax)`
  obtain ⟨Cab, hCab_pos, hCab⟩ := exists_alpha_mul_A_sub_B_bound
  have hsum_ab : Summable (fun n : ℕ ↦ Cab * ((n : ℝ) * (10 / 338 : ℝ) ^ n)) := by
    have := (summable_pow_mul_geometric_real 1 (by norm_num : (0 : ℝ) ≤ 10 / 338)
      (by norm_num : (10 / 338 : ℝ) < 1)).mul_left Cab
    simpa only [pow_one] using this
  let K : ℝ := ∑' n : ℕ, Cab * ((n : ℝ) * (10 / 338 : ℝ) ^ n)
  have hdiff_bd : ∀ x ∈ Ioo 0 tMax, |deriv SB x - alpha * deriv SA x| ≤ K := by
    intro x hx
    have hSA_bd : ∀ n, |(A n : ℝ)| ≤ 1 * Rval ^ n := fun n ↦ by
      rw [abs_of_pos (A_pos n), one_mul]; exact A_le_Rval_pow n
    have hSB_bd : ∀ n, |(B n : ℝ)| ≤ alpha * Rval ^ n := fun n ↦ by
      rw [abs_of_nonneg (B_nonneg n)]; exact B_le_alpha_mul_Rval_pow n
    have hdA : deriv SA x = ∑' n : ℕ, (n : ℝ) * (A n : ℝ) * x ^ (n - 1) :=
      (hasDerivAt_powerSeries hSA_bd (by rw [abs_of_pos hx.1]; exact hx.2)).deriv
    have hdB : deriv SB x = ∑' n : ℕ, (n : ℝ) * (B n : ℝ) * x ^ (n - 1) :=
      (hasDerivAt_powerSeries hSB_bd (by rw [abs_of_pos hx.1]; exact hx.2)).deriv
    have hsA := summable_seq_deriv_mul_pow hSA_bd (by rw [abs_of_pos hx.1]; exact hx.2)
    have hsB := summable_seq_deriv_mul_pow hSB_bd (by rw [abs_of_pos hx.1]; exact hx.2)
    rw [hdB, hdA, ← tsum_mul_left, ← hsB.tsum_sub (hsA.mul_left alpha)]
    have hterm : ∀ n : ℕ, ‖(n : ℝ) * (B n : ℝ) * x ^ (n - 1) -
        alpha * ((n : ℝ) * (A n : ℝ) * x ^ (n - 1))‖ ≤ Cab * ((n : ℝ) * (10 / 338 : ℝ) ^ n) := by
      intro n
      rw [Real.norm_eq_abs, show (n : ℝ) * (B n : ℝ) * x ^ (n - 1) -
          alpha * ((n : ℝ) * (A n : ℝ) * x ^ (n - 1)) =
          -((n : ℝ) * (alpha * (A n : ℝ) - (B n : ℝ)) * x ^ (n - 1)) by ring,
        abs_neg, abs_mul, abs_mul, Nat.abs_cast, abs_of_pos (alpha_mul_A_sub_B_pos n),
        abs_of_pos (pow_pos hx.1 _)]
      have hx1 : x ^ (n - 1) ≤ 1 := pow_le_one₀ hx.1.le (hx.2.le.trans (tMax_lt_one_div_33.le.trans
        (by norm_num)))
      have hdiv : Cab / (338 / 10 : ℝ) ^ n = Cab * (10 / 338 : ℝ) ^ n := by
        rw [div_eq_mul_inv, ← inv_pow]; norm_num
      calc (n : ℝ) * (alpha * (A n : ℝ) - (B n : ℝ)) * x ^ (n - 1)
          ≤ (n : ℝ) * (Cab / (338 / 10 : ℝ) ^ n) * 1 := by
            have h1 := mul_le_mul_of_nonneg_left (hCab n) (Nat.cast_nonneg n)
            exact mul_le_mul h1 hx1 (pow_nonneg hx.1.le _) (by positivity)
        _ = Cab * ((n : ℝ) * (10 / 338 : ℝ) ^ n) := by rw [mul_one, hdiv]; ring
    have hs_norm : Summable (fun n : ℕ ↦ ‖(n : ℝ) * (B n : ℝ) * x ^ (n - 1) -
        alpha * ((n : ℝ) * (A n : ℝ) * x ^ (n - 1))‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsum_ab
    exact (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hs_norm).trans
      (hs_norm.tsum_le_tsum hterm hsum_ab)
  -- Express `deriv LR y / deriv tR y` on `y > y0`
  have hrel : ∀ y ∈ Ioi y0,
      deriv LR y / deriv tR y =
        (deriv SB (tR y) - alpha * deriv SA (tR y)) +
          (alpha - period) * (deriv HR y / deriv tR y) := by
    intro y hy
    have heq : LR =ᶠ[nhds y] fun s ↦ SB (tR s) - period * SA (tR s) := by
      filter_upwards [Ioi_mem_nhds hy] with s hs
      unfold LR
      rw [mul_sub, HR_mul_ER_eq_SB_tR hs, HR_eq_SA_tR hs]; ring
    have hty_mem : tR y ∈ Ioo 0 tMax := by
      rw [← tR_image_Ioi_y0]; exact ⟨y, hy, rfl⟩
    have hSA_bd : ∀ n, |(A n : ℝ)| ≤ 1 * Rval ^ n := fun n ↦ by
      rw [abs_of_pos (A_pos n), one_mul]; exact A_le_Rval_pow n
    have hSB_bd : ∀ n, |(B n : ℝ)| ≤ alpha * Rval ^ n := fun n ↦ by
      rw [abs_of_nonneg (B_nonneg n)]; exact B_le_alpha_mul_Rval_pow n
    have hdA : HasDerivAt SA (deriv SA (tR y)) (tR y) :=
      (hasDerivAt_powerSeries hSA_bd
        (by rw [abs_of_pos hty_mem.1]; exact hty_mem.2)).differentiableAt.hasDerivAt
    have hdB : HasDerivAt SB (deriv SB (tR y)) (tR y) :=
      (hasDerivAt_powerSeries hSB_bd
        (by rw [abs_of_pos hty_mem.1]; exact hty_mem.2)).differentiableAt.hasDerivAt
    have hd_t := (hasDerivAt_tR (y0_pos.trans hy)).differentiableAt.hasDerivAt
    have hd_LR := ((hdB.comp y hd_t).sub ((hdA.comp y hd_t).const_mul period)).congr_of_eventuallyEq
      heq
    have hHR_eq : HR =ᶠ[nhds y] fun s ↦ SA (tR s) := by
      filter_upwards [Ioi_mem_nhds hy] with s hs; exact HR_eq_SA_tR hs
    have hd_HR := (hdA.comp y hd_t).congr_of_eventuallyEq hHR_eq
    have htne : deriv tR y ≠ 0 := (deriv_tR_neg hy).ne
    rw [hd_LR.deriv, hd_HR.deriv]
    field_simp [htne]
    ring
  by_contra hne
  have hpos_ap : 0 < |alpha - period| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have htop : Tendsto (fun y ↦ |alpha - period| * (deriv HR y / deriv tR y))
      (nhdsWithin y0 (Ioi y0)) atTop :=
    Tendsto.const_mul_atTop hpos_ap hH_ratio
  have hfin : Tendsto (fun y ↦ |deriv LR y / deriv tR y| + K)
      (nhdsWithin y0 (Ioi y0)) (nhds (|deriv (deriv LR) y0 / t2| + K)) :=
    (hL_ratio.abs).add tendsto_const_nhds
  have hle_ev : ∀ᶠ y in nhdsWithin y0 (Ioi y0),
      |alpha - period| * (deriv HR y / deriv tR y) ≤ |deriv LR y / deriv tR y| + K := by
    have hH_pos_ev : ∀ᶠ y in nhdsWithin y0 (Ioi y0), 0 ≤ deriv HR y / deriv tR y :=
      hH_ratio.eventually (eventually_ge_atTop 0)
    filter_upwards [self_mem_nhdsWithin, hH_pos_ev] with y hy hHnn
    have hty_mem : tR y ∈ Ioo 0 tMax := by rw [← tR_image_Ioi_y0]; exact ⟨y, hy, rfl⟩
    have hr := hrel y hy
    have hkb := hdiff_bd (tR y) hty_mem
    have h1 : (alpha - period) * (deriv HR y / deriv tR y) =
        deriv LR y / deriv tR y - (deriv SB (tR y) - alpha * deriv SA (tR y)) := by linarith
    have h2 : |alpha - period| * (deriv HR y / deriv tR y) =
        |(alpha - period) * (deriv HR y / deriv tR y)| := by
      rw [abs_mul, abs_of_nonneg hHnn]
    rw [h2, h1]
    exact (abs_sub _ _).trans (add_le_add le_rfl hkb)
  have hlt_ev : ∀ᶠ y in nhdsWithin y0 (Ioi y0),
      |deriv LR y / deriv tR y| + K < |deriv (deriv LR) y0 / t2| + K + 1 :=
    hfin.eventually (Iio_mem_nhds (by linarith))
  have hgt_ev : ∀ᶠ y in nhdsWithin y0 (Ioi y0),
      |deriv (deriv LR) y0 / t2| + K + 1 < |alpha - period| * (deriv HR y / deriv tR y) :=
    htop.eventually (eventually_gt_atTop _)
  obtain ⟨y, h1, h2, h3⟩ := (hle_ev.and (hlt_ev.and hgt_ev)).exists
  linarith

/-- **Conjunct 4:** `A (n + 1) / B (n + 1) → period⁻¹`. -/
theorem tendsto_A_div_B_period_inv :
    Tendsto (fun n : ℕ ↦ (A (n + 1) : ℝ) / (B (n + 1) : ℝ)) atTop (nhds period⁻¹) := by
  have hBA : Tendsto (fun n : ℕ ↦ (B (n + 1) : ℝ) / (A (n + 1) : ℝ)) atTop (nhds period) := by
    rw [← alpha_eq_period]
    exact tendsto_B_div_A_alpha.comp (tendsto_add_atTop_nat 1)
  have hinv := hBA.inv₀ period_pos.ne'
  refine hinv.congr fun n ↦ ?_
  rw [inv_div]

end RealAxisAndODE

/-! ### Section 7: Polynomial `q`-approximations, `4ⁿ` & `lcm(1..n)²` denominators, and
`Irrational period` (Conjunct 3) -/

section Irrationality

open MeasureTheory Set
open scoped Real

/-- `f(y) = P(q(y)) + O(q(y)^{N+1})` as `y → +∞`, for a rational polynomial `P ∈ ℚ[X]`. -/
def HasQPolyApprox (f : ℝ → ℝ) (P : Polynomial ℚ) (N : ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ y : ℝ in atTop, |f y - Polynomial.aeval (qReal y) P| ≤ C * qReal y ^ (N + 1)

/-- All coefficients of `P ∈ ℚ[X]` are integers. -/
def HasIntCoeffs (P : Polynomial ℚ) : Prop :=
  ∀ k : ℕ, ∃ z : ℤ, P.coeff k = z

/-- `4^k · P.coeff k ∈ ℤ` for all `k`. -/
def HasFourPowIntCoeffs (P : Polynomial ℚ) : Prop :=
  ∀ k : ℕ, ∃ z : ℤ, (4 : ℚ) ^ k * P.coeff k = z

/-- `4^k · D² · P.coeff k ∈ ℤ` for all `k ≤ N`. -/
def HasScaledIntCoeffs (D N : ℕ) (P : Polynomial ℚ) : Prop :=
  ∀ k ≤ N, ∃ z : ℤ, (4 : ℚ) ^ k * (D : ℚ) ^ 2 * P.coeff k = z

lemma HasIntCoeffs.zero : HasIntCoeffs 0 := fun k ↦ ⟨0, by simp⟩
lemma HasIntCoeffs.one : HasIntCoeffs 1 := fun k ↦ by
  by_cases hk : k = 0
  · subst hk; exact ⟨1, by simp⟩
  · exact ⟨0, by simp [Polynomial.coeff_one, hk]⟩

lemma HasIntCoeffs.X : HasIntCoeffs Polynomial.X := fun k ↦ by
  by_cases hk : k = 1
  · subst hk; exact ⟨1, by simp⟩
  · exact ⟨0, by simp [Polynomial.coeff_X, Ne.symm hk]⟩

lemma HasIntCoeffs.C_int (z : ℤ) : HasIntCoeffs (Polynomial.C (z : ℚ)) := fun k ↦ by
  by_cases hk : k = 0
  · subst hk; exact ⟨z, by simp⟩
  · exact ⟨0, by rw [Polynomial.coeff_C, if_neg hk]; simp⟩

lemma HasIntCoeffs.add {P Q : Polynomial ℚ} (hP : HasIntCoeffs P) (hQ : HasIntCoeffs Q) :
    HasIntCoeffs (P + Q) := fun k ↦ by
  obtain ⟨a, ha⟩ := hP k; obtain ⟨b, hb⟩ := hQ k
  exact ⟨a + b, by rw [Polynomial.coeff_add, ha, hb]; push_cast; rfl⟩

lemma HasIntCoeffs.sub {P Q : Polynomial ℚ} (hP : HasIntCoeffs P) (hQ : HasIntCoeffs Q) :
    HasIntCoeffs (P - Q) := fun k ↦ by
  obtain ⟨a, ha⟩ := hP k; obtain ⟨b, hb⟩ := hQ k
  exact ⟨a - b, by rw [Polynomial.coeff_sub, ha, hb]; push_cast; rfl⟩

lemma HasIntCoeffs.mul {P Q : Polynomial ℚ} (hP : HasIntCoeffs P) (hQ : HasIntCoeffs Q) :
    HasIntCoeffs (P * Q) := fun k ↦ by
  rw [Polynomial.coeff_mul]
  choose zP hzP using hP
  choose zQ hzQ using hQ
  refine ⟨∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, zP p.1 * zQ p.2, ?_⟩
  push_cast
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hzP p.1, hzQ p.2]

lemma HasIntCoeffs.pow {P : Polynomial ℚ} (hP : HasIntCoeffs P) (n : ℕ) :
    HasIntCoeffs (P ^ n) := by
  induction n with
  | zero => exact HasIntCoeffs.one
  | succ n ih => rw [pow_succ]; exact ih.mul hP

lemma HasIntCoeffs.finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ)
    (hf : ∀ i ∈ s, HasIntCoeffs (f i)) : HasIntCoeffs (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasIntCoeffs.zero
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma HasIntCoeffs.finset_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ)
    (hf : ∀ i ∈ s, HasIntCoeffs (f i)) : HasIntCoeffs (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasIntCoeffs.one
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma HasIntCoeffs.toFourPow {P : Polynomial ℚ} (hP : HasIntCoeffs P) :
    HasFourPowIntCoeffs P := fun k ↦ by
  obtain ⟨z, hz⟩ := hP k
  exact ⟨(4 : ℤ) ^ k * z, by rw [hz]; push_cast; rfl⟩

lemma HasFourPowIntCoeffs.mul {P Q : Polynomial ℚ}
    (hP : HasFourPowIntCoeffs P) (hQ : HasFourPowIntCoeffs Q) :
    HasFourPowIntCoeffs (P * Q) := fun k ↦ by
  rw [Polynomial.coeff_mul, Finset.mul_sum]
  choose zP hzP using hP
  choose zQ hzQ using hQ
  refine ⟨∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, zP p.1 * zQ p.2, ?_⟩
  push_cast
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hsum : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [← hsum, pow_add, ← hzP p.1, ← hzQ p.2]
  ring

lemma HasFourPowIntCoeffs.mul_scaled {D N : ℕ} {P Q : Polynomial ℚ}
    (hP : HasFourPowIntCoeffs P) (hQ : HasScaledIntCoeffs D N Q) :
    HasScaledIntCoeffs D N (P * Q) := fun k hk ↦ by
  rw [Polynomial.coeff_mul, Finset.mul_sum]
  have hterm : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal k,
      ∃ z : ℤ, (4 : ℚ) ^ k * (D : ℚ) ^ 2 * (P.coeff p.1 * Q.coeff p.2) = z := by
    intro p hp
    have hsum : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    obtain ⟨zP, hzP⟩ := hP p.1
    obtain ⟨zQ, hzQ⟩ := hQ p.2 (by omega)
    refine ⟨zP * zQ, ?_⟩
    rw [← hsum, pow_add]
    have hrew : (4 : ℚ) ^ p.1 * (4 : ℚ) ^ p.2 * (D : ℚ) ^ 2 * (P.coeff p.1 * Q.coeff p.2) =
        ((4 : ℚ) ^ p.1 * P.coeff p.1) * ((4 : ℚ) ^ p.2 * (D : ℚ) ^ 2 * Q.coeff p.2) := by ring
    rw [hrew, hzP, hzQ]
    push_cast; rfl
  choose zf hzf using hterm
  refine ⟨∑ p ∈ (Finset.HasAntidiagonal.antidiagonal k).attach, zf p.1 p.2, ?_⟩
  rw [← Finset.sum_attach (Finset.HasAntidiagonal.antidiagonal k)]
  push_cast
  exact Finset.sum_congr rfl fun p _ ↦ hzf p.1 p.2

/-! #### Basic closure and uniqueness of `HasQPolyApprox` -/

lemma aeval_eq_sum_range (P : Polynomial ℚ) (x : ℝ) :
    Polynomial.aeval x P =
      ∑ k ∈ Finset.range (P.natDegree + 1), (P.coeff k : ℝ) * x ^ k := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eq_ratCast]

lemma aeval_qReal_tendsto (P : Polynomial ℚ) :
    Tendsto (fun y ↦ Polynomial.aeval (qReal y) P) atTop (nhds (P.coeff 0 : ℝ)) := by
  have hsum : Tendsto (fun y ↦ ∑ k ∈ Finset.range (P.natDegree + 1),
      (P.coeff k : ℝ) * qReal y ^ k) atTop
      (nhds (∑ k ∈ Finset.range (P.natDegree + 1),
        (P.coeff k : ℝ) * (0 : ℝ) ^ k)) :=
    tendsto_finsetSum _ fun k _ ↦ (qReal_tendsto_zero.pow k).const_mul (P.coeff k : ℝ)
  have hval : ∑ k ∈ Finset.range (P.natDegree + 1), (P.coeff k : ℝ) * (0 : ℝ) ^ k =
      (P.coeff 0 : ℝ) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [zero_pow hk]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
  rw [hval] at hsum
  exact hsum.congr fun y ↦ (aeval_eq_sum_range P (qReal y)).symm

lemma aeval_qReal_bounded (P : Polynomial ℚ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ y : ℝ in atTop, |Polynomial.aeval (qReal y) P| ≤ M := by
  refine ⟨|(P.coeff 0 : ℝ)| + 1, by positivity, ?_⟩
  have h := (aeval_qReal_tendsto P).eventually (Metric.ball_mem_nhds _ one_pos)
  filter_upwards [h] with y hy
  rw [Real.dist_eq] at hy
  have htri : |Polynomial.aeval (qReal y) P| ≤
      |Polynomial.aeval (qReal y) P - (P.coeff 0 : ℝ)| + |(P.coeff 0 : ℝ)| := by
    simpa using abs_add_le (Polynomial.aeval (qReal y) P - (P.coeff 0 : ℝ)) (P.coeff 0 : ℝ)
  linarith

lemma aeval_qReal_le_of_X_pow_dvd {m : ℕ} {P : Polynomial ℚ} (hdvd : Polynomial.X ^ m ∣ P) :
    ∃ C : ℝ, ∀ᶠ y : ℝ in atTop, |Polynomial.aeval (qReal y) P| ≤ C * qReal y ^ m := by
  obtain ⟨Q, rfl⟩ := hdvd
  obtain ⟨M, _, hM⟩ := aeval_qReal_bounded Q
  refine ⟨M, ?_⟩
  filter_upwards [hM] with y hy
  rw [map_mul, map_pow, Polynomial.aeval_X, abs_mul, abs_of_pos (pow_pos (qReal_pos y) m)]
  nlinarith [pow_pos (qReal_pos y) m]

lemma HasQPolyApprox.congr_eventually {f g : ℝ → ℝ} {P : Polynomial ℚ} {N : ℕ}
    (hf : HasQPolyApprox f P N) (heq : f =ᶠ[atTop] g) : HasQPolyApprox g P N := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, ?_⟩
  filter_upwards [hC, heq] with y hy hfg
  rwa [← hfg]

lemma HasQPolyApprox.one (N : ℕ) : HasQPolyApprox (fun _ ↦ (1 : ℝ)) 1 N :=
  ⟨0, Eventually.of_forall fun y ↦ by simp⟩

lemma HasQPolyApprox.qReal_X (N : ℕ) : HasQPolyApprox qReal Polynomial.X N :=
  ⟨0, Eventually.of_forall fun y ↦ by simp⟩

lemma HasQPolyApprox.add {f g : ℝ → ℝ} {P Q : Polynomial ℚ} {N : ℕ}
    (hf : HasQPolyApprox f P N) (hg : HasQPolyApprox g Q N) :
    HasQPolyApprox (fun y ↦ f y + g y) (P + Q) N := by
  obtain ⟨C1, h1⟩ := hf; obtain ⟨C2, h2⟩ := hg
  refine ⟨C1 + C2, ?_⟩
  filter_upwards [h1, h2] with y hy1 hy2
  rw [map_add]
  have hrew : f y + g y - (Polynomial.aeval (qReal y) P + Polynomial.aeval (qReal y) Q) =
      (f y - Polynomial.aeval (qReal y) P) + (g y - Polynomial.aeval (qReal y) Q) := by ring
  rw [hrew]
  exact (abs_add_le _ _).trans (by linarith)

lemma HasQPolyApprox.sub {f g : ℝ → ℝ} {P Q : Polynomial ℚ} {N : ℕ}
    (hf : HasQPolyApprox f P N) (hg : HasQPolyApprox g Q N) :
    HasQPolyApprox (fun y ↦ f y - g y) (P - Q) N := by
  obtain ⟨C1, h1⟩ := hf; obtain ⟨C2, h2⟩ := hg
  refine ⟨C1 + C2, ?_⟩
  filter_upwards [h1, h2] with y hy1 hy2
  rw [map_sub]
  have hrew : f y - g y - (Polynomial.aeval (qReal y) P - Polynomial.aeval (qReal y) Q) =
      (f y - Polynomial.aeval (qReal y) P) - (g y - Polynomial.aeval (qReal y) Q) := by ring
  rw [hrew]
  exact (abs_sub _ _).trans (by linarith)

lemma HasQPolyApprox.const_mul {f : ℝ → ℝ} {P : Polynomial ℚ} {N : ℕ} (c : ℚ)
    (hf : HasQPolyApprox f P N) :
    HasQPolyApprox (fun y ↦ (c : ℝ) * f y) (Polynomial.C c * P) N := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨|(c : ℝ)| * C, ?_⟩
  filter_upwards [hC] with y hy
  rw [map_mul, Polynomial.aeval_C, eq_ratCast, ← mul_sub, abs_mul]
  calc |(c : ℝ)| * |f y - Polynomial.aeval (qReal y) P|
      ≤ |(c : ℝ)| * (C * qReal y ^ (N + 1)) := mul_le_mul_of_nonneg_left hy (abs_nonneg _)
    _ = |(c : ℝ)| * C * qReal y ^ (N + 1) := by ring

lemma HasQPolyApprox.mul {f g : ℝ → ℝ} {P Q : Polynomial ℚ} {N : ℕ}
    (hf : HasQPolyApprox f P N) (hg : HasQPolyApprox g Q N) :
    HasQPolyApprox (fun y ↦ f y * g y) (P * Q) N := by
  obtain ⟨C1, h1⟩ := hf; obtain ⟨C2, h2⟩ := hg
  obtain ⟨MP, hMP_pos, hMP⟩ := aeval_qReal_bounded P
  obtain ⟨MQ, hMQ_pos, hMQ⟩ := aeval_qReal_bounded Q
  refine ⟨(MQ + max C2 0) * max C1 0 + MP * max C2 0, ?_⟩
  filter_upwards [h1, h2, hMP, hMQ, qReal_eventually_le_half] with y hy1 hy2 hP hQ hq
  have hqnn : 0 ≤ qReal y ^ (N + 1) := pow_nonneg (qReal_pos y).le _
  have hq1 : qReal y ^ (N + 1) ≤ 1 := pow_le_one₀ (qReal_pos y).le (hq.trans (by norm_num))
  have hg_bd : |g y| ≤ MQ + max C2 0 := by
    have htri : |g y| ≤ |g y - Polynomial.aeval (qReal y) Q| + |Polynomial.aeval (qReal y) Q| := by
      simpa using abs_add_le (g y - Polynomial.aeval (qReal y) Q) (Polynomial.aeval (qReal y) Q)
    have h2' : |g y - Polynomial.aeval (qReal y) Q| ≤ max C2 0 :=
      hy2.trans ((mul_le_mul_of_nonneg_right (le_max_left C2 0) hqnn).trans
        (mul_le_of_le_one_right (le_max_right C2 0) hq1))
    linarith
  have h1' : |f y - Polynomial.aeval (qReal y) P| ≤ max C1 0 * qReal y ^ (N + 1) :=
    hy1.trans (mul_le_mul_of_nonneg_right (le_max_left C1 0) hqnn)
  have h2' : |g y - Polynomial.aeval (qReal y) Q| ≤ max C2 0 * qReal y ^ (N + 1) :=
    hy2.trans (mul_le_mul_of_nonneg_right (le_max_left C2 0) hqnn)
  rw [map_mul]
  have hrew : f y * g y - Polynomial.aeval (qReal y) P * Polynomial.aeval (qReal y) Q =
      (f y - Polynomial.aeval (qReal y) P) * g y +
        Polynomial.aeval (qReal y) P * (g y - Polynomial.aeval (qReal y) Q) := by ring
  rw [hrew]
  have ht1 : |(f y - Polynomial.aeval (qReal y) P) * g y| ≤
      (MQ + max C2 0) * max C1 0 * qReal y ^ (N + 1) := by
    rw [abs_mul, mul_comm (MQ + max C2 0), mul_assoc]
    have hm := mul_le_mul h1' hg_bd (abs_nonneg _)
      (mul_nonneg (le_max_right C1 0) hqnn)
    linarith
  have ht2 : |Polynomial.aeval (qReal y) P * (g y - Polynomial.aeval (qReal y) Q)| ≤
      MP * max C2 0 * qReal y ^ (N + 1) := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul hP h2' (abs_nonneg _) hMP_pos.le
  exact (abs_add_le _ _).trans (by linarith)

lemma HasQPolyApprox.pow {f : ℝ → ℝ} {P : Polynomial ℚ} {N : ℕ}
    (hf : HasQPolyApprox f P N) (k : ℕ) :
    HasQPolyApprox (fun y ↦ f y ^ k) (P ^ k) N := by
  induction k with
  | zero => simpa using HasQPolyApprox.one N
  | succ k ih =>
      have h := ih.mul hf
      simpa only [pow_succ] using h

lemma HasQPolyApprox.of_coeff_eq {f : ℝ → ℝ} {P Q : Polynomial ℚ} {N : ℕ}
    (hf : HasQPolyApprox f P N) (hcoeff : ∀ k ≤ N, P.coeff k = Q.coeff k) :
    HasQPolyApprox f Q N := by
  have hdvd : Polynomial.X ^ (N + 1) ∣ P - Q := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, hcoeff d (Nat.lt_succ_iff.mp hd), sub_self]
  obtain ⟨C1, h1⟩ := hf
  obtain ⟨C2, h2⟩ := aeval_qReal_le_of_X_pow_dvd hdvd
  refine ⟨C1 + C2, ?_⟩
  filter_upwards [h1, h2] with y hy1 hy2
  have hrew : f y - Polynomial.aeval (qReal y) Q =
      (f y - Polynomial.aeval (qReal y) P) + Polynomial.aeval (qReal y) (P - Q) := by
    rw [map_sub]; ring
  rw [hrew]
  exact (abs_add_le _ _).trans (by linarith)

/-- Uniqueness of polynomial `q`-expansion coefficients up to order `N`. -/
lemma HasQPolyApprox.coeff_eq {f : ℝ → ℝ} {P Q : Polynomial ℚ} {N : ℕ}
    (hP : HasQPolyApprox f P N) (hQ : HasQPolyApprox f Q N) :
    ∀ k ≤ N, P.coeff k = Q.coeff k := by
  let R : Polynomial ℚ := P - Q
  have hR0 : HasQPolyApprox (fun _ ↦ (0 : ℝ)) R N := by
    have h := hP.sub hQ
    simpa [R] using h
  let Rlo : Polynomial ℚ := ∑ k ∈ Finset.range (N + 1), Polynomial.C (R.coeff k) * Polynomial.X ^ k
  have hRlo_coeff : ∀ k ≤ N, R.coeff k = Rlo.coeff k := fun k hk ↦ by
    dsimp only [Rlo]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
    · intro j _ hjk
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hjk), mul_zero]
    · intro hk'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hk'
  have hRlo : HasQPolyApprox (fun _ ↦ (0 : ℝ)) Rlo N := hR0.of_coeff_eq hRlo_coeff
  obtain ⟨C, hC⟩ := hRlo
  have hzero : ∀ j ≤ N, ((R.coeff j : ℚ) : ℂ) = 0 :=
    coeff_eq_zero_of_sum_mul_qReal_bound (N := N) (a := fun j ↦ ((R.coeff j : ℚ) : ℂ)) ⟨C, by
      filter_upwards [hC] with y hy
      have heval : (∑ j ∈ Finset.range (N + 1), ((R.coeff j : ℚ) : ℂ) * qC y ^ j) =
          ((Polynomial.aeval (qReal y) Rlo : ℝ) : ℂ) := by
        dsimp only [Rlo]
        rw [map_sum]
        push_cast
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, Polynomial.aeval_C, eq_ratCast, map_pow, Polynomial.aeval_X]
        simp [qC]
      rw [heval, Complex.norm_real, Real.norm_eq_abs]
      simpa using hy⟩
  intro k hk
  have hck : R.coeff k = 0 := by exact_mod_cast hzero k hk
  rw [Polynomial.coeff_sub] at hck
  exact sub_eq_zero.mp hck

/-! #### Inversion preserving integer coefficients -/

lemma geom_sum_one_sub_mul (Δ : Polynomial ℚ) (N : ℕ) :
    (1 - Δ) * ∑ k ∈ Finset.range (N + 1), Δ ^ k = 1 - Δ ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring

lemma HasQPolyApprox.inv_int {f : ℝ → ℝ} {P : Polynomial ℚ} {N : ℕ}
    (hf : HasQPolyApprox f P N) (hP : HasIntCoeffs P) (hP0 : P.coeff 0 = 1) :
    ∃ Q : Polynomial ℚ, HasQPolyApprox (fun y ↦ (f y)⁻¹) Q N ∧
      HasIntCoeffs Q ∧ Q.coeff 0 = 1 := by
  let Δ : Polynomial ℚ := 1 - P
  have hΔ_int : HasIntCoeffs Δ := HasIntCoeffs.one.sub hP
  have hΔ0 : Δ.coeff 0 = 0 := by simp [Δ, hP0]
  have hXdvd : Polynomial.X ∣ Δ := by
    rw [← pow_one Polynomial.X, Polynomial.X_pow_dvd_iff]
    intro d hd; have : d = 0 := by omega
    subst this; exact hΔ0
  let Q : Polynomial ℚ := ∑ k ∈ Finset.range (N + 1), Δ ^ k
  have hQ_int : HasIntCoeffs Q :=
    HasIntCoeffs.finset_sum _ _ fun k _ ↦ hΔ_int.pow k
  have hQ0 : Q.coeff 0 = 1 := by
    dsimp only [Q]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have hdvd_k : Polynomial.X ^ 1 ∣ Δ ^ k :=
        (pow_dvd_pow_of_dvd hXdvd 1).trans (pow_dvd_pow Δ hk1)
      exact (Polynomial.X_pow_dvd_iff.mp hdvd_k) 0 zero_lt_one
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0
  have hPQ : 1 - P * Q = Δ ^ (N + 1) := by
    have hPeq : P = 1 - Δ := by simp [Δ]
    rw [hPeq, geom_sum_one_sub_mul]
    ring
  have hdvd_err : Polynomial.X ^ (N + 1) ∣ 1 - P * Q := by
    rw [hPQ]; exact pow_dvd_pow_of_dvd hXdvd (N + 1)
  obtain ⟨C1, h1⟩ := hf
  obtain ⟨C2, h2⟩ := aeval_qReal_le_of_X_pow_dvd hdvd_err
  obtain ⟨MQ, hMQ_pos, hMQ⟩ := aeval_qReal_bounded Q
  have hf_lim : Tendsto f atTop (nhds 1) := by
    have hP_lim : Tendsto (fun y ↦ Polynomial.aeval (qReal y) P) atTop (nhds 1) := by
      simpa [hP0] using aeval_qReal_tendsto P
    have herr : Tendsto (fun y ↦ f y - Polynomial.aeval (qReal y) P) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero_norm' ?_
        ((qReal_tendsto_zero.pow (N + 1)).const_mul C1 |>.trans_eq (by simp))
      filter_upwards [h1] with y hy; simpa using hy
    simpa using herr.add hP_lim
  have hf_ge : ∀ᶠ y : ℝ in atTop, 1 / 2 ≤ f y :=
    hf_lim.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  refine ⟨Q, ⟨2 * (C2 + max C1 0 * MQ), ?_⟩, hQ_int, hQ0⟩
  filter_upwards [h1, h2, hMQ, hf_ge] with y hy1 hy2 hQb hfy
  have hfy_pos : 0 < f y := by linarith
  have hrew : (f y)⁻¹ - Polynomial.aeval (qReal y) Q =
      ((1 - Polynomial.aeval (qReal y) P * Polynomial.aeval (qReal y) Q) +
        (Polynomial.aeval (qReal y) P - f y) * Polynomial.aeval (qReal y) Q) / f y := by
    field_simp [hfy_pos.ne']; ring
  rw [hrew, abs_div, abs_of_pos hfy_pos]
  have hnum1 : |1 - Polynomial.aeval (qReal y) P * Polynomial.aeval (qReal y) Q| ≤
      C2 * qReal y ^ (N + 1) := by
    simpa [map_sub, map_one, map_mul] using hy2
  have hnum2 : |(Polynomial.aeval (qReal y) P - f y) * Polynomial.aeval (qReal y) Q| ≤
      max C1 0 * MQ * qReal y ^ (N + 1) := by
    rw [abs_mul, abs_sub_comm]
    have hqnn : 0 ≤ qReal y ^ (N + 1) := pow_nonneg (qReal_pos y).le _
    have h1' : |f y - Polynomial.aeval (qReal y) P| ≤ max C1 0 * qReal y ^ (N + 1) :=
      hy1.trans (mul_le_mul_of_nonneg_right (le_max_left C1 0) hqnn)
    have hm := mul_le_mul h1' hQb (abs_nonneg _) (mul_nonneg (le_max_right C1 0) hqnn)
    linarith
  have hnum : |(1 - Polynomial.aeval (qReal y) P * Polynomial.aeval (qReal y) Q) +
      (Polynomial.aeval (qReal y) P - f y) * Polynomial.aeval (qReal y) Q| ≤
      (C2 + max C1 0 * MQ) * qReal y ^ (N + 1) :=
    (abs_add_le _ _).trans (by linarith)
  rw [div_le_iff₀ hfy_pos]
  have hnn : 0 ≤ (C2 + max C1 0 * MQ) * qReal y ^ (N + 1) :=
    (abs_nonneg _).trans hnum
  nlinarith

/-! #### Square root preserving `4^k` denominators (`√(1 + Δ)`) -/

/-- Integer Catalan-scaled coefficients for `√(1 + x) = 1 + ∑_{k ≥ 1} (2 · sqrtInt k / 4^k) x^k`. -/
def sqrtInt : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => - ∑ j ∈ (Finset.range (n + 1)).attach,
      sqrtInt (j.1 + 1) * sqrtInt (n + 1 - j.1)
termination_by n => n
decreasing_by
  · have := Finset.mem_range.mp j.2; omega
  · have := Finset.mem_range.mp j.2; omega

lemma sqrtInt_succ_succ (n : ℕ) :
    sqrtInt (n + 2) = - ∑ j ∈ Finset.range (n + 1), sqrtInt (j + 1) * sqrtInt (n + 1 - j) := by
  rw [sqrtInt, ← Finset.sum_attach (Finset.range (n + 1))]

/-- Rational Taylor coefficients of `√(1 + x)`. -/
def sqrtRat (k : ℕ) : ℚ :=
  if k = 0 then 1 else (2 * (sqrtInt k : ℚ)) / (4 : ℚ) ^ k

lemma four_pow_mul_sqrtRat_int (k : ℕ) : ∃ z : ℤ, (4 : ℚ) ^ k * sqrtRat k = z := by
  by_cases hk : k = 0
  · subst hk; exact ⟨1, by simp [sqrtRat]⟩
  · refine ⟨2 * sqrtInt k, ?_⟩
    simp only [sqrtRat, if_neg hk]
    have h4 : ((4 : ℚ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
    push_cast
    field_simp [h4]

lemma sqrtRat_conv (m : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, sqrtRat p.1 * sqrtRat p.2 =
      if m = 0 then 1 else if m = 1 then 1 else 0 := by
  match m with
  | 0 => simp [sqrtRat]
  | 1 =>
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ sqrtRat i * sqrtRat j) 1]
      simp [Finset.sum_range_succ, sqrtRat, sqrtInt]; norm_num
  | n + 2 =>
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
        Nat.reduceEqDiff]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ sqrtRat i * sqrtRat j) (n + 2)]
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have h0 : sqrtRat 0 * sqrtRat (n + 2) = (2 * (sqrtInt (n + 2) : ℚ)) / (4 : ℚ) ^ (n + 2) := by
        simp [sqrtRat]
      have hlast : sqrtRat (n + 2) * sqrtRat 0 =
          (2 * (sqrtInt (n + 2) : ℚ)) / (4 : ℚ) ^ (n + 2) := by
        simp [sqrtRat]
      have hmid : ∑ j ∈ Finset.range (n + 1), sqrtRat (j + 1) * sqrtRat (n + 2 - (j + 1)) =
          (4 : ℚ) / (4 : ℚ) ^ (n + 2) *
            ∑ j ∈ Finset.range (n + 1), (sqrtInt (j + 1) : ℚ) * (sqrtInt (n + 1 - j) : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : n + 2 - (j + 1) = n + 1 - j := by omega
        have hne1 : j + 1 ≠ 0 := Nat.succ_ne_zero j
        have hne2 : n + 1 - j ≠ 0 := by omega
        rw [hsub]
        simp only [sqrtRat, if_neg hne1, if_neg hne2]
        have hpow : (4 : ℚ) ^ (j + 1) * (4 : ℚ) ^ (n + 1 - j) = (4 : ℚ) ^ (n + 2) := by
          rw [← pow_add]; congr 1; omega
        have h4a : (4 : ℚ) ^ (j + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
        have h4b : (4 : ℚ) ^ (n + 1 - j) ≠ 0 := pow_ne_zero _ (by norm_num)
        rw [← hpow]
        field_simp [h4a, h4b]
        ring
      simp only [Nat.sub_zero, Nat.sub_self]
      rw [h0, hlast, hmid]
      have hdef : (sqrtInt (n + 2) : ℚ) =
          - ∑ j ∈ Finset.range (n + 1), (sqrtInt (j + 1) : ℚ) * (sqrtInt (n + 1 - j) : ℚ) := by
        rw [sqrtInt_succ_succ]
        simp only [Int.cast_neg, Int.cast_sum, Int.cast_mul]
      rw [hdef]
      ring

lemma HasQPolyApprox.sqrt_fourPow {f : ℝ → ℝ} {P : Polynomial ℚ} {N : ℕ}
    (hf : HasQPolyApprox f P N) (hP : HasIntCoeffs P) (hP0 : P.coeff 0 = 1) :
    ∃ Q : Polynomial ℚ, HasQPolyApprox (fun y ↦ Real.sqrt (f y)) Q N ∧
      HasFourPowIntCoeffs Q ∧ Q.coeff 0 = 1 := by
  let Δ : Polynomial ℚ := P - 1
  have hΔ_int : HasIntCoeffs Δ := hP.sub HasIntCoeffs.one
  have hΔ0 : Δ.coeff 0 = 0 := by simp [Δ, hP0]
  have hXdvd : Polynomial.X ∣ Δ := by
    rw [← pow_one Polynomial.X, Polynomial.X_pow_dvd_iff]
    intro d hd; have : d = 0 := by omega
    subst this; exact hΔ0
  let Q : Polynomial ℚ := ∑ k ∈ Finset.range (N + 1), Polynomial.C (sqrtRat k) * Δ ^ k
  have hQ_4 : HasFourPowIntCoeffs Q := by
    intro k
    dsimp only [Q]
    rw [Polynomial.finsetSum_coeff, Finset.mul_sum]
    have hterm : ∀ j ∈ Finset.range (N + 1),
        ∃ z : ℤ, (4 : ℚ) ^ k * (Polynomial.C (sqrtRat j) * Δ ^ j).coeff k = z := by
      intro j _
      rw [Polynomial.coeff_C_mul]
      by_cases hkj : k < j
      · have hdvd : Polynomial.X ^ j ∣ Δ ^ j := pow_dvd_pow_of_dvd hXdvd j
        have hc0 : (Δ ^ j).coeff k = 0 := (Polynomial.X_pow_dvd_iff.mp hdvd) k hkj
        exact ⟨0, by simp [hc0]⟩
      · have hjk : j ≤ k := not_lt.mp hkj
        obtain ⟨z1, hz1⟩ := four_pow_mul_sqrtRat_int j
        obtain ⟨z2, hz2⟩ := (hΔ_int.pow j) k
        refine ⟨(4 : ℤ) ^ (k - j) * z1 * z2, ?_⟩
        have hpow : (4 : ℚ) ^ k = (4 : ℚ) ^ (k - j) * (4 : ℚ) ^ j := by
          rw [← pow_add]; congr 1; omega
        rw [hpow, mul_assoc, ← mul_assoc ((4 : ℚ) ^ j), hz1, hz2]
        push_cast; ring
    choose zf hzf using hterm
    refine ⟨∑ j ∈ (Finset.range (N + 1)).attach, zf j.1 j.2, ?_⟩
    rw [← Finset.sum_attach (Finset.range (N + 1))]
    push_cast
    exact Finset.sum_congr rfl fun j _ ↦ hzf j.1 j.2
  have hQ0 : Q.coeff 0 = 1 := by
    dsimp only [Q]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
    · simp [sqrtRat]
    · intro k _ hk
      rw [Polynomial.coeff_C_mul]
      have hdvd : Polynomial.X ^ 1 ∣ Δ ^ k :=
        (pow_dvd_pow_of_dvd hXdvd 1).trans (pow_dvd_pow Δ (Nat.pos_of_ne_zero hk))
      rw [(Polynomial.X_pow_dvd_iff.mp hdvd) 0 zero_lt_one, mul_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0
  have hdvd_sq : Polynomial.X ^ (N + 1) ∣ Q ^ 2 - P := by
    have hQsq : Q ^ 2 = ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        Polynomial.C (sqrtRat p.1 * sqrtRat p.2) * Δ ^ (p.1 + p.2) := by
      rw [pow_two]
      dsimp only [Q]
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_mul, pow_add]; ring
    rw [hQsq, ← Finset.sum_filter_add_sum_filter_not
      (Finset.range (N + 1) ×ˢ Finset.range (N + 1)) (fun p ↦ p.1 + p.2 ≤ N)]
    set S_lo := (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p ↦ p.1 + p.2 ≤ N)
    set S_hi := (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p ↦ ¬ p.1 + p.2 ≤ N)
    have hhi_dvd : Polynomial.X ^ (N + 1) ∣
        ∑ p ∈ S_hi, Polynomial.C (sqrtRat p.1 * sqrtRat p.2) * Δ ^ (p.1 + p.2) := by
      refine Finset.dvd_sum fun p hp ↦ ?_
      have hge : N + 1 ≤ p.1 + p.2 := by
        have := (Finset.mem_filter.mp hp).2; omega
      exact dvd_mul_of_dvd_right
        ((pow_dvd_pow_of_dvd hXdvd (N + 1)).trans (pow_dvd_pow Δ hge)) _
    have hlo_eq : ∑ p ∈ S_lo, Polynomial.C (sqrtRat p.1 * sqrtRat p.2) * Δ ^ (p.1 + p.2) =
        ∑ m ∈ Finset.range (N + 1),
          Polynomial.C (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
            sqrtRat p.1 * sqrtRat p.2) * Δ ^ m := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ ↦ p.1 + p.2)
        (t := Finset.range (N + 1))
        (fun p hp ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2))]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_le : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hfib : S_lo.filter (fun p ↦ p.1 + p.2 = m) = Finset.HasAntidiagonal.antidiagonal m := by
        ext ⟨i, j⟩
        simp only [S_lo, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.HasAntidiagonal.mem_antidiagonal]
        constructor
        · rintro ⟨_, h⟩; exact h
        · intro h; exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, h⟩
      rw [hfib, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
    have hlo_sub_dvd : Polynomial.X ^ (N + 1) ∣
        (∑ p ∈ S_lo, Polynomial.C (sqrtRat p.1 * sqrtRat p.2) * Δ ^ (p.1 + p.2)) - P := by
      rw [hlo_eq]
      have hsum_val : ∀ m ∈ Finset.range (N + 1),
          Polynomial.C (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
            sqrtRat p.1 * sqrtRat p.2) * Δ ^ m =
            if m = 0 then 1 else if m = 1 then Δ else 0 := fun m _ ↦ by
        rw [sqrtRat_conv m]
        split_ifs with h0 h1
        · subst h0; simp
        · subst h1; simp
        · simp
      rw [Finset.sum_congr rfl hsum_val]
      cases N with
      | zero =>
          rw [show (0 : ℕ) + 1 = 1 from rfl, Finset.sum_range_one]
          simp only [↓reduceIte]
          have hsub : (1 : Polynomial ℚ) - P = -Δ := by dsimp only [Δ]; ring
          rw [hsub, pow_one]
          exact dvd_neg.mpr hXdvd
      | succ M =>
          have h2 : ∑ m ∈ Finset.range (M + 2),
              (if m = 0 then (1 : Polynomial ℚ) else if m = 1 then Δ else 0) = 1 + Δ := by
            rw [Finset.sum_range_succ']
            simp only [↓reduceIte, Nat.succ_ne_zero]
            rw [Finset.sum_range_succ']
            simp only [↓reduceIte, Nat.succ_inj, Nat.succ_ne_zero, Finset.sum_const_zero,
              zero_add]
            ring
          rw [h2]
          have h0 : (1 + Δ) - P = 0 := by dsimp only [Δ]; ring
          rw [h0]; exact dvd_zero _
    have hrew : (∑ p ∈ S_lo, Polynomial.C (sqrtRat p.1 * sqrtRat p.2) * Δ ^ (p.1 + p.2)) +
        (∑ p ∈ S_hi, Polynomial.C (sqrtRat p.1 * sqrtRat p.2) * Δ ^ (p.1 + p.2)) - P =
        ((∑ p ∈ S_lo, Polynomial.C (sqrtRat p.1 * sqrtRat p.2) * Δ ^ (p.1 + p.2)) - P) +
        (∑ p ∈ S_hi, Polynomial.C (sqrtRat p.1 * sqrtRat p.2) * Δ ^ (p.1 + p.2)) := by ring
    rw [hrew]
    exact dvd_add hlo_sub_dvd hhi_dvd
  obtain ⟨C1, h1⟩ := hf
  obtain ⟨C2, h2⟩ := aeval_qReal_le_of_X_pow_dvd hdvd_sq
  have hQ_lim : Tendsto (fun y ↦ Polynomial.aeval (qReal y) Q) atTop (nhds 1) := by
    simpa [hQ0] using aeval_qReal_tendsto Q
  have hQ_ge : ∀ᶠ y : ℝ in atTop, 1 / 2 ≤ Polynomial.aeval (qReal y) Q :=
    hQ_lim.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hf_lim : Tendsto f atTop (nhds 1) := by
    have hP_lim : Tendsto (fun y ↦ Polynomial.aeval (qReal y) P) atTop (nhds 1) := by
      simpa [hP0] using aeval_qReal_tendsto P
    have herr : Tendsto (fun y ↦ f y - Polynomial.aeval (qReal y) P) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero_norm' ?_
        ((qReal_tendsto_zero.pow (N + 1)).const_mul C1 |>.trans_eq (by simp))
      filter_upwards [h1] with y hy; simpa using hy
    simpa using herr.add hP_lim
  have hf_pos : ∀ᶠ y : ℝ in atTop, 0 < f y :=
    hf_lim.eventually (Ioi_mem_nhds zero_lt_one)
  refine ⟨Q, ⟨2 * (C1 + C2), ?_⟩, hQ_4, hQ0⟩
  filter_upwards [h1, h2, hQ_ge, hf_pos] with y hy1 hy2 hQy hfy
  have hsum_pos : 0 < Real.sqrt (f y) + Polynomial.aeval (qReal y) Q := by
    have := Real.sqrt_nonneg (f y); linarith
  have hdiff : Real.sqrt (f y) - Polynomial.aeval (qReal y) Q =
      (f y - Polynomial.aeval (qReal y) Q ^ 2) /
        (Real.sqrt (f y) + Polynomial.aeval (qReal y) Q) := by
    rw [eq_div_iff hsum_pos.ne']
    have hsq : Real.sqrt (f y) ^ 2 = f y := Real.sq_sqrt hfy.le
    linear_combination hsq
  rw [hdiff, abs_div, abs_of_pos hsum_pos, div_le_iff₀ hsum_pos]
  have hnum : |f y - Polynomial.aeval (qReal y) Q ^ 2| ≤ (C1 + C2) * qReal y ^ (N + 1) := by
    have hrew : f y - Polynomial.aeval (qReal y) Q ^ 2 =
        (f y - Polynomial.aeval (qReal y) P) - Polynomial.aeval (qReal y) (Q ^ 2 - P) := by
      rw [map_sub, map_pow]; ring
    rw [hrew]
    exact (abs_sub _ _).trans (by linarith)
  have hnn : 0 ≤ (C1 + C2) * qReal y ^ (N + 1) := (abs_nonneg _).trans hnum
  have hge_half : 1 / 2 ≤ Real.sqrt (f y) + Polynomial.aeval (qReal y) Q := by
    have := Real.sqrt_nonneg (f y); linarith
  nlinarith

/-! #### Double integral preserving `4^k · lcm(1..N)²` denominators -/

lemma dvd_lcmUpto {m N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) : m ∣ Nat.lcmUpto N :=
  Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hm, hmN⟩)

lemma lcmUpto_dvd_lcmUpto {k n : ℕ} (hkn : k ≤ n) : Nat.lcmUpto k ∣ Nat.lcmUpto n :=
  Finset.lcm_dvd fun _ hm ↦
    Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1,
      (Finset.mem_Icc.mp hm).2.trans hkn⟩)

lemma integrableOn_sub_mul_qReal_pow {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 ≤ y) :
    IntegrableOn (fun s : ℝ ↦ (s - y) * qReal s ^ m) (Ioi y) := by
  have ha : 0 < 2 * π * (m : ℝ) := mul_pos (mul_pos two_pos Real.pi_pos) (Nat.cast_pos.mpr hm)
  have h1 : IntegrableOn (fun s ↦ (2 / (2 * π * (m : ℝ))) *
      Real.exp (-((2 * π * (m : ℝ)) / 2) * s)) (Ioi y) :=
    (integrableOn_exp_mul_Ioi (by linarith) y).const_mul _
  refine h1.mono' (by unfold qReal; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 ≤ s := hy.trans hs.le
  rw [qReal_pow, Real.norm_of_nonneg (mul_nonneg (sub_pos.mpr hs).le (Real.exp_pos _).le)]
  set a : ℝ := 2 * π * (m : ℝ)
  have hs_exp : s - y ≤ (2 / a) * Real.exp ((a / 2) * s) := by
    have := Real.add_one_le_exp ((a / 2) * s)
    have ha2 : 0 < a / 2 := half_pos ha
    rw [← mul_le_mul_iff_left₀ ha2]
    calc (s - y) * (a / 2) ≤ (a / 2) * s + 1 := by nlinarith
      _ ≤ Real.exp ((a / 2) * s) := by linarith
      _ = (2 / a) * Real.exp ((a / 2) * s) * (a / 2) := by field_simp [ha.ne']
  have hprod : Real.exp ((a / 2) * s) * Real.exp (-a * s) = Real.exp (-(a / 2) * s) := by
    rw [← Real.exp_add]; congr 1; ring
  have harg : -2 * π * (m : ℝ) * s = -a * s := by dsimp only [a]; ring
  rw [harg]
  calc (s - y) * Real.exp (-a * s) ≤ (2 / a) * Real.exp ((a / 2) * s) * Real.exp (-a * s) := by
        gcongr
    _ = (2 / a) * Real.exp (-(a / 2) * s) := by rw [mul_assoc, hprod]

lemma integral_sub_mul_qReal_pow {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 ≤ y) :
    4 * π ^ 2 * ∫ s in Ioi y, (s - y) * qReal s ^ m = qReal y ^ m / (m : ℝ) ^ 2 := by
  have ha : 0 < 2 * π * (m : ℝ) := mul_pos (mul_pos two_pos Real.pi_pos) (Nat.cast_pos.mpr hm)
  have hfun : (fun s : ℝ ↦ (s - y) * qReal s ^ m) =
      fun s ↦ (s - y) * Real.exp (-(2 * π * (m : ℝ)) * s) := by
    ext s; rw [qReal_pow]; congr 2; ring
  rw [hfun, integral_sub_mul_exp_Ioi_nonneg ha hy, qReal_pow]
  have harg : -(2 * π * (m : ℝ)) * y = -2 * π * (m : ℝ) * y := by ring
  rw [harg]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
  field_simp [hpi, hmne]
  ring

lemma HasQPolyApprox.doubleIntegral {f : ℝ → ℝ} {P : Polynomial ℚ} {N : ℕ}
    (hf : HasQPolyApprox f P N) (hP4 : HasFourPowIntCoeffs P) (hP0 : P.coeff 0 = 0)
    (hint : ∀ y ≥ y0, IntegrableOn (fun s ↦ (s - y) * f s) (Ioi y)) :
    ∃ Q : Polynomial ℚ,
      HasQPolyApprox (fun y ↦ 4 * π ^ 2 * ∫ s in Ioi y, (s - y) * f s) Q N ∧
      HasScaledIntCoeffs (Nat.lcmUpto N) N Q ∧ Q.coeff 0 = 0 := by
  let Ptr : Polynomial ℚ :=
    ∑ m ∈ Finset.Icc 1 N, Polynomial.C (P.coeff m) * Polynomial.X ^ m
  have hPtr_coeff : ∀ k ≤ N, P.coeff k = Ptr.coeff k := fun k hk ↦ by
    dsimp only [Ptr]
    rw [Polynomial.finsetSum_coeff]
    by_cases hk0 : k = 0
    · subst hk0
      rw [hP0, Finset.sum_eq_zero]
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
    · rw [Finset.sum_eq_single k]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
      · intro m _ hmk
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hmk), mul_zero]
      · intro hk'; exact absurd (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk0, hk⟩) hk'
  obtain ⟨C, hC⟩ := hf.of_coeff_eq hPtr_coeff
  obtain ⟨Y, hY⟩ := eventually_atTop.mp hC
  let Q : Polynomial ℚ :=
    ∑ m ∈ Finset.Icc 1 N, Polynomial.C (P.coeff m / (m : ℚ) ^ 2) * Polynomial.X ^ m
  have hQ_coeff : ∀ k : ℕ, Q.coeff k =
      if 1 ≤ k ∧ k ≤ N then P.coeff k / (k : ℚ) ^ 2 else 0 := fun k ↦ by
    dsimp only [Q]
    rw [Polynomial.finsetSum_coeff]
    by_cases hk : 1 ≤ k ∧ k ≤ N
    · rw [if_pos hk, Finset.sum_eq_single k]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
      · intro m _ hmk
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hmk), mul_zero]
      · intro hk'; exact absurd (Finset.mem_Icc.mpr hk) hk'
    · rw [if_neg hk, Finset.sum_eq_zero]
      intro m hm
      have hmk : m ≠ k := fun h ↦ hk (h ▸ Finset.mem_Icc.mp hm)
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hmk), mul_zero]
  have hQ0 : Q.coeff 0 = 0 := by rw [hQ_coeff 0]; simp
  have hQ_sc : HasScaledIntCoeffs (Nat.lcmUpto N) N Q := by
    intro k hk
    rw [hQ_coeff k]
    by_cases hk1 : 1 ≤ k
    · rw [if_pos ⟨hk1, hk⟩]
      obtain ⟨z, hz⟩ := hP4 k
      obtain ⟨q, hq⟩ := dvd_lcmUpto hk1 hk
      refine ⟨z * (q : ℤ) ^ 2, ?_⟩
      have hkq : (Nat.lcmUpto N : ℚ) = (k : ℚ) * (q : ℚ) := by exact_mod_cast hq
      have hkne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hkq, mul_pow]
      calc (4 : ℚ) ^ k * ((k : ℚ) ^ 2 * (q : ℚ) ^ 2) * (P.coeff k / (k : ℚ) ^ 2)
          = ((4 : ℚ) ^ k * P.coeff k) * (q : ℚ) ^ 2 := by field_simp [hkne]
        _ = ((z * (q : ℤ) ^ 2 : ℤ) : ℚ) := by rw [hz]; push_cast; rfl
    · rw [if_neg (by omega)]; exact ⟨0, by simp⟩
  refine ⟨Q, ⟨max C 0, ?_⟩, hQ_sc, hQ0⟩
  filter_upwards [eventually_ge_atTop (max Y y0)] with y hy
  have hyY : Y ≤ y := (le_max_left Y y0).trans hy
  have hy0 : y0 ≤ y := (le_max_right Y y0).trans hy
  have hy_pos : 0 < y := y0_pos.trans_le hy0
  have hint_P : IntegrableOn (fun s ↦ (s - y) * Polynomial.aeval (qReal s) Ptr) (Ioi y) := by
    have hfun : (fun s ↦ (s - y) * Polynomial.aeval (qReal s) Ptr) =
        fun s ↦ ∑ m ∈ Finset.Icc 1 N, (P.coeff m : ℝ) * ((s - y) * qReal s ^ m) := by
      ext s
      dsimp only [Ptr]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_mul, Polynomial.aeval_C, eq_ratCast, map_pow, Polynomial.aeval_X]
      ring
    rw [hfun]
    exact integrable_finsetSum _ fun m hm ↦
      (integrableOn_sub_mul_qReal_pow (Finset.mem_Icc.mp hm).1 hy_pos.le).const_mul _
  have hQ_eval : Polynomial.aeval (qReal y) Q =
      4 * π ^ 2 * ∫ s in Ioi y, (s - y) * Polynomial.aeval (qReal s) Ptr := by
    have hfun : (fun s ↦ (s - y) * Polynomial.aeval (qReal s) Ptr) =
        fun s ↦ ∑ m ∈ Finset.Icc 1 N, (P.coeff m : ℝ) * ((s - y) * qReal s ^ m) := by
      ext s
      dsimp only [Ptr]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_mul, Polynomial.aeval_C, eq_ratCast, map_pow, Polynomial.aeval_X]
      ring
    rw [hfun, integral_finsetSum _ fun m hm ↦
      (integrableOn_sub_mul_qReal_pow (Finset.mem_Icc.mp hm).1 hy_pos.le).const_mul _,
      Finset.mul_sum]
    dsimp only [Q]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [map_mul, Polynomial.aeval_C, eq_ratCast, map_pow, Polynomial.aeval_X,
      integral_const_mul, mul_left_comm, integral_sub_mul_qReal_pow (Finset.mem_Icc.mp hm).1
        hy_pos.le]
    push_cast; ring
  have hsub_eq : (4 * π ^ 2 * ∫ s in Ioi y, (s - y) * f s) - Polynomial.aeval (qReal y) Q =
      4 * π ^ 2 * ∫ s in Ioi y, (s - y) * (f s - Polynomial.aeval (qReal s) Ptr) := by
    rw [hQ_eval, ← mul_sub, ← integral_sub (hint y hy0) hint_P]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
  rw [hsub_eq, abs_mul, abs_of_pos (by positivity : 0 < 4 * π ^ 2)]
  have hint_diff : IntegrableOn (fun s ↦ (s - y) * (f s - Polynomial.aeval (qReal s) Ptr))
      (Ioi y) :=
    IntegrableOn.congr_fun ((hint y hy0).sub hint_P)
      (fun s _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hint_dom : IntegrableOn (fun s ↦ max C 0 * ((s - y) * qReal s ^ (N + 1))) (Ioi y) :=
    (integrableOn_sub_mul_qReal_pow (Nat.succ_pos N) hy_pos.le).const_mul (max C 0)
  have hnorm_le : |∫ s in Ioi y, (s - y) * (f s - Polynomial.aeval (qReal s) Ptr)| ≤
      ∫ s in Ioi y, max C 0 * ((s - y) * qReal s ^ (N + 1)) := by
    calc |∫ s in Ioi y, (s - y) * (f s - Polynomial.aeval (qReal s) Ptr)|
        ≤ ∫ s in Ioi y, |(s - y) * (f s - Polynomial.aeval (qReal s) Ptr)| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm
              (f := fun s ↦ (s - y) * (f s - Polynomial.aeval (qReal s) Ptr))
      _ ≤ ∫ s in Ioi y, max C 0 * ((s - y) * qReal s ^ (N + 1)) := by
          refine setIntegral_mono_on hint_diff.abs hint_dom measurableSet_Ioi fun s hs ↦ ?_
          rw [abs_mul, abs_of_pos (sub_pos.mpr hs)]
          have hsY : Y ≤ s := hyY.trans hs.le
          have h1 : |f s - Polynomial.aeval (qReal s) Ptr| ≤ max C 0 * qReal s ^ (N + 1) :=
            (hY s hsY).trans
              (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (qReal_pos s).le _))
          have hm := mul_le_mul_of_nonneg_left h1 (sub_pos.mpr hs).le
          linarith
  have hdom_val : 4 * π ^ 2 * ∫ s in Ioi y, max C 0 * ((s - y) * qReal s ^ (N + 1)) =
      max C 0 * (qReal y ^ (N + 1) / ((N + 1 : ℕ) : ℝ) ^ 2) := by
    rw [integral_const_mul, mul_left_comm, integral_sub_mul_qReal_pow (Nat.succ_pos N) hy_pos.le]
  have hdiv_le : qReal y ^ (N + 1) / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ qReal y ^ (N + 1) := by
    have h1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
      nlinarith
    exact div_le_self (pow_nonneg (qReal_pos y).le _) h1
  calc 4 * π ^ 2 * |∫ s in Ioi y, (s - y) * (f s - Polynomial.aeval (qReal s) Ptr)|
      ≤ 4 * π ^ 2 * ∫ s in Ioi y, max C 0 * ((s - y) * qReal s ^ (N + 1)) :=
        mul_le_mul_of_nonneg_left hnorm_le (by positivity)
    _ = max C 0 * (qReal y ^ (N + 1) / ((N + 1 : ℕ) : ℝ) ^ 2) := hdom_val
    _ ≤ max C 0 * qReal y ^ (N + 1) := mul_le_mul_of_nonneg_left hdiv_le (le_max_right C 0)

/-! #### `q`-expansions of `etaProdR`, `u·v`, `H²`, `t`, `H`, `F`, `E`, `H·E` -/

lemma exp_sub_one_le_two_mul_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u - 1 ≤ 2 * u := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have h2 : 0 < 1 - u := by linarith
  have h3 : Real.exp u ≤ (1 - u)⁻¹ := by
    rw [← inv_inv (Real.exp u), ← Real.exp_neg]
    exact inv_anti₀ h2 h1
  have h4 : (1 - u)⁻¹ ≤ 1 + 2 * u := by
    rw [inv_le_iff_one_le_mul₀' h2]
    nlinarith
  linarith

lemma etaProdR_hasQPolyApprox (d N : ℕ) (hd : 1 ≤ d) :
    ∃ P : Polynomial ℚ, HasQPolyApprox (etaProdR d) P N ∧
      HasIntCoeffs P ∧ P.coeff 0 = 1 := by
  let P : Polynomial ℚ := ∏ n ∈ Finset.range (N + 1), (1 - Polynomial.X ^ (d * (n + 1)))
  have hP_int : HasIntCoeffs P :=
    HasIntCoeffs.finset_prod _ _ fun n _ ↦ HasIntCoeffs.one.sub (HasIntCoeffs.X.pow _)
  have hP0 : P.coeff 0 = 1 := by
    have hconst : ∀ n : ℕ, (1 - Polynomial.X ^ (d * (n + 1)) : Polynomial ℚ).coeff 0 = 1 :=
      fun n ↦ by
        rw [Polynomial.coeff_sub, Polynomial.coeff_one_zero, Polynomial.coeff_X_pow,
          if_neg (by positivity : (0 : ℕ) ≠ d * (n + 1)), sub_zero]
    have hmul0 : ∀ (s : Finset ℕ),
        (∏ n ∈ s, (1 - Polynomial.X ^ (d * (n + 1)) : Polynomial ℚ)).coeff 0 = 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.prod_insert ha, Polynomial.mul_coeff_zero, hconst a, ih, one_mul]
    exact hmul0 (Finset.range (N + 1))
  refine ⟨P, ⟨(2 : ℝ) ^ (N + 1) * 4, ?_⟩, hP_int, hP0⟩
  have hq4 : ∀ᶠ y : ℝ in atTop, qReal y ≤ 1 / 4 :=
    qReal_tendsto_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hq4] with y hy hq
  have hqhalf : qReal y ≤ 1 / 2 := hq.trans (by norm_num)
  have hraw := etaProd_sub_range_norm_le (d := d) (N := N + 1) hd hqhalf
  have hdiff_eq : (etaProd d y - ∏ n ∈ Finset.range (N + 1), (1 - qC y ^ (d * (n + 1)))) =
      ((etaProdR d y - Polynomial.aeval (qReal y) P : ℝ) : ℂ) := by
    rw [etaProd_eq_ofReal hd hy]
    dsimp only [P]
    rw [map_prod]
    push_cast
    congr 1
    refine Finset.prod_congr rfl fun n _ ↦ ?_
    simp [qC]
  rw [hdiff_eq, Complex.norm_real, Real.norm_eq_abs] at hraw
  have hexp_ge : N + 1 ≤ d * (N + 2) := by nlinarith
  have hqpow_le : qReal y ^ (d * (N + 2)) ≤ qReal y ^ (N + 1) :=
    pow_le_pow_of_le_one (qReal_pos y).le (hq.trans (by norm_num)) hexp_ge
  have h2q_le : 2 * qReal y ^ (d * (N + 2)) ≤ 1 / 2 := by
    have h1 : qReal y ^ (d * (N + 2)) ≤ qReal y ^ 1 :=
      pow_le_pow_of_le_one (qReal_pos y).le (hq.trans (by norm_num)) (by nlinarith)
    rw [pow_one] at h1
    linarith
  have hexp_bd : Real.exp (2 * qReal y ^ (d * (N + 2))) - 1 ≤ 4 * qReal y ^ (N + 1) := by
    have h1 := exp_sub_one_le_two_mul_half
      (mul_nonneg zero_le_two (pow_nonneg (qReal_pos y).le _)) h2q_le
    linarith
  calc |etaProdR d y - Polynomial.aeval (qReal y) P|
      ≤ (2 : ℝ) ^ (N + 1) * (Real.exp (2 * qReal y ^ (d * (N + 2))) - 1) := hraw
    _ ≤ (2 : ℝ) ^ (N + 1) * (4 * qReal y ^ (N + 1)) :=
        mul_le_mul_of_nonneg_left hexp_bd (by positivity)
    _ = (2 : ℝ) ^ (N + 1) * 4 * qReal y ^ (N + 1) := by ring

lemma etaImag_eq_exp_mul_etaProdR (d : ℕ) (hd : 1 ≤ d) {y : ℝ} (hy : 0 < y) :
    etaImag ((d : ℝ) * y) = Real.exp (-2 * π * (d : ℝ) * y / 24) * etaProdR d y := by
  have hdy : 0 < (d : ℝ) * y := mul_pos (Nat.cast_pos.mpr hd) hy
  have h1 := eta_smul_iyH d hy
  have harg : (d : ℂ) * (iyH y hy : ℂ) = (((d : ℝ) * y : ℝ) : ℂ) * Complex.I := by
    change (d : ℂ) * ((y : ℂ) * Complex.I) = _
    simp [mul_assoc]
  rw [harg, eta_iyH_eq_ofReal hdy, etaProd_eq_ofReal hd hy, ← Complex.ofReal_mul] at h1
  exact Complex.ofReal_injective h1

lemma uvR_eq_etaProdR {y : ℝ} (hy : 0 < y) :
    uR y * vR y = qReal y * (etaProdR 1 y ^ 7 * etaProdR 6 y ^ 7 *
      (etaProdR 2 y ^ 5 * etaProdR 3 y ^ 5)⁻¹) := by
  unfold uR vR
  let e : ℕ → ℝ := fun k ↦ Real.exp (-2 * π * (k : ℝ) * y / 24)
  have h1 : etaImag y = e 1 * etaProdR 1 y := by
    simpa [e] using etaImag_eq_exp_mul_etaProdR 1 (by decide) hy
  have h2 : etaImag (2 * y) = e 2 * etaProdR 2 y := by
    simpa [e] using etaImag_eq_exp_mul_etaProdR 2 (by decide) hy
  have h3 : etaImag (3 * y) = e 3 * etaProdR 3 y := by
    simpa [e] using etaImag_eq_exp_mul_etaProdR 3 (by decide) hy
  have h6 : etaImag (6 * y) = e 6 * etaProdR 6 y := by
    simpa [e] using etaImag_eq_exp_mul_etaProdR 6 (by decide) hy
  have hp2 : etaProdR 2 y ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h2; exact (etaImag_pos (by linarith : 0 < 2 * y)).ne' h2
  have hp3 : etaProdR 3 y ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h3; exact (etaImag_pos (by linarith : 0 < 3 * y)).ne' h3
  have he2 : e 2 ≠ 0 := (Real.exp_pos _).ne'
  have he3 : e 3 ≠ 0 := (Real.exp_pos _).ne'
  have hfact : e 1 ^ 7 * e 6 ^ 7 / (e 2 ^ 5 * e 3 ^ 5) = qReal y := by
    dsimp only [e]
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub, qReal]
    congr 1; push_cast; ring
  rw [h1, h2, h3, h6, ← hfact]
  field_simp [hp2, hp3, he2, he3]

lemma HR_sq_eq_etaProdR {y : ℝ} (hy : 0 < y) :
    HR y ^ 2 = etaProdR 2 y ^ 7 * etaProdR 3 y ^ 7 *
      (etaProdR 1 y ^ 5 * etaProdR 6 y ^ 5)⁻¹ := by
  rw [HR_sq hy]
  let e : ℕ → ℝ := fun k ↦ Real.exp (-2 * π * (k : ℝ) * y / 24)
  have h1 : etaImag y = e 1 * etaProdR 1 y := by
    simpa [e] using etaImag_eq_exp_mul_etaProdR 1 (by decide) hy
  have h2 : etaImag (2 * y) = e 2 * etaProdR 2 y := by
    simpa [e] using etaImag_eq_exp_mul_etaProdR 2 (by decide) hy
  have h3 : etaImag (3 * y) = e 3 * etaProdR 3 y := by
    simpa [e] using etaImag_eq_exp_mul_etaProdR 3 (by decide) hy
  have h6 : etaImag (6 * y) = e 6 * etaProdR 6 y := by
    simpa [e] using etaImag_eq_exp_mul_etaProdR 6 (by decide) hy
  have hp1 : etaProdR 1 y ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h1; exact (etaImag_pos hy).ne' h1
  have hp6 : etaProdR 6 y ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h6; exact (etaImag_pos (by linarith : 0 < 6 * y)).ne' h6
  have he1 : e 1 ≠ 0 := (Real.exp_pos _).ne'
  have he6 : e 6 ≠ 0 := (Real.exp_pos _).ne'
  have hfact : e 2 ^ 7 * e 3 ^ 7 = e 1 ^ 5 * e 6 ^ 5 := by
    dsimp only [e]
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      ← Real.exp_add, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [h1, h2, h3, h6]
  field_simp [hp1, hp6, he1, he6]
  linear_combination (etaProdR 2 y ^ 7 * etaProdR 3 y ^ 7) * hfact

lemma coeff_pow_zero (P : Polynomial ℚ) (k : ℕ) : (P ^ k).coeff 0 = P.coeff 0 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Polynomial.mul_coeff_zero, ih, pow_succ]

lemma uvR_hasQPolyApprox (N : ℕ) :
    ∃ P : Polynomial ℚ, HasQPolyApprox (fun y ↦ uR y * vR y) P N ∧
      HasIntCoeffs P ∧ P.coeff 0 = 0 ∧ P.coeff 1 = 1 := by
  obtain ⟨P1, h1, hi1, h01⟩ := etaProdR_hasQPolyApprox 1 N (by decide)
  obtain ⟨P2, h2, hi2, h02⟩ := etaProdR_hasQPolyApprox 2 N (by decide)
  obtain ⟨P3, h3, hi3, h03⟩ := etaProdR_hasQPolyApprox 3 N (by decide)
  obtain ⟨P6, h6, hi6, h06⟩ := etaProdR_hasQPolyApprox 6 N (by decide)
  have hden := (h2.pow 5).mul (h3.pow 5)
  have hden_int : HasIntCoeffs (P2 ^ 5 * P3 ^ 5) := (hi2.pow 5).mul (hi3.pow 5)
  have hden0 : (P2 ^ 5 * P3 ^ 5).coeff 0 = 1 := by
    rw [Polynomial.mul_coeff_zero, coeff_pow_zero, coeff_pow_zero, h02, h03]; norm_num
  obtain ⟨Qinv, hinv, hi_inv, h0_inv⟩ := hden.inv_int hden_int hden0
  have hbody := ((h1.pow 7).mul (h6.pow 7)).mul hinv
  have hbody_int : HasIntCoeffs (P1 ^ 7 * P6 ^ 7 * Qinv) :=
    ((hi1.pow 7).mul (hi6.pow 7)).mul hi_inv
  have hbody0 : (P1 ^ 7 * P6 ^ 7 * Qinv).coeff 0 = 1 := by
    rw [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero,
      coeff_pow_zero, coeff_pow_zero, h01, h06, h0_inv]; norm_num
  have hfull := (HasQPolyApprox.qReal_X N).mul hbody
  refine ⟨Polynomial.X * (P1 ^ 7 * P6 ^ 7 * Qinv), ?_, HasIntCoeffs.X.mul hbody_int, ?_, ?_⟩
  · refine hfull.congr_eventually ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact (uvR_eq_etaProdR hy).symm
  · rw [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul]
  · rw [Polynomial.coeff_X_mul, hbody0]

lemma HR_sq_hasQPolyApprox (N : ℕ) :
    ∃ P : Polynomial ℚ, HasQPolyApprox (fun y ↦ HR y ^ 2) P N ∧
      HasIntCoeffs P ∧ P.coeff 0 = 1 := by
  obtain ⟨P1, h1, hi1, h01⟩ := etaProdR_hasQPolyApprox 1 N (by decide)
  obtain ⟨P2, h2, hi2, h02⟩ := etaProdR_hasQPolyApprox 2 N (by decide)
  obtain ⟨P3, h3, hi3, h03⟩ := etaProdR_hasQPolyApprox 3 N (by decide)
  obtain ⟨P6, h6, hi6, h06⟩ := etaProdR_hasQPolyApprox 6 N (by decide)
  have hden := (h1.pow 5).mul (h6.pow 5)
  have hden_int : HasIntCoeffs (P1 ^ 5 * P6 ^ 5) := (hi1.pow 5).mul (hi6.pow 5)
  have hden0 : (P1 ^ 5 * P6 ^ 5).coeff 0 = 1 := by
    rw [Polynomial.mul_coeff_zero, coeff_pow_zero, coeff_pow_zero, h01, h06]; norm_num
  obtain ⟨Qinv, hinv, hi_inv, h0_inv⟩ := hden.inv_int hden_int hden0
  have hfull := ((h2.pow 7).mul (h3.pow 7)).mul hinv
  refine ⟨P2 ^ 7 * P3 ^ 7 * Qinv, ?_, ((hi2.pow 7).mul (hi3.pow 7)).mul hi_inv, ?_⟩
  · refine hfull.congr_eventually ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact (HR_sq_eq_etaProdR hy).symm
  · rw [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero,
      coeff_pow_zero, coeff_pow_zero, h02, h03, h0_inv]; norm_num

lemma tR_hasQPolyApprox (N : ℕ) :
    ∃ P : Polynomial ℚ, HasQPolyApprox tR P N ∧
      HasIntCoeffs P ∧ P.coeff 0 = 0 ∧ P.coeff 1 = 1 := by
  obtain ⟨Puv, huv, hi_uv, h0_uv, h1_uv⟩ := uvR_hasQPolyApprox N
  obtain ⟨PH2, hH2, hi_H2, h0_H2⟩ := HR_sq_hasQPolyApprox N
  obtain ⟨Qinv, hinv, hi_inv, h0_inv⟩ := hH2.inv_int hi_H2 h0_H2
  refine ⟨Puv * Qinv, ?_, hi_uv.mul hi_inv, ?_, ?_⟩
  · refine (huv.mul hinv).congr_eventually (Eventually.of_forall fun y ↦ ?_)
    simp [tR, div_eq_mul_inv]
  · rw [Polynomial.mul_coeff_zero, h0_uv, zero_mul]
  · rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ Puv.coeff i * Qinv.coeff j) 1]
    simp [Finset.sum_range_succ, h0_uv, h1_uv, h0_inv]

lemma HR_hasQPolyApprox (N : ℕ) :
    ∃ P : Polynomial ℚ, HasQPolyApprox HR P N ∧ HasFourPowIntCoeffs P := by
  obtain ⟨PH2, hH2, hi_H2, h0_H2⟩ := HR_sq_hasQPolyApprox N
  obtain ⟨PH, hH, h4_H, _⟩ := hH2.sqrt_fourPow hi_H2 h0_H2
  refine ⟨PH, ?_, h4_H⟩
  refine hH.congr_eventually ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  exact Real.sqrt_sq (HR_pos hy).le

lemma FR_hasQPolyApprox (N : ℕ) :
    ∃ P : Polynomial ℚ, HasQPolyApprox FR P N ∧ HasFourPowIntCoeffs P ∧ P.coeff 0 = 0 := by
  obtain ⟨Puv, huv, hi_uv, h0_uv, _⟩ := uvR_hasQPolyApprox N
  obtain ⟨PH, hH, h4_H⟩ := HR_hasQPolyApprox N
  refine ⟨Puv * PH, huv.mul hH, hi_uv.toFourPow.mul h4_H, ?_⟩
  rw [Polynomial.mul_coeff_zero, h0_uv, zero_mul]

lemma HR_mul_ER_hasQPolyApprox (N : ℕ) :
    ∃ P : Polynomial ℚ, HasQPolyApprox (fun y ↦ HR y * ER y) P N ∧
      HasScaledIntCoeffs (Nat.lcmUpto N) N P := by
  obtain ⟨PF, hF, h4_F, h0_F⟩ := FR_hasQPolyApprox N
  have hint : ∀ y ≥ y0, IntegrableOn (fun s ↦ (s - y) * FR s) (Ioi y) := fun y hy ↦ by
    have hy0 : 0 < y := y0_pos.trans_le hy
    have h1 := integrableOn_mul_FR.mono_set (Ioi_subset_Ioi hy0.le)
    have h2 := (integrableOn_FR.mono_set (Ioi_subset_Ioi hy0.le)).const_mul y
    exact IntegrableOn.congr_fun (h1.sub h2)
      (fun s _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
  obtain ⟨PE, hE_raw, hsc_E, _⟩ := hF.doubleIntegral h4_F h0_F hint
  have hE : HasQPolyApprox ER PE N := by
    refine hE_raw.congr_eventually ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact (ER_eq_integral hy).symm
  obtain ⟨PH, hH, h4_H⟩ := HR_hasQPolyApprox N
  exact ⟨PH * PE, hH.mul hE, h4_H.mul_scaled hsc_E⟩

/-! #### Power-series truncation and `4ⁿ`, `4ⁿ · lcm(1..n)²` denominator theorems -/

lemma pow_coeff_of_coeff_zero_one {P : Polynomial ℚ} (h0 : P.coeff 0 = 0) (h1 : P.coeff 1 = 1) :
    ∀ k : ℕ, (P ^ k).coeff k = 1 ∧ ∀ j < k, (P ^ k).coeff j = 0 := by
  intro k
  induction k with
  | zero => exact ⟨by simp, fun j hj ↦ by omega⟩
  | succ k ih =>
      obtain ⟨ih_eq, ih_lt⟩ := ih
      constructor
      · rw [pow_succ, Polynomial.coeff_mul, Finset.sum_eq_single (k, 1)]
        · rw [ih_eq, h1, mul_one]
        · intro p hp hne
          have hsum : p.1 + p.2 = k + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          by_cases hp1 : p.1 < k
          · rw [ih_lt p.1 hp1, zero_mul]
          · have hp2 : p.2 = 0 := by
              by_contra h2
              have : p.1 = k ∧ p.2 = 1 := by omega
              exact hne (Prod.ext this.1 this.2)
            rw [hp2, h0, mul_zero]
        · intro hmem
          exact absurd (Finset.HasAntidiagonal.mem_antidiagonal (a := (k, 1)) |>.mpr rfl) hmem
      · intro j hj
        rw [pow_succ, Polynomial.coeff_mul, Finset.sum_eq_zero]
        intro p hp
        have hsum : p.1 + p.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        by_cases hp1 : p.1 < k
        · rw [ih_lt p.1 hp1, zero_mul]
        · have hp2 : p.2 = 0 := by omega
          rw [hp2, h0, mul_zero]

lemma powerSeries_comp_tR_hasQPolyApprox {f : ℕ → ℚ} {C0 : ℝ} (hC0 : 0 ≤ C0)
    (hbd : ∀ k : ℕ, |(f k : ℝ)| ≤ C0 * Rval ^ k) (N : ℕ) {Pt : Polynomial ℚ}
    (ht : HasQPolyApprox tR Pt N) :
    HasQPolyApprox (fun y ↦ ∑' k : ℕ, (f k : ℝ) * tR y ^ k)
      (∑ k ∈ Finset.range (N + 1), Polynomial.C (f k) * Pt ^ k) N := by
  have hsum_approx : HasQPolyApprox
      (fun y ↦ ∑ k ∈ Finset.range (N + 1), (f k : ℝ) * tR y ^ k)
      (∑ k ∈ Finset.range (N + 1), Polynomial.C (f k) * Pt ^ k) N := by
    induction N + 1 with
    | zero => exact ⟨0, Eventually.of_forall fun _ ↦ by simp⟩
    | succ M ih =>
        rw [Finset.sum_range_succ]
        have hstep := ih.add ((ht.pow M).const_mul (f M))
        refine hstep.congr_eventually (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [Finset.sum_range_succ]
  -- Bound the tail `|∑' k, f k * tR y ^ k - ∑ k < N + 1, f k * tR y ^ k| = O(qReal y ^ (N + 1))`
  obtain ⟨Mt, hMt⟩ : ∃ Mt : ℝ, ∀ᶠ y : ℝ in atTop, tR y ≤ Mt * qReal y := by
    obtain ⟨P0, hP0, _, h00, _⟩ := tR_hasQPolyApprox 0
    obtain ⟨C, hC⟩ := hP0.of_coeff_eq (Q := 0) (fun k hk ↦ by
      have : k = 0 := by omega
      subst this; simpa using h00)
    exact ⟨max C 0, by
      filter_upwards [hC, eventually_gt_atTop (0 : ℝ)] with y hy hy0
      rw [map_zero, sub_zero, abs_of_pos (tR_pos hy0), pow_one] at hy
      exact hy.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (qReal_pos y).le)⟩
  have ht_half : ∀ᶠ y : ℝ in atTop, tR y ≤ tMax / 2 :=
    tR_tendsto_zero.eventually (Iic_mem_nhds (half_pos tMax_pos))
  obtain ⟨Csum, hCsum⟩ := hsum_approx
  refine ⟨Csum + 2 * C0 * (Rval * Mt) ^ (N + 1), ?_⟩
  filter_upwards [hCsum, hMt, ht_half, eventually_gt_atTop (0 : ℝ)] with y hsy hty_q hty_h hy0
  have ht_pos : 0 < tR y := tR_pos hy0
  have hRt_le : Rval * tR y ≤ 1 / 2 := by
    calc Rval * tR y ≤ Rval * (tMax / 2) := mul_le_mul_of_nonneg_left hty_h Rval_pos.le
      _ = (Rval * tMax) / 2 := by ring
      _ = 1 / 2 := by rw [Rval_mul_tMax]
  have hRt_nn : 0 ≤ Rval * tR y := mul_nonneg Rval_pos.le ht_pos.le
  have hterm_bd : ∀ j : ℕ, ‖(f (j + (N + 1)) : ℝ) * tR y ^ (j + (N + 1))‖ ≤
      (C0 * (Rval * tR y) ^ (N + 1)) * (1 / 2 : ℝ) ^ j := fun j ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos ht_pos _)]
    calc |(f (j + (N + 1)) : ℝ)| * tR y ^ (j + (N + 1))
        ≤ (C0 * Rval ^ (j + (N + 1))) * tR y ^ (j + (N + 1)) :=
          mul_le_mul_of_nonneg_right (hbd _) (pow_nonneg ht_pos.le _)
      _ = C0 * (Rval * tR y) ^ (N + 1) * (Rval * tR y) ^ j := by
          rw [mul_assoc, ← mul_pow, pow_add]; ring
      _ ≤ C0 * (Rval * tR y) ^ (N + 1) * (1 / 2 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hRt_nn hRt_le j)
            (mul_nonneg hC0 (pow_nonneg hRt_nn _))
  have hgeom : HasSum (fun j : ℕ ↦ (C0 * (Rval * tR y) ^ (N + 1)) * (1 / 2 : ℝ) ^ j)
      ((C0 * (Rval * tR y) ^ (N + 1)) * (1 - 1 / 2 : ℝ)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsumm_tail : Summable (fun j : ℕ ↦ ‖(f (j + (N + 1)) : ℝ) * tR y ^ (j + (N + 1))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd hgeom.summable
  have hsumm_all : Summable (fun k : ℕ ↦ (f k : ℝ) * tR y ^ k) :=
    (summable_nat_add_iff (N + 1)).mp hsumm_tail.of_norm
  have hsplit := hsumm_all.sum_add_tsum_nat_add (N + 1)
  have htail_bd : |(∑' k : ℕ, (f k : ℝ) * tR y ^ k) -
      ∑ k ∈ Finset.range (N + 1), (f k : ℝ) * tR y ^ k| ≤
      2 * C0 * (Rval * Mt) ^ (N + 1) * qReal y ^ (N + 1) := by
    rw [← hsplit, add_sub_cancel_left]
    have hnorm : |∑' j : ℕ, (f (j + (N + 1)) : ℝ) * tR y ^ (j + (N + 1))| ≤
        (C0 * (Rval * tR y) ^ (N + 1)) * (1 - 1 / 2 : ℝ)⁻¹ :=
      (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hsumm_tail).trans
        ((hsumm_tail.tsum_le_tsum hterm_bd hgeom.summable).trans_eq hgeom.tsum_eq)
    have h2eq : (C0 * (Rval * tR y) ^ (N + 1)) * (1 - 1 / 2 : ℝ)⁻¹ =
        2 * C0 * (Rval * tR y) ^ (N + 1) := by norm_num; ring
    rw [h2eq] at hnorm
    have hMt_le : Rval * tR y ≤ Rval * Mt * qReal y := by
      have := mul_le_mul_of_nonneg_left hty_q Rval_pos.le; linarith
    have hpow_le : (Rval * tR y) ^ (N + 1) ≤ (Rval * Mt) ^ (N + 1) * qReal y ^ (N + 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hRt_nn hMt_le (N + 1)
    exact hnorm.trans (by
      calc 2 * C0 * (Rval * tR y) ^ (N + 1)
          ≤ 2 * C0 * ((Rval * Mt) ^ (N + 1) * qReal y ^ (N + 1)) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = 2 * C0 * (Rval * Mt) ^ (N + 1) * qReal y ^ (N + 1) := by ring)
  have htri : |(∑' k : ℕ, (f k : ℝ) * tR y ^ k) -
      Polynomial.aeval (qReal y) (∑ k ∈ Finset.range (N + 1), Polynomial.C (f k) * Pt ^ k)| ≤
      |(∑' k : ℕ, (f k : ℝ) * tR y ^ k) - ∑ k ∈ Finset.range (N + 1), (f k : ℝ) * tR y ^ k| +
      |(∑ k ∈ Finset.range (N + 1), (f k : ℝ) * tR y ^ k) -
        Polynomial.aeval (qReal y) (∑ k ∈ Finset.range (N + 1), Polynomial.C (f k) * Pt ^ k)| := by
    have hrew : (∑' k : ℕ, (f k : ℝ) * tR y ^ k) -
        Polynomial.aeval (qReal y) (∑ k ∈ Finset.range (N + 1), Polynomial.C (f k) * Pt ^ k) =
        ((∑' k : ℕ, (f k : ℝ) * tR y ^ k) - ∑ k ∈ Finset.range (N + 1), (f k : ℝ) * tR y ^ k) +
        ((∑ k ∈ Finset.range (N + 1), (f k : ℝ) * tR y ^ k) -
          Polynomial.aeval (qReal y)
            (∑ k ∈ Finset.range (N + 1), Polynomial.C (f k) * Pt ^ k)) := by ring
    rw [hrew]; exact abs_add_le _ _
  linarith

/-- Denominator theorem 1: `4ⁿ · A n ∈ ℤ` for all `n : ℕ`. -/
theorem four_pow_mul_A_int : ∀ n : ℕ, ∃ z : ℤ, (4 : ℚ) ^ n * A n = z := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      obtain ⟨Pt, ht, hi_t, h0_t, h1_t⟩ := tR_hasQPolyApprox n
      obtain ⟨PH, hH, h4_H⟩ := HR_hasQPolyApprox n
      have hSA_approx : HasQPolyApprox HR
          (∑ k ∈ Finset.range (n + 1), Polynomial.C (A k) * Pt ^ k) n := by
        have h := powerSeries_comp_tR_hasQPolyApprox (f := A) (C0 := 1) zero_le_one
          (fun k ↦ by rw [abs_of_pos (A_pos k), one_mul]; exact A_le_Rval_pow k) n ht
        refine h.congr_eventually ?_
        filter_upwards [eventually_gt_atTop y0] with y hy
        exact (HR_eq_SA_tR hy).symm
      have hcn := hSA_approx.coeff_eq hH n le_rfl
      rw [Polynomial.finsetSum_coeff, Finset.sum_range_succ, Polynomial.coeff_C_mul,
        (pow_coeff_of_coeff_zero_one h0_t h1_t n).1, mul_one] at hcn
      have hA_eq : (4 : ℚ) ^ n * A n = (4 : ℚ) ^ n * PH.coeff n -
          ∑ k ∈ Finset.range n, (4 : ℚ) ^ n * (A k * (Pt ^ k).coeff n) := by
        have hmul := congrArg (fun q : ℚ ↦ (4 : ℚ) ^ n * q) hcn
        rw [mul_add, Finset.mul_sum] at hmul
        have hsum_eq : ∑ k ∈ Finset.range n, (4 : ℚ) ^ n * (Polynomial.C (A k) * Pt ^ k).coeff n =
            ∑ k ∈ Finset.range n, (4 : ℚ) ^ n * (A k * (Pt ^ k).coeff n) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [Polynomial.coeff_C_mul]
        rw [hsum_eq] at hmul
        linarith
      obtain ⟨zH, hzH⟩ := h4_H n
      have hterm : ∀ k ∈ Finset.range n,
          ∃ z : ℤ, (4 : ℚ) ^ n * (A k * (Pt ^ k).coeff n) = z := by
        intro k hk
        have hkn : k < n := Finset.mem_range.mp hk
        obtain ⟨zA, hzA⟩ := ih k hkn
        obtain ⟨zP, hzP⟩ := (hi_t.pow k) n
        refine ⟨(4 : ℤ) ^ (n - k) * zA * zP, ?_⟩
        have hpow : (4 : ℚ) ^ n = (4 : ℚ) ^ (n - k) * (4 : ℚ) ^ k := by
          rw [← pow_add]; congr 1; omega
        rw [hpow, mul_assoc, ← mul_assoc ((4 : ℚ) ^ k), hzA, hzP]
        push_cast; ring
      choose zf hzf using hterm
      refine ⟨zH - ∑ k ∈ (Finset.range n).attach, zf k.1 k.2, ?_⟩
      rw [hA_eq, hzH, ← Finset.sum_attach (Finset.range n)]
      push_cast
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ hzf k.1 k.2

/-- Denominator theorem 2: `4ⁿ · lcm(1..n)² · B n ∈ ℤ` for all `n : ℕ`. -/
theorem four_pow_lcm_sq_mul_B_int :
    ∀ n : ℕ, ∃ z : ℤ, (4 : ℚ) ^ n * (Nat.lcmUpto n : ℚ) ^ 2 * B n = z := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      obtain ⟨Pt, ht, hi_t, h0_t, h1_t⟩ := tR_hasQPolyApprox n
      obtain ⟨PHE, hHE, hsc_HE⟩ := HR_mul_ER_hasQPolyApprox n
      have hSB_approx : HasQPolyApprox (fun y ↦ HR y * ER y)
          (∑ k ∈ Finset.range (n + 1), Polynomial.C (B k) * Pt ^ k) n := by
        have h := powerSeries_comp_tR_hasQPolyApprox (f := B) (C0 := alpha) alpha_pos.le
          (fun k ↦ by rw [abs_of_nonneg (B_nonneg k)]; exact B_le_alpha_mul_Rval_pow k) n ht
        refine h.congr_eventually ?_
        filter_upwards [eventually_gt_atTop y0] with y hy
        exact (HR_mul_ER_eq_SB_tR hy).symm
      have hcn := hSB_approx.coeff_eq hHE n le_rfl
      rw [Polynomial.finsetSum_coeff, Finset.sum_range_succ, Polynomial.coeff_C_mul,
        (pow_coeff_of_coeff_zero_one h0_t h1_t n).1, mul_one] at hcn
      set D : ℚ := (4 : ℚ) ^ n * (Nat.lcmUpto n : ℚ) ^ 2
      have hB_eq : D * B n = D * PHE.coeff n -
          ∑ k ∈ Finset.range n, D * (B k * (Pt ^ k).coeff n) := by
        have hmul := congrArg (fun q : ℚ ↦ D * q) hcn
        rw [mul_add, Finset.mul_sum] at hmul
        have hsum_eq : ∑ k ∈ Finset.range n, D * (Polynomial.C (B k) * Pt ^ k).coeff n =
            ∑ k ∈ Finset.range n, D * (B k * (Pt ^ k).coeff n) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [Polynomial.coeff_C_mul]
        rw [hsum_eq] at hmul
        linarith
      obtain ⟨zHE, hzHE⟩ := hsc_HE n le_rfl
      have hterm : ∀ k ∈ Finset.range n,
          ∃ z : ℤ, D * (B k * (Pt ^ k).coeff n) = z := by
        intro k hk
        have hkn : k < n := Finset.mem_range.mp hk
        obtain ⟨zB, hzB⟩ := ih k hkn
        obtain ⟨zP, hzP⟩ := (hi_t.pow k) n
        obtain ⟨q, hq⟩ := lcmUpto_dvd_lcmUpto hkn.le
        refine ⟨(4 : ℤ) ^ (n - k) * (q : ℤ) ^ 2 * zB * zP, ?_⟩
        have hpow : (4 : ℚ) ^ n = (4 : ℚ) ^ (n - k) * (4 : ℚ) ^ k := by
          rw [← pow_add]; congr 1; omega
        have hlcm : (Nat.lcmUpto n : ℚ) = (Nat.lcmUpto k : ℚ) * (q : ℚ) := by
          exact_mod_cast hq
        dsimp only [D]
        rw [hpow, hlcm, mul_pow]
        have hrew : (4 : ℚ) ^ (n - k) * (4 : ℚ) ^ k *
            ((Nat.lcmUpto k : ℚ) ^ 2 * (q : ℚ) ^ 2) * (B k * (Pt ^ k).coeff n) =
            (4 : ℚ) ^ (n - k) * (q : ℚ) ^ 2 *
              ((4 : ℚ) ^ k * (Nat.lcmUpto k : ℚ) ^ 2 * B k) * (Pt ^ k).coeff n := by ring
        rw [hrew, hzB, hzP]
        push_cast; ring
      choose zf hzf using hterm
      refine ⟨zHE - ∑ k ∈ (Finset.range n).attach, zf k.1 k.2, ?_⟩
      rw [hB_eq, ← Finset.sum_attach (Finset.range n)]
      dsimp only [D]
      rw [hzHE]
      push_cast
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ hzf k.1 k.2

/-! #### Conjunct 3: `Irrational period` -/

/-- **Conjunct 3:** `Irrational period` (Beukers Theorem 3 / Apéry irrationality criterion
with `4 · (2.9)² / 33.8 = 3364 / 3380 < 1`). -/
theorem irrational_period : Irrational period := by
  rw [irrational_iff_ne_rational]
  intro p q hq hper
  set s : ℤ := if 0 < q then 1 else -1
  have hsq_pos : (0 : ℤ) < s * q := by
    dsimp only [s]
    split_ifs with h
    · simpa using h
    · have : q < 0 := lt_of_le_of_ne (not_lt.mp h) hq
      linarith
  have hsq_Rpos : (0 : ℝ) < ((s * q : ℤ) : ℝ) := Int.cast_pos.mpr hsq_pos
  have hper_eq : period = ((s * p : ℤ) : ℝ) / ((s * q : ℤ) : ℝ) := by
    rw [hper]
    have hs_ne : (s : ℝ) ≠ 0 := by dsimp only [s]; split_ifs <;> norm_num
    have hq_ne : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
    push_cast
    field_simp [hs_ne, hq_ne]
  obtain ⟨N0, hN0⟩ := eventually_lcmUpto_le_pow
  obtain ⟨Cab, hCab_pos, hCab⟩ := exists_alpha_mul_A_sub_B_bound
  have hratio_lt : (3364 / 3380 : ℝ) < 1 := by norm_num
  have hlim : Tendsto (fun n : ℕ ↦ ((s * q : ℤ) : ℝ) * Cab * (3364 / 3380 : ℝ) ^ n)
      atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) hratio_lt).const_mul
      (((s * q : ℤ) : ℝ) * Cab)
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds zero_lt_one))
  set n := max N0 N1
  have hn0 : N0 ≤ n := le_max_left N0 N1
  have hn1 : N1 ≤ n := le_max_right N0 N1
  obtain ⟨zA, hzA⟩ := four_pow_mul_A_int n
  obtain ⟨zB, hzB⟩ := four_pow_lcm_sq_mul_B_int n
  let m : ℤ := (s * p) * (Nat.lcmUpto n : ℤ) ^ 2 * zA - (s * q) * zB
  have hm_eq : (m : ℝ) = ((s * q : ℤ) : ℝ) * (4 : ℝ) ^ n * (Nat.lcmUpto n : ℝ) ^ 2 *
      (alpha * (A n : ℝ) - (B n : ℝ)) := by
    have hzA_R : (4 : ℝ) ^ n * (A n : ℝ) = (zA : ℝ) := by exact_mod_cast hzA
    have hzB_R : (4 : ℝ) ^ n * (Nat.lcmUpto n : ℝ) ^ 2 * (B n : ℝ) = (zB : ℝ) := by
      exact_mod_cast hzB
    have hs_ne : (s : ℝ) ≠ 0 := by dsimp only [s]; split_ifs <;> norm_num
    have hq_ne : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
    rw [alpha_eq_period, hper_eq]
    dsimp only [m]
    push_cast
    rw [← hzA_R, ← hzB_R]
    field_simp [hs_ne, hq_ne]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    rw [hm_eq]
    have hlcm_pos : (0 : ℝ) < (Nat.lcmUpto n : ℝ) := Nat.cast_pos.mpr (Nat.lcmUpto_pos n)
    have hab_pos : 0 < alpha * (A n : ℝ) - (B n : ℝ) := alpha_mul_A_sub_B_pos n
    positivity
  have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := by
    have hm_int_pos : (0 : ℤ) < m := Int.cast_pos.mp hm_pos
    exact_mod_cast hm_int_pos
  have hm_le : (m : ℝ) ≤ ((s * q : ℤ) : ℝ) * Cab * (3364 / 3380 : ℝ) ^ n := by
    rw [hm_eq]
    have hlcm_le : (Nat.lcmUpto n : ℝ) ^ 2 ≤ ((29 / 10 : ℝ) ^ n) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hN0 n hn0) 2
    have hab_le := hCab n
    have hab_nn : 0 ≤ alpha * (A n : ℝ) - (B n : ℝ) := (alpha_mul_A_sub_B_pos n).le
    have h4_le : (4 : ℝ) ^ n * (Nat.lcmUpto n : ℝ) ^ 2 * (alpha * (A n : ℝ) - (B n : ℝ)) ≤
        (4 : ℝ) ^ n * ((29 / 10 : ℝ) ^ n) ^ 2 * (Cab / (338 / 10 : ℝ) ^ n) := by
      have h1 : (4 : ℝ) ^ n * (Nat.lcmUpto n : ℝ) ^ 2 ≤ (4 : ℝ) ^ n * ((29 / 10 : ℝ) ^ n) ^ 2 :=
        mul_le_mul_of_nonneg_left hlcm_le (by positivity)
      exact mul_le_mul h1 hab_le hab_nn (by positivity)
    have hpow_id : (4 : ℝ) ^ n * ((29 / 10 : ℝ) ^ n) ^ 2 * (Cab / (338 / 10 : ℝ) ^ n) =
        Cab * (3364 / 3380 : ℝ) ^ n := by
      rw [← pow_mul, mul_comm n 2, pow_mul, ← mul_pow, mul_div_assoc', mul_comm _ Cab,
        mul_div_assoc, ← div_pow]
      congr 2; norm_num
    calc ((s * q : ℤ) : ℝ) * (4 : ℝ) ^ n * (Nat.lcmUpto n : ℝ) ^ 2 *
            (alpha * (A n : ℝ) - (B n : ℝ))
        = ((s * q : ℤ) : ℝ) * ((4 : ℝ) ^ n * (Nat.lcmUpto n : ℝ) ^ 2 *
            (alpha * (A n : ℝ) - (B n : ℝ))) := by ring
      _ ≤ ((s * q : ℤ) : ℝ) * (Cab * (3364 / 3380 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left (h4_le.trans_eq hpow_id) hsq_Rpos.le
      _ = ((s * q : ℤ) : ℝ) * Cab * (3364 / 3380 : ℝ) ^ n := by ring
  have hm_lt : ((s * q : ℤ) : ℝ) * Cab * (3364 / 3380 : ℝ) ^ n < 1 := hN1 n hn1
  linarith

end Irrationality

end OMA.P_mo_447394

theorem OMA.solution : type_of% @OMA.S_mo_447394.main :=
  ⟨OMA.P_mo_447394.integrableOn_periodKernel,
   OMA.P_mo_447394.period_pos,
   OMA.P_mo_447394.irrational_period,
   OMA.P_mo_447394.tendsto_A_div_B_period_inv⟩
