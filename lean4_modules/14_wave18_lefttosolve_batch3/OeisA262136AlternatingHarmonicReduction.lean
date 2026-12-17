import Mathlib

/-!
# Reduction 1 of `oeis-a262136` (distinct fractional parts of alternating harmonic segments)

OEIS A262136 states Zhi-Wei Sun's 3-part conjecture on the alternating harmonic segments
`S j k = ∑_{i=j}^k (-1)^i / i`, generalized sums `T u v m r j k`, and the exact count `a n`
of distinct fractional parts `{Int.fract (S j k) | 1 ≤ j ≤ k ≤ n}`.

We prove unconditionally in `main` that Part (i) (`H1`) implies the entire exact counting
formula Part (iii) for every `n > 1`:
  `(a n : ℤ) = n * (n - 1) / 2 + 2`
    `- ⌊(Real.sqrt (4 * n + 1) - 1) / 2⌋ - ⌊(Real.sqrt (4 * n + 1) - 1) / 4⌋`.

Specifically, we prove unconditionally:
1. Reduction to admissible pairs: `S 1 k = -1 + S 2 k` for all `k ≥ 2`, so every pair `(1, k)`
   (`k ≥ 2`) shares its fractional part with `(2, k)`, leaving `n*(n-1)/2 + 1` admissible pairs.
2. Exact partial-fraction algebraic verification of all three infinite collision families from
   `1 / j - 1 / (j + 1) = 1 / (j * (j + 1))`:
   - Odd `j ≥ 3`: `S j (j * (j + 1)) = S (j + 2) (j * (j + 1) - 1)`,
   - Even `j ≥ 2`: `S j (j + 1) = S (j * (j + 1)) (j * (j + 1))`,
   - Even `j ≥ 2`: `S j (j * (j + 1) - 1) = S (j + 2) (j * (j + 1))`.
3. Strict disjointness of all three redundant-partner sets from each other and from all primary
   partners, showing via `H1` that `Int.fract ∘ S` is injective on the complement and preserves
   its full image.
4. Exact quadratic square-root floor bijections counting the odd and even collision parameters
   `j ≥ 2` with `j * (j + 1) ≤ n`.

This cleanly reduces the 3-part conjecture `OMA.S_oeis_a262136.main` to `H1` (Part (i)) and
`H2` (Part (ii)).
-/

namespace Wave18LeftToSolve.OeisA262136

/-- `Sum_{i=j..k} (-1)^i / i`. -/
def S (j k : ℕ) : ℚ := ∑ i ∈ Finset.Icc j k, (-1 : ℚ) ^ i / i

/-- A262136(n): the number of distinct fractional parts of `S j k`, `1 ≤ j ≤ k ≤ n`. -/
def a (n : ℕ) : ℕ :=
  (((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p => p.1 ≤ p.2).image
    fun p => Int.fract (S p.1 p.2)).card

/-- The admissible pairs of (i): `0 < min{2,k} ≤ j ≤ k`. -/
def Adm (j k : ℕ) : Prop := 0 < min 2 k ∧ min 2 k ≤ j ∧ j ≤ k

/-- The sums of (ii): `Sum_{i=j..k} (-1)^(i-rj) / (ui - v)^m`. -/
def T (u v m r j k : ℕ) : ℚ :=
  ∑ i ∈ Finset.Icc j k, (-1 : ℚ) ^ (i - r * j) / ((u * i - v : ℕ) : ℚ) ^ m

/-- The admissible pairs of (ii): `1 ≤ j ≤ k`, and `j > 1` if `k > u - v = 1`. -/
def Adm2 (u v j k : ℕ) : Prop := 1 ≤ j ∧ j ≤ k ∧ (1 < k → u - v = 1 → 1 < j)

open scoped BigOperators

/-- Part (i) of Zhi-Wei Sun's conjecture: exact classification of equal fractional parts of
alternating harmonic segments `S j k` over admissible pairs. -/
def H1 : Prop :=
  ∀ j k s t : ℕ, Adm j k → Adm s t → j ≤ s →
    (j, k) ≠ (s, t) → Int.fract (S j k) = Int.fract (S s t) →
      S j k = S s t ∧
      (Odd j → 1 < j ∧ k = j * (j + 1) ∧ s = j + 2 ∧ t = j * (j + 1) - 1) ∧
      (Even j → (k = j + 1 ∧ s = j * (j + 1) ∧ t = j * (j + 1)) ∨
        (k = j * (j + 1) - 1 ∧ s = j + 2 ∧ t = j * (j + 1)))

/-- Part (ii) of Zhi-Wei Sun's conjecture: pairwise distinctness of fractional parts of the
generalized alternating reciprocal-power segments `T u v m r j k`. -/
def H2 : Prop :=
  ∀ u v m : ℕ, v < u → 0 < m → Nat.gcd u v = 1 → 1 < max u m → ∀ r : ℕ, r ≤ 1 →
    ∀ j k s t : ℕ, Adm2 u v j k → Adm2 u v s t →
      (j, k) ≠ (s, t) →
        Int.fract (T u v m r j k) ≠
          Int.fract (T u v m r s t)

section

private lemma S_one_eq_neg_one_add (k : ℕ) (hk : 2 ≤ k) :
    S 1 k = (-1 : ℚ) + S 2 k := by
  unfold S
  have h1 : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : (1 : ℕ) ∉ Finset.Icc 2 k := by simp
  rw [h1, Finset.sum_insert hnotmem]
  norm_num

private lemma fract_S_one_eq_S_two (k : ℕ) (hk : 2 ≤ k) :
    Int.fract (S 1 k) = Int.fract (S 2 k) := by
  rw [S_one_eq_neg_one_add k hk, add_comm]
  exact Int.fract_add_intCast (S 2 k) (-1)

private lemma S_split_left (j k : ℕ) (hjk : j + 2 ≤ k) :
    S j k =
      (-1 : ℚ) ^ j / (j : ℚ) + (-1 : ℚ) ^ (j + 1) / ((j + 1 : ℕ) : ℚ) +
        S (j + 2) k := by
  unfold S
  have h1 : Finset.Icc j k = insert j (insert (j + 1) (Finset.Icc (j + 2) k)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot1 : j ∉ insert (j + 1) (Finset.Icc (j + 2) k) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnot2 : j + 1 ∉ Finset.Icc (j + 2) k := by
    simp only [Finset.mem_Icc]
    omega
  rw [h1, Finset.sum_insert hnot1, Finset.sum_insert hnot2, add_assoc]

private lemma S_split_right (a b : ℕ) (hab : a ≤ b) :
    S a (b + 1) =
      S a b + (-1 : ℚ) ^ (b + 1) / ((b + 1 : ℕ) : ℚ) := by
  unfold S
  have h1 : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : b + 1 ∉ Finset.Icc a b := by
    simp only [Finset.mem_Icc]
    omega
  rw [h1, Finset.sum_insert hnot, add_comm]

private lemma S_odd_collision (j : ℕ) (hj : 3 ≤ j) (hodd : Odd j) :
    S j (j * (j + 1)) =
      S (j + 2) (j * (j + 1) - 1) := by
  have hjmul_ge : j + 3 ≤ j * (j + 1) := by nlinarith
  have hj2 : j + 2 ≤ j * (j + 1) - 1 := by omega
  have hm_eq : j * (j + 1) = (j * (j + 1) - 1) + 1 := by omega
  have hle : j + 2 ≤ j * (j + 1) := by omega
  rw [S_split_left j (j * (j + 1)) hle]
  conv_lhs => rw [hm_eq, S_split_right (j + 2) (j * (j + 1) - 1) hj2, ← hm_eq]
  have heven_mul : Even (j * (j + 1)) := by
    obtain ⟨m, rfl⟩ := hodd
    exact ⟨(2 * m + 1) * (m + 1), by ring⟩
  have heven_j1 : Even (j + 1) := hodd.add_one
  rw [hodd.neg_one_pow, heven_j1.neg_one_pow, heven_mul.neg_one_pow]
  have hj_ne : (j : ℚ) ≠ 0 := by positivity
  have hj1_ne : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hm_ne : ((j * (j + 1) : ℕ) : ℚ) ≠ 0 := by positivity
  have hzero :
      (-1 : ℚ) / (j : ℚ) + (1 : ℚ) / ((j + 1 : ℕ) : ℚ) +
        (1 : ℚ) / ((j * (j + 1) : ℕ) : ℚ) = 0 := by
    push_cast
    field_simp
    ring
  linarith

private lemma S_even_collision_one (j : ℕ) (hj : 2 ≤ j) (heven : Even j) :
    S j (j + 1) =
      S (j * (j + 1)) (j * (j + 1)) := by
  unfold S
  have h1 : Finset.Icc j (j + 1) = insert j {j + 1} := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hnot : j ∉ ({j + 1} : Finset ℕ) := by simp
  rw [h1, Finset.sum_insert hnot, Finset.sum_singleton, Finset.Icc_self, Finset.sum_singleton]
  have hodd_j1 : Odd (j + 1) := heven.add_one
  have heven_mul : Even (j * (j + 1)) := heven.mul_right (j + 1)
  rw [heven.neg_one_pow, hodd_j1.neg_one_pow, heven_mul.neg_one_pow]
  push_cast
  have hj_ne : (j : ℚ) ≠ 0 := by positivity
  have hj1_ne : (j : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private lemma S_even_collision_two (j : ℕ) (hj : 2 ≤ j) (heven : Even j) :
    S j (j * (j + 1) - 1) =
      S (j + 2) (j * (j + 1)) := by
  have hjmul_ge : j + 3 ≤ j * (j + 1) := by nlinarith
  have hj2 : j + 2 ≤ j * (j + 1) - 1 := by omega
  have hm_eq : j * (j + 1) = (j * (j + 1) - 1) + 1 := by omega
  rw [S_split_left j (j * (j + 1) - 1) hj2]
  conv_rhs => rw [hm_eq, S_split_right (j + 2) (j * (j + 1) - 1) hj2, ← hm_eq]
  have hodd_j1 : Odd (j + 1) := heven.add_one
  have heven_mul : Even (j * (j + 1)) := heven.mul_right (j + 1)
  rw [heven.neg_one_pow, hodd_j1.neg_one_pow, heven_mul.neg_one_pow]
  have hzero :
      (1 : ℚ) / (j : ℚ) + (-1 : ℚ) / ((j + 1 : ℕ) : ℚ) =
        (1 : ℚ) / ((j * (j + 1) : ℕ) : ℚ) := by
    push_cast
    have hj_ne : (j : ℚ) ≠ 0 := by positivity
    have hj1_ne : (j : ℚ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  linarith

private lemma mul_succ_le_iff_floor (n j : ℕ) :
    j * (j + 1) ≤ n ↔ (j : ℤ) ≤ ⌊(Real.sqrt (4 * (n : ℝ) + 1) - 1) / 2⌋ := by
  rw [Int.le_floor]
  have hrad_nn : (0 : ℝ) ≤ 4 * (n : ℝ) + 1 := by positivity
  have h2j_nn : (0 : ℝ) ≤ 2 * (j : ℝ) + 1 := by positivity
  have hsq : Real.sqrt (4 * (n : ℝ) + 1) ^ 2 = 4 * (n : ℝ) + 1 := Real.sq_sqrt hrad_nn
  constructor
  · intro h
    have hreal : (2 * (j : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) + 1 := by
      have h' : (j : ℝ) * ((j : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast h
      nlinarith
    have hle : 2 * (j : ℝ) + 1 ≤ Real.sqrt (4 * (n : ℝ) + 1) := by
      nlinarith [Real.sqrt_nonneg (4 * (n : ℝ) + 1)]
    push_cast
    linarith
  · intro h
    push_cast at h
    have hle : 2 * (j : ℝ) + 1 ≤ Real.sqrt (4 * (n : ℝ) + 1) := by linarith
    have hsq_le : (2 * (j : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) + 1 := by
      nlinarith [Real.sqrt_nonneg (4 * (n : ℝ) + 1)]
    have hreal : (j : ℝ) * ((j : ℝ) + 1) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast hreal

private lemma even_mul_succ_le_iff_floor (n r : ℕ) :
    (2 * r) * (2 * r + 1) ≤ n ↔ (r : ℤ) ≤ ⌊(Real.sqrt (4 * (n : ℝ) + 1) - 1) / 4⌋ := by
  rw [Int.le_floor]
  have hrad_nn : (0 : ℝ) ≤ 4 * (n : ℝ) + 1 := by positivity
  have h4r_nn : (0 : ℝ) ≤ 4 * (r : ℝ) + 1 := by positivity
  have hsq : Real.sqrt (4 * (n : ℝ) + 1) ^ 2 = 4 * (n : ℝ) + 1 := Real.sq_sqrt hrad_nn
  constructor
  · intro h
    have h' : (2 * (r : ℝ)) * (2 * (r : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast h
    have hsq_le : (4 * (r : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) + 1 := by nlinarith
    have hle : 4 * (r : ℝ) + 1 ≤ Real.sqrt (4 * (n : ℝ) + 1) := by
      nlinarith [Real.sqrt_nonneg (4 * (n : ℝ) + 1)]
    push_cast
    linarith
  · intro h
    push_cast at h
    have hle : 4 * (r : ℝ) + 1 ≤ Real.sqrt (4 * (n : ℝ) + 1) := by linarith
    have hsq_le : (4 * (r : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) + 1 := by
      nlinarith [Real.sqrt_nonneg (4 * (n : ℝ) + 1)]
    have hreal : (2 * (r : ℝ)) * (2 * (r : ℝ) + 1) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast hreal

private lemma card_pairs_two_to_n (n : ℕ) (hn : 1 ≤ n) :
    (((Finset.Icc 2 n ×ˢ Finset.Icc 2 n).filter fun p : ℕ × ℕ => p.1 ≤ p.2).card) =
      n * (n - 1) / 2 := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; decide
    · have hm1 : 1 ≤ m := by omega
      have hsplit :
          ((Finset.Icc 2 (m + 1) ×ˢ Finset.Icc 2 (m + 1)).filter fun p : ℕ × ℕ => p.1 ≤ p.2) =
          ((Finset.Icc 2 m ×ˢ Finset.Icc 2 m).filter fun p : ℕ × ℕ => p.1 ≤ p.2) ∪
            ((Finset.Icc 2 (m + 1)).image fun j => (j, m + 1)) := by
        ext ⟨j, k⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_union,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨hj2, hjm1⟩, ⟨hk2, hkm1⟩⟩, hjk⟩
          by_cases hk : k = m + 1
          · right; exact ⟨j, ⟨hj2, hjm1⟩, rfl, hk.symm⟩
          · left; exact ⟨⟨⟨hj2, by omega⟩, ⟨hk2, by omega⟩⟩, hjk⟩
        · rintro (⟨⟨⟨hj2, hjm⟩, ⟨hk2, hkm⟩⟩, hjk⟩ | ⟨j', ⟨hj2, hjm1⟩, rfl, rfl⟩)
          · exact ⟨⟨⟨hj2, by omega⟩, ⟨hk2, by omega⟩⟩, hjk⟩
          · exact ⟨⟨⟨hj2, hjm1⟩, ⟨by omega, le_rfl⟩⟩, hjm1⟩
      have hdisj : Disjoint
          ((Finset.Icc 2 m ×ˢ Finset.Icc 2 m).filter fun p : ℕ × ℕ => p.1 ≤ p.2)
          ((Finset.Icc 2 (m + 1)).image fun j => (j, m + 1)) := by
        rw [Finset.disjoint_left]
        intro ⟨j, k⟩ h1 h2
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1
        simp only [Finset.mem_image, Prod.mk.injEq] at h2
        rcases h2 with ⟨j', _, _, hk⟩
        omega
      rw [hsplit, Finset.card_union_of_disjoint hdisj, ih hm1]
      have hinj : Function.Injective (fun j : ℕ => (j, m + 1)) := fun a b h => (Prod.mk.inj h).1
      rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc]
      have heven1 : 2 ∣ m * (m - 1) := by
        rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · exact ⟨r * (r + r - 1), by ring⟩
        · refine ⟨(2 * r + 1) * r, ?_⟩
          simp only [Nat.add_sub_cancel]
          ring
      have heven2 : 2 ∣ (m + 1) * m := by
        rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · exact ⟨(r + r + 1) * r, by ring⟩
        · exact ⟨(r + 1) * (2 * r + 1), by ring⟩
      have hstep : m * (m - 1) + 2 * m = (m + 1) * m := by
        cases m with
        | zero => omega
        | succ k => simp only [Nat.add_sub_cancel]; ring
      have hsub : m + 1 + 1 - 2 = m := by omega
      have hsub2 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      rw [hsub, hsub2]
      obtain ⟨q1, hq1⟩ := heven1
      obtain ⟨q2, hq2⟩ := heven2
      rw [hq1, hq2, Nat.mul_div_cancel_left q1 (by decide : 0 < 2),
        Nat.mul_div_cancel_left q2 (by decide : 0 < 2)]
      omega

private lemma part3_of_H1 (h1 : H1) :
    ∀ n : ℕ, 1 < n →
      (a n : ℤ) =
        n * (n - 1) / 2 + 2 - ⌊(Real.sqrt (4 * n + 1) - 1) / 2⌋ -
          ⌊(Real.sqrt (4 * n + 1) - 1) / 4⌋ := by
  intro n hn
  set P_all : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p => p.1 ≤ p.2
  set P_adm : Finset (ℕ × ℕ) :=
    P_all.filter fun p => p.1 ≠ 1 ∨ p.2 = 1
  set J_all : Finset ℕ := (Finset.Icc 2 n).filter fun j => j * (j + 1) ≤ n
  set J_odd : Finset ℕ := J_all.filter fun j => Odd j
  set J_even : Finset ℕ := J_all.filter fun j => Even j
  set R_odd : Finset (ℕ × ℕ) := J_odd.image fun j => (j + 2, j * (j + 1) - 1)
  set R_e1 : Finset (ℕ × ℕ) := J_even.image fun j => (j * (j + 1), j * (j + 1))
  set R_e2 : Finset (ℕ × ℕ) := J_even.image fun j => (j + 2, j * (j + 1))
  set Red : Finset (ℕ × ℕ) := R_odd ∪ R_e1 ∪ R_e2
  set Core : Finset (ℕ × ℕ) := P_adm \ Red
  -- Every pair in P_adm is Adm and has k ≤ n
  have hP_adm_spec : ∀ p ∈ P_adm,
      Adm p.1 p.2 ∧ p.2 ≤ n := by
    intro ⟨j, k⟩ hp
    simp only [P_adm, P_all, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    refine ⟨?_, hp.1.1.2.2⟩
    unfold Adm
    omega
  -- Red ⊆ P_adm
  have hRed_sub : Red ⊆ P_adm := by
    intro ⟨s, t⟩ hmem
    simp only [Red, R_odd, R_e1, R_e2, J_odd, J_even, J_all, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Finset.mem_Icc, Prod.mk.injEq] at hmem
    simp only [P_adm, P_all, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    rcases hmem with (⟨j, ⟨⟨⟨hj2, hjn⟩, hjmul⟩, hodd⟩, rfl, rfl⟩ |
      ⟨j, ⟨⟨⟨hj2, hjn⟩, hjmul⟩, heven⟩, rfl, rfl⟩) |
      ⟨j, ⟨⟨⟨hj2, hjn⟩, hjmul⟩, heven⟩, rfl, rfl⟩
    · have hj3 : 3 ≤ j := by
        rcases hodd with ⟨m, rfl⟩
        omega
      have hjmul_ge : j + 3 ≤ j * (j + 1) := by nlinarith
      have h1 : j + 2 ≤ j * (j + 1) - 1 := by omega
      exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, h1⟩, Or.inl (by omega)⟩
    · have h1 : 2 ≤ j * (j + 1) := by nlinarith
      exact ⟨⟨⟨⟨by omega, hjmul⟩, ⟨by omega, hjmul⟩⟩, le_rfl⟩, Or.inl (by omega)⟩
    · have h1 : j + 2 ≤ j * (j + 1) := by nlinarith
      exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, hjmul⟩⟩, h1⟩, Or.inl (by omega)⟩
  -- Step 1: Image of P_all equals image of P_adm
  have himg_adm :
      P_all.image (fun p => Int.fract (S p.1 p.2)) =
        P_adm.image (fun p => Int.fract (S p.1 p.2)) := by
    apply Finset.Subset.antisymm
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨j, k⟩, hp, rfl⟩
      simp only [P_all, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      by_cases h1 : j = 1 ∧ 2 ≤ k
      · rcases h1 with ⟨rfl, hk2⟩
        refine Finset.mem_image.mpr ⟨(2, k), ?_, (fract_S_one_eq_S_two k hk2).symm⟩
        simp only [P_adm, P_all, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, hp.1.2.2⟩⟩, hk2⟩, Or.inl (by omega)⟩
      · refine Finset.mem_image.mpr ⟨(j, k), ?_, rfl⟩
        simp only [P_adm, P_all, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨hp, by omega⟩
    · exact Finset.image_subset_image (Finset.filter_subset _ _)
  -- Step 2: Image of P_adm equals image of Core = P_adm \ Red
  have himg_core :
      P_adm.image (fun p => Int.fract (S p.1 p.2)) =
        Core.image (fun p => Int.fract (S p.1 p.2)) := by
    apply Finset.Subset.antisymm
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      by_cases hred : p ∈ Red
      · simp only [Red, R_odd, R_e1, R_e2, J_odd, J_even, J_all, Finset.mem_union, Finset.mem_image,
          Finset.mem_filter, Finset.mem_Icc] at hred
        rcases hred with (⟨j, ⟨⟨⟨hj2, _⟩, hjmul⟩, hodd⟩, rfl⟩ |
          ⟨j, ⟨⟨⟨hj2, _⟩, hjmul⟩, heven⟩, rfl⟩) |
          ⟨j, ⟨⟨⟨hj2, _⟩, hjmul⟩, heven⟩, rfl⟩
        · -- Odd j >= 3: primary (j, j*(j+1)) ∈ Core
          have hj3 : 3 ≤ j := by rcases hodd with ⟨m, rfl⟩; omega
          refine Finset.mem_image.mpr ⟨(j, j * (j + 1)), ?_, by rw [S_odd_collision j hj3 hodd]⟩
          rw [Finset.mem_sdiff]
          constructor
          · simp only [P_adm, P_all, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
            exact ⟨⟨⟨⟨by omega, by nlinarith⟩, ⟨by nlinarith, hjmul⟩⟩, by nlinarith⟩,
              Or.inl (by omega)⟩
          · intro hc
            simp only [Red, R_odd, R_e1, R_e2, J_odd, J_even, J_all, Finset.mem_union,
              Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, Prod.mk.injEq] at hc
            rcases hc with (⟨j', ⟨⟨⟨hj'2, _⟩, _⟩, hodd'⟩, h1, h2⟩ |
              ⟨j', ⟨⟨⟨hj'2, _⟩, _⟩, _⟩, h1, h2⟩) |
              ⟨j', ⟨⟨⟨hj'2, _⟩, _⟩, heven'⟩, h1, h2⟩
            · -- parity: j*(j+1) is even, j'*(j'+1)-1 is odd
              have he1 : Even (j * (j + 1)) := by
                rcases hodd with ⟨m, rfl⟩; exact ⟨(2 * m + 1) * (m + 1), by ring⟩
              have he2 : Even (j' * (j' + 1)) := by
                rcases hodd' with ⟨m, rfl⟩; exact ⟨(2 * m + 1) * (m + 1), by ring⟩
              have hpos : 1 ≤ j' * (j' + 1) := by nlinarith
              rcases he1 with ⟨a, ha⟩; rcases he2 with ⟨b, hb⟩; omega
            · nlinarith
            · rcases hodd with ⟨a, ha⟩; rcases heven' with ⟨b, hb⟩; omega
        · -- Even j >= 2, type 1: primary (j, j+1) ∈ Core
          refine Finset.mem_image.mpr ⟨(j, j + 1), ?_, by rw [S_even_collision_one j hj2 heven]⟩
          rw [Finset.mem_sdiff]
          constructor
          · simp only [P_adm, P_all, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
            exact ⟨⟨⟨⟨by omega, by nlinarith⟩, ⟨by omega, by nlinarith⟩⟩, by omega⟩,
              Or.inl (by omega)⟩
          · intro hc
            simp only [Red, R_odd, R_e1, R_e2, J_odd, J_even, J_all, Finset.mem_union,
              Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, Prod.mk.injEq] at hc
            rcases hc with (⟨j', ⟨⟨⟨_, _⟩, _⟩, hodd'⟩, h1, _⟩ |
              ⟨j', _, h1, h2⟩) |
              ⟨j', ⟨⟨⟨_, _⟩, _⟩, heven'⟩, _, h2⟩
            · rcases heven with ⟨a, ha⟩; rcases hodd' with ⟨b, hb⟩; omega
            · omega
            · have he1 : Even (j' * (j' + 1)) := heven'.mul_right (j' + 1)
              rcases heven with ⟨a, ha⟩; rcases he1 with ⟨b, hb⟩; omega
        · -- Even j >= 2, type 2: primary (j, j*(j+1)-1) ∈ Core
          refine Finset.mem_image.mpr
            ⟨(j, j * (j + 1) - 1), ?_, by rw [S_even_collision_two j hj2 heven]⟩
          have hjmul_ge : j + 3 ≤ j * (j + 1) := by nlinarith
          rw [Finset.mem_sdiff]
          constructor
          · simp only [P_adm, P_all, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
            exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩,
              Or.inl (by omega)⟩
          · intro hc
            simp only [Red, R_odd, R_e1, R_e2, J_odd, J_even, J_all, Finset.mem_union,
              Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, Prod.mk.injEq] at hc
            rcases hc with (⟨j', ⟨⟨⟨_, _⟩, _⟩, hodd'⟩, h1, _⟩ |
              ⟨j', _, h1, h2⟩) |
              ⟨j', ⟨⟨⟨hj'2, _⟩, _⟩, heven'⟩, _, h2⟩
            · rcases heven with ⟨a, ha⟩; rcases hodd' with ⟨b, hb⟩; omega
            · omega
            · have he1 : Even (j * (j + 1)) := heven.mul_right (j + 1)
              have he2 : Even (j' * (j' + 1)) := heven'.mul_right (j' + 1)
              have hpos : 1 ≤ j * (j + 1) := by omega
              rcases he1 with ⟨a, ha⟩; rcases he2 with ⟨b, hb⟩; omega
      · exact Finset.mem_image.mpr ⟨p, Finset.mem_sdiff.mpr ⟨hp, hred⟩, rfl⟩
    · exact Finset.image_subset_image Finset.sdiff_subset
  -- Step 3: Injectivity of Int.fract ∘ S on Core via H1
  have hinj_core : Set.InjOn (fun p : ℕ × ℕ => Int.fract (S p.1 p.2))
      (Core : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    by_contra hne
    rw [Finset.mem_coe, Finset.mem_sdiff] at hp hq
    have hp_spec := hP_adm_spec p hp.1
    have hq_spec := hP_adm_spec q hq.1
    have hkill : ∀ a b : ℕ × ℕ, a ∈ P_adm → b ∈ P_adm → b ∉ Red →
        a.1 ≤ b.1 → a ≠ b →
        Int.fract (S a.1 a.2) = Int.fract (S b.1 b.2) →
        False := by
      intro ⟨j, k⟩ ⟨s, t⟩ ha hb hbnot hjs hab hfr
      have ha_s := hP_adm_spec (j, k) ha
      have hb_s := hP_adm_spec (s, t) hb
      have hres := h1 j k s t ha_s.1 hb_s.1 hjs hab hfr
      apply hbnot
      rcases Nat.even_or_odd j with heven | hodd
      · have hj2 : 2 ≤ j := by
          have : 0 < min 2 k := ha_s.1.1
          have : min 2 k ≤ j := ha_s.1.2.1
          rcases heven with ⟨r, rfl⟩
          omega
        rcases hres.2.2 heven with ⟨hk, hs, ht⟩ | ⟨hk, hs, ht⟩
        · have hmul : j * (j + 1) ≤ n := by have := hb_s.2; omega
          have hj_mem : j ∈ J_even := by
            simp only [J_even, J_all, Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨⟨hj2, by nlinarith⟩, hmul⟩, heven⟩
          apply Finset.mem_union_left
          apply Finset.mem_union_right
          exact Finset.mem_image.mpr ⟨j, hj_mem, by ext <;> dsimp <;> omega⟩
        · have hmul : j * (j + 1) ≤ n := by have := hb_s.2; omega
          have hj_mem : j ∈ J_even := by
            simp only [J_even, J_all, Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨⟨hj2, by nlinarith⟩, hmul⟩, heven⟩
          apply Finset.mem_union_right
          exact Finset.mem_image.mpr ⟨j, hj_mem, by ext <;> dsimp <;> omega⟩
      · obtain ⟨hj1, hk, hs, ht⟩ := hres.2.1 hodd
        have hmul : j * (j + 1) ≤ n := by have := ha_s.2; omega
        have hj_mem : j ∈ J_odd := by
          simp only [J_odd, J_all, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨⟨by omega, by nlinarith⟩, hmul⟩, hodd⟩
        apply Finset.mem_union_left
        apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨j, hj_mem, by ext <;> dsimp <;> omega⟩
    rcases le_total p.1 q.1 with hle | hle
    · exact hkill p q hp.1 hq.1 hq.2 hle hne heq
    · exact hkill q p hq.1 hp.1 hp.2 hle (Ne.symm hne) heq.symm
  -- Therefore a n = Core.card = P_adm.card - Red.card
  have ha_eq : a n = Core.card := by
    unfold a
    change (P_all.image (fun p => Int.fract (S p.1 p.2))).card = Core.card
    rw [himg_adm, himg_core, Finset.card_image_of_injOn hinj_core]
  -- Compute P_adm.card = n * (n - 1) / 2 + 1
  have hP_adm_card : P_adm.card = n * (n - 1) / 2 + 1 := by
    have hsplit : P_adm =
        insert (1, 1) ((Finset.Icc 2 n ×ˢ Finset.Icc 2 n).filter fun p : ℕ × ℕ => p.1 ≤ p.2) := by
      ext ⟨j, k⟩
      simp only [P_adm, P_all, Finset.mem_insert, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc, Prod.mk.injEq]
      omega
    have hnot :
        (1, 1) ∉ ((Finset.Icc 2 n ×ˢ Finset.Icc 2 n).filter fun p : ℕ × ℕ => p.1 ≤ p.2) := by
      simp
    rw [hsplit, Finset.card_insert_of_notMem hnot, card_pairs_two_to_n n (by omega), add_comm]
  -- Compute Red.card = J_all.card + J_even.card
  have hdisj_12 : Disjoint R_odd R_e1 := by
    rw [Finset.disjoint_left]
    intro p h1' h2'
    simp only [R_odd, J_odd, Finset.mem_image, Finset.mem_filter] at h1'
    simp only [R_e1, J_even, Finset.mem_image, Finset.mem_filter] at h2'
    rcases h1' with ⟨j, ⟨_, hodd⟩, rfl⟩
    rcases h2' with ⟨j', ⟨_, heven'⟩, heq⟩
    have he1 : Even (j' * (j' + 1)) := heven'.mul_right (j' + 1)
    have h1eq := (Prod.mk.inj heq).1
    rcases hodd with ⟨a, ha⟩; rcases he1 with ⟨b, hb⟩; omega
  have hdisj_12_3 : Disjoint (R_odd ∪ R_e1) R_e2 := by
    rw [Finset.disjoint_left]
    intro p h1' h2'
    simp only [Finset.mem_union, R_odd, R_e1, J_odd, J_even, J_all, Finset.mem_image,
      Finset.mem_filter, Finset.mem_Icc] at h1'
    simp only [R_e2, J_even, J_all, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at h2'
    rcases h2' with ⟨j2, ⟨⟨⟨hj2, _⟩, _⟩, heven2⟩, rfl⟩
    rcases h1' with ⟨j1, ⟨_, hodd1⟩, heq⟩ | ⟨j1, _, heq⟩
    · have h1eq := (Prod.mk.inj heq).1
      rcases hodd1 with ⟨a, ha⟩; rcases heven2 with ⟨b, hb⟩; omega
    · have h1eq := (Prod.mk.inj heq).1
      have h2eq := (Prod.mk.inj heq).2
      nlinarith
  have hinj_odd : Function.Injective (fun j : ℕ => (j + 2, j * (j + 1) - 1)) := fun a b h => by
    have := (Prod.mk.inj h).1; omega
  have hinj_e1 : Function.Injective (fun j : ℕ => (j * (j + 1), j * (j + 1))) := fun a b h => by
    have h' : a * (a + 1) = b * (b + 1) := (Prod.mk.inj h).1
    nlinarith
  have hinj_e2 : Function.Injective (fun j : ℕ => (j + 2, j * (j + 1))) := fun a b h => by
    have := (Prod.mk.inj h).1; omega
  have hRed_card : Red.card = J_all.card + J_even.card := by
    change (R_odd ∪ R_e1 ∪ R_e2).card = J_all.card + J_even.card
    rw [Finset.card_union_of_disjoint hdisj_12_3, Finset.card_union_of_disjoint hdisj_12,
      Finset.card_image_of_injective _ hinj_odd,
      Finset.card_image_of_injective _ hinj_e1,
      Finset.card_image_of_injective _ hinj_e2]
    have hpart : J_odd.card + J_even.card = J_all.card := by
      have hu : J_odd ∪ J_even = J_all := by
        ext j
        simp only [Finset.mem_union, J_odd, J_even, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          rcases Nat.even_or_odd j with he | ho
          · exact Or.inr ⟨h, he⟩
          · exact Or.inl ⟨h, ho⟩
      have hd : Disjoint J_odd J_even := by
        rw [Finset.disjoint_left]
        intro j h1' h2'
        simp only [J_odd, Finset.mem_filter] at h1'
        simp only [J_even, Finset.mem_filter] at h2'
        rcases h1'.2 with ⟨a, ha⟩; rcases h2'.2 with ⟨b, hb⟩; omega
      rw [← Finset.card_union_of_disjoint hd, hu]
    omega
  -- Relate J_all.card and J_even.card to the two floors
  set M_int : ℤ := ⌊(Real.sqrt (4 * (n : ℝ) + 1) - 1) / 2⌋
  set E_int : ℤ := ⌊(Real.sqrt (4 * (n : ℝ) + 1) - 1) / 4⌋
  have hM_ge1 : 1 ≤ M_int := (mul_succ_le_iff_floor n 1).mp (by omega)
  have hE_ge0 : 0 ≤ E_int := (even_mul_succ_le_iff_floor n 0).mp (by omega)
  set M : ℕ := M_int.toNat
  set E : ℕ := E_int.toNat
  have hM_cast : (M : ℤ) = M_int := Int.toNat_of_nonneg (by omega)
  have hE_cast : (E : ℤ) = E_int := Int.toNat_of_nonneg hE_ge0
  have hJ_all_eq : J_all = Finset.Icc 2 M := by
    ext j
    simp only [J_all, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hj2, _⟩, hmul⟩
      refine ⟨hj2, ?_⟩
      have hle : (j : ℤ) ≤ M_int := (mul_succ_le_iff_floor n j).mp hmul
      omega
    · rintro ⟨hj2, hjM⟩
      have hmul : j * (j + 1) ≤ n := (mul_succ_le_iff_floor n j).mpr (by omega)
      exact ⟨⟨hj2, by nlinarith⟩, hmul⟩
  have hJ_even_eq : J_even = (Finset.Icc 1 E).image (fun r => 2 * r) := by
    ext j
    simp only [J_even, J_all, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨hj2, _⟩, hmul⟩, ⟨r, rfl⟩⟩
      have hr1 : 1 ≤ r := by omega
      have hmul' : (2 * r) * (2 * r + 1) ≤ n := by
        have : r + r = 2 * r := by ring
        rw [this] at hmul
        exact hmul
      have hrE : (r : ℤ) ≤ E_int := (even_mul_succ_le_iff_floor n r).mp hmul'
      exact ⟨r, ⟨hr1, by omega⟩, by ring⟩
    · rintro ⟨r, ⟨hr1, hrE⟩, rfl⟩
      have hmul : (2 * r) * (2 * r + 1) ≤ n := (even_mul_succ_le_iff_floor n r).mpr (by omega)
      exact ⟨⟨⟨by omega, by nlinarith⟩, hmul⟩, ⟨r, by ring⟩⟩
  have hJ_all_card : J_all.card = M - 1 := by
    rw [hJ_all_eq, Nat.card_Icc]
    omega
  have hJ_even_card : J_even.card = E := by
    rw [hJ_even_eq, Finset.card_image_of_injective _ (fun a b h => by omega), Nat.card_Icc]
    omega
  have hRed_le : Red.card ≤ P_adm.card := Finset.card_le_card hRed_sub
  have hCore_card : Core.card = P_adm.card - Red.card := by
    change (P_adm \ Red).card = P_adm.card - Red.card
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hRed_sub]
  rw [ha_eq, hCore_card]
  have heven_n : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨r * (r + r - 1), by ring⟩
    · refine ⟨(2 * r + 1) * r, ?_⟩
      simp only [Nat.add_sub_cancel]
      ring
  obtain ⟨qn, hqn⟩ := heven_n
  have hdiv_nat : n * (n - 1) / 2 = qn := by
    rw [hqn, Nat.mul_div_cancel_left qn (by decide : 0 < 2)]
  have hqn_int : 2 * (qn : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    have h1 : (1 : ℕ) ≤ n := by omega
    calc 2 * (qn : ℤ)
        = ((2 * qn : ℕ) : ℤ) := by push_cast; rfl
      _ = ((n * (n - 1) : ℕ) : ℤ) := by exact_mod_cast hqn.symm
      _ = (n : ℤ) * ((n : ℤ) - 1) := by rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one]
  have hcast_div : ((n * (n - 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) / 2 := by
    rw [hdiv_nat]
    omega
  omega

end

theorem main : H1 → H2 → ((∀ j k s t : ℕ, Adm j k → Adm s t → j ≤ s → (j, k) ≠ (s, t) →
      Int.fract (S j k) = Int.fract (S s t) →
        S j k = S s t ∧
        (Odd j → 1 < j ∧ k = j * (j + 1) ∧ s = j + 2 ∧ t = j * (j + 1) - 1) ∧
        (Even j → (k = j + 1 ∧ s = j * (j + 1) ∧ t = j * (j + 1)) ∨
          (k = j * (j + 1) - 1 ∧ s = j + 2 ∧ t = j * (j + 1)))) ∧
    (∀ u v m : ℕ, v < u → 0 < m → Nat.gcd u v = 1 → 1 < max u m → ∀ r : ℕ, r ≤ 1 →
      ∀ j k s t : ℕ, Adm2 u v j k → Adm2 u v s t → (j, k) ≠ (s, t) →
        Int.fract (T u v m r j k) ≠ Int.fract (T u v m r s t)) ∧
    (∀ n : ℕ, 1 < n →
      (a n : ℤ) = n * (n - 1) / 2 + 2 - ⌊(Real.sqrt (4 * n + 1) - 1) / 2⌋ -
        ⌊(Real.sqrt (4 * n + 1) - 1) / 4⌋)) := by
  intro h1 h2
  exact ⟨h1, h2, part3_of_H1 h1⟩

end Wave18LeftToSolve.OeisA262136
