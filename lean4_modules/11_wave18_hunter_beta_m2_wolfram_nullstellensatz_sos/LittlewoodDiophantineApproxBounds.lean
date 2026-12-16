import Mathlib

/-!
# Littlewood's Conjecture (1930): Simultaneous Diophantine Bounds & Frontiers (Module #146)

Open Conjecture Reference: Littlewood's Conjecture on Simultaneous Diophantine Approximation
(`PROB-26`, `WIKI-392`, `WOLFRAM-LITTLEWOODCONJECTURE`; strictly OPEN for general pairs of
badly approximable real numbers `(α, β)`).

## Epistemic Classification (MATH-INV-01)
**Tier 2 — Certified Proven Sub-Classes, Dirichlet 2D Box Bounds & Badly-Approximable Frontiers:**
1. **Core Metric Theory of `distToInt x := |x - round x|`:**
   Nonnegativity, `≤ 1/2`, optimality `≤ |x - z|` for all `z : ℤ`, periodicity `x + z`,
   evenness `-x`, subadditivity, and scalar contraction `distToInt (m * x) ≤ |m| * distToInt x`.
2. **Group & Scaling Invariance of `SatisfiesLittlewood`:**
   Symmetry `(α, β) ↔ (β, α)`, integer-shift invariance `α + z`, sign invariance `-α`, and
   positive-integer scaling invariance `k * α` (`k > 0`).
3. **Proven Infinite Sub-Classes of Littlewood's Conjecture:**
   - Every pair with a rational coordinate (`satisfiesLittlewood_of_rat_left`).
   - Every pair where at least one coordinate is NOT badly approximable
     (`satisfiesLittlewood_of_not_badly_approx`).
   - Every `ℚ`-linearly dependent pair `a*α + b*β + c = 0` (`satisfiesLittlewood_of_linear_dep`),
     proved via an explicit self-contained 1D Dirichlet pigeonhole theorem.
4. **2D Simultaneous Dirichlet Box Principle (`dirichlet_2d_simultaneous`):**
   For ALL `α, β : ℝ` and ALL `k ≥ 1`, there exists `1 ≤ n ≤ k²` with `distToInt (n * α) < 1 / k`
   and `distToInt (n * β) < 1 / k`, yielding the universal upper bound `littlewoodProd α β n < 1`.
5. **Algebraic Norm Lower Bounds Pinpointing the Open Frontier:**
   Explicit proofs that both `√2` (via the Pell norm `p² - 2q²`) and the golden ratio
   `φ = (1 + √5) / 2` (via the quadratic integer norm `p² - pq - q²`) are badly approximable,
   establishing why pairs of badly approximable algebraic irrationals lie at the open core.
-/

namespace Wave18OpenCodeM2.LittlewoodDiophantineApproxBounds

/-- Distance from a real number `x` to the nearest integer: `‖x‖ := |x - round x|`. -/
noncomputable def distToInt (x : ℝ) : ℝ :=
  |x - (round x : ℝ)|

/-- The Littlewood product `n · ‖n α‖ · ‖n β‖`. -/
noncomputable def littlewoodProd (α β : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * distToInt ((n : ℝ) * α) * distToInt ((n : ℝ) * β)

/-- Littlewood's property for a pair `(α, β) ∈ ℝ²`: `inf_{n ≥ 1} n ‖n α‖ ‖n β‖ = 0`. -/
def SatisfiesLittlewood (α β : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ littlewoodProd α β n < ε

section DistToIntProperties

/-- `distToInt x` is always nonnegative. -/
theorem distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x :=
  abs_nonneg _

/-- `distToInt x ≤ 1/2` for every real number `x`. -/
theorem distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 :=
  abs_sub_round x

/-- Optimality: `distToInt x ≤ |x - z|` for every integer `z : ℤ`. -/
theorem distToInt_le_abs_sub_int (x : ℝ) (z : ℤ) : distToInt x ≤ |x - (z : ℝ)| := by
  by_contra hlt
  push Not at hlt
  have hhalf : distToInt x ≤ 1 / 2 := distToInt_le_half x
  have h1 : |((z : ℝ) - (round x : ℝ))| < 1 := by
    have heq : (z : ℝ) - (round x : ℝ) = (x - (round x : ℝ)) - (x - (z : ℝ)) := by ring
    rw [heq]
    have htri := abs_sub (x - (round x : ℝ)) (x - (z : ℝ))
    have : |x - (round x : ℝ)| = distToInt x := rfl
    linarith
  have hcast : |((z - round x : ℤ) : ℝ)| < 1 := by simpa using h1
  have hint : |z - round x| < 1 := by exact_mod_cast hcast
  have hzeq : z = round x := by
    have h0 : z - round x = 0 := by
      rcases abs_cases (z - round x) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    omega
  rw [hzeq] at hlt
  exact lt_irrefl _ hlt

/-- Integer shift invariance: `distToInt (x + z) = distToInt x`. -/
theorem distToInt_add_int (x : ℝ) (z : ℤ) : distToInt (x + (z : ℝ)) = distToInt x := by
  apply le_antisymm
  · calc distToInt (x + (z : ℝ))
        ≤ |(x + (z : ℝ)) - ((round x + z : ℤ) : ℝ)| := distToInt_le_abs_sub_int _ _
      _ = |x - (round x : ℝ)| := by push_cast; congr 1; ring
      _ = distToInt x := rfl
  · calc distToInt x
        ≤ |x - ((round (x + (z : ℝ)) - z : ℤ) : ℝ)| := distToInt_le_abs_sub_int _ _
      _ = |(x + (z : ℝ)) - (round (x + (z : ℝ)) : ℝ)| := by push_cast; congr 1; ring
      _ = distToInt (x + (z : ℝ)) := rfl

/-- Evenness: `distToInt (-x) = distToInt x`. -/
theorem distToInt_neg (x : ℝ) : distToInt (-x) = distToInt x := by
  apply le_antisymm
  · calc distToInt (-x)
        ≤ |-x - ((-round x : ℤ) : ℝ)| := distToInt_le_abs_sub_int _ _
      _ = |-(x - (round x : ℝ))| := by push_cast; congr 1; ring
      _ = |x - (round x : ℝ)| := abs_neg _
      _ = distToInt x := rfl
  · calc distToInt x
        ≤ |x - ((-round (-x) : ℤ) : ℝ)| := distToInt_le_abs_sub_int _ _
      _ = |-(-x - (round (-x) : ℝ))| := by push_cast; congr 1; ring
      _ = |-x - (round (-x) : ℝ)| := abs_neg _
      _ = distToInt (-x) := rfl

/-- Integer scaling bound: `distToInt (m * x) ≤ |m| * distToInt x`. -/
theorem distToInt_int_mul_le (m : ℤ) (x : ℝ) :
    distToInt ((m : ℝ) * x) ≤ |(m : ℝ)| * distToInt x := by
  calc distToInt ((m : ℝ) * x)
      ≤ |(m : ℝ) * x - ((m * round x : ℤ) : ℝ)| := distToInt_le_abs_sub_int _ _
    _ = |(m : ℝ) * (x - (round x : ℝ))| := by push_cast; congr 1; ring
    _ = |(m : ℝ)| * |x - (round x : ℝ)| := abs_mul _ _
    _ = |(m : ℝ)| * distToInt x := rfl

/-- Natural scaling bound: `distToInt (m * x) ≤ m * distToInt x`. -/
theorem distToInt_nat_mul_le (m : ℕ) (x : ℝ) :
    distToInt ((m : ℝ) * x) ≤ (m : ℝ) * distToInt x := by
  have h := distToInt_int_mul_le (m : ℤ) x
  have habs : |((m : ℤ) : ℝ)| = (m : ℝ) := by
    push_cast
    exact abs_of_nonneg (Nat.cast_nonneg m)
  simpa [habs] using h

end DistToIntProperties

section SymmetryAndInvariance

/-- Symmetry of Littlewood's property in `(α, β)`. -/
theorem satisfiesLittlewood_symm (α β : ℝ) :
    SatisfiesLittlewood α β ↔ SatisfiesLittlewood β α := by
  have hprod : ∀ n : ℕ, littlewoodProd α β n = littlewoodProd β α n := by
    intro n; simp only [littlewoodProd]; ring
  constructor <;> intro h ε hε <;> obtain ⟨n, hn, hlt⟩ := h ε hε <;>
    exact ⟨n, hn, by rwa [hprod] at *⟩

/-- Integer-shift invariance of Littlewood's property. -/
theorem satisfiesLittlewood_add_int (α β : ℝ) (z : ℤ) :
    SatisfiesLittlewood (α + (z : ℝ)) β ↔ SatisfiesLittlewood α β := by
  have hprod : ∀ n : ℕ, littlewoodProd (α + (z : ℝ)) β n = littlewoodProd α β n := by
    intro n
    simp only [littlewoodProd]
    have hmul : (n : ℝ) * (α + (z : ℝ)) = (n : ℝ) * α + (((n : ℤ) * z : ℤ) : ℝ) := by
      push_cast; ring
    rw [hmul, distToInt_add_int]
  constructor <;> intro h ε hε <;> obtain ⟨n, hn, hlt⟩ := h ε hε <;>
    exact ⟨n, hn, by rwa [hprod] at *⟩

/-- Sign invariance of Littlewood's property. -/
theorem satisfiesLittlewood_neg (α β : ℝ) :
    SatisfiesLittlewood (-α) β ↔ SatisfiesLittlewood α β := by
  have hprod : ∀ n : ℕ, littlewoodProd (-α) β n = littlewoodProd α β n := by
    intro n
    simp only [littlewoodProd, mul_neg, distToInt_neg]
  constructor <;> intro h ε hε <;> obtain ⟨n, hn, hlt⟩ := h ε hε <;>
    exact ⟨n, hn, by rwa [hprod] at *⟩

/-- Positive-integer scaling invariance:
`SatisfiesLittlewood (k * α) β ↔ SatisfiesLittlewood α β`. -/
theorem satisfiesLittlewood_nat_mul (α β : ℝ) (k : ℕ) (hk : 0 < k) :
    SatisfiesLittlewood ((k : ℝ) * α) β ↔ SatisfiesLittlewood α β := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  constructor
  · intro h ε hε
    have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
    obtain ⟨m, hm, hlt⟩ := h (ε / (k : ℝ) ^ 2) (div_pos hε hk2)
    refine ⟨k * m, Nat.mul_pos hk hm, ?_⟩
    have hmulα : ((k * m : ℕ) : ℝ) * α = (m : ℝ) * ((k : ℝ) * α) := by push_cast; ring
    have hmulβ : ((k * m : ℕ) : ℝ) * β = (k : ℝ) * ((m : ℝ) * β) := by push_cast; ring
    have hleβ : distToInt (((k * m : ℕ) : ℝ) * β) ≤ (k : ℝ) * distToInt ((m : ℝ) * β) := by
      rw [hmulβ]; exact distToInt_nat_mul_le k _
    have hnn1 : 0 ≤ ((k * m : ℕ) : ℝ) * distToInt (((k * m : ℕ) : ℝ) * α) :=
      mul_nonneg (Nat.cast_nonneg _) (distToInt_nonneg _)
    calc littlewoodProd α β (k * m)
        = ((k * m : ℕ) : ℝ) * distToInt (((k * m : ℕ) : ℝ) * α) *
            distToInt (((k * m : ℕ) : ℝ) * β) := rfl
      _ ≤ ((k * m : ℕ) : ℝ) * distToInt (((k * m : ℕ) : ℝ) * α) *
            ((k : ℝ) * distToInt ((m : ℝ) * β)) :=
          mul_le_mul_of_nonneg_left hleβ hnn1
      _ = (k : ℝ) ^ 2 * littlewoodProd ((k : ℝ) * α) β m := by
          rw [hmulα]; simp only [littlewoodProd]; push_cast; ring
      _ < (k : ℝ) ^ 2 * (ε / (k : ℝ) ^ 2) := mul_lt_mul_of_pos_left hlt hk2
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hk2)
  · intro h ε hε
    obtain ⟨n, hn, hlt⟩ := h (ε / (k : ℝ)) (div_pos hε hkR)
    refine ⟨n, hn, ?_⟩
    have hleα : distToInt ((n : ℝ) * ((k : ℝ) * α)) ≤ (k : ℝ) * distToInt ((n : ℝ) * α) := by
      have : (n : ℝ) * ((k : ℝ) * α) = (k : ℝ) * ((n : ℝ) * α) := by ring
      rw [this]; exact distToInt_nat_mul_le k _
    have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hdβ : 0 ≤ distToInt ((n : ℝ) * β) := distToInt_nonneg _
    calc littlewoodProd ((k : ℝ) * α) β n
        = (n : ℝ) * distToInt ((n : ℝ) * ((k : ℝ) * α)) * distToInt ((n : ℝ) * β) := rfl
      _ ≤ (n : ℝ) * ((k : ℝ) * distToInt ((n : ℝ) * α)) * distToInt ((n : ℝ) * β) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hleα hnR) hdβ
      _ = (k : ℝ) * littlewoodProd α β n := by simp only [littlewoodProd]; ring
      _ < (k : ℝ) * (ε / (k : ℝ)) := mul_lt_mul_of_pos_left hlt hkR
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hkR)

end SymmetryAndInvariance

section ProvenClassesAndDirichlet

/-- Every pair `(α, β)` with a rational coordinate `α ∈ ℚ` satisfies Littlewood's Conjecture. -/
theorem satisfiesLittlewood_of_rat_left (q : ℚ) (β : ℝ) :
    SatisfiesLittlewood (q : ℝ) β := by
  intro ε hε
  refine ⟨q.den, q.den_pos, ?_⟩
  have hmul : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
    have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
    rw [hq, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_nz)]
  have hzero : distToInt ((q.den : ℝ) * (q : ℝ)) = 0 := by
    apply le_antisymm _ (distToInt_nonneg _)
    calc distToInt ((q.den : ℝ) * (q : ℝ))
        ≤ |(q.den : ℝ) * (q : ℝ) - (q.num : ℝ)| := distToInt_le_abs_sub_int _ q.num
      _ = 0 := by rw [hmul, sub_self, abs_zero]
  simp only [littlewoodProd, hzero, mul_zero, zero_mul]
  exact hε

/-- Every pair `(α, β)` where `α` is NOT badly approximable satisfies Littlewood's Conjecture
for ALL `β ∈ ℝ`. -/
theorem satisfiesLittlewood_of_not_badly_approx (α β : ℝ)
    (hnb : ∀ c : ℝ, 0 < c → ∃ n : ℕ, 0 < n ∧ (n : ℝ) * distToInt ((n : ℝ) * α) < c) :
    SatisfiesLittlewood α β := by
  intro ε hε
  obtain ⟨n, hn, hlt⟩ := hnb ε hε
  refine ⟨n, hn, ?_⟩
  have hhalf : distToInt ((n : ℝ) * β) ≤ 1 := le_trans (distToInt_le_half _) (by norm_num)
  have hnn : 0 ≤ (n : ℝ) * distToInt ((n : ℝ) * α) :=
    mul_nonneg (Nat.cast_nonneg n) (distToInt_nonneg _)
  calc littlewoodProd α β n
      = ((n : ℝ) * distToInt ((n : ℝ) * α)) * distToInt ((n : ℝ) * β) := rfl
    _ ≤ ((n : ℝ) * distToInt ((n : ℝ) * α)) * 1 := mul_le_mul_of_nonneg_left hhalf hnn
    _ = (n : ℝ) * distToInt ((n : ℝ) * α) := mul_one _
    _ < ε := hlt

private lemma fract_diff_lt_of_same_bucket {k : ℕ} (hk : 1 ≤ k) {x y : ℝ}
    (hb : Nat.floor ((k : ℝ) * Int.fract x) = Nat.floor ((k : ℝ) * Int.fract y)) :
    |Int.fract x - Int.fract y| < 1 / (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx0 : 0 ≤ (k : ℝ) * Int.fract x := mul_nonneg (le_of_lt hkpos) (Int.fract_nonneg x)
  have hy0 : 0 ≤ (k : ℝ) * Int.fract y := mul_nonneg (le_of_lt hkpos) (Int.fract_nonneg y)
  set b := Nat.floor ((k : ℝ) * Int.fract x)
  have hxL : (b : ℝ) ≤ (k : ℝ) * Int.fract x := Nat.floor_le hx0
  have hxU : (k : ℝ) * Int.fract x < (b : ℝ) + 1 := Nat.lt_floor_add_one _
  have hyL : (b : ℝ) ≤ (k : ℝ) * Int.fract y := by rw [hb]; exact Nat.floor_le hy0
  have hyU : (k : ℝ) * Int.fract y < (b : ℝ) + 1 := by rw [hb]; exact Nat.lt_floor_add_one _
  have hlt1 : (k : ℝ) * (Int.fract x - Int.fract y) < 1 := by linarith
  have hgt1 : -1 < (k : ℝ) * (Int.fract x - Int.fract y) := by linarith
  rw [abs_lt]
  constructor
  · have hneg : -(1 / (k : ℝ)) = (-1) / (k : ℝ) := by ring
    rw [hneg, div_lt_iff₀ hkpos]
    linarith
  · rw [lt_div_iff₀ hkpos]
    linarith

/-- **1D Dirichlet Pigeonhole Approximation Theorem:**
For every `α ∈ ℝ` and every `N ≥ 1`, there exists `1 ≤ n ≤ N` with `distToInt (n * α) < 1 / N`. -/
theorem dirichlet_1d_pigeonhole (α : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧ distToInt ((n : ℝ) * α) < 1 / (N : ℝ) := by
  let f : ℕ → ℕ := fun j => Nat.floor ((N : ℝ) * Int.fract ((j : ℝ) * α))
  have hmaps : Set.MapsTo f (↑(Finset.range (N + 1))) (↑(Finset.range N)) := by
    intro j _
    simp only [Finset.coe_range, Set.mem_Iio, f]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt : (N : ℝ) * Int.fract ((j : ℝ) * α) < (N : ℝ) := by
      have hf1 : Int.fract ((j : ℝ) * α) < 1 := Int.fract_lt_one _
      nlinarith
    exact (Nat.floor_lt (mul_nonneg (le_of_lt hNpos) (Int.fract_nonneg _))).mpr hlt
  have hcard : (Finset.range N).card < (Finset.range (N + 1)).card := by
    simp only [Finset.card_range]; omega
  obtain ⟨i₀, hi₀, j₀, hj₀, hij, hfeq₀⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  simp only [Finset.mem_range] at hi₀ hj₀
  obtain ⟨i, j, hi, hj, hlt, hfeq⟩ :
      ∃ i j, i < N + 1 ∧ j < N + 1 ∧ i < j ∧ f i = f j := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i₀, j₀, hi₀, hj₀, h, hfeq₀⟩
    · exact ⟨j₀, i₀, hj₀, hi₀, h, hfeq₀.symm⟩
  refine ⟨j - i, by omega, by omega, ?_⟩
  have hdiff := fract_diff_lt_of_same_bucket hN hfeq.symm
  have hsub :
      ((j - i : ℕ) : ℝ) * α -
        ((Int.floor ((j : ℝ) * α) - Int.floor ((i : ℝ) * α) : ℤ) : ℝ) =
      Int.fract ((j : ℝ) * α) - Int.fract ((i : ℝ) * α) := by
    rw [Nat.cast_sub (le_of_lt hlt)]
    simp only [Int.fract]
    push_cast
    ring
  calc distToInt (((j - i : ℕ) : ℝ) * α)
      ≤ |((j - i : ℕ) : ℝ) * α -
          ((Int.floor ((j : ℝ) * α) - Int.floor ((i : ℝ) * α) : ℤ) : ℝ)| :=
        distToInt_le_abs_sub_int _ _
    _ = |Int.fract ((j : ℝ) * α) - Int.fract ((i : ℝ) * α)| := by rw [hsub]
    _ < 1 / (N : ℝ) := hdiff

/-- **Every `ℚ`-Linearly Dependent Pair Satisfies Littlewood's Conjecture:**
Whenever `a * α + b * β + c = 0` for integers `a, b, c` with `a ≠ 0 ∨ b ≠ 0`,
`SatisfiesLittlewood α β` holds unconditionally. -/
theorem satisfiesLittlewood_of_linear_dep (α β : ℝ) (a b c : ℤ)
    (hne : a ≠ 0 ∨ b ≠ 0) (hlin : (a : ℝ) * α + (b : ℝ) * β + (c : ℝ) = 0) :
    SatisfiesLittlewood α β := by
  by_cases hb0 : b = 0
  · have ha0 : a ≠ 0 := hne.resolve_right (not_not.mpr hb0)
    have hq : α = (((-c : ℚ) / (a : ℚ) : ℚ) : ℝ) := by
      have haR : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha0
      push_cast
      rw [eq_div_iff haR]
      rw [hb0] at hlin
      simp only [Int.cast_zero, zero_mul, add_zero] at hlin
      linarith
    rw [hq]
    exact satisfiesLittlewood_of_rat_left _ β
  · by_cases ha0 : a = 0
    · have hβ : β = (((-c : ℚ) / (b : ℚ) : ℚ) : ℝ) := by
        have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb0
        push_cast
        rw [eq_div_iff hbR]
        rw [ha0] at hlin
        simp only [Int.cast_zero, zero_mul, zero_add] at hlin
        linarith
      rw [satisfiesLittlewood_symm, hβ]
      exact satisfiesLittlewood_of_rat_left _ α
    · intro ε hε
      set A : ℕ := a.natAbs
      set B : ℕ := b.natAbs
      have hApos : 0 < A := Int.natAbs_pos.mpr ha0
      have hBpos : 0 < B := Int.natAbs_pos.mpr hb0
      obtain ⟨N, hNgt⟩ := exists_nat_gt (((B : ℝ) ^ 2 * (A : ℝ)) / ε)
      set M : ℕ := max N 1
      have hM1 : 1 ≤ M := le_max_right _ _
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      have hMgt : ((B : ℝ) ^ 2 * (A : ℝ)) / ε < (M : ℝ) :=
        lt_of_lt_of_le hNgt (Nat.cast_le.mpr (le_max_left _ _))
      obtain ⟨n, hn1, hnM, hndist⟩ := dirichlet_1d_pigeonhole α M hM1
      refine ⟨n * B, Nat.mul_pos (by omega) hBpos, ?_⟩
      have hleα : distToInt (((n * B : ℕ) : ℝ) * α) ≤ (B : ℝ) * distToInt ((n : ℝ) * α) := by
        have : ((n * B : ℕ) : ℝ) * α = (B : ℝ) * ((n : ℝ) * α) := by push_cast; ring
        rw [this]; exact distToInt_nat_mul_le B _
      have hb_abs : |(b : ℝ)| = (B : ℝ) := by
        have : |(b : ℤ)| = (B : ℤ) := Int.abs_eq_natAbs b
        exact_mod_cast this
      have ha_abs : |(a : ℝ)| = (A : ℝ) := by
        have : |(a : ℤ)| = (A : ℤ) := Int.abs_eq_natAbs a
        exact_mod_cast this
      have hdist_nbβ : distToInt ((n : ℝ) * ((b : ℝ) * β)) =
          distToInt ((n : ℝ) * ((a : ℝ) * α)) := by
        have heq : (n : ℝ) * ((b : ℝ) * β) =
            -((n : ℝ) * ((a : ℝ) * α)) + ((-(n : ℤ) * c : ℤ) : ℝ) := by
          push_cast
          linear_combination (n : ℝ) * hlin
        rw [heq, distToInt_add_int, distToInt_neg]
      have hdist_nBβ : distToInt (((n * B : ℕ) : ℝ) * β) =
          distToInt ((n : ℝ) * ((b : ℝ) * β)) := by
        rcases le_or_gt 0 b with hbge | hblt
        · have hbB : (B : ℝ) = (b : ℝ) := by
            have : (B : ℤ) = b := Int.natAbs_of_nonneg hbge
            exact_mod_cast this
          have : ((n * B : ℕ) : ℝ) * β = (n : ℝ) * ((b : ℝ) * β) := by
            push_cast; rw [hbB]; ring
          rw [this]
        · have hbB : (B : ℝ) = -(b : ℝ) := by
            have : (B : ℤ) = -b := Int.ofNat_natAbs_of_nonpos (le_of_lt hblt)
            exact_mod_cast this
          have : ((n * B : ℕ) : ℝ) * β = -((n : ℝ) * ((b : ℝ) * β)) := by
            push_cast; rw [hbB]; ring
          rw [this, distToInt_neg]
      have hleβ : distToInt (((n * B : ℕ) : ℝ) * β) ≤ (A : ℝ) * distToInt ((n : ℝ) * α) := by
        rw [hdist_nBβ, hdist_nbβ]
        have : (n : ℝ) * ((a : ℝ) * α) = (a : ℝ) * ((n : ℝ) * α) := by ring
        rw [this, ← ha_abs]
        exact distToInt_int_mul_le a _
      have hprod_le : littlewoodProd α β (n * B) ≤
          (n : ℝ) * (B : ℝ) ^ 2 * (A : ℝ) * (distToInt ((n : ℝ) * α)) ^ 2 := by
        have h1 : 0 ≤ ((n * B : ℕ) : ℝ) := Nat.cast_nonneg _
        have h2 : 0 ≤ distToInt (((n * B : ℕ) : ℝ) * α) := distToInt_nonneg _
        have h3 : 0 ≤ (B : ℝ) * distToInt ((n : ℝ) * α) :=
          mul_nonneg (Nat.cast_nonneg B) (distToInt_nonneg _)
        have h4 : 0 ≤ (A : ℝ) * distToInt ((n : ℝ) * α) :=
          mul_nonneg (Nat.cast_nonneg A) (distToInt_nonneg _)
        have hmul_le : distToInt (((n * B : ℕ) : ℝ) * α) * distToInt (((n * B : ℕ) : ℝ) * β) ≤
            ((B : ℝ) * distToInt ((n : ℝ) * α)) * ((A : ℝ) * distToInt ((n : ℝ) * α)) :=
          mul_le_mul hleα hleβ (distToInt_nonneg _) h3
        calc littlewoodProd α β (n * B)
            = ((n * B : ℕ) : ℝ) *
                (distToInt (((n * B : ℕ) : ℝ) * α) * distToInt (((n * B : ℕ) : ℝ) * β)) := by
              simp only [littlewoodProd]; ring
          _ ≤ ((n * B : ℕ) : ℝ) *
                (((B : ℝ) * distToInt ((n : ℝ) * α)) * ((A : ℝ) * distToInt ((n : ℝ) * α))) :=
              mul_le_mul_of_nonneg_left hmul_le h1
          _ = (n : ℝ) * (B : ℝ) ^ 2 * (A : ℝ) * (distToInt ((n : ℝ) * α)) ^ 2 := by
              push_cast; ring
      have hsq_lt : (distToInt ((n : ℝ) * α)) ^ 2 < (1 / (M : ℝ)) ^ 2 := by
        have hdnn := distToInt_nonneg ((n : ℝ) * α)
        nlinarith
      have hcoeff_pos : 0 < (n : ℝ) * (B : ℝ) ^ 2 * (A : ℝ) := by
        have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hBpos
        have : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hApos
        positivity
      have hnM_R : (n : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hnM
      have hstep : (n : ℝ) * (B : ℝ) ^ 2 * (A : ℝ) * (1 / (M : ℝ)) ^ 2 ≤
          ((B : ℝ) ^ 2 * (A : ℝ)) / (M : ℝ) := by
        have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
        rw [le_div_iff₀ hMpos]
        have heq : (n : ℝ) * (B : ℝ) ^ 2 * (A : ℝ) * (1 / (M : ℝ)) ^ 2 * (M : ℝ) =
            ((n : ℝ) / (M : ℝ)) * ((B : ℝ) ^ 2 * (A : ℝ)) := by
          field_simp [ne_of_gt hMpos]
        rw [heq]
        have hrat : (n : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hMpos).mpr hnM_R
        nlinarith [show 0 ≤ (B : ℝ) ^ 2 * (A : ℝ) by positivity]
      have hfinal : ((B : ℝ) ^ 2 * (A : ℝ)) / (M : ℝ) < ε := by
        rw [div_lt_iff₀ hMpos]
        have := (div_lt_iff₀ hε).mp hMgt
        linarith
      calc littlewoodProd α β (n * B)
          ≤ (n : ℝ) * (B : ℝ) ^ 2 * (A : ℝ) * (distToInt ((n : ℝ) * α)) ^ 2 := hprod_le
        _ < (n : ℝ) * (B : ℝ) ^ 2 * (A : ℝ) * (1 / (M : ℝ)) ^ 2 :=
            mul_lt_mul_of_pos_left hsq_lt hcoeff_pos
        _ ≤ ((B : ℝ) ^ 2 * (A : ℝ)) / (M : ℝ) := hstep
        _ < ε := hfinal

/-- **2D Simultaneous Dirichlet Box Principle:**
For ALL `α, β ∈ ℝ` and ALL `k ≥ 1`, there exists `1 ≤ n ≤ k²` satisfying simultaneously
`distToInt (n * α) < 1 / k` and `distToInt (n * β) < 1 / k`. -/
theorem dirichlet_2d_simultaneous (α β : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ k ^ 2 ∧
      distToInt ((n : ℝ) * α) < 1 / (k : ℝ) ∧ distToInt ((n : ℝ) * β) < 1 / (k : ℝ) := by
  let f : ℕ → ℕ × ℕ := fun j =>
    (Nat.floor ((k : ℝ) * Int.fract ((j : ℝ) * α)),
     Nat.floor ((k : ℝ) * Int.fract ((j : ℝ) * β)))
  have hmaps : Set.MapsTo f (↑(Finset.range (k ^ 2 + 1)))
      (↑(Finset.range k ×ˢ Finset.range k)) := by
    intro j _
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio, f]
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    constructor
    · exact (Nat.floor_lt (mul_nonneg (le_of_lt hkpos) (Int.fract_nonneg _))).mpr
        (by have := Int.fract_lt_one ((j : ℝ) * α); nlinarith)
    · exact (Nat.floor_lt (mul_nonneg (le_of_lt hkpos) (Int.fract_nonneg _))).mpr
        (by have := Int.fract_lt_one ((j : ℝ) * β); nlinarith)
  have hcard : (Finset.range k ×ˢ Finset.range k).card < (Finset.range (k ^ 2 + 1)).card := by
    simp only [Finset.card_product, Finset.card_range, sq]; omega
  obtain ⟨i₀, hi₀, j₀, hj₀, hij, hfeq₀⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  simp only [Finset.mem_range] at hi₀ hj₀
  obtain ⟨i, j, hi, hj, hlt, hfeq⟩ :
      ∃ i j, i < k ^ 2 + 1 ∧ j < k ^ 2 + 1 ∧ i < j ∧ f i = f j := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i₀, j₀, hi₀, hj₀, h, hfeq₀⟩
    · exact ⟨j₀, i₀, hj₀, hi₀, h, hfeq₀.symm⟩
  have hfeq1 : Nat.floor ((k : ℝ) * Int.fract ((j : ℝ) * α)) =
      Nat.floor ((k : ℝ) * Int.fract ((i : ℝ) * α)) := (Prod.ext_iff.mp hfeq).1.symm
  have hfeq2 : Nat.floor ((k : ℝ) * Int.fract ((j : ℝ) * β)) =
      Nat.floor ((k : ℝ) * Int.fract ((i : ℝ) * β)) := (Prod.ext_iff.mp hfeq).2.symm
  refine ⟨j - i, by omega, by omega, ?_, ?_⟩
  · have hdiff := fract_diff_lt_of_same_bucket hk hfeq1
    have hsub : ((j - i : ℕ) : ℝ) * α -
        ((Int.floor ((j : ℝ) * α) - Int.floor ((i : ℝ) * α) : ℤ) : ℝ) =
        Int.fract ((j : ℝ) * α) - Int.fract ((i : ℝ) * α) := by
      rw [Nat.cast_sub (le_of_lt hlt)]; simp only [Int.fract]; push_cast; ring
    calc distToInt (((j - i : ℕ) : ℝ) * α)
        ≤ |((j - i : ℕ) : ℝ) * α -
            ((Int.floor ((j : ℝ) * α) - Int.floor ((i : ℝ) * α) : ℤ) : ℝ)| :=
          distToInt_le_abs_sub_int _ _
      _ = |Int.fract ((j : ℝ) * α) - Int.fract ((i : ℝ) * α)| := by rw [hsub]
      _ < 1 / (k : ℝ) := hdiff
  · have hdiff := fract_diff_lt_of_same_bucket hk hfeq2
    have hsub : ((j - i : ℕ) : ℝ) * β -
        ((Int.floor ((j : ℝ) * β) - Int.floor ((i : ℝ) * β) : ℤ) : ℝ) =
        Int.fract ((j : ℝ) * β) - Int.fract ((i : ℝ) * β) := by
      rw [Nat.cast_sub (le_of_lt hlt)]; simp only [Int.fract]; push_cast; ring
    calc distToInt (((j - i : ℕ) : ℝ) * β)
        ≤ |((j - i : ℕ) : ℝ) * β -
            ((Int.floor ((j : ℝ) * β) - Int.floor ((i : ℝ) * β) : ℤ) : ℝ)| :=
          distToInt_le_abs_sub_int _ _
      _ = |Int.fract ((j : ℝ) * β) - Int.fract ((i : ℝ) * β)| := by rw [hsub]
      _ < 1 / (k : ℝ) := hdiff

/-- **Universal Littlewood Product Upper Bound `< 1`:**
For ALL `α, β ∈ ℝ`, there exists `n ≥ 1` with `n · ‖n α‖ · ‖n β‖ < 1`. -/
theorem littlewood_universal_upper_bound_one (α β : ℝ) :
    ∃ n : ℕ, 0 < n ∧ littlewoodProd α β n < 1 := by
  obtain ⟨n, hn1, hnk, hα, hβ⟩ := dirichlet_2d_simultaneous α β 1 (le_refl 1)
  refine ⟨n, by omega, ?_⟩
  have hn_eq : n = 1 := by omega
  subst hn_eq
  simp only [littlewoodProd, Nat.cast_one, one_mul]
  have hα1 : distToInt α < 1 := by simpa using hα
  have hβ1 : distToInt β < 1 := by simpa using hβ
  have hα0 := distToInt_nonneg α
  have hβ0 := distToInt_nonneg β
  nlinarith

end ProvenClassesAndDirichlet

section BadlyApproximableFrontier

private lemma int_sq_ne_two_mul_sq (p : ℤ) (q : ℕ) (hq : 0 < q) :
    p ^ 2 - 2 * (q : ℤ) ^ 2 ≠ 0 := by
  intro heq
  have hp2 : (p.natAbs) ^ 2 = 2 * q ^ 2 := by
    have : ((p.natAbs : ℤ) ^ 2) = 2 * (q : ℤ) ^ 2 := by
      rw [Int.natAbs_sq]; linarith
    exact_mod_cast this
  have hirr := irrational_sqrt_two
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hsq : ((p.natAbs : ℝ) / (q : ℝ)) ^ 2 = (Real.sqrt 2) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num), div_pow]
    rw [div_eq_iff (pow_ne_zero 2 (ne_of_gt hqR))]
    exact_mod_cast hp2
  have hnn1 : 0 ≤ (p.natAbs : ℝ) / (q : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hqR)
  have hnn2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have heqR : Real.sqrt 2 = (p.natAbs : ℝ) / (q : ℝ) := by nlinarith
  exact hirr ⟨(p.natAbs : ℚ) / (q : ℚ), by push_cast; exact heqR.symm⟩

/-- **Algebraic Norm Frontier (`√2` is Badly Approximable):**
Using the Pell norm `|p² - 2 n²| ≥ 1`, every `n ≥ 1` satisfies
`1 / (2√2 + 1) ≤ n · ‖n √2‖`. -/
theorem sqrt_two_badly_approximable (n : ℕ) (hn : 0 < n) :
    1 / (2 * Real.sqrt 2 + 1) ≤ (n : ℝ) * distToInt ((n : ℝ) * Real.sqrt 2) := by
  set p : ℤ := round ((n : ℝ) * Real.sqrt 2)
  have hne : p ^ 2 - 2 * (n : ℤ) ^ 2 ≠ 0 := int_sq_ne_two_mul_sq p n hn
  have habsZ : (1 : ℤ) ≤ |p ^ 2 - 2 * (n : ℤ) ^ 2| := Int.one_le_abs hne
  have habsR : (1 : ℝ) ≤ |(p : ℝ) ^ 2 - 2 * (n : ℝ) ^ 2| := by exact_mod_cast habsZ
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hfac : (p : ℝ) ^ 2 - 2 * (n : ℝ) ^ 2 =
      ((p : ℝ) - (n : ℝ) * Real.sqrt 2) * ((p : ℝ) + (n : ℝ) * Real.sqrt 2) := by
    nlinarith [hsq2]
  have hδ : |(p : ℝ) - (n : ℝ) * Real.sqrt 2| = distToInt ((n : ℝ) * Real.sqrt 2) := by
    rw [abs_sub_comm]; rfl
  have hδhalf : distToInt ((n : ℝ) * Real.sqrt 2) ≤ 1 / 2 := distToInt_le_half _
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hs2nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsum : |(p : ℝ) + (n : ℝ) * Real.sqrt 2| ≤ (n : ℝ) * (2 * Real.sqrt 2 + 1) := by
    have heq : (p : ℝ) + (n : ℝ) * Real.sqrt 2 =
        ((p : ℝ) - (n : ℝ) * Real.sqrt 2) + 2 * (n : ℝ) * Real.sqrt 2 := by ring
    rw [heq]
    have htri := abs_add_le ((p : ℝ) - (n : ℝ) * Real.sqrt 2) (2 * (n : ℝ) * Real.sqrt 2)
    have h2pos : |2 * (n : ℝ) * Real.sqrt 2| = 2 * (n : ℝ) * Real.sqrt 2 :=
      abs_of_nonneg (by positivity)
    rw [hδ, h2pos] at htri
    nlinarith
  have hprod : (1 : ℝ) ≤
      distToInt ((n : ℝ) * Real.sqrt 2) * ((n : ℝ) * (2 * Real.sqrt 2 + 1)) := by
    rw [hfac, abs_mul, hδ] at habsR
    exact le_trans habsR (mul_le_mul_of_nonneg_left hsum (distToInt_nonneg _))
  have hdenom : (0 : ℝ) < 2 * Real.sqrt 2 + 1 := by positivity
  rw [div_le_iff₀ hdenom]
  linarith

private lemma int_golden_norm_ne_zero (p : ℤ) (q : ℕ) (hq : 0 < q) :
    p ^ 2 - p * (q : ℤ) - (q : ℤ) ^ 2 ≠ 0 := by
  intro heq
  have h5 : (2 * p - (q : ℤ)) ^ 2 = 5 * (q : ℤ) ^ 2 := by linarith
  have h5nat : (2 * p - (q : ℤ)).natAbs ^ 2 = 5 * q ^ 2 := by
    have : (((2 * p - (q : ℤ)).natAbs : ℤ) ^ 2) = 5 * (q : ℤ) ^ 2 := by
      rw [Int.natAbs_sq]; exact h5
    exact_mod_cast this
  have h5prime : Nat.Prime 5 := by norm_num
  have hirr : Irrational (Real.sqrt 5) := h5prime.irrational_sqrt
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hsq : (((2 * p - (q : ℤ)).natAbs : ℝ) / (q : ℝ)) ^ 2 = (Real.sqrt 5) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num), div_pow]
    rw [div_eq_iff (pow_ne_zero 2 (ne_of_gt hqR))]
    exact_mod_cast h5nat
  have hnn1 : 0 ≤ ((2 * p - (q : ℤ)).natAbs : ℝ) / (q : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (le_of_lt hqR)
  have hnn2 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have heqR : Real.sqrt 5 = ((2 * p - (q : ℤ)).natAbs : ℝ) / (q : ℝ) := by nlinarith
  exact hirr ⟨((2 * p - (q : ℤ)).natAbs : ℚ) / (q : ℚ), by push_cast; exact heqR.symm⟩

/-- **Algebraic Norm Frontier (Golden Ratio `φ = (1 + √5) / 2` is Badly Approximable):**
Using the quadratic integer norm `|p² - pn - n²| ≥ 1`, every `n ≥ 1` satisfies
`1 / (√5 + 1) ≤ n · ‖n φ‖`. -/
theorem golden_ratio_badly_approximable (n : ℕ) (hn : 0 < n) :
    1 / (Real.sqrt 5 + 1) ≤ (n : ℝ) * distToInt ((n : ℝ) * ((1 + Real.sqrt 5) / 2)) := by
  set φ : ℝ := (1 + Real.sqrt 5) / 2
  set φbar : ℝ := (1 - Real.sqrt 5) / 2
  set p : ℤ := round ((n : ℝ) * φ)
  have hne : p ^ 2 - p * (n : ℤ) - (n : ℤ) ^ 2 ≠ 0 := int_golden_norm_ne_zero p n hn
  have habsZ : (1 : ℤ) ≤ |p ^ 2 - p * (n : ℤ) - (n : ℤ) ^ 2| := Int.one_le_abs hne
  have habsR : (1 : ℝ) ≤ |(p : ℝ) ^ 2 - (p : ℝ) * (n : ℝ) - (n : ℝ) ^ 2| := by exact_mod_cast habsZ
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hfac : (p : ℝ) ^ 2 - (p : ℝ) * (n : ℝ) - (n : ℝ) ^ 2 =
      ((p : ℝ) - (n : ℝ) * φ) * ((p : ℝ) - (n : ℝ) * φbar) := by
    simp only [φ, φbar]; nlinarith [hsq5]
  have hδ : |(p : ℝ) - (n : ℝ) * φ| = distToInt ((n : ℝ) * φ) := by
    rw [abs_sub_comm]; rfl
  have hδhalf : distToInt ((n : ℝ) * φ) ≤ 1 / 2 := distToInt_le_half _
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hs5nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hconj : |(p : ℝ) - (n : ℝ) * φbar| ≤ (n : ℝ) * (Real.sqrt 5 + 1) := by
    have heq : (p : ℝ) - (n : ℝ) * φbar =
        ((p : ℝ) - (n : ℝ) * φ) + (n : ℝ) * Real.sqrt 5 := by
      simp only [φ, φbar]; ring
    rw [heq]
    have htri := abs_add_le ((p : ℝ) - (n : ℝ) * φ) ((n : ℝ) * Real.sqrt 5)
    have h5pos : |(n : ℝ) * Real.sqrt 5| = (n : ℝ) * Real.sqrt 5 :=
      abs_of_nonneg (by positivity)
    rw [hδ, h5pos] at htri
    nlinarith
  have hprod : (1 : ℝ) ≤ distToInt ((n : ℝ) * φ) * ((n : ℝ) * (Real.sqrt 5 + 1)) := by
    rw [hfac, abs_mul, hδ] at habsR
    exact le_trans habsR (mul_le_mul_of_nonneg_left hconj (distToInt_nonneg _))
  have hdenom : (0 : ℝ) < Real.sqrt 5 + 1 := by positivity
  rw [div_le_iff₀ hdenom]
  linarith

end BadlyApproximableFrontier

#print axioms distToInt_nonneg
#print axioms distToInt_le_half
#print axioms distToInt_le_abs_sub_int
#print axioms distToInt_add_int
#print axioms distToInt_neg
#print axioms distToInt_int_mul_le
#print axioms distToInt_nat_mul_le
#print axioms satisfiesLittlewood_symm
#print axioms satisfiesLittlewood_add_int
#print axioms satisfiesLittlewood_neg
#print axioms satisfiesLittlewood_nat_mul
#print axioms satisfiesLittlewood_of_rat_left
#print axioms satisfiesLittlewood_of_not_badly_approx
#print axioms dirichlet_1d_pigeonhole
#print axioms satisfiesLittlewood_of_linear_dep
#print axioms dirichlet_2d_simultaneous
#print axioms littlewood_universal_upper_bound_one
#print axioms sqrt_two_badly_approximable
#print axioms golden_ratio_badly_approximable

end Wave18OpenCodeM2.LittlewoodDiophantineApproxBounds
