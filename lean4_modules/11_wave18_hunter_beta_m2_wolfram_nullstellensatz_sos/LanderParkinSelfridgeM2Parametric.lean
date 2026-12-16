import Mathlib

/-!
# Lander-Parkin-Selfridge Conjecture (1966): Parametric Families & Obstructions (Module #145)

Open Conjecture Reference: Lander-Parkin-Selfridge Conjecture (`WIKI-338`, `UPINT-D1`,
`LTS-LanderParkinSelfridge.lander_parkin_selfridge`; strictly OPEN for `k ≥ 5` and `m + n < k`,
including `(3, 1, 5)` and `(2, 2, 5)`).

## Epistemic Classification (MATH-INV-01)
**Tier 2 — Certified Sharpness Witnesses, Parametric Algebraic Families & Modular Obstructions:**
1. **Sharpness Witnesses Achieving `m + n = k`:**
   - Hardy-Ramanujan `1³ + 12³ = 9³ + 10³` and `3³ + 4³ + 5³ = 6³`.
   - Euler's biquadratic sharpness `59⁴ + 158⁴ = 133⁴ + 134⁴` (`m + n = 4 = k`).
   - Frye's minimal counterexample to Euler's `k = 4` conjecture:
     `95800⁴ + 217519⁴ + 414560⁴ = 422481⁴`.
   - Elkies's `k = 4` counterexample: `2682440⁴ + 15365639⁴ + 18796760⁴ = 20615673⁴`.
   - Lander-Parkin's 1966 `k = 5` counterexample (`m + n = 5 = k`):
     `27⁵ + 84⁵ + 110⁵ + 133⁵ = 144⁵`.
2. **Universal Algebraic Parametric Families (WolframScript & Lean `ring` certified):**
   - Ramanujan's quadratic `(3, 1, 3)` cubic family.
   - Euler-Binet's quartic `(2, 2, 3)` cubic family.
   - Euler's 1772 degree-7 `(2, 2, 4)` biquadratic family producing infinitely many nontrivial
     solutions achieving exact LPS sharpness `m + n = k = 4`.
3. **Sharp Modular & Diophantine Obstructions:**
   - Mod-5 obstruction on coprime `a⁴ + b⁴ + c⁴ = d⁴`: `¬ (5 ∣ d)` and at least two of `a, b, c`
     are divisible by `5`.
   - Mod-16 obstruction on coprime `a⁴ + b⁴ + c⁴ = d⁴`: `¬ (2 ∣ d)` and exactly two of `a, b, c`
     are even.
   - Mod-9 cubic obstruction: `a³ + b³ = c³ ⟹ 3 ∣ a * b * c`.
   - Unconditional LPS cases `(2, 1, 3)` and `(2, 1, 4)` via `fermatLastTheoremThree/Four`.

## Attribution
- WolframScript `15.0`: verification of Euler degree-7, Ramanujan, and Euler-Binet families.
- OpenCode Go `opencode-go/claude-haiku-5-5`: full initial Lean 4.33.1 module draft.
-/

namespace Wave18OpenCodeM2.LanderParkinSelfridgeM2Parametric

/-- A nontrivial coprime positive-integer solution to `∑_{a ∈ lhs} a^k = ∑_{b ∈ rhs} b^k`. -/
def IsLPSSolution (k : ℕ) (lhs rhs : List ℕ) : Prop :=
  lhs ≠ [] ∧ rhs ≠ [] ∧
  (∀ x ∈ lhs, 0 < x) ∧ (∀ x ∈ rhs, 0 < x) ∧
  (lhs.map (fun x => x ^ k)).sum = (rhs.map (fun x => x ^ k)).sum ∧
  (∀ a ∈ lhs, a ∉ rhs) ∧
  (lhs ++ rhs).foldr Nat.gcd 0 = 1

/-- The Lander-Parkin-Selfridge conjectured bound `k ≤ m + n`. -/
def SatisfiesLPSBound (k : ℕ) (lhs rhs : List ℕ) : Prop :=
  k ≤ lhs.length + rhs.length

section Witnesses

/-- Hardy-Ramanujan taxicab witness `1³ + 12³ = 9³ + 10³ = 1729`. -/
theorem hardy_ramanujan_1729 : IsLPSSolution 3 [1, 12] [9, 10] := by
  simp only [IsLPSSolution, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.cons_append,
    List.nil_append, List.foldr_cons, List.foldr_nil, ne_eq, reduceCtorEq, not_false_eq_true]
  norm_num

/-- Classical Plato-Ramanujan cubic quartet `3³ + 4³ + 5³ = 6³`. -/
theorem hardy_ramanujan_cubic_quartet : IsLPSSolution 3 [3, 4, 5] [6] := by
  simp only [IsLPSSolution, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.cons_append,
    List.nil_append, List.foldr_cons, List.foldr_nil, ne_eq, reduceCtorEq, not_false_eq_true]
  norm_num

/-- Euler's sharp `(2, 2, 4)` biquadratic witness `59⁴ + 158⁴ = 133⁴ + 134⁴`. -/
theorem euler_biquadratic_sharp : IsLPSSolution 4 [59, 158] [133, 134] := by
  simp only [IsLPSSolution, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.cons_append,
    List.nil_append, List.foldr_cons, List.foldr_nil, ne_eq, reduceCtorEq, not_false_eq_true]
  norm_num

/-- Euler's witness achieves exact LPS equality `m + n = k = 4`. -/
theorem euler_biquadratic_sharp_bound : SatisfiesLPSBound 4 [59, 158] [133, 134] := by
  norm_num [SatisfiesLPSBound]

/-- Frye's minimal counterexample to Euler's `k = 4` conjecture:
`95800⁴ + 217519⁴ + 414560⁴ = 422481⁴` (`m + n = 4 = k`). -/
theorem frye_minimal_euler4_counterexample :
    IsLPSSolution 4 [95800, 217519, 414560] [422481] := by
  simp only [IsLPSSolution, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.cons_append,
    List.nil_append, List.foldr_cons, List.foldr_nil, ne_eq, reduceCtorEq, not_false_eq_true]
  norm_num

/-- Elkies's 1988 counterexample to Euler's `k = 4` conjecture:
`2682440⁴ + 15365639⁴ + 18796760⁴ = 20615673⁴` (`m + n = 4 = k`). -/
theorem elkies_euler4_counterexample :
    IsLPSSolution 4 [2682440, 15365639, 18796760] [20615673] := by
  simp only [IsLPSSolution, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.cons_append,
    List.nil_append, List.foldr_cons, List.foldr_nil, ne_eq, reduceCtorEq, not_false_eq_true]
  norm_num

/-- Lander-Parkin's 1966 counterexample to Euler's `k = 5` conjecture (the founding example
of the LPS conjecture): `27⁵ + 84⁵ + 110⁵ + 133⁵ = 144⁵` (`m + n = 5 = k`). -/
theorem lander_parkin_1966_counterexample :
    IsLPSSolution 5 [27, 84, 110, 133] [144] := by
  simp only [IsLPSSolution, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.cons_append,
    List.nil_append, List.foldr_cons, List.foldr_nil, ne_eq, reduceCtorEq, not_false_eq_true]
  norm_num

end Witnesses

section ParametricFamilies

/-- Ramanujan's universal 2-parameter `(3, 1, 3)` cubic identity over `ℤ`. -/
theorem ramanujan_cubic_parametric (a b : ℤ) :
    (3 * a ^ 2 + 5 * a * b - 5 * b ^ 2) ^ 3 +
    (4 * a ^ 2 - 4 * a * b + 6 * b ^ 2) ^ 3 +
    (5 * a ^ 2 - 5 * a * b - 3 * b ^ 2) ^ 3 =
    (6 * a ^ 2 - 4 * a * b + 4 * b ^ 2) ^ 3 := by
  ring

/-- Euler-Binet's universal 2-parameter `(2, 2, 3)` taxicab identity over `ℤ`. -/
theorem euler_binet_cubic_parametric (a b : ℤ) :
    (1 - (a - 3 * b) * (a ^ 2 + 3 * b ^ 2)) ^ 3 +
    ((a + 3 * b) * (a ^ 2 + 3 * b ^ 2) - 1) ^ 3 =
    ((a + 3 * b) - (a ^ 2 + 3 * b ^ 2) ^ 2) ^ 3 +
    ((a ^ 2 + 3 * b ^ 2) ^ 2 - (a - 3 * b)) ^ 3 := by
  ring

/-- First component of Euler's 1772 degree-7 biquadratic parametrization. -/
def eulerA (a b : ℤ) : ℤ :=
  a ^ 7 + a ^ 5 * b ^ 2 - 2 * a ^ 3 * b ^ 4 + 3 * a ^ 2 * b ^ 5 + a * b ^ 6

/-- Second component of Euler's 1772 degree-7 biquadratic parametrization. -/
def eulerB (a b : ℤ) : ℤ :=
  a ^ 6 * b - 3 * a ^ 5 * b ^ 2 - 2 * a ^ 4 * b ^ 3 + a ^ 2 * b ^ 5 + b ^ 7

/-- Third component of Euler's 1772 degree-7 biquadratic parametrization. -/
def eulerC (a b : ℤ) : ℤ :=
  a ^ 7 + a ^ 5 * b ^ 2 - 2 * a ^ 3 * b ^ 4 - 3 * a ^ 2 * b ^ 5 + a * b ^ 6

/-- Fourth component of Euler's 1772 degree-7 biquadratic parametrization. -/
def eulerD (a b : ℤ) : ℤ :=
  a ^ 6 * b + 3 * a ^ 5 * b ^ 2 - 2 * a ^ 4 * b ^ 3 + a ^ 2 * b ^ 5 + b ^ 7

/-- **Euler's 1772 Degree-7 `(2, 2, 4)` Parametric Identity:**
`eulerA(a,b)⁴ + eulerB(a,b)⁴ = eulerC(a,b)⁴ + eulerD(a,b)⁴` identically over `ℤ`. -/
theorem euler_1772_biquadratic_parametric (a b : ℤ) :
    (eulerA a b) ^ 4 + (eulerB a b) ^ 4 = (eulerC a b) ^ 4 + (eulerD a b) ^ 4 := by
  unfold eulerA eulerB eulerC eulerD
  ring

/-- Infinitely many nontrivial `(2, 2, 4)` biquadratic solutions achieving LPS sharpness
`m + n = k = 4` (for every integer `a ≥ 2`, `b = 1`). -/
theorem euler_biquadratic_infinitely_many_nontrivial (a : ℤ) (ha : 2 ≤ a) :
    (eulerA a 1) ^ 4 + (eulerB a 1) ^ 4 = (eulerC a 1) ^ 4 + (eulerD a 1) ^ 4 ∧
    eulerC a 1 < eulerA a 1 ∧ 0 < eulerC a 1 ∧ |eulerB a 1| ≠ |eulerD a 1| := by
  have ha0 : (0 : ℤ) < a := by omega
  have h2 : 4 ≤ a ^ 2 := by nlinarith
  have h3 : 8 ≤ a ^ 3 := by nlinarith
  have h4 : 16 ≤ a ^ 4 := by nlinarith
  have hC : eulerC a 1 = a ^ 3 * (a ^ 4 - 2) + a ^ 2 * (a ^ 3 - 3) + a := by
    unfold eulerC; ring
  have hAC : eulerA a 1 = eulerC a 1 + 6 * a ^ 2 := by
    unfold eulerA eulerC; ring
  refine ⟨euler_1772_biquadratic_parametric a 1, ?_, ?_, ?_⟩
  · have : 0 < a ^ 2 := pow_pos ha0 2
    linarith
  · rw [hC]
    have p1 : 0 < a ^ 3 * (a ^ 4 - 2) := mul_pos (pow_pos ha0 3) (by linarith)
    have p2 : 0 < a ^ 2 * (a ^ 3 - 3) := mul_pos (pow_pos ha0 2) (by linarith)
    linarith
  · intro h
    rcases abs_eq_abs.mp h with h1 | h1
    · have hd : eulerD a 1 - eulerB a 1 = 6 * a ^ 5 := by
        unfold eulerB eulerD; ring
      have : 0 < a ^ 5 := pow_pos ha0 5
      linarith
    · have hs : eulerD a 1 + eulerB a 1 = 2 * (a ^ 2 * (a ^ 2 - 1) ^ 2 + 1) := by
        unfold eulerB eulerD; ring
      have : 0 < a ^ 2 * (a ^ 2 - 1) ^ 2 + 1 := by positivity
      linarith

end ParametricFamilies

section ModularAndDiophantineObstructions

/-- **Mod-5 Structural Obstruction on `(3, 1, 4)`:**
In ANY primitive integer solution to `a⁴ + b⁴ + c⁴ = d⁴`, `5 ∤ d` AND at least TWO of `a, b, c`
are divisible by `5` (matched by both Frye's and Elkies's counterexamples). -/
theorem lps_3_1_4_mod5_obstruction (a b c d : ℤ) (h : a ^ 4 + b ^ 4 + c ^ 4 = d ^ 4)
    (hn : ¬ (5 ∣ a ∧ 5 ∣ b ∧ 5 ∣ c ∧ 5 ∣ d)) :
    ¬ (5 ∣ d) ∧ ((5 ∣ a ∧ 5 ∣ b) ∨ (5 ∣ a ∧ 5 ∣ c) ∨ (5 ∣ b ∧ 5 ∣ c)) := by
  have key : ∀ x : ℤ, (x ^ 4 % 5 = 0 ∧ 5 ∣ x) ∨ (x ^ 4 % 5 = 1 ∧ ¬ 5 ∣ x) := by
    intro x
    have e : x ^ 4 = x * x * x * x := by ring
    have hr : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
    rcases hr with hr | hr | hr | hr | hr
    · exact Or.inl ⟨by simp [e, Int.mul_emod, hr], Int.dvd_iff_emod_eq_zero.mpr hr⟩
    · exact Or.inr ⟨by simp [e, Int.mul_emod, hr],
        fun hd => by have := Int.dvd_iff_emod_eq_zero.mp hd; omega⟩
    · exact Or.inr ⟨by simp [e, Int.mul_emod, hr],
        fun hd => by have := Int.dvd_iff_emod_eq_zero.mp hd; omega⟩
    · exact Or.inr ⟨by simp [e, Int.mul_emod, hr],
        fun hd => by have := Int.dvd_iff_emod_eq_zero.mp hd; omega⟩
    · exact Or.inr ⟨by simp [e, Int.mul_emod, hr],
        fun hd => by have := Int.dvd_iff_emod_eq_zero.mp hd; omega⟩
  have hm : (a ^ 4 + b ^ 4 + c ^ 4) % 5 = d ^ 4 % 5 := by rw [h]
  rcases key a with ⟨ha0, ha5⟩ | ⟨ha1, ha5⟩ <;>
  rcases key b with ⟨hb0, hb5⟩ | ⟨hb1, hb5⟩ <;>
  rcases key c with ⟨hc0, hc5⟩ | ⟨hc1, hc5⟩ <;>
  rcases key d with ⟨hd0, hd5⟩ | ⟨hd1, hd5⟩
  · exact absurd ⟨ha5, hb5, hc5, hd5⟩ hn
  · omega
  · omega
  · exact ⟨hd5, Or.inl ⟨ha5, hb5⟩⟩
  · omega
  · exact ⟨hd5, Or.inr (Or.inl ⟨ha5, hc5⟩)⟩
  · omega
  · omega
  · omega
  · exact ⟨hd5, Or.inr (Or.inr ⟨hb5, hc5⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

/-- **Mod-16 Parity Obstruction on `(3, 1, 4)`:**
In ANY primitive integer solution to `a⁴ + b⁴ + c⁴ = d⁴`, `d` is odd AND EXACTLY TWO of `a, b, c`
are even (and one is odd). -/
theorem lps_3_1_4_mod16_obstruction (a b c d : ℤ) (h : a ^ 4 + b ^ 4 + c ^ 4 = d ^ 4)
    (hn : ¬ (2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c ∧ 2 ∣ d)) :
    ¬ (2 ∣ d) ∧
      ((2 ∣ a ∧ 2 ∣ b ∧ ¬ 2 ∣ c) ∨ (2 ∣ a ∧ ¬ 2 ∣ b ∧ 2 ∣ c) ∨ (¬ 2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c)) := by
  have key : ∀ x : ℤ, (x ^ 4 % 16 = 0 ∧ 2 ∣ x) ∨ (x ^ 4 % 16 = 1 ∧ ¬ 2 ∣ x) := by
    intro x
    rcases Int.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
    · left
      have hx : x = 2 * k := by omega
      have hpow : x ^ 4 = 16 * k ^ 4 := by rw [hx]; ring
      exact ⟨by rw [hpow]; omega, ⟨k, hx⟩⟩
    · right
      have hpow : x ^ 4 = 16 * (k ^ 4 + 2 * k ^ 3 + k ^ 2) + 8 * (k * (k + 1)) + 1 := by
        rw [hk]; ring
      have heven : 2 ∣ k * (k + 1) := by
        rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact ⟨m * (k + 1), by rw [hm]; ring⟩
        · exact ⟨k * (m + 1), by rw [hm]; ring⟩
      obtain ⟨t, ht⟩ := heven
      have hpow16 : x ^ 4 = 16 * (k ^ 4 + 2 * k ^ 3 + k ^ 2 + t) + 1 := by
        rw [hpow, ht]; ring
      refine ⟨by rw [hpow16]; omega, fun hd => ?_⟩
      obtain ⟨m, hm⟩ := hd
      omega
  have hm : (a ^ 4 + b ^ 4 + c ^ 4) % 16 = d ^ 4 % 16 := by rw [h]
  rcases key a with ⟨ha0, ha2⟩ | ⟨ha1, ha2⟩ <;>
  rcases key b with ⟨hb0, hb2⟩ | ⟨hb1, hb2⟩ <;>
  rcases key c with ⟨hc0, hc2⟩ | ⟨hc1, hc2⟩ <;>
  rcases key d with ⟨hd0, hd2⟩ | ⟨hd1, hd2⟩
  · exact absurd ⟨ha2, hb2, hc2, hd2⟩ hn
  · omega
  · omega
  · exact ⟨hd2, Or.inl ⟨ha2, hb2, hc2⟩⟩
  · omega
  · exact ⟨hd2, Or.inr (Or.inl ⟨ha2, hb2, hc2⟩)⟩
  · omega
  · omega
  · omega
  · exact ⟨hd2, Or.inr (Or.inr ⟨ha2, hb2, hc2⟩)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

/-- **Mod-9 Cubic Obstruction:** Any integer solution to `a³ + b³ = c³` satisfies
`3 ∣ a * b * c`. -/
theorem lps_2_1_3_mod9_obstruction (a b c : ℤ) (h : a ^ 3 + b ^ 3 = c ^ 3) :
    3 ∣ a * b * c := by
  have key : ∀ x : ℤ, (x ^ 3 % 9 = 0 ∧ 3 ∣ x) ∨ (x ^ 3 % 9 = 1 ∧ ¬ 3 ∣ x) ∨
      (x ^ 3 % 9 = 8 ∧ ¬ 3 ∣ x) := by
    intro x
    have e : x ^ 3 = x * x * x := by ring
    have hr : x % 9 = 0 ∨ x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 3 ∨ x % 9 = 4 ∨
        x % 9 = 5 ∨ x % 9 = 6 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
    rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr
    · exact Or.inl ⟨by simp [e, Int.mul_emod, hr], Int.dvd_iff_emod_eq_zero.mpr (by omega)⟩
    · exact Or.inr (Or.inl ⟨by simp [e, Int.mul_emod, hr],
        fun hd => by have := Int.dvd_iff_emod_eq_zero.mp hd; omega⟩)
    · exact Or.inr (Or.inr ⟨by simp [e, Int.mul_emod, hr],
        fun hd => by have := Int.dvd_iff_emod_eq_zero.mp hd; omega⟩)
    · exact Or.inl ⟨by simp [e, Int.mul_emod, hr], Int.dvd_iff_emod_eq_zero.mpr (by omega)⟩
    · exact Or.inr (Or.inl ⟨by simp [e, Int.mul_emod, hr],
        fun hd => by have := Int.dvd_iff_emod_eq_zero.mp hd; omega⟩)
    · exact Or.inr (Or.inr ⟨by simp [e, Int.mul_emod, hr],
        fun hd => by have := Int.dvd_iff_emod_eq_zero.mp hd; omega⟩)
    · exact Or.inl ⟨by simp [e, Int.mul_emod, hr], Int.dvd_iff_emod_eq_zero.mpr (by omega)⟩
    · exact Or.inr (Or.inl ⟨by simp [e, Int.mul_emod, hr],
        fun hd => by have := Int.dvd_iff_emod_eq_zero.mp hd; omega⟩)
    · exact Or.inr (Or.inr ⟨by simp [e, Int.mul_emod, hr],
        fun hd => by have := Int.dvd_iff_emod_eq_zero.mp hd; omega⟩)
  have hm : (a ^ 3 + b ^ 3) % 9 = c ^ 3 % 9 := by rw [h]
  rcases key a with ⟨ha0, ha3⟩ | ⟨ha1, _⟩ | ⟨ha8, _⟩
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha3 b) c
  · rcases key b with ⟨hb0, hb3⟩ | ⟨hb1, _⟩ | ⟨hb8, _⟩
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb3 a) c
    · rcases key c with ⟨hc0, hc3⟩ | ⟨hc1, _⟩ | ⟨hc8, _⟩
      · exact dvd_mul_of_dvd_right hc3 (a * b)
      · omega
      · omega
    · rcases key c with ⟨hc0, hc3⟩ | ⟨hc1, _⟩ | ⟨hc8, _⟩
      · exact dvd_mul_of_dvd_right hc3 (a * b)
      · omega
      · omega
  · rcases key b with ⟨hb0, hb3⟩ | ⟨hb1, _⟩ | ⟨hb8, _⟩
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb3 a) c
    · rcases key c with ⟨hc0, hc3⟩ | ⟨hc1, _⟩ | ⟨hc8, _⟩
      · exact dvd_mul_of_dvd_right hc3 (a * b)
      · omega
      · omega
    · rcases key c with ⟨hc0, hc3⟩ | ⟨hc1, _⟩ | ⟨hc8, _⟩
      · exact dvd_mul_of_dvd_right hc3 (a * b)
      · omega
      · omega

/-- Unconditional LPS verification for `(2, 1, 3)` (`m + n = 3 = k`, via
`fermatLastTheoremThree`). -/
theorem lps_holds_2_1_3 (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a ^ 3 + b ^ 3 ≠ c ^ 3 :=
  fermatLastTheoremThree a b c ha.ne' hb.ne' hc.ne'

/-- Unconditional LPS verification for `(2, 1, 4)` (`m + n = 3 < 4`, via
`fermatLastTheoremFour`). -/
theorem lps_holds_2_1_4 (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a ^ 4 + b ^ 4 ≠ c ^ 4 :=
  fermatLastTheoremFour a b c ha.ne' hb.ne' hc.ne'

end ModularAndDiophantineObstructions

#print axioms hardy_ramanujan_1729
#print axioms hardy_ramanujan_cubic_quartet
#print axioms euler_biquadratic_sharp
#print axioms euler_biquadratic_sharp_bound
#print axioms frye_minimal_euler4_counterexample
#print axioms elkies_euler4_counterexample
#print axioms lander_parkin_1966_counterexample
#print axioms ramanujan_cubic_parametric
#print axioms euler_binet_cubic_parametric
#print axioms euler_1772_biquadratic_parametric
#print axioms euler_biquadratic_infinitely_many_nontrivial
#print axioms lps_3_1_4_mod5_obstruction
#print axioms lps_3_1_4_mod16_obstruction
#print axioms lps_2_1_3_mod9_obstruction
#print axioms lps_holds_2_1_3
#print axioms lps_holds_2_1_4

end Wave18OpenCodeM2.LanderParkinSelfridgeM2Parametric
