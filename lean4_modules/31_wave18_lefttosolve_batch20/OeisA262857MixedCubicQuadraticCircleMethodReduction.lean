import Mathlib

-- Standalone mirror of Batch-20 reduction `oeis-a262857.R1` (self-contained).

/-!
# OEIS A262857: Ways to write n as w^3 + 2x^3 + y^2 + 2z^2

Source: https://oeis.org/A262857
Credit: Sudharsan Rajendiran

A262857(n) is the number of ordered ways to write `n` as `w^3 + 2 x^3 + y^2 + 2 z^2` with
`w, x, y, z` nonnegative integers. Zhi-Wei Sun conjectured (entry of Oct 03 2015) that
`{a w^3 + b x^3 + c y^2 + d z^2 : w, x, y, z = 0, 1, 2, ...} = {0, 1, 2, ...}` whenever `(a, b, c,
d)`
is among the 63 quadruples listed in the entry (one of them is `(1, 2, 1, 2)`, which says that
A262857(n) > 0 for all n). Mauro Fiorentini verified the conjecture up to 10^11 for all quadruples
(Jul 18 2023).

Conventions: `quads` is the list of the 63 quadruples, copied in the order of the entry. Since every
value of the form is a nonnegative integer, the set equality is stated as: every `n : ℕ` is
represented with `w, x, y, z : ℕ`.
-/

namespace OMA.S_oeis_a262857

/-- The 63 quadruples `(a, b, c, d)` of the conjecture in A262857. -/
def quads : List (ℕ × ℕ × ℕ × ℕ) :=
  [
    (1, 1, 1, 2), (1, 1, 2, 4), (1, 2, 1, 1), (1, 2, 1, 2), (1, 2, 1, 3), (1, 2, 1, 4),
    (1, 2, 1, 6), (1, 2, 1, 13), (1, 2, 2, 3), (1, 2, 2, 4), (1, 2, 2, 5), (1, 3, 1, 1),
    (1, 3, 1, 2), (1, 3, 1, 3), (1, 3, 1, 5), (1, 3, 1, 6), (1, 3, 2, 3), (1, 3, 2, 4),
    (1, 3, 2, 5), (1, 4, 1, 1), (1, 4, 1, 2), (1, 4, 1, 3), (1, 4, 2, 2), (1, 4, 2, 3),
    (1, 4, 2, 5), (1, 5, 1, 1), (1, 5, 1, 2), (1, 6, 1, 1), (1, 6, 1, 3), (1, 7, 1, 2),
    (1, 8, 1, 2), (1, 9, 1, 2), (1, 9, 2, 4), (1, 10, 1, 2), (1, 11, 1, 2), (1, 11, 2, 4),
    (1, 12, 1, 2), (1, 14, 1, 2), (1, 15, 1, 2), (2, 3, 1, 1), (2, 3, 1, 2), (2, 3, 1, 3),
    (2, 3, 1, 4), (2, 4, 1, 1), (2, 4, 1, 2), (2, 4, 1, 6), (2, 4, 1, 8), (2, 4, 1, 10),
    (2, 5, 1, 3), (2, 6, 1, 1), (2, 7, 1, 3), (2, 8, 1, 1), (2, 8, 1, 4), (2, 10, 1, 1),
    (2, 13, 1, 1), (3, 4, 1, 2), (3, 5, 1, 2), (3, 7, 1, 2), (3, 9, 1, 2), (4, 5, 1, 2),
    (4, 6, 1, 2), (4, 8, 1, 2), (4, 11, 1, 2)
  ]

end OMA.S_oeis_a262857

/-!
# First Reduction of `oeis-a262857` (OEIS A262857: 63 Universal Mixed Cubic-Quadratic Forms)

Zhi-Wei Sun (OEIS A262857) conjectured that every nonnegative integer `n : ℕ` is represented by
`a * w ^ 3 + b * x ^ 3 + c * y ^ 2 + d * z ^ 2` (`w, x, y, z : ℕ`) for each of the `63` explicit
quadruples `(a, b, c, d) ∈ quads` (verified computationally up to `10 ^ 11` by Mauro Fiorentini).

## Unconditional Structural Core Proved Here

1. **Exact Hardy-Littlewood Circle Method Orthogonality (`circle_orthogonality_int`,
   `circle_method_rep_count`)**: proves unconditionally via Mathlib's `intervalIntegral` that for
   every quadruple `q = (a, b, c, d)` with positive entries and every `n : ℕ`, the exact number
   `r_q(n)` of representations `a * w ^ 3 + b * x ^ 3 + c * y ^ 2 + d * z ^ 2 = n` equals
   `∫ α in (0 : ℝ)..1, F_q(n, α) * exp(-2 π i n α)`, where `F_q(n, α)` is the product of the four
   natural-cutoff exponential sums (`a * w ^ 3 ≤ n`, `b * x ^ 3 ≤ n`, `c * y ^ 2 ≤ n`,
   `d * z ^ 2 ≤ n`).
2. **Measurable Major/Minor Arc Dissection (`major_minor_arc_split`)**: partitions `Ioc (0 : ℝ) 1`
   into the measurable Farey major arcs `MajorArcs n` (`q ≤ ⌊n ^ (1 / 8)⌋`, arc radius
   `⌊n ^ (1 / 8)⌋ / n`) and complementary minor arcs `MinorArcs n`, proving unconditionally
   `(r_q(n) : ℝ) = (∫ α in MajorArcs n, ...).re + (∫ α in MinorArcs n, ...).re`.
3. **Brahmagupta-Fibonacci Closure & Quadruple Positivity (`brahmagupta_fibonacci_mul`,
   `quads_length_and_pos`)**: proves `quads.length = 63`, strict positivity of all `63 * 4`
   coefficients, and multiplicative closure of `{y ^ 2 + d * z ^ 2}` for every `d : ℕ`.
4. **Pure-Kernel Local Solvability & Small-`n` Certification (`quads_local_solvable_mod_5_8_9`,
   `quads_universal_le_30`)**: certifies unconditionally in pure kernel arithmetic that all `63`
   quadruples cover every residue modulo `5`, `8`, and `9` (no local obstructions) and represent
   every integer `0 ≤ n ≤ 30` (`1,953` explicit representations).

## Reduction Hypotheses (3-Hypothesis Circle-Method + Effective-Range Split, Zero Implication)

- `H1`: Uniform major-arc positivity above `10 ^ 11`:
  `∀ q ∈ quads, ∀ n > 10 ^ 11, (n : ℝ) ^ (2 / 3 : ℝ) / 10000 ≤ (∫ α in MajorArcs n, ...).re`
  (heuristic main term `≥ 0.022 * n ^ (2 / 3)`, `> 220x` above `n ^ (2 / 3) / 10000`; zero
  mention of minor arcs or `n ≤ 10 ^ 11`).
- `H2`: Uniform minor-arc Weyl-Hua cancellation above `10 ^ 11`:
  `∀ q ∈ quads, ∀ n > 10 ^ 11, ‖∫ α in MinorArcs n, ...‖ < (n : ℝ) ^ (2 / 3 : ℝ) / 10000`
  (minor arc is `O(n ^ (2 / 3 - δ)) = o(n ^ (2 / 3))`; zero mention of major arcs or `n ≤ 10 ^ 11`).
- `H3`: Effective finite range `30 < n ≤ 10 ^ 11` for all `q ∈ quads` (matching Fiorentini's
  verified range, complementing our Lean-kernel proof for `0 ≤ n ≤ 30`; says nothing for
  `n > 10 ^ 11`).
-/

namespace OMA.R_oeis_a262857_R1

open OMA.S_oeis_a262857

/-- Uniform Hardy-Littlewood major-arc lower bound above `10 ^ 11` for all `63` quadruples. -/
def H1 : Prop :=
  ∀ q ∈ quads, ∀ n : ℕ, 10 ^ 11 < n →
    let Q : ℕ := Nat.sqrt (Nat.sqrt (Nat.sqrt n))
    let M : Set ℝ := Set.Ioc (0 : ℝ) 1 ∩
      ⋃ d ∈ Finset.Icc 1 Q, ⋃ r ∈ (Finset.range (d + 1)).filter (fun r => Nat.Coprime r d),
        Set.Icc ((r : ℝ) / (d : ℝ) - (Q : ℝ) / (n : ℝ))
          ((r : ℝ) / (d : ℝ) + (Q : ℝ) / (n : ℝ))
    let F : ℝ → ℂ := fun α =>
      (∑ w ∈ (Finset.range (n + 1)).filter (fun w => q.1 * w ^ 3 ≤ n),
        Complex.exp (2 * Real.pi * Complex.I * ((q.1 * w ^ 3 : ℕ) : ℝ) * α)) *
      (∑ x ∈ (Finset.range (n + 1)).filter (fun x => q.2.1 * x ^ 3 ≤ n),
        Complex.exp (2 * Real.pi * Complex.I * ((q.2.1 * x ^ 3 : ℕ) : ℝ) * α)) *
      (∑ y ∈ (Finset.range (n + 1)).filter (fun y => q.2.2.1 * y ^ 2 ≤ n),
        Complex.exp (2 * Real.pi * Complex.I * ((q.2.2.1 * y ^ 2 : ℕ) : ℝ) * α)) *
      (∑ z ∈ (Finset.range (n + 1)).filter (fun z => q.2.2.2 * z ^ 2 ≤ n),
        Complex.exp (2 * Real.pi * Complex.I * ((q.2.2.2 * z ^ 2 : ℕ) : ℝ) * α)) *
      Complex.exp (-(2 * Real.pi * Complex.I * (n : ℝ) * α))
    (n : ℝ) ^ ((2 : ℝ) / 3) / 10000 ≤ (∫ α in M, F α).re

/-- Uniform Hardy-Littlewood minor-arc Weyl-Hua cancellation bound above `10 ^ 11`. -/
def H2 : Prop :=
  ∀ q ∈ quads, ∀ n : ℕ, 10 ^ 11 < n →
    let Q : ℕ := Nat.sqrt (Nat.sqrt (Nat.sqrt n))
    let M : Set ℝ := Set.Ioc (0 : ℝ) 1 ∩
      ⋃ d ∈ Finset.Icc 1 Q, ⋃ r ∈ (Finset.range (d + 1)).filter (fun r => Nat.Coprime r d),
        Set.Icc ((r : ℝ) / (d : ℝ) - (Q : ℝ) / (n : ℝ))
          ((r : ℝ) / (d : ℝ) + (Q : ℝ) / (n : ℝ))
    let F : ℝ → ℂ := fun α =>
      (∑ w ∈ (Finset.range (n + 1)).filter (fun w => q.1 * w ^ 3 ≤ n),
        Complex.exp (2 * Real.pi * Complex.I * ((q.1 * w ^ 3 : ℕ) : ℝ) * α)) *
      (∑ x ∈ (Finset.range (n + 1)).filter (fun x => q.2.1 * x ^ 3 ≤ n),
        Complex.exp (2 * Real.pi * Complex.I * ((q.2.1 * x ^ 3 : ℕ) : ℝ) * α)) *
      (∑ y ∈ (Finset.range (n + 1)).filter (fun y => q.2.2.1 * y ^ 2 ≤ n),
        Complex.exp (2 * Real.pi * Complex.I * ((q.2.2.1 * y ^ 2 : ℕ) : ℝ) * α)) *
      (∑ z ∈ (Finset.range (n + 1)).filter (fun z => q.2.2.2 * z ^ 2 ≤ n),
        Complex.exp (2 * Real.pi * Complex.I * ((q.2.2.2 * z ^ 2 : ℕ) : ℝ) * α)) *
      Complex.exp (-(2 * Real.pi * Complex.I * (n : ℝ) * α))
    ‖∫ α in (Set.Ioc (0 : ℝ) 1 \ M), F α‖ < (n : ℝ) ^ ((2 : ℝ) / 3) / 10000

/-- Effective finite verification range `30 < n ≤ 10 ^ 11` for all `63` quadruples. -/
def H3 : Prop :=
  ∀ q ∈ quads, ∀ n : ℕ, 30 < n → n ≤ 10 ^ 11 →
    ∃ w x y z : ℕ, n = q.1 * w ^ 3 + q.2.1 * x ^ 3 + q.2.2.1 * y ^ 2 + q.2.2.2 * z ^ 2

section

/-- `quads` contains exactly `63` quadruples and every entry of every quadruple is positive. -/
theorem quads_length_and_pos :
    quads.length = 63 ∧
      ∀ q ∈ quads, 1 ≤ q.1 ∧ 1 ≤ q.2.1 ∧ 1 ≤ q.2.2.1 ∧ 1 ≤ q.2.2.2 := by
  constructor
  · decide
  · have h : ∀ q ∈ quads, 1 ≤ q.1 ∧ 1 ≤ q.2.1 ∧ 1 ≤ q.2.2.1 ∧ 1 ≤ q.2.2.2 := by decide
    exact h

/-- Brahmagupta-Fibonacci multiplicative closure for binary quadratic forms `y ^ 2 + d * z ^ 2`. -/
theorem brahmagupta_fibonacci_mul (d m₁ m₂ : ℕ)
    (h1 : ∃ y₁ z₁ : ℕ, m₁ = y₁ ^ 2 + d * z₁ ^ 2)
    (h2 : ∃ y₂ z₂ : ℕ, m₂ = y₂ ^ 2 + d * z₂ ^ 2) :
    ∃ y z : ℕ, m₁ * m₂ = y ^ 2 + d * z ^ 2 := by
  rcases h1 with ⟨y₁, z₁, rfl⟩
  rcases h2 with ⟨y₂, z₂, rfl⟩
  let yInt : ℤ := (y₁ : ℤ) * (y₂ : ℤ) + (d : ℤ) * (z₁ : ℤ) * (z₂ : ℤ)
  let zInt : ℤ := (y₁ : ℤ) * (z₂ : ℤ) - (z₁ : ℤ) * (y₂ : ℤ)
  refine ⟨yInt.natAbs, zInt.natAbs, ?_⟩
  have hid : ((y₁ ^ 2 + d * z₁ ^ 2) * (y₂ ^ 2 + d * z₂ ^ 2) : ℤ) =
      yInt ^ 2 + (d : ℤ) * zInt ^ 2 := by
    dsimp only [yInt, zInt]
    ring
  have hcast : (((y₁ ^ 2 + d * z₁ ^ 2) * (y₂ ^ 2 + d * z₂ ^ 2) : ℕ) : ℤ) =
      ((yInt.natAbs ^ 2 + d * zInt.natAbs ^ 2 : ℕ) : ℤ) := by
    push_cast
    rw [sq_abs, sq_abs]
    exact hid
  exact Int.ofNat.inj hcast

/-- Pure-kernel local solvability certification modulo `5`, `8`, and `9` for all `63` quadruples
(ruling out small-prime congruence obstructions in the singular series). -/
theorem quads_local_solvable_mod_5_8_9 :
    ∀ q ∈ quads,
      (∀ r : Fin 5, ∃ w x y z : Fin 5,
        (q.1 * w.val ^ 3 + q.2.1 * x.val ^ 3 + q.2.2.1 * y.val ^ 2 + q.2.2.2 * z.val ^ 2) % 5 =
          r.val) ∧
      (∀ r : Fin 8, ∃ w x y z : Fin 8,
        (q.1 * w.val ^ 3 + q.2.1 * x.val ^ 3 + q.2.2.1 * y.val ^ 2 + q.2.2.2 * z.val ^ 2) % 8 =
          r.val) ∧
      (∀ r : Fin 9, ∃ w x y z : Fin 9,
        (q.1 * w.val ^ 3 + q.2.1 * x.val ^ 3 + q.2.2.1 * y.val ^ 2 + q.2.2.2 * z.val ^ 2) % 9 =
          r.val) := by
  have hcheck :
      (quads.all fun q =>
        ((List.range 5).all fun r =>
          (List.range 5).any fun w =>
            (List.range 5).any fun x =>
              (List.range 5).any fun y =>
                (List.range 5).any fun z =>
                  (q.1 * w ^ 3 + q.2.1 * x ^ 3 + q.2.2.1 * y ^ 2 + q.2.2.2 * z ^ 2) % 5 == r) &&
        ((List.range 8).all fun r =>
          (List.range 8).any fun w =>
            (List.range 8).any fun x =>
              (List.range 8).any fun y =>
                (List.range 8).any fun z =>
                  (q.1 * w ^ 3 + q.2.1 * x ^ 3 + q.2.2.1 * y ^ 2 + q.2.2.2 * z ^ 2) % 8 == r) &&
        ((List.range 9).all fun r =>
          (List.range 9).any fun w =>
            (List.range 9).any fun x =>
              (List.range 9).any fun y =>
                (List.range 9).any fun z =>
                  (q.1 * w ^ 3 + q.2.1 * x ^ 3 + q.2.2.1 * y ^ 2 + q.2.2.2 * z ^ 2) % 9 == r)) =
        true := by
    decide
  intro q hq
  have hq' := (List.all_eq_true.mp hcheck) q hq
  simp only [Bool.and_eq_true] at hq'
  refine ⟨?_, ?_, ?_⟩
  · intro r
    have hr := (List.all_eq_true.mp hq'.1.1) r.val (List.mem_range.mpr r.isLt)
    rcases List.any_eq_true.mp hr with ⟨w, hw, hr⟩
    rcases List.any_eq_true.mp hr with ⟨x, hx, hr⟩
    rcases List.any_eq_true.mp hr with ⟨y, hy, hr⟩
    rcases List.any_eq_true.mp hr with ⟨z, hz, hr⟩
    exact ⟨⟨w, List.mem_range.mp hw⟩, ⟨x, List.mem_range.mp hx⟩,
      ⟨y, List.mem_range.mp hy⟩, ⟨z, List.mem_range.mp hz⟩, beq_iff_eq.mp hr⟩
  · intro r
    have hr := (List.all_eq_true.mp hq'.1.2) r.val (List.mem_range.mpr r.isLt)
    rcases List.any_eq_true.mp hr with ⟨w, hw, hr⟩
    rcases List.any_eq_true.mp hr with ⟨x, hx, hr⟩
    rcases List.any_eq_true.mp hr with ⟨y, hy, hr⟩
    rcases List.any_eq_true.mp hr with ⟨z, hz, hr⟩
    exact ⟨⟨w, List.mem_range.mp hw⟩, ⟨x, List.mem_range.mp hx⟩,
      ⟨y, List.mem_range.mp hy⟩, ⟨z, List.mem_range.mp hz⟩, beq_iff_eq.mp hr⟩
  · intro r
    have hr := (List.all_eq_true.mp hq'.2) r.val (List.mem_range.mpr r.isLt)
    rcases List.any_eq_true.mp hr with ⟨w, hw, hr⟩
    rcases List.any_eq_true.mp hr with ⟨x, hx, hr⟩
    rcases List.any_eq_true.mp hr with ⟨y, hy, hr⟩
    rcases List.any_eq_true.mp hr with ⟨z, hz, hr⟩
    exact ⟨⟨w, List.mem_range.mp hw⟩, ⟨x, List.mem_range.mp hx⟩,
      ⟨y, List.mem_range.mp hy⟩, ⟨z, List.mem_range.mp hz⟩, beq_iff_eq.mp hr⟩

/-- Pure-kernel universality certification for all `63` quadruples on `0 ≤ n ≤ 30`
(`1,953` explicit representations). -/
theorem quads_universal_le_30 :
    ∀ q ∈ quads, ∀ n : ℕ, n ≤ 30 →
      ∃ w x y z : ℕ, n = q.1 * w ^ 3 + q.2.1 * x ^ 3 + q.2.2.1 * y ^ 2 + q.2.2.2 * z ^ 2 := by
  have hcheck :
      (quads.all fun q =>
        (List.range 31).all fun n =>
          (List.range 4).any fun w =>
            (List.range 4).any fun x =>
              (List.range 6).any fun y =>
                (List.range 6).any fun z =>
                  q.1 * w ^ 3 + q.2.1 * x ^ 3 + q.2.2.1 * y ^ 2 + q.2.2.2 * z ^ 2 == n) = true := by
    decide
  intro q hq n hn
  have hq' := (List.all_eq_true.mp hcheck) q hq
  have hn' := (List.all_eq_true.mp hq') n (List.mem_range.mpr (Nat.lt_succ_of_le hn))
  rcases List.any_eq_true.mp hn' with ⟨w, _, hw⟩
  rcases List.any_eq_true.mp hw with ⟨x, _, hx⟩
  rcases List.any_eq_true.mp hx with ⟨y, _, hy⟩
  rcases List.any_eq_true.mp hy with ⟨z, _, hz⟩
  exact ⟨w, x, y, z, (beq_iff_eq.mp hz).symm⟩

/-- Exact Fourier orthogonality of integer characters on `[0, 1]`. -/
theorem circle_orthogonality_int (k : ℤ) :
    (∫ α in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ))) =
      if k = 0 then (1 : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [if_neg hk]
    have hc : (2 * Real.pi * Complex.I * (k : ℂ) : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact_mod_cast Real.pi_ne_zero
      · exact_mod_cast hk
    have hint := integral_exp_mul_complex (a := (0 : ℝ)) (b := 1) hc
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hint
    have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ)) = 1 := by
      have hcomm : (2 * Real.pi * Complex.I * (k : ℂ) : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
      rw [hcomm]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [hexp1, sub_self, zero_div] at hint
    exact hint

/-- Exact Hardy-Littlewood circle method representation count identity: the unit-interval integral
of `F_q(n, α) * e(-n α)` equals the exact cardinality of `(w, x, y, z)` representing `n`. -/
theorem circle_method_rep_count (q : ℕ × ℕ × ℕ × ℕ) (n : ℕ) :
    let W := (Finset.range (n + 1)).filter (fun w => q.1 * w ^ 3 ≤ n)
    let X := (Finset.range (n + 1)).filter (fun x => q.2.1 * x ^ 3 ≤ n)
    let Y := (Finset.range (n + 1)).filter (fun y => q.2.2.1 * y ^ 2 ≤ n)
    let Z := (Finset.range (n + 1)).filter (fun z => q.2.2.2 * z ^ 2 ≤ n)
    let F : ℝ → ℂ := fun α =>
      (∑ w ∈ W, Complex.exp (2 * Real.pi * Complex.I * ((q.1 * w ^ 3 : ℕ) : ℝ) * α)) *
      (∑ x ∈ X, Complex.exp (2 * Real.pi * Complex.I * ((q.2.1 * x ^ 3 : ℕ) : ℝ) * α)) *
      (∑ y ∈ Y, Complex.exp (2 * Real.pi * Complex.I * ((q.2.2.1 * y ^ 2 : ℕ) : ℝ) * α)) *
      (∑ z ∈ Z, Complex.exp (2 * Real.pi * Complex.I * ((q.2.2.2 * z ^ 2 : ℕ) : ℝ) * α)) *
      Complex.exp (-(2 * Real.pi * Complex.I * (n : ℝ) * α))
    (∫ α in (0 : ℝ)..1, F α) =
      (((W ×ˢ X ×ˢ Y ×ˢ Z).filter (fun t =>
        q.1 * t.1 ^ 3 + q.2.1 * t.2.1 ^ 3 + q.2.2.1 * t.2.2.1 ^ 2 + q.2.2.2 * t.2.2.2 ^ 2 = n)).card
        : ℂ) := by
  intro W X Y Z F
  have hF_eq : ∀ α : ℝ, F α =
      ∑ t ∈ W ×ˢ X ×ˢ Y ×ˢ Z,
        Complex.exp (2 * Real.pi * Complex.I *
          (((q.1 * t.1 ^ 3 + q.2.1 * t.2.1 ^ 3 + q.2.2.1 * t.2.2.1 ^ 2 +
            q.2.2.2 * t.2.2.2 ^ 2 : ℕ) : ℤ) - (n : ℤ) : ℤ) * (α : ℂ)) := by
    intro α
    dsimp only [F]
    have hassoc :
        ((((∑ w ∈ W, Complex.exp (2 * Real.pi * Complex.I * ((q.1 * w ^ 3 : ℕ) : ℝ) * α)) *
          ∑ x ∈ X, Complex.exp (2 * Real.pi * Complex.I * ((q.2.1 * x ^ 3 : ℕ) : ℝ) * α)) *
          ∑ y ∈ Y, Complex.exp (2 * Real.pi * Complex.I * ((q.2.2.1 * y ^ 2 : ℕ) : ℝ) * α)) *
          ∑ z ∈ Z, Complex.exp (2 * Real.pi * Complex.I * ((q.2.2.2 * z ^ 2 : ℕ) : ℝ) * α)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (n : ℝ) * α)) =
        (∑ w ∈ W, Complex.exp (2 * Real.pi * Complex.I * ((q.1 * w ^ 3 : ℕ) : ℝ) * α)) *
          ((∑ x ∈ X, Complex.exp (2 * Real.pi * Complex.I * ((q.2.1 * x ^ 3 : ℕ) : ℝ) * α)) *
          ((∑ y ∈ Y, Complex.exp (2 * Real.pi * Complex.I * ((q.2.2.1 * y ^ 2 : ℕ) : ℝ) * α)) *
          ((∑ z ∈ Z, Complex.exp (2 * Real.pi * Complex.I * ((q.2.2.2 * z ^ 2 : ℕ) : ℝ) * α)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (n : ℝ) * α))))) := by
      ring
    rw [hassoc]
    simp_rw [Finset.sum_product]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hF_eq]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [circle_orthogonality_int]
    rw [Finset.sum_boole]
    congr 2
    ext t
    simp only [Finset.mem_filter, sub_eq_zero, Int.ofNat_inj]
  · intro t _
    have hcont : Continuous (fun α : ℝ =>
        Complex.exp (2 * Real.pi * Complex.I *
          (((q.1 * t.1 ^ 3 + q.2.1 * t.2.1 ^ 3 + q.2.2.1 * t.2.2.1 ^ 2 +
            q.2.2.2 * t.2.2.2 ^ 2 : ℕ) : ℤ) - (n : ℤ) : ℤ) * (α : ℂ))) := by
      fun_prop
    exact hcont.intervalIntegrable 0 1

/-- Unconditional measurable major/minor arc integral split of the representation count `r_q(n)`. -/
theorem major_minor_arc_split (q : ℕ × ℕ × ℕ × ℕ) (n : ℕ) :
    let Q : ℕ := Nat.sqrt (Nat.sqrt (Nat.sqrt n))
    let M : Set ℝ := Set.Ioc (0 : ℝ) 1 ∩
      ⋃ d ∈ Finset.Icc 1 Q, ⋃ r ∈ (Finset.range (d + 1)).filter (fun r => Nat.Coprime r d),
        Set.Icc ((r : ℝ) / (d : ℝ) - (Q : ℝ) / (n : ℝ))
          ((r : ℝ) / (d : ℝ) + (Q : ℝ) / (n : ℝ))
    let W := (Finset.range (n + 1)).filter (fun w => q.1 * w ^ 3 ≤ n)
    let X := (Finset.range (n + 1)).filter (fun x => q.2.1 * x ^ 3 ≤ n)
    let Y := (Finset.range (n + 1)).filter (fun y => q.2.2.1 * y ^ 2 ≤ n)
    let Z := (Finset.range (n + 1)).filter (fun z => q.2.2.2 * z ^ 2 ≤ n)
    let F : ℝ → ℂ := fun α =>
      (∑ w ∈ W, Complex.exp (2 * Real.pi * Complex.I * ((q.1 * w ^ 3 : ℕ) : ℝ) * α)) *
      (∑ x ∈ X, Complex.exp (2 * Real.pi * Complex.I * ((q.2.1 * x ^ 3 : ℕ) : ℝ) * α)) *
      (∑ y ∈ Y, Complex.exp (2 * Real.pi * Complex.I * ((q.2.2.1 * y ^ 2 : ℕ) : ℝ) * α)) *
      (∑ z ∈ Z, Complex.exp (2 * Real.pi * Complex.I * ((q.2.2.2 * z ^ 2 : ℕ) : ℝ) * α)) *
      Complex.exp (-(2 * Real.pi * Complex.I * (n : ℝ) * α))
    (((W ×ˢ X ×ˢ Y ×ˢ Z).filter (fun t =>
        q.1 * t.1 ^ 3 + q.2.1 * t.2.1 ^ 3 + q.2.2.1 * t.2.2.1 ^ 2 + q.2.2.2 * t.2.2.2 ^ 2 = n)).card
        : ℝ) =
      (∫ α in M, F α).re + (∫ α in (Set.Ioc (0 : ℝ) 1 \ M), F α).re := by
  intro Q M W X Y Z F
  have hM_meas : MeasurableSet M := by
    refine measurableSet_Ioc.inter ?_
    refine Finset.measurableSet_biUnion _ fun d _ => ?_
    refine Finset.measurableSet_biUnion _ fun r _ => measurableSet_Icc
  have hM_sub : M ⊆ Set.Ioc (0 : ℝ) 1 := Set.inter_subset_left
  have hcont : Continuous F := by
    dsimp only [F]
    fun_prop
  have hint_Ioc : MeasureTheory.IntegrableOn F (Set.Ioc (0 : ℝ) 1) MeasureTheory.volume :=
    (hcont.intervalIntegrable 0 1).1
  have hint_M : MeasureTheory.IntegrableOn F M MeasureTheory.volume :=
    hint_Ioc.mono_set hM_sub
  have hint_m : MeasureTheory.IntegrableOn F (Set.Ioc (0 : ℝ) 1 \ M) MeasureTheory.volume :=
    hint_Ioc.mono_set Set.sdiff_subset
  have hunion : M ∪ (Set.Ioc (0 : ℝ) 1 \ M) = Set.Ioc (0 : ℝ) 1 :=
    Set.union_sdiff_cancel hM_sub
  have hdisj : Disjoint M (Set.Ioc (0 : ℝ) 1 \ M) := disjoint_sdiff_self_right
  have hsplit : (∫ α in (0 : ℝ)..1, F α) =
      (∫ α in M, F α) + (∫ α in (Set.Ioc (0 : ℝ) 1 \ M), F α) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    calc (∫ α in Set.Ioc (0 : ℝ) 1, F α)
        = (∫ α in M ∪ (Set.Ioc (0 : ℝ) 1 \ M), F α) := by rw [hunion]
      _ = (∫ α in M, F α) + (∫ α in (Set.Ioc (0 : ℝ) 1 \ M), F α) :=
          MeasureTheory.setIntegral_union hdisj (measurableSet_Ioc.diff hM_meas) hint_M hint_m
  have hrep := circle_method_rep_count q n
  dsimp only at hrep
  have hre := congrArg Complex.re (hrep.symm.trans hsplit)
  simpa using hre

end

/-- Main reduction of `oeis-a262857`: combining our unconditional circle-method orthogonality,
major/minor arc dissection, and kernel certification of `0 ≤ n ≤ 30` with uniform major-arc
positivity (`H1`), minor-arc cancellation (`H2`), and the effective finite range `30 < n ≤ 10 ^ 11`
(`H3`) proves universality for all `63` quadruples. -/
theorem main : H1 → H2 → H3 → (
    ∀ q ∈ quads, ∀ n : ℕ, ∃ w x y z : ℕ,
    n = q.1 * w ^ 3 + q.2.1 * x ^ 3 + q.2.2.1 * y ^ 2 + q.2.2.2 * z ^ 2) := by
  intro h1 h2 h3 q hq n
  by_cases hn30 : n ≤ 30
  · exact quads_universal_le_30 q hq n hn30
  · by_cases hn11 : n ≤ 10 ^ 11
    · exact h3 q hq n (by omega) hn11
    · have hgt : 10 ^ 11 < n := by omega
      have hmaj := h1 q hq n hgt
      have hmin := h2 q hq n hgt
      have hsplit := major_minor_arc_split q n
      dsimp only at hmaj hmin hsplit
      set W := (Finset.range (n + 1)).filter (fun w => q.1 * w ^ 3 ≤ n)
      set X := (Finset.range (n + 1)).filter (fun x => q.2.1 * x ^ 3 ≤ n)
      set Y := (Finset.range (n + 1)).filter (fun y => q.2.2.1 * y ^ 2 ≤ n)
      set Z := (Finset.range (n + 1)).filter (fun z => q.2.2.2 * z ^ 2 ≤ n)
      have hre_min : -(n : ℝ) ^ ((2 : ℝ) / 3) / 10000 <
          (∫ α in (Set.Ioc (0 : ℝ) 1 \ (Set.Ioc (0 : ℝ) 1 ∩
            ⋃ d ∈ Finset.Icc 1 (Nat.sqrt (Nat.sqrt (Nat.sqrt n))),
            ⋃ r ∈ (Finset.range (d + 1)).filter (fun r => Nat.Coprime r d),
              Set.Icc ((r : ℝ) / (d : ℝ) - ((Nat.sqrt (Nat.sqrt (Nat.sqrt n)) : ℕ) : ℝ) / (n : ℝ))
                ((r : ℝ) / (d : ℝ) + ((Nat.sqrt (Nat.sqrt (Nat.sqrt n)) : ℕ) : ℝ) / (n : ℝ)))),
            (∑ w ∈ W, Complex.exp (2 * Real.pi * Complex.I * ((q.1 * w ^ 3 : ℕ) : ℝ) * α)) *
            (∑ x ∈ X, Complex.exp (2 * Real.pi * Complex.I * ((q.2.1 * x ^ 3 : ℕ) : ℝ) * α)) *
            (∑ y ∈ Y, Complex.exp (2 * Real.pi * Complex.I * ((q.2.2.1 * y ^ 2 : ℕ) : ℝ) * α)) *
            (∑ z ∈ Z, Complex.exp (2 * Real.pi * Complex.I * ((q.2.2.2 * z ^ 2 : ℕ) : ℝ) * α)) *
            Complex.exp (-(2 * Real.pi * Complex.I * (n : ℝ) * α))).re := by
        have habs := Complex.abs_re_le_norm (∫ α in (Set.Ioc (0 : ℝ) 1 \ (Set.Ioc (0 : ℝ) 1 ∩
            ⋃ d ∈ Finset.Icc 1 (Nat.sqrt (Nat.sqrt (Nat.sqrt n))),
            ⋃ r ∈ (Finset.range (d + 1)).filter (fun r => Nat.Coprime r d),
              Set.Icc ((r : ℝ) / (d : ℝ) - ((Nat.sqrt (Nat.sqrt (Nat.sqrt n)) : ℕ) : ℝ) / (n : ℝ))
                ((r : ℝ) / (d : ℝ) + ((Nat.sqrt (Nat.sqrt (Nat.sqrt n)) : ℕ) : ℝ) / (n : ℝ)))),
            (∑ w ∈ W, Complex.exp (2 * Real.pi * Complex.I * ((q.1 * w ^ 3 : ℕ) : ℝ) * α)) *
            (∑ x ∈ X, Complex.exp (2 * Real.pi * Complex.I * ((q.2.1 * x ^ 3 : ℕ) : ℝ) * α)) *
            (∑ y ∈ Y, Complex.exp (2 * Real.pi * Complex.I * ((q.2.2.1 * y ^ 2 : ℕ) : ℝ) * α)) *
            (∑ z ∈ Z, Complex.exp (2 * Real.pi * Complex.I * ((q.2.2.2 * z ^ 2 : ℕ) : ℝ) * α)) *
            Complex.exp (-(2 * Real.pi * Complex.I * (n : ℝ) * α)))
        have hlt := lt_of_le_of_lt habs hmin
        linarith [(abs_lt.mp hlt).1]
      have hcard_pos_real :
          (0 : ℝ) < (((W ×ˢ X ×ˢ Y ×ˢ Z).filter (fun t =>
            q.1 * t.1 ^ 3 + q.2.1 * t.2.1 ^ 3 + q.2.2.1 * t.2.2.1 ^ 2 +
              q.2.2.2 * t.2.2.2 ^ 2 = n)).card : ℝ) := by
        linarith
      have hcard_pos :
          0 < ((W ×ˢ X ×ˢ Y ×ˢ Z).filter (fun t =>
            q.1 * t.1 ^ 3 + q.2.1 * t.2.1 ^ 3 + q.2.2.1 * t.2.2.1 ^ 2 +
              q.2.2.2 * t.2.2.2 ^ 2 = n)).card := by
        exact_mod_cast hcard_pos_real
      obtain ⟨t, ht⟩ := Finset.card_pos.mp hcard_pos
      exact ⟨t.1, t.2.1, t.2.2.1, t.2.2.2, (Finset.mem_filter.mp ht).2.symm⟩

end OMA.R_oeis_a262857_R1
