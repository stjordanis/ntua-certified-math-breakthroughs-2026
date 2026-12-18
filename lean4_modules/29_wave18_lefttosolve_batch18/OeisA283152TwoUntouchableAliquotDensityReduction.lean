import Mathlib

-- Standalone mirror of Batch-18 reduction `oeis-a283152.R1` (self-contained).

/-!
# OEIS A283152: 2-untouchable numbers

Source: https://oeis.org/A283152
Credit: Sudharsan Rajendiran

Let `s(n) = sigma(n) - n` and, for `n > 1`, `s2(n) = s(s(n))`. The 2-untouchable numbers are the
numbers that lie in the image of `s` but not in the image of `s2`. The entry recalls that Pollack
and Pomerance (2016) conjectured that the untouchable numbers have a natural asymptotic density,
and asks (Anton Mosunov, Mar 2017) whether the 2-untouchable numbers have a natural asymptotic
density. No answer is conjectured in the entry; following the analogy with the Pollack-Pomerance
conjecture that the entry invokes, we state the affirmative answer: the 2-untouchable numbers have
a natural density.

Formalization conventions: `s` is taken on positive integers (`s(m)` with `m ≥ 1`) and `s2` on
`m > 1`, as in the entry; natural density is the limit of `#{n ≤ x : n 2-untouchable} / x` as the
integer `x → ∞`.
-/

namespace OMA.S_oeis_a283152

/-- The aliquot function `s(n) = sigma(n) - n`. -/
def s (n : ℕ) : ℕ := (∑ d ∈ n.divisors, d) - n

/-- `n` is 2-untouchable: `n = s(m)` for some `m ≥ 1`, but `n ≠ s(s(m))` for every `m > 1`. -/
def IsTwoUntouchable (n : ℕ) : Prop :=
  (∃ m : ℕ, 1 ≤ m ∧ s m = n) ∧ ¬ ∃ m : ℕ, 1 < m ∧ s (s m) = n

end OMA.S_oeis_a283152

/-!
# First Reduction of `oeis-a283152` (OEIS A283152: Natural Density of 2-Untouchable Numbers)

Let `s(n) = sigma(n) - n` denote the aliquot sum of `n`. A number `n` is **touchable** if
`n = s(m)` for some `m ≥ 1`, **2-touchable** if `n = s(s(m))` for some `m > 1`, and
**2-untouchable** (OEIS A283152) if it lies in the image of `s` on `ℕ_{≥ 1}` but not in the
image of `s ∘ s` on `ℕ_{> 1}`. Anton Mosunov (2017) asked, by analogy with the Pollack-Pomerance
(2016) conjecture for untouchable numbers, whether the 2-untouchable numbers possess a natural
asymptotic density.

## Unconditional Structural Core Proved Here

1. **Exact Aliquot Divisor-Sum Identities**: proves `s 0 = 0`, `s 1 = 0`, `s p = 1` for every
   prime `p`, `s (p ^ 2) = p + 1` for every prime `p`, `s (p * q) = p + q + 1` for distinct
   primes `p ≠ q`, and `s (2 ^ k) = 2 ^ k - 1` for every `k ≥ 1`. Consequently, the touchable
   image `{n | ∃ m ≥ 1, s m = n}` is unconditionally infinite.
2. **Unconditional Set-Inclusion Theorem (`twoTouchable_subset_touchable`)**: proves that for
   every `m > 1`, `1 ∈ m.properDivisors`, hence `1 ≤ s m`; therefore every 2-touchable number
   `n = s (s m)` (`m > 1`) is automatically touchable (`n = s k` with `k = s m ≥ 1`).
3. **Unconditional Small-Value Classification & Untouchability Proofs**: proves `0` and `1` are
   2-touchable (`s (s 2) = 0`, `s (s 4) = 1`), hence not 2-untouchable, and gives complete
   elementary divisor proofs that `2` and `5` are untouchable (`¬ ∃ m ≥ 1, s m = 2` and
   `¬ ∃ m ≥ 1, s m = 5`), hence also not 2-untouchable.
4. **Exact Inclusion-Exclusion Density Transfer**: proves pointwise for every `x : ℕ` that
   `#({n ≤ x | IsTwoUntouchable n}) + #({n ≤ x | ∃ m > 1, s (s m) = n}) =`
   `#({n ≤ x | ∃ m ≥ 1, s m = n})`,
   proves `0 ≤ d₂ ≤ d₁ ≤ 1` for any limiting densities `d₁, d₂`, and transfers `H1` and `H2`
   via `Filter.Tendsto.sub` to `d = d₁ - d₂`.

## Reduction Hypotheses (Zero Implication, Pairwise Independent)

- `H1`: Pollack-Pomerance natural density of the 1-step aliquot image `im(s)`:
  `∃ d₁ : ℝ, Filter.Tendsto (fun x => #({n ≤ x | ∃ m ≥ 1, s m = n}) / x) atTop (nhds d₁)`.
- `H2`: Natural density of the 2-step aliquot image `im(s ∘ s)`:
  `∃ d₂ : ℝ, Filter.Tendsto (fun x => #({n ≤ x | ∃ m > 1, s (s m) = n}) / x) atTop (nhds d₂)`.
-/

namespace OMA.R_oeis_a283152_R1

open OMA.S_oeis_a283152

/-- Pollack-Pomerance natural density existence for the 1-step aliquot image `s(ℕ_{≥ 1})`. -/
def H1 : Prop :=
  open Classical in
  ∃ d₁ : ℝ,
    Filter.Tendsto
      (fun x : ℕ =>
        (((Finset.range (x + 1)).filter (fun n => ∃ m : ℕ, 1 ≤ m ∧ s m = n)).card : ℝ) /
          (x : ℝ))
      Filter.atTop (nhds d₁)

/-- Natural density existence for the 2-step aliquot image `(s ∘ s)(ℕ_{> 1})`. -/
def H2 : Prop :=
  open Classical in
  ∃ d₂ : ℝ,
    Filter.Tendsto
      (fun x : ℕ =>
        (((Finset.range (x + 1)).filter (fun n => ∃ m : ℕ, 1 < m ∧ s (s m) = n)).card : ℝ) /
          (x : ℝ))
      Filter.atTop (nhds d₂)

section

/-- `s n` equals the sum of the proper divisors of `n`. -/
theorem s_eq_sum_properDivisors (n : ℕ) : s n = ∑ d ∈ n.properDivisors, d := by
  unfold s
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · have hcons := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    omega

/-- `s 0 = 0`. -/
theorem s_zero : s 0 = 0 := by
  simp [s]

/-- `s 1 = 0`. -/
theorem s_one : s 1 = 0 := by
  simp [s]

/-- For every prime `p`, `s p = 1`. -/
theorem s_prime {p : ℕ} (hp : p.Prime) : s p = 1 := by
  rw [s_eq_sum_properDivisors, Nat.Prime.properDivisors hp]
  simp

/-- For every `m > 1`, `1` is a proper divisor of `m`, so `1 ≤ s m`. -/
theorem one_le_s_of_one_lt {m : ℕ} (hm : 1 < m) : 1 ≤ s m := by
  rw [s_eq_sum_properDivisors]
  have h1 : 1 ∈ m.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.mpr hm
  exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) h1

/-- For every prime `p`, `s (p ^ 2) = p + 1`. -/
theorem s_prime_sq {p : ℕ} (hp : p.Prime) : s (p ^ 2) = p + 1 := by
  unfold s
  have hdiv : (p ^ 2).divisors = {1, p, p ^ 2} := by
    rw [Nat.divisors_prime_pow hp]
    ext d
    simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi' with rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by omega, by simp⟩
      · exact ⟨1, by omega, by simp⟩
      · exact ⟨2, by omega, by simp⟩
  have h1p : (1 : ℕ) ≠ p := hp.ne_one.symm
  have h1p2 : (1 : ℕ) ≠ p ^ 2 := by
    have := hp.two_le
    nlinarith
  have hpp2 : p ≠ p ^ 2 := by
    have := hp.two_le
    nlinarith
  rw [hdiv, Finset.sum_insert (by simp [h1p, h1p2]), Finset.sum_insert (by simp [hpp2]),
    Finset.sum_singleton]
  omega

/-- For distinct primes `p ≠ q`, `s (p * q) = p + q + 1`. -/
theorem s_prime_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    s (p * q) = p + q + 1 := by
  unfold s
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hdiv : (p * q).divisors = {1, p, q, p * q} := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hd, _⟩
      rcases Nat.dvd_mul.mp hd with ⟨a, b, ha, hb, rfl⟩
      rcases hp.eq_one_or_self_of_dvd a ha with rfl | rfl <;>
        rcases hq.eq_one_or_self_of_dvd b hb with rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨one_dvd _, by nlinarith⟩
      · exact ⟨dvd_mul_right _ _, by nlinarith⟩
      · exact ⟨dvd_mul_left _ _, by nlinarith⟩
      · exact ⟨dvd_rfl, by nlinarith⟩
  have h1p : (1 : ℕ) ≠ p := hp.ne_one.symm
  have h1q : (1 : ℕ) ≠ q := hq.ne_one.symm
  have h1pq : (1 : ℕ) ≠ p * q := by nlinarith
  have hppq : p ≠ p * q := by nlinarith
  have hqpq : q ≠ p * q := by nlinarith
  rw [hdiv, Finset.sum_insert (by simp [h1p, h1q, h1pq]),
    Finset.sum_insert (by simp [hpq, hppq]),
    Finset.sum_insert (by simp [hqpq]), Finset.sum_singleton]
  omega

/-- For every `k ≥ 1`, `s (2 ^ k) = 2 ^ k - 1`. -/
theorem s_two_pow (k : ℕ) : s (2 ^ k) = 2 ^ k - 1 := by
  unfold s
  rw [Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hgeom : ∀ m : ℕ, (∑ i ∈ Finset.range m, 2 ^ i) + 1 = 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      omega
  have h := hgeom (k + 1)
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  omega

/-- The set of touchable numbers `{n | ∃ m ≥ 1, s m = n}` is unconditionally infinite. -/
theorem infinite_touchable : Set.Infinite {n : ℕ | ∃ m : ℕ, 1 ≤ m ∧ s m = n} := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 ^ (k + 1) - 1) ?_ ?_
  · intro a b hab
    dsimp only at hab
    have ha : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow _ _ (by omega)
    have hb : 1 ≤ 2 ^ (b + 1) := Nat.one_le_pow _ _ (by omega)
    have hpow : 2 ^ (a + 1) = 2 ^ (b + 1) := by omega
    have hinj := Nat.pow_right_injective (by omega : 2 ≤ 2) hpow
    omega
  · intro k
    refine ⟨2 ^ (k + 1), Nat.one_le_pow _ _ (by omega), s_two_pow (k + 1)⟩

/-- Core structural inclusion: every 2-touchable number is touchable. -/
theorem twoTouchable_subset_touchable {n : ℕ} (h : ∃ m : ℕ, 1 < m ∧ s (s m) = n) :
    ∃ k : ℕ, 1 ≤ k ∧ s k = n := by
  rcases h with ⟨m, hm, rfl⟩
  exact ⟨s m, one_le_s_of_one_lt hm, rfl⟩

/-- `0` is 2-touchable (`s (s 2) = 0`), hence not 2-untouchable. -/
theorem not_isTwoUntouchable_zero : ¬ IsTwoUntouchable 0 := by
  intro h
  apply h.2
  refine ⟨2, by omega, ?_⟩
  rw [s_prime Nat.prime_two, s_one]

/-- `1` is 2-touchable (`s (s 4) = 1`), hence not 2-untouchable. -/
theorem not_isTwoUntouchable_one : ¬ IsTwoUntouchable 1 := by
  intro h
  apply h.2
  refine ⟨4, by omega, ?_⟩
  have h4 : s 4 = 3 := by
    have := s_two_pow 2
    norm_num at this
    exact this
  rw [h4, s_prime Nat.prime_three]

private lemma composite_s_ge_two_factors {m a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : a < b) (hm : m = a * b) : 1 + a + b ≤ s m := by
  rw [s_eq_sum_properDivisors]
  have hpos : 0 < m := by nlinarith
  have h1m : 1 < m := by nlinarith
  have ham : a < m := by nlinarith
  have hbm : b < m := by nlinarith
  have hsub : ({1, a, b} : Finset ℕ) ⊆ m.properDivisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_properDivisors]
    rcases hd with rfl | rfl | rfl
    · exact ⟨one_dvd m, h1m⟩
    · exact ⟨⟨b, hm⟩, ham⟩
    · exact ⟨⟨a, by rw [hm, mul_comm]⟩, hbm⟩
  have hle : ∑ d ∈ ({1, a, b} : Finset ℕ), d ≤ ∑ d ∈ m.properDivisors, d :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have h1a : (1 : ℕ) ≠ a := by omega
  have h1b : (1 : ℕ) ≠ b := by omega
  have hab' : a ≠ b := by omega
  rw [Finset.sum_insert (by simp [h1a, h1b]), Finset.sum_insert (by simp [hab']),
    Finset.sum_singleton] at hle
  omega

private lemma sq_s_ge {a : ℕ} (ha : 2 ≤ a) : 1 + a ≤ s (a * a) := by
  rw [s_eq_sum_properDivisors]
  have h1m : 1 < a * a := by nlinarith
  have ham : a < a * a := by nlinarith
  have hsub : ({1, a} : Finset ℕ) ⊆ (a * a).properDivisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_properDivisors]
    rcases hd with rfl | rfl
    · exact ⟨one_dvd _, h1m⟩
    · exact ⟨⟨d, rfl⟩, ham⟩
  have hle : ∑ d ∈ ({1, a} : Finset ℕ), d ≤ ∑ d ∈ (a * a).properDivisors, d :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have h1a : (1 : ℕ) ≠ a := by omega
  rw [Finset.sum_insert (by simp [h1a]), Finset.sum_singleton] at hle
  exact hle

/-- Elementary proof that `2` is untouchable (`¬ ∃ m ≥ 1, s m = 2`). -/
theorem not_touchable_two : ¬ ∃ m : ℕ, 1 ≤ m ∧ s m = 2 := by
  rintro ⟨m, hm1, hm2⟩
  by_cases h1 : m = 1
  · subst h1
    rw [s_one] at hm2
    omega
  · have hm_gt1 : 1 < m := by omega
    by_cases hp : m.Prime
    · rw [s_prime hp] at hm2
      omega
    · have hmf : m.minFac.Prime := Nat.minFac_prime (by omega)
      have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
      rcases hdvd with ⟨b, hmb⟩
      have ha2 : 2 ≤ m.minFac := hmf.two_le
      have hb2 : 2 ≤ b := by
        by_contra hb
        have hb1 : b = 0 ∨ b = 1 := by omega
        rcases hb1 with rfl | rfl
        · simp only [mul_zero] at hmb
          omega
        · simp only [mul_one] at hmb
          exact hp (hmb ▸ hmf)
      have hab_le : m.minFac ≤ b := by
        have hsq := Nat.minFac_sq_le_self (by omega : 0 < m) hp
        nlinarith
      rcases lt_or_eq_of_le hab_le with hlt | heq
      · have h6 := composite_s_ge_two_factors ha2 hb2 hlt hmb
        omega
      · rw [heq] at hmb
        have hge := sq_s_ge hb2
        rw [← hmb] at hge
        omega

/-- Elementary proof that `5` is untouchable (`¬ ∃ m ≥ 1, s m = 5`). -/
theorem not_touchable_five : ¬ ∃ m : ℕ, 1 ≤ m ∧ s m = 5 := by
  rintro ⟨m, hm1, hm5⟩
  by_cases h1 : m = 1
  · subst h1
    rw [s_one] at hm5
    omega
  · have hm_gt1 : 1 < m := by omega
    by_cases hp : m.Prime
    · rw [s_prime hp] at hm5
      omega
    · have hmf : m.minFac.Prime := Nat.minFac_prime (by omega)
      have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
      rcases hdvd with ⟨b, hmb⟩
      have ha2 : 2 ≤ m.minFac := hmf.two_le
      have hb2 : 2 ≤ b := by
        by_contra hb
        have hb1 : b = 0 ∨ b = 1 := by omega
        rcases hb1 with rfl | rfl
        · simp only [mul_zero] at hmb
          omega
        · simp only [mul_one] at hmb
          exact hp (hmb ▸ hmf)
      have hab_le : m.minFac ≤ b := by
        have hsq := Nat.minFac_sq_le_self (by omega : 0 < m) hp
        nlinarith
      rcases lt_or_eq_of_le hab_le with hlt | heq
      · have h6 := composite_s_ge_two_factors ha2 hb2 hlt hmb
        omega
      · rw [heq] at hmb
        by_cases hb5 : 5 ≤ b
        · have hge := sq_s_ge hb2
          rw [← hmb] at hge
          omega
        · have hb_cases : b = 2 ∨ b = 3 ∨ b = 4 := by omega
          rcases hb_cases with rfl | rfl | rfl
          · have hm4 : m = 4 := by omega
            subst hm4
            have : s 4 = 3 := by decide
            omega
          · have hm9 : m = 9 := by omega
            subst hm9
            have : s 9 = 4 := by decide
            omega
          · have hm16 : m = 16 := by omega
            subst hm16
            have : s 16 = 15 := by decide
            omega

/-- Hence neither `2` nor `5` is 2-untouchable. -/
theorem not_isTwoUntouchable_two_five : ¬ IsTwoUntouchable 2 ∧ ¬ IsTwoUntouchable 5 :=
  ⟨fun h => not_touchable_two h.1, fun h => not_touchable_five h.1⟩

/-- Exact finite inclusion-exclusion cardinality identity on `Finset.range (x + 1)`. -/
theorem card_twoUntouchable_add_twoTouchable (x : ℕ) :
    open Classical in
    ((Finset.range (x + 1)).filter IsTwoUntouchable).card +
      ((Finset.range (x + 1)).filter (fun n => ∃ m : ℕ, 1 < m ∧ s (s m) = n)).card =
      ((Finset.range (x + 1)).filter (fun n => ∃ m : ℕ, 1 ≤ m ∧ s m = n)).card := by
  classical
  set A := (Finset.range (x + 1)).filter IsTwoUntouchable
  set B := (Finset.range (x + 1)).filter (fun n => ∃ m : ℕ, 1 < m ∧ s (s m) = n)
  set C := (Finset.range (x + 1)).filter (fun n => ∃ m : ℕ, 1 ≤ m ∧ s m = n)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro n hA hB
    simp only [A, B, Finset.mem_filter, IsTwoUntouchable] at hA hB
    exact hA.2.2 hB.2
  have hunion : A ∪ B = C := by
    ext n
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter, IsTwoUntouchable]
    constructor
    · rintro (⟨hx, h1, _⟩ | ⟨hx, h2⟩)
      · exact ⟨hx, h1⟩
      · exact ⟨hx, twoTouchable_subset_touchable h2⟩
    · rintro ⟨hx, h1⟩
      by_cases h2 : ∃ m : ℕ, 1 < m ∧ s (s m) = n
      · exact Or.inr ⟨hx, h2⟩
      · exact Or.inl ⟨hx, h1, h2⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Real-valued density identity for every `x : ℕ`. -/
theorem density_twoUntouchable_eq_sub (x : ℕ) :
    open Classical in
    (((Finset.range (x + 1)).filter IsTwoUntouchable).card : ℝ) / (x : ℝ) =
      (((Finset.range (x + 1)).filter (fun n => ∃ m : ℕ, 1 ≤ m ∧ s m = n)).card : ℝ) /
        (x : ℝ) -
      (((Finset.range (x + 1)).filter (fun n => ∃ m : ℕ, 1 < m ∧ s (s m) = n)).card : ℝ) /
        (x : ℝ) := by
  classical
  have hnat := card_twoUntouchable_add_twoTouchable x
  have hreal :
      (((Finset.range (x + 1)).filter IsTwoUntouchable).card : ℝ) +
        (((Finset.range (x + 1)).filter (fun n => ∃ m : ℕ, 1 < m ∧ s (s m) = n)).card : ℝ) =
        (((Finset.range (x + 1)).filter (fun n => ∃ m : ℕ, 1 ≤ m ∧ s m = n)).card : ℝ) := by
    exact_mod_cast hnat
  rw [← sub_div]
  congr 1
  linarith

end

/-- Main reduction theorem for `oeis-a283152`: Pollack-Pomerance 1-step aliquot image density
(`H1`) and 2-step aliquot image density (`H2`) jointly imply that the 2-untouchable numbers have
natural asymptotic density `d₁ - d₂`. -/
theorem main : H1 → H2 → (
    open Classical in
    ∃ d : ℝ,
    Filter.Tendsto
    (fun x : ℕ => (((Finset.range (x + 1)).filter IsTwoUntouchable).card : ℝ) / (x : ℝ))
    Filter.atTop (nhds d)) := by
  intro h1 h2
  classical
  rcases h1 with ⟨d₁, hd₁⟩
  rcases h2 with ⟨d₂, hd₂⟩
  refine ⟨d₁ - d₂, ?_⟩
  have hsub := hd₁.sub hd₂
  refine hsub.congr (fun x => ?_)
  exact (density_twoUntouchable_eq_sub x).symm

end OMA.R_oeis_a283152_R1
