import Mathlib

-- Standalone mirror of Batch-10 reduction `oeis-a079404.R1` (self-contained).

/-!
# OEIS A079404: minimal 2-adic valuation of denominators of double harmonic sums over a dyadic block

Source: https://oeis.org/A079404
Credit: Sudharsan Rajendiran

Let `S(m) = Sum_{1 <= k < l <= m} 1/(k l)` be the `m`-th partial sum of the double harmonic series
and `G(n) = {2^(n-1), ..., 2^n - 1}`. A079404(n) (offset 2) is the exponent of the smallest power
of 2 dividing a denominator of `S(m)` for `m` in `G(n)` (the entry notes this minimum is attained at
a
unique `m(n)`). It is conjectured that the sequence goes to positive infinity.

Conventions: `S(m)` is a rational number in lowest terms, its denominator is `(S m).den`, and
`a(n)` is the minimum over `m` in `G(n)` of `padicValNat 2 (S m).den`, written as an `sInf`
of a nonempty finite set of naturals. The conjecture is `a(n) → ∞`, i.e. `Tendsto a atTop atTop`.
-/

namespace OMA.S_oeis_a079404

/-- `S(m) = Sum_{1 <= k < l <= m} 1/(k l)`. -/
def S (m : ℕ) : ℚ :=
  ∑ l ∈ Finset.Icc 1 m, ∑ k ∈ Finset.Ico 1 l, (1 : ℚ) / ((k : ℚ) * (l : ℚ))

/-- A079404(n): the least 2-adic valuation of the denominator of `S(m)`, `2^(n-1) <= m <= 2^n - 1`.
-/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {v : ℕ | ∃ m ∈ Finset.Icc (2 ^ (n - 1)) (2 ^ n - 1), v = padicValNat 2 (S m).den}

end OMA.S_oeis_a079404

/-!
# Reduction 1 of `oeis-a079404` (2-adic Dyadic Block Eliminations for Double Harmonic Sums)

OEIS A079404 studies `S m = ∑_{1 ≤ k < l ≤ m} 1 / (k * l)` and defines `a n` to be the minimum of
`padicValNat 2 (S m).den` over the dyadic block `G n = {2^(n-1), ..., 2^n - 1}`. The entry
conjectures that `a n → ∞` (`Filter.Tendsto a Filter.atTop Filter.atTop`).

We prove unconditionally in `main`:
1. Exact Newton Symmetric-Sum Identity & Positivity: `2 * S m = H1 m ^ 2 - H2 m`, step recurrence
   `S (m + 1) = S m + H1 m / (m + 1)`, and `0 < S m` for all `m ≥ 2`.
2. Exact Dyadic 2-adic Unit Theorem: for every `n ≥ 1` and `m ∈ [2^(n-1), 2^n - 1]`, both
   `2^(n-1) * H1 m` and `2^(2n-2) * H2 m` are 2-adic units (odd numerator, odd denominator), so
   `padicValNat 2 (H1 m).den = n - 1` and `padicValNat 2 (H2 m).den = 2 * n - 2`.
3. Exact 2-adic Cancellation Formula: for every `n ≥ 2` and `m ∈ [2^(n-1), 2^n - 1]`,
   `U m n = 2^(2n-1) * S m = (2^(n-1) * H1 m)^2 - 2^(2n-2) * H2 m` has odd denominator and
   positive even numerator, and `padicValNat 2 (S m).den = (2 * n - 1) - v_2(U m n)`.
4. Consecutive-Pair Ultrametric Separation: for every `n ≥ 2` and every even `2 * t` in
   `[2^(n-1), 2^n - 2]`, `S (2 * t + 1) - S (2 * t) = H1 (2 * t) / (2 * t + 1)` has exact
   denominator 2-adic valuation `n - 1`, so at least one of `S (2 * t)` and `S (2 * t + 1)` has
   `padicValNat 2 (S m).den ≥ n - 1`.
5. Unconditional 50% Lower-Half Elimination (Mod 8): for every `n ≥ 3` and every
   `m ∈ [2^(n-1), 3 * 2^(n-2) - 1]`, `U m n ≡ 4 (mod 8)` in `ℤ_(2)`, forcing
   `padicValNat 2 (S m).den = 2 * n - 3` identically.
6. Unconditional 25% Top-Quarter Elimination (Mod 16): for every `n ≥ 4` and every
   `m ∈ [7 * 2^(n-3), 2^n - 1]`, `2^(n-1) * H1 m ≡ 1 (mod 8)` and `2^(2n-2) * H2 m ≡ 9 (mod 16)`
   in `ℤ_(2)`, forcing `U m n ≡ 8 (mod 16)` and `padicValNat 2 (S m).den = 2 * n - 4` identically.
7. Unconditional Trapping Theorem & Kernel Certification: for all `n ≥ 4`, `a n ≤ 2 * n - 5` and
   `a n` is strictly attained in the surviving 25% middle quarter `[3 * 2^(n-2), 7 * 2^(n-3) - 1]`;
   furthermore `a 2 = 0`, `a 3 = 1`, and `a 4 = 1` are certified directly.

This eliminates 75% of every dyadic block unconditionally and reduces `OMA.S_oeis_a079404.main`
cleanly to two disjoint 2-adic non-cancellation hypotheses on the surviving middle quarter
`[3 * 2^(n-2), 7 * 2^(n-3) - 1]` (separated by the consecutive-pair ultrametric step law):
- `H1`: asymptotic 2-adic non-cancellation for even indices `m` in `[3*2^(n-2), 7*2^(n-3) - 1]`,
- `H2`: asymptotic 2-adic non-cancellation for odd indices `m` in `[3*2^(n-2), 7*2^(n-3) - 1]`.
-/

namespace OMA.R_oeis_a079404_R1

open Finset Filter OMA.S_oeis_a079404

/-- Asymptotic 2-adic non-cancellation for even indices in the surviving middle-quarter
sub-block `[3 * 2^(n-2), 7 * 2^(n-3) - 1]`. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ m ∈ Finset.Icc (3 * 2 ^ (n - 2)) (7 * 2 ^ (n - 3) - 1), Even m →
      padicValNat 2 ((2 : ℚ) ^ (2 * n - 1) * S m).num.natAbs + B ≤ 2 * n - 1

/-- Asymptotic 2-adic non-cancellation for odd indices in the surviving middle-quarter
sub-block `[3 * 2^(n-2), 7 * 2^(n-3) - 1]`. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ m ∈ Finset.Icc (3 * 2 ^ (n - 2)) (7 * 2 ^ (n - 3) - 1), Odd m →
      padicValNat 2 ((2 : ℚ) ^ (2 * n - 1) * S m).num.natAbs + B ≤ 2 * n - 1

section

/-! ### Part 1: Newton Identity, Step Recurrence, and Positivity -/

private def H1sum (m : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 m, (1 : ℚ) / (k : ℚ)

private def H2sum (m : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 m, (1 : ℚ) / ((k : ℚ) ^ 2)

private lemma H1sum_succ (m : ℕ) :
    H1sum (m + 1) = H1sum m + (1 : ℚ) / ((m + 1 : ℕ) : ℚ) := by
  unfold H1sum
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp)]
  ring

private lemma H2sum_succ (m : ℕ) :
    H2sum (m + 1) = H2sum m + (1 : ℚ) / (((m + 1 : ℕ) : ℚ) ^ 2) := by
  unfold H2sum
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp)]
  ring

private lemma S_succ (m : ℕ) :
    S (m + 1) = S m + H1sum m / ((m + 1 : ℕ) : ℚ) := by
  unfold S H1sum
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp), add_comm]
  congr 1
  have hIco : Finset.Ico 1 (m + 1) = Finset.Icc 1 m := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hIco, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  ring

private lemma two_mul_S_eq (m : ℕ) :
    2 * S m = H1sum m ^ 2 - H2sum m := by
  induction m with
  | zero =>
    simp [S, H1sum, H2sum]
  | succ m ih =>
    rw [S_succ, H1sum_succ, H2sum_succ]
    have hmul : 2 * (S m + H1sum m / ((m + 1 : ℕ) : ℚ)) =
        2 * S m + 2 * (H1sum m / ((m + 1 : ℕ) : ℚ)) := by ring
    rw [hmul, ih]
    ring

private lemma S_pos {m : ℕ} (hm : 2 ≤ m) : 0 < S m := by
  unfold S
  have hmem : (2 : ℕ) ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, hm⟩
  have hterm : 0 < ∑ k ∈ Finset.Ico (1 : ℕ) 2, (1 : ℚ) / ((k : ℚ) * ((2 : ℕ) : ℚ)) := by
    have h1 : Finset.Ico (1 : ℕ) 2 = {1} := by decide
    rw [h1, Finset.sum_singleton]
    norm_num
  have hnonneg : ∀ l ∈ Finset.Icc 1 m,
      0 ≤ ∑ k ∈ Finset.Ico 1 l, (1 : ℚ) / ((k : ℚ) * (l : ℚ)) := by
    intro l _
    apply Finset.sum_nonneg
    intro k _
    positivity
  exact lt_of_lt_of_le hterm (Finset.single_le_sum hnonneg hmem)

/-! ### Part 2: `ℤ_(2)` Congruence Arithmetic (`TwoMod`) & Valuation Formulas -/

private def IsTwoInt (q : ℚ) : Prop := ¬ 2 ∣ q.den

private def TwoMod (M : ℕ) (q : ℚ) (r : ZMod M) : Prop :=
  ∃ (a : ℤ) (b : ℕ), Odd b ∧ q = (a : ℚ) / (b : ℚ) ∧ (a : ZMod M) = r * (b : ZMod M)

private lemma odd_not_two_dvd {b : ℕ} (hb : Odd b) : ¬ 2 ∣ b := by
  rcases hb with ⟨k, rfl⟩
  omega

private lemma odd_of_not_two_dvd {b : ℕ} (hb : ¬ 2 ∣ b) : Odd b := by
  rcases Nat.even_or_odd b with ⟨k, rfl⟩ | ho
  · exact absurd ⟨k, by omega⟩ hb
  · exact ho

private lemma isTwoInt_of_div {a : ℤ} {b : ℕ} (hb : Odd b) :
    IsTwoInt ((a : ℚ) / (b : ℚ)) := by
  unfold IsTwoInt
  have hb_pos : 0 < b := by rcases hb with ⟨k, rfl⟩; omega
  have hden : ((a : ℚ) / (b : ℚ)).den ∣ b := by
    have hq : (a : ℚ) / (b : ℚ) = Rat.divInt a b := by
      rw [Rat.divInt_eq_div, Int.cast_natCast]
    rw [hq]
    exact Int.natCast_dvd_natCast.mp (by simpa [Int.natAbs_natCast] using Rat.den_dvd a b)
  intro h2
  exact odd_not_two_dvd hb (dvd_trans h2 hden)

private lemma twoMod_isTwoInt {M : ℕ} {q : ℚ} {r : ZMod M} (h : TwoMod M q r) :
    IsTwoInt q := by
  rcases h with ⟨a, b, hb, rfl, _⟩
  exact isTwoInt_of_div hb

private lemma twoMod_zero (M : ℕ) : TwoMod M 0 0 :=
  ⟨0, 1, ⟨0, rfl⟩, by norm_num, by simp⟩

private lemma twoMod_add {M : ℕ} {q₁ q₂ : ℚ} {r₁ r₂ : ZMod M}
    (h₁ : TwoMod M q₁ r₁) (h₂ : TwoMod M q₂ r₂) :
    TwoMod M (q₁ + q₂) (r₁ + r₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, rfl, hm₁⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, rfl, hm₂⟩
  have hb1ne : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rcases hb₁ with ⟨k, rfl⟩; omega)
  have hb2ne : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rcases hb₂ with ⟨k, rfl⟩; omega)
  refine ⟨a₁ * (b₂ : ℤ) + a₂ * (b₁ : ℤ), b₁ * b₂, hb₁.mul hb₂, ?_, ?_⟩
  · push_cast
    field_simp [hb1ne, hb2ne]
  · push_cast
    rw [hm₁, hm₂]
    ring

private lemma twoMod_sub {M : ℕ} {q₁ q₂ : ℚ} {r₁ r₂ : ZMod M}
    (h₁ : TwoMod M q₁ r₁) (h₂ : TwoMod M q₂ r₂) :
    TwoMod M (q₁ - q₂) (r₁ - r₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, rfl, hm₁⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, rfl, hm₂⟩
  have hb1ne : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rcases hb₁ with ⟨k, rfl⟩; omega)
  have hb2ne : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rcases hb₂ with ⟨k, rfl⟩; omega)
  refine ⟨a₁ * (b₂ : ℤ) - a₂ * (b₁ : ℤ), b₁ * b₂, hb₁.mul hb₂, ?_, ?_⟩
  · push_cast
    field_simp [hb1ne, hb2ne]
  · push_cast
    rw [hm₁, hm₂]
    ring

private lemma twoMod_mul {M : ℕ} {q₁ q₂ : ℚ} {r₁ r₂ : ZMod M}
    (h₁ : TwoMod M q₁ r₁) (h₂ : TwoMod M q₂ r₂) :
    TwoMod M (q₁ * q₂) (r₁ * r₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, rfl, hm₁⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, rfl, hm₂⟩
  refine ⟨a₁ * a₂, b₁ * b₂, hb₁.mul hb₂, ?_, ?_⟩
  · push_cast
    ring
  · push_cast
    rw [hm₁, hm₂]
    ring

private lemma twoMod_sum {ι : Type*} {M : ℕ} (s : Finset ι)
    (f : ι → ℚ) (g : ι → ZMod M) (h : ∀ x ∈ s, TwoMod M (f x) (g x)) :
    TwoMod M (∑ x ∈ s, f x) (∑ x ∈ s, g x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using twoMod_zero M
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact twoMod_add (h x (Finset.mem_insert_self x s))
      (ih (fun y hy => h y (Finset.mem_insert_of_mem hy)))

private lemma twoMod_num_eq {k : ℕ} {q : ℚ} {r : ZMod (2 ^ k)}
    (h : TwoMod (2 ^ k) q r) :
    (q.num : ZMod (2 ^ k)) = r * (q.den : ZMod (2 ^ k)) := by
  rcases h with ⟨a, b, hb, hq, hm⟩
  have hb_pos : 0 < b := by rcases hb with ⟨t, rfl⟩; omega
  have hcross : (a : ℤ) * (q.den : ℤ) = q.num * (b : ℤ) := by
    have hq' : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by
      rw [← hq, Rat.num_div_den]
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
    have heq : (a : ℚ) * (q.den : ℚ) = (q.num : ℚ) * (b : ℚ) := by
      field_simp [hden_ne, hb_ne] at hq'
      linarith
    exact_mod_cast heq
  have hz : (a : ZMod (2 ^ k)) * (q.den : ZMod (2 ^ k)) =
      (q.num : ZMod (2 ^ k)) * (b : ZMod (2 ^ k)) := by
    have hc := congrArg (Int.cast : ℤ → ZMod (2 ^ k)) hcross
    simpa only [Int.cast_mul, Int.cast_natCast] using hc
  rw [hm] at hz
  have hcop : Nat.Coprime b (2 ^ k) := (Nat.coprime_two_right.mpr hb).pow_right k
  have hu : IsUnit (b : ZMod (2 ^ k)) := (ZMod.isUnit_iff_coprime b (2 ^ k)).mpr hcop
  have hz' : (q.num : ZMod (2 ^ k)) * (b : ZMod (2 ^ k)) =
      (r * (q.den : ZMod (2 ^ k))) * (b : ZMod (2 ^ k)) := by
    rw [← hz]
    ring
  exact hu.mul_right_cancel hz'

private lemma padicValNat_eq_two_of_twoMod_eight {q : ℚ} (hq : 0 < q)
    (h : TwoMod 8 q 4) : padicValNat 2 q.num.natAbs = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hodd_den : Odd q.den := odd_of_not_two_dvd (twoMod_isTwoInt h)
  have hnum_eq : (q.num : ZMod 8) = 4 * (q.den : ZMod 8) := twoMod_num_eq (k := 3) h
  have h4den : (4 : ZMod 8) * (q.den : ZMod 8) = 4 := by
    rcases hodd_den with ⟨t, ht⟩
    rw [ht]
    push_cast
    have h8 : (8 : ZMod 8) = 0 := by decide
    calc (4 : ZMod 8) * (2 * (t : ZMod 8) + 1) = (8 : ZMod 8) * (t : ZMod 8) + 4 := by ring
      _ = 4 := by rw [h8, zero_mul, zero_add]
  rw [h4den] at hnum_eq
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
  have hnat_eq : ((q.num.natAbs : ℕ) : ZMod 8) = 4 := by
    have hc : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hnum_pos.le
    rw [← hc, Int.cast_natCast] at hnum_eq
    exact hnum_eq
  have hmod8 : q.num.natAbs % 8 = 4 := by
    have hm := (ZMod.natCast_eq_natCast_iff' q.num.natAbs 4 8).mp hnat_eq
    simpa using hm
  have hd4 : 2 ^ 2 ∣ q.num.natAbs := by omega
  have hnd8 : ¬ 2 ^ 3 ∣ q.num.natAbs := by omega
  have hne0 : q.num.natAbs ≠ 0 := by omega
  have hge2 : 2 ≤ padicValNat 2 q.num.natAbs :=
    (padicValNat_dvd_iff_le hne0).mp hd4
  have hlt3 : ¬ 3 ≤ padicValNat 2 q.num.natAbs := fun h3 =>
    hnd8 ((padicValNat_dvd_iff_le hne0).mpr h3)
  omega

private lemma padicValNat_eq_three_of_twoMod_sixteen {q : ℚ} (hq : 0 < q)
    (h : TwoMod 16 q 8) : padicValNat 2 q.num.natAbs = 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hodd_den : Odd q.den := odd_of_not_two_dvd (twoMod_isTwoInt h)
  have hnum_eq : (q.num : ZMod 16) = 8 * (q.den : ZMod 16) := twoMod_num_eq (k := 4) h
  have h8den : (8 : ZMod 16) * (q.den : ZMod 16) = 8 := by
    rcases hodd_den with ⟨t, ht⟩
    rw [ht]
    push_cast
    have h16 : (16 : ZMod 16) = 0 := by decide
    calc (8 : ZMod 16) * (2 * (t : ZMod 16) + 1) = (16 : ZMod 16) * (t : ZMod 16) + 8 := by ring
      _ = 8 := by rw [h16, zero_mul, zero_add]
  rw [h8den] at hnum_eq
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
  have hnat_eq : ((q.num.natAbs : ℕ) : ZMod 16) = 8 := by
    have hc : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hnum_pos.le
    rw [← hc, Int.cast_natCast] at hnum_eq
    exact hnum_eq
  have hmod16 : q.num.natAbs % 16 = 8 := by
    have hm := (ZMod.natCast_eq_natCast_iff' q.num.natAbs 8 16).mp hnat_eq
    simpa using hm
  have hd8 : 2 ^ 3 ∣ q.num.natAbs := by omega
  have hnd16 : ¬ 2 ^ 4 ∣ q.num.natAbs := by omega
  have hne0 : q.num.natAbs ≠ 0 := by omega
  have hge3 : 3 ≤ padicValNat 2 q.num.natAbs :=
    (padicValNat_dvd_iff_le hne0).mp hd8
  have hlt4 : ¬ 4 ≤ padicValNat 2 q.num.natAbs := fun h4 =>
    hnd16 ((padicValNat_dvd_iff_le hne0).mpr h4)
  omega

private lemma padicValNat_den_of_two_pow_mul {q : ℚ} (hq : q ≠ 0) (K : ℕ)
    (hu : IsTwoInt ((2 : ℚ) ^ K * q)) :
    padicValNat 2 q.den = K - padicValNat 2 ((2 : ℚ) ^ K * q).num.natAbs := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set u : ℚ := (2 : ℚ) ^ K * q
  have hu_ne : u ≠ 0 := mul_ne_zero (pow_ne_zero K (by norm_num)) hq
  have hqnum_ne : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
  have hunum_ne : u.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hu_ne)
  have hcross_q : (u.num : ℚ) * (q.den : ℚ) = (2 : ℚ) ^ K * (q.num : ℚ) * (u.den : ℚ) := by
    have hu_eq : (u.num : ℚ) / (u.den : ℚ) = (2 : ℚ) ^ K * ((q.num : ℚ) / (q.den : ℚ)) := by
      rw [Rat.num_div_den, Rat.num_div_den]
    have hqden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have huden : (u.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u.den_nz
    field_simp [hqden, huden] at hu_eq
    linarith
  have hcross_z : u.num * (q.den : ℤ) = (2 : ℤ) ^ K * q.num * (u.den : ℤ) := by
    exact_mod_cast hcross_q
  have hcross_n : u.num.natAbs * q.den = 2 ^ K * q.num.natAbs * u.den := by
    have habs := congrArg Int.natAbs hcross_z
    simpa only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow,
      show (2 : ℤ).natAbs = 2 from rfl] using habs
  have hv_uden : padicValNat 2 u.den = 0 := padicValNat.eq_zero_of_not_dvd hu
  have hv_eq : padicValNat 2 u.num.natAbs + padicValNat 2 q.den =
      K + padicValNat 2 q.num.natAbs := by
    have h1 := congrArg (padicValNat 2) hcross_n
    rw [padicValNat.mul hunum_ne q.den_nz,
      padicValNat.mul (mul_ne_zero (pow_ne_zero K (by omega)) hqnum_ne) u.den_nz,
      padicValNat.mul (pow_ne_zero K (by omega)) hqnum_ne,
      padicValNat.prime_pow, hv_uden, add_zero] at h1
    exact h1
  have hcop : padicValNat 2 q.num.natAbs = 0 ∨ padicValNat 2 q.den = 0 := by
    by_cases hd : 2 ∣ q.den
    · left
      apply padicValNat.eq_zero_of_not_dvd
      intro h2n
      have hg : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd h2n hd
      rw [q.reduced] at hg
      omega
    · right
      exact padicValNat.eq_zero_of_not_dvd hd
  rcases hcop with hqn0 | hqd0
  · rw [hqn0, add_zero] at hv_eq
    omega
  · rw [hqd0, add_zero] at hv_eq
    omega

/-! ### Part 3: Dyadic 2-adic Unit Theorem & Mod-8 / Mod-16 Block Eliminations -/

private lemma term_val_lt_of_dyadic {n m k : ℕ} (hm : m ≤ 2 ^ n - 1)
    (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    padicValNat 2 k ≤ n - 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hklt : k < 2 ^ n := by
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    omega
  have hdvd : 2 ^ padicValNat 2 k ∣ k := pow_padicValNat_dvd
  have hle : 2 ^ padicValNat 2 k ≤ k := Nat.le_of_dvd (by omega) hdvd
  have hlt : 2 ^ padicValNat 2 k < 2 ^ n := lt_of_le_of_lt hle hklt
  have hvlt : padicValNat 2 k < n := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
  omega

private lemma decomp_two_pow {k : ℕ} (hk : 1 ≤ k) :
    ∃ d : ℕ, Odd d ∧ k = 2 ^ padicValNat 2 k * d := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨d, hd⟩ := pow_padicValNat_dvd (p := 2) (n := k)
  refine ⟨d, ?_, hd⟩
  apply odd_of_not_two_dvd
  intro h2d
  obtain ⟨c, rfl⟩ := h2d
  have hpow : 2 ^ (padicValNat 2 k + 1) ∣ k := by
    refine ⟨c, ?_⟩
    calc k = 2 ^ padicValNat 2 k * (2 * c) := hd
      _ = 2 ^ (padicValNat 2 k + 1) * c := by rw [pow_succ]; ring
  have hle := (padicValNat_dvd_iff_le (by omega : k ≠ 0)).mp hpow
  omega

private lemma dyadic_H1_twoMod_two {n m : ℕ} (hn : 1 ≤ n)
    (hm1 : 2 ^ (n - 1) ≤ m) (hm2 : m ≤ 2 ^ n - 1) :
    TwoMod 2 ((2 : ℚ) ^ (n - 1) * H1sum m) 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold H1sum
  rw [Finset.mul_sum]
  have hmem : 2 ^ (n - 1) ∈ Finset.Icc 1 m :=
    Finset.mem_Icc.mpr ⟨Nat.one_le_pow _ 2 (by omega), hm1⟩
  have hsum : TwoMod 2 (∑ k ∈ Finset.Icc 1 m, (2 : ℚ) ^ (n - 1) * ((1 : ℚ) / (k : ℚ)))
      (∑ k ∈ Finset.Icc 1 m, if k = 2 ^ (n - 1) then (1 : ZMod 2) else 0) := by
    apply twoMod_sum
    intro k hk
    simp only [Finset.mem_Icc] at hk
    obtain ⟨d, hd_odd, hk_eq⟩ := decomp_two_pow hk.1
    set v := padicValNat 2 k
    have hv_le : v ≤ n - 1 := term_val_lt_of_dyadic hm2 hk.1 hk.2
    have hq_eq : (2 : ℚ) ^ (n - 1) * ((1 : ℚ) / (k : ℚ)) =
        (((2 ^ (n - 1 - v) : ℕ) : ℤ) : ℚ) / (d : ℚ) := by
      rw [hk_eq]
      push_cast
      have hpow : (2 : ℚ) ^ (n - 1) = (2 : ℚ) ^ (n - 1 - v) * (2 : ℚ) ^ v := by
        rw [← pow_add, Nat.sub_add_cancel hv_le]
      have h2v : (2 : ℚ) ^ v ≠ 0 := pow_ne_zero v (by norm_num)
      have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rcases hd_odd with ⟨t, rfl⟩; omega)
      rw [hpow]
      field_simp [h2v, hd_ne]
    rw [hq_eq]
    split_ifs with hkeq
    · have hv_eq : v = n - 1 := by
        dsimp only [v]
        rw [hkeq, padicValNat.prime_pow]
      have hd1 : d = 1 := by
        rw [hv_eq] at hk_eq
        have hpos : 0 < 2 ^ (n - 1) := pow_pos (by omega) (n - 1)
        nlinarith
      refine ⟨1, 1, ⟨0, rfl⟩, ?_, by simp⟩
      rw [hv_eq, Nat.sub_self, pow_zero, hd1]
      norm_num
    · have hv_lt : v < n - 1 := by
        by_contra hge
        have hv_eq : v = n - 1 := by omega
        have hd1 : d = 1 := by
          rcases hd_odd with ⟨t, rfl⟩
          have hpow_eq : 2 ^ n = 2 * 2 ^ (n - 1) := by
            conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
          have hlt2 : 2 ^ (n - 1) * (2 * t + 1) < 2 ^ n := by
            have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
            rw [← hv_eq, ← hk_eq]
            omega
          rw [hpow_eq] at hlt2
          have hpos : 0 < 2 ^ (n - 1) := pow_pos (by omega) (n - 1)
          have ht0 : t = 0 := by nlinarith
          omega
        rw [hv_eq, hd1, mul_one] at hk_eq
        exact hkeq hk_eq
      refine ⟨(2 ^ (n - 1 - v) : ℕ), d, hd_odd, rfl, ?_⟩
      simp only [zero_mul, Int.cast_natCast]
      rw [ZMod.natCast_eq_zero_iff]
      exact dvd_pow_self 2 (by omega)
  simpa only [Finset.sum_ite_eq', if_pos hmem] using hsum

private lemma dyadic_H2_twoMod_eight {n m : ℕ} (hn : 3 ≤ n)
    (hm1 : 2 ^ (n - 1) ≤ m) (hm2 : m ≤ 2 ^ n - 1) :
    TwoMod 8 ((2 : ℚ) ^ (2 * n - 2) * H2sum m)
      (if 3 * 2 ^ (n - 2) ≤ m then 1 else 5) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold H2sum
  rw [Finset.mul_sum]
  have hmem1 : 2 ^ (n - 1) ∈ Finset.Icc 1 m :=
    Finset.mem_Icc.mpr ⟨Nat.one_le_pow _ 2 (by omega), hm1⟩
  have hmem2 : 2 ^ (n - 2) ∈ Finset.Icc 1 m := by
    have hle : 2 ^ (n - 2) ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_pow _ 2 (by omega), le_trans hle hm1⟩
  have hne12 : 2 ^ (n - 1) ≠ 2 ^ (n - 2) := by
    intro h
    have he := Nat.pow_right_injective (by omega : 2 ≤ 2) h
    omega
  have hne13 : 2 ^ (n - 1) ≠ 3 * 2 ^ (n - 2) := by
    have h2 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
    have hpos : 0 < 2 ^ (n - 2) := pow_pos (by omega) (n - 2)
    omega
  have hne23 : 2 ^ (n - 2) ≠ 3 * 2 ^ (n - 2) := by
    have hpos : 0 < 2 ^ (n - 2) := pow_pos (by omega) (n - 2)
    omega
  let g : ℕ → ZMod 8 := fun k =>
    if k = 2 ^ (n - 1) then 1
    else if k = 2 ^ (n - 2) then 4
    else if k = 3 * 2 ^ (n - 2) then 4
    else 0
  have hsum : TwoMod 8 (∑ k ∈ Finset.Icc 1 m, (2 : ℚ) ^ (2 * n - 2) * ((1 : ℚ) / ((k : ℚ) ^ 2)))
      (∑ k ∈ Finset.Icc 1 m, g k) := by
    apply twoMod_sum
    intro k hk
    simp only [Finset.mem_Icc] at hk
    obtain ⟨d, hd_odd, hk_eq⟩ := decomp_two_pow hk.1
    set v := padicValNat 2 k
    have hv_le : v ≤ n - 1 := term_val_lt_of_dyadic hm2 hk.1 hk.2
    have hq_eq : (2 : ℚ) ^ (2 * n - 2) * ((1 : ℚ) / ((k : ℚ) ^ 2)) =
        (((2 ^ (2 * (n - 1 - v)) : ℕ) : ℤ) : ℚ) / ((d ^ 2 : ℕ) : ℚ) := by
      rw [hk_eq]
      push_cast
      have hpow : (2 : ℚ) ^ (2 * n - 2) = (2 : ℚ) ^ (2 * (n - 1 - v)) * ((2 : ℚ) ^ v) ^ 2 := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      have h2v : ((2 : ℚ) ^ v) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero v (by norm_num))
      have hd_ne : (d : ℚ) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by rcases hd_odd with ⟨t, rfl⟩; omega))
      rw [hpow]
      field_simp [h2v, hd_ne]
    rw [hq_eq]
    have hd2_odd : Odd (d ^ 2) := hd_odd.pow
    dsimp only [g]
    by_cases hv1 : v = n - 1
    · have hd1 : d = 1 := by
        rcases hd_odd with ⟨t, rfl⟩
        have hpow_eq : 2 ^ n = 2 * 2 ^ (n - 1) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
        have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
        have hlt2 : 2 ^ (n - 1) * (2 * t + 1) < 2 ^ n := by rw [← hv1, ← hk_eq]; omega
        rw [hpow_eq] at hlt2
        have hp0 : 0 < 2 ^ (n - 1) := pow_pos (by omega) (n - 1)
        have ht0 : t = 0 := by nlinarith
        omega
      have hkeq : k = 2 ^ (n - 1) := by rw [hk_eq, hv1, hd1, mul_one]
      rw [if_pos hkeq, hv1, Nat.sub_self, mul_zero, pow_zero, hd1]
      exact ⟨1, 1, ⟨0, rfl⟩, by norm_num, by simp⟩
    · by_cases hv2 : v = n - 2
      · have hd13 : d = 1 ∨ d = 3 := by
          rcases hd_odd with ⟨t, rfl⟩
          have hpow_eq : 2 ^ n = 4 * 2 ^ (n - 2) := by
            conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
            ring
          have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
          have hlt4 : 2 ^ (n - 2) * (2 * t + 1) < 2 ^ n := by rw [← hv2, ← hk_eq]; omega
          rw [hpow_eq] at hlt4
          have hp0 : 0 < 2 ^ (n - 2) := pow_pos (by omega) (n - 2)
          have ht1 : t ≤ 1 := by nlinarith
          omega
        have hexp : 2 * (n - 1 - v) = 2 := by omega
        rw [hexp]
        have h4d2 : (4 : ZMod 8) = 4 * ((d ^ 2 : ℕ) : ZMod 8) := by
          rcases hd2_odd with ⟨u, hu⟩
          rw [hu]; push_cast
          have h8 : (8 : ZMod 8) = 0 := by decide
          calc (4 : ZMod 8) = (8 : ZMod 8) * (u : ZMod 8) + 4 := by rw [h8, zero_mul, zero_add]
            _ = 4 * (2 * (u : ZMod 8) + 1) := by ring
        rcases hd13 with rfl | rfl
        · have hkeq : k = 2 ^ (n - 2) := by rw [hk_eq, hv2, mul_one]
          rw [if_neg (by rw [hkeq]; exact hne12.symm), if_pos hkeq]
          exact ⟨(2 ^ 2 : ℕ), 1 ^ 2, hd2_odd, rfl, by decide⟩
        · have hkeq : k = 3 * 2 ^ (n - 2) := by rw [hk_eq, hv2]; ring
          rw [if_neg (by rw [hkeq]; exact hne13.symm), if_neg (by rw [hkeq]; exact hne23.symm),
            if_pos hkeq]
          exact ⟨(2 ^ 2 : ℕ), 3 ^ 2, hd2_odd, rfl, by simpa using h4d2⟩
      · have hv_le3 : v ≤ n - 3 := by omega
        have hne_a : k ≠ 2 ^ (n - 1) := by
          intro h; apply hv1; dsimp only [v]; rw [h, padicValNat.prime_pow]
        have hne_b : k ≠ 2 ^ (n - 2) := by
          intro h; apply hv2; dsimp only [v]; rw [h, padicValNat.prime_pow]
        have hne_c : k ≠ 3 * 2 ^ (n - 2) := by
          intro h; apply hv2; dsimp only [v]
          rw [h, padicValNat.mul (by omega) (pow_ne_zero _ (by omega)),
            padicValNat.eq_zero_of_not_dvd (by omega), zero_add, padicValNat.prime_pow]
        rw [if_neg hne_a, if_neg hne_b, if_neg hne_c]
        refine ⟨(2 ^ (2 * (n - 1 - v)) : ℕ), d ^ 2, hd2_odd, rfl, ?_⟩
        simp only [zero_mul, Int.cast_natCast]
        rw [ZMod.natCast_eq_zero_iff]
        have hge3 : 3 ≤ 2 * (n - 1 - v) := by omega
        exact dvd_trans (by decide : 8 ∣ 2 ^ 3) (Nat.pow_dvd_pow 2 hge3)
  have hg_sum : ∑ k ∈ Finset.Icc 1 m, g k = if 3 * 2 ^ (n - 2) ≤ m then (1 : ZMod 8) else 5 := by
    have hsplit : ∀ k : ℕ, g k =
        (if k = 2 ^ (n - 1) then (1 : ZMod 8) else 0) +
        (if k = 2 ^ (n - 2) then (4 : ZMod 8) else 0) +
        (if k = 3 * 2 ^ (n - 2) then (4 : ZMod 8) else 0) := by
      intro k
      dsimp only [g]
      by_cases h1 : k = 2 ^ (n - 1)
      · rw [if_pos h1, if_pos h1, if_neg (h1 ▸ hne12), if_neg (h1 ▸ hne13)]; simp
      · by_cases h2 : k = 2 ^ (n - 2)
        · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, if_neg (h2 ▸ hne23)]; simp
        · by_cases h3 : k = 3 * 2 ^ (n - 2)
          · simp [h3, hne13.symm, hne23.symm]
          · simp [h1, h2, h3]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hmem1, if_pos hmem2]
    by_cases h3m : 3 * 2 ^ (n - 2) ≤ m
    · have h3in : 3 * 2 ^ (n - 2) ∈ Finset.Icc 1 m :=
        Finset.mem_Icc.mpr ⟨by have := Nat.one_le_pow (n - 2) 2 (by omega); omega, h3m⟩
      rw [if_pos h3in, if_pos h3m]
      decide
    · have h3nin : 3 * 2 ^ (n - 2) ∉ Finset.Icc 1 m := fun h => h3m (Finset.mem_Icc.mp h).2
      rw [if_neg h3nin, if_neg h3m]
      decide
  rwa [hg_sum] at hsum

private lemma dyadic_H2_twoMod_sixteen {n m : ℕ} (hn : 4 ≤ n)
    (hm1 : 3 * 2 ^ (n - 2) ≤ m) (hm2 : m ≤ 2 ^ n - 1) :
    TwoMod 16 ((2 : ℚ) ^ (2 * n - 2) * H2sum m) 9 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold H2sum
  rw [Finset.mul_sum]
  have h2le3 : 2 ^ (n - 1) ≤ 3 * 2 ^ (n - 2) := by
    have h2 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
    omega
  have hmem1 : 2 ^ (n - 1) ∈ Finset.Icc 1 m :=
    Finset.mem_Icc.mpr ⟨Nat.one_le_pow _ 2 (by omega), le_trans h2le3 hm1⟩
  have hmem2 : 2 ^ (n - 2) ∈ Finset.Icc 1 m := by
    have hle : 2 ^ (n - 2) ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_pow _ 2 (by omega), le_trans (le_trans hle h2le3) hm1⟩
  have hmem3 : 3 * 2 ^ (n - 2) ∈ Finset.Icc 1 m :=
    Finset.mem_Icc.mpr ⟨by have := Nat.one_le_pow (n - 2) 2 (by omega); omega, hm1⟩
  have hne12 : 2 ^ (n - 1) ≠ 2 ^ (n - 2) := by
    intro h; have := Nat.pow_right_injective (by omega : 2 ≤ 2) h; omega
  have hne13 : 2 ^ (n - 1) ≠ 3 * 2 ^ (n - 2) := by
    have h2 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
    have hpos : 0 < 2 ^ (n - 2) := pow_pos (by omega) (n - 2)
    omega
  have hne23 : 2 ^ (n - 2) ≠ 3 * 2 ^ (n - 2) := by
    have hpos : 0 < 2 ^ (n - 2) := pow_pos (by omega) (n - 2)
    omega
  let g : ℕ → ZMod 16 := fun k =>
    if k = 2 ^ (n - 1) then 1
    else if k = 2 ^ (n - 2) then 4
    else if k = 3 * 2 ^ (n - 2) then 4
    else 0
  have hsum : TwoMod 16 (∑ k ∈ Finset.Icc 1 m, (2 : ℚ) ^ (2 * n - 2) * ((1 : ℚ) / ((k : ℚ) ^ 2)))
      (∑ k ∈ Finset.Icc 1 m, g k) := by
    apply twoMod_sum
    intro k hk
    simp only [Finset.mem_Icc] at hk
    obtain ⟨d, hd_odd, hk_eq⟩ := decomp_two_pow hk.1
    set v := padicValNat 2 k
    have hv_le : v ≤ n - 1 := term_val_lt_of_dyadic hm2 hk.1 hk.2
    have hq_eq : (2 : ℚ) ^ (2 * n - 2) * ((1 : ℚ) / ((k : ℚ) ^ 2)) =
        (((2 ^ (2 * (n - 1 - v)) : ℕ) : ℤ) : ℚ) / ((d ^ 2 : ℕ) : ℚ) := by
      rw [hk_eq]
      push_cast
      have hpow : (2 : ℚ) ^ (2 * n - 2) = (2 : ℚ) ^ (2 * (n - 1 - v)) * ((2 : ℚ) ^ v) ^ 2 := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have h2v : ((2 : ℚ) ^ v) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero v (by norm_num))
      have hd_ne : (d : ℚ) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by rcases hd_odd with ⟨t, rfl⟩; omega))
      rw [hpow]
      field_simp [h2v, hd_ne]
    rw [hq_eq]
    have hd2_odd : Odd (d ^ 2) := hd_odd.pow
    dsimp only [g]
    by_cases hv1 : v = n - 1
    · have hd1 : d = 1 := by
        rcases hd_odd with ⟨t, rfl⟩
        have hpow_eq : 2 ^ n = 2 * 2 ^ (n - 1) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
        have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
        have hlt2 : 2 ^ (n - 1) * (2 * t + 1) < 2 ^ n := by rw [← hv1, ← hk_eq]; omega
        rw [hpow_eq] at hlt2
        have hp0 : 0 < 2 ^ (n - 1) := pow_pos (by omega) (n - 1)
        have ht0 : t = 0 := by nlinarith
        omega
      have hkeq : k = 2 ^ (n - 1) := by rw [hk_eq, hv1, hd1, mul_one]
      rw [if_pos hkeq, hv1, Nat.sub_self, mul_zero, pow_zero, hd1]
      exact ⟨1, 1, ⟨0, rfl⟩, by norm_num, by simp⟩
    · by_cases hv2 : v = n - 2
      · have hd13 : d = 1 ∨ d = 3 := by
          rcases hd_odd with ⟨t, rfl⟩
          have hpow_eq : 2 ^ n = 4 * 2 ^ (n - 2) := by
            conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
            ring
          have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
          have hlt4 : 2 ^ (n - 2) * (2 * t + 1) < 2 ^ n := by rw [← hv2, ← hk_eq]; omega
          rw [hpow_eq] at hlt4
          have hp0 : 0 < 2 ^ (n - 2) := pow_pos (by omega) (n - 2)
          have ht1 : t ≤ 1 := by nlinarith
          omega
        have hexp : 2 * (n - 1 - v) = 2 := by omega
        rw [hexp]
        rcases hd13 with rfl | rfl
        · have hkeq : k = 2 ^ (n - 2) := by rw [hk_eq, hv2, mul_one]
          rw [if_neg (by rw [hkeq]; exact hne12.symm), if_pos hkeq]
          exact ⟨4, 1, hd2_odd, by norm_num, by decide⟩
        · have hkeq : k = 3 * 2 ^ (n - 2) := by rw [hk_eq, hv2]; ring
          rw [if_neg (by rw [hkeq]; exact hne13.symm), if_neg (by rw [hkeq]; exact hne23.symm),
            if_pos hkeq]
          exact ⟨4, 9, hd2_odd, by norm_num, by decide⟩
      · have hv_le3 : v ≤ n - 3 := by omega
        have hne_a : k ≠ 2 ^ (n - 1) := by
          intro h; apply hv1; dsimp only [v]; rw [h, padicValNat.prime_pow]
        have hne_b : k ≠ 2 ^ (n - 2) := by
          intro h; apply hv2; dsimp only [v]; rw [h, padicValNat.prime_pow]
        have hne_c : k ≠ 3 * 2 ^ (n - 2) := by
          intro h; apply hv2; dsimp only [v]
          rw [h, padicValNat.mul (by omega) (pow_ne_zero _ (by omega)),
            padicValNat.eq_zero_of_not_dvd (by omega), zero_add, padicValNat.prime_pow]
        rw [if_neg hne_a, if_neg hne_b, if_neg hne_c]
        refine ⟨(2 ^ (2 * (n - 1 - v)) : ℕ), d ^ 2, hd2_odd, rfl, ?_⟩
        simp only [zero_mul, Int.cast_natCast]
        rw [ZMod.natCast_eq_zero_iff]
        have hge4 : 4 ≤ 2 * (n - 1 - v) := by omega
        exact dvd_trans (by decide : 16 ∣ 2 ^ 4) (Nat.pow_dvd_pow 2 hge4)
  have hg_sum : ∑ k ∈ Finset.Icc 1 m, g k = (9 : ZMod 16) := by
    have hsplit : ∀ k : ℕ, g k =
        (if k = 2 ^ (n - 1) then (1 : ZMod 16) else 0) +
        (if k = 2 ^ (n - 2) then (4 : ZMod 16) else 0) +
        (if k = 3 * 2 ^ (n - 2) then (4 : ZMod 16) else 0) := by
      intro k
      dsimp only [g]
      by_cases h1 : k = 2 ^ (n - 1)
      · rw [if_pos h1, if_pos h1, if_neg (h1 ▸ hne12), if_neg (h1 ▸ hne13)]; simp
      · by_cases h2 : k = 2 ^ (n - 2)
        · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, if_neg (h2 ▸ hne23)]; simp
        · by_cases h3 : k = 3 * 2 ^ (n - 2)
          · simp [h3, hne13.symm, hne23.symm]
          · simp [h1, h2, h3]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hmem1, if_pos hmem2,
      if_pos hmem3]
    decide
  rwa [hg_sum] at hsum

private lemma dyadic_H1_twoMod_eight_top_quarter {n m : ℕ} (hn : 4 ≤ n)
    (hm1 : 7 * 2 ^ (n - 3) ≤ m) (hm2 : m ≤ 2 ^ n - 1) :
    TwoMod 8 ((2 : ℚ) ^ (n - 1) * H1sum m) 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold H1sum
  rw [Finset.mul_sum]
  set b := 2 ^ (n - 3)
  have hb_pos : 0 < b := pow_pos (by omega) (n - 3)
  have h21 : 2 ^ (n - 1) = 4 * b := by
    dsimp only [b]
    conv_lhs => rw [show n - 1 = (n - 3) + 2 by omega, pow_add]
    ring
  have h22 : 2 ^ (n - 2) = 2 * b := by
    dsimp only [b]
    conv_lhs => rw [show n - 2 = (n - 3) + 1 by omega, pow_add]
    ring
  have h2n : 2 ^ n = 8 * b := by
    dsimp only [b]
    conv_lhs => rw [show n = (n - 3) + 3 by omega, pow_add]
    ring
  let g : ℕ → ZMod 8 := fun k =>
    if k = 4 * b then 1
    else if k = 2 * b then 2
    else if k = 6 * b then 6
    else if k = b ∨ k = 3 * b ∨ k = 5 * b ∨ k = 7 * b then 4
    else 0
  have hsum : TwoMod 8 (∑ k ∈ Finset.Icc 1 m, (2 : ℚ) ^ (n - 1) * ((1 : ℚ) / (k : ℚ)))
      (∑ k ∈ Finset.Icc 1 m, g k) := by
    apply twoMod_sum
    intro k hk
    simp only [Finset.mem_Icc] at hk
    obtain ⟨d, hd_odd, hk_eq⟩ := decomp_two_pow hk.1
    set v := padicValNat 2 k
    have hv_le : v ≤ n - 1 := term_val_lt_of_dyadic hm2 hk.1 hk.2
    have hq_eq : (2 : ℚ) ^ (n - 1) * ((1 : ℚ) / (k : ℚ)) =
        (((2 ^ (n - 1 - v) : ℕ) : ℤ) : ℚ) / (d : ℚ) := by
      rw [hk_eq]; push_cast
      have hpow : (2 : ℚ) ^ (n - 1) = (2 : ℚ) ^ (n - 1 - v) * (2 : ℚ) ^ v := by
        rw [← pow_add, Nat.sub_add_cancel hv_le]
      have h2v : (2 : ℚ) ^ v ≠ 0 := pow_ne_zero v (by norm_num)
      have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rcases hd_odd with ⟨t, rfl⟩; omega)
      rw [hpow]; field_simp [h2v, hd_ne]
    rw [hq_eq]
    dsimp only [g]
    by_cases hv1 : v = n - 1
    · have hd1 : d = 1 := by
        rcases hd_odd with ⟨t, rfl⟩
        have hlt : 4 * b * (2 * t + 1) < 8 * b := by
          rw [← h21, ← hv1, ← hk_eq, ← h2n]; omega
        have ht0 : t = 0 := by nlinarith
        omega
      have hkeq : k = 4 * b := by rw [hk_eq, hv1, hd1, mul_one, h21]
      rw [if_pos hkeq, hv1, Nat.sub_self, pow_zero, hd1]
      exact ⟨1, 1, ⟨0, rfl⟩, by norm_num, by decide⟩
    · by_cases hv2 : v = n - 2
      · have hd13 : d = 1 ∨ d = 3 := by
          rcases hd_odd with ⟨t, rfl⟩
          have hlt : 2 * b * (2 * t + 1) < 8 * b := by
            rw [← h22, ← hv2, ← hk_eq, ← h2n]; omega
          have ht1 : t ≤ 1 := by nlinarith
          omega
        have hexp : n - 1 - v = 1 := by omega
        rw [hexp]
        rcases hd13 with rfl | rfl
        · have hkeq : k = 2 * b := by rw [hk_eq, hv2, mul_one, h22]
          rw [if_neg (by omega), if_pos hkeq]
          exact ⟨2, 1, hd_odd, by norm_num, by decide⟩
        · have hkeq : k = 6 * b := by rw [hk_eq, hv2, h22]; ring
          rw [if_neg (by omega), if_neg (by omega), if_pos hkeq]
          exact ⟨2, 3, hd_odd, by norm_num, by decide⟩
      · by_cases hv3 : v = n - 3
        · have hd1357 : d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7 := by
            rcases hd_odd with ⟨t, rfl⟩
            have hlt : b * (2 * t + 1) < 8 * b := by
              rw [← h2n]
              dsimp only [b]
              rw [← hv3, ← hk_eq]
              omega
            have ht3 : t ≤ 3 := by nlinarith
            omega
          have hexp : n - 1 - v = 2 := by omega
          rw [hexp]
          have h4d : (4 : ZMod 8) = 4 * (d : ZMod 8) := by
            rcases hd_odd with ⟨u, hu⟩
            rw [hu]; push_cast
            have h8 : (8 : ZMod 8) = 0 := by decide
            calc (4 : ZMod 8) = (8 : ZMod 8) * (u : ZMod 8) + 4 := by rw [h8, zero_mul, zero_add]
              _ = 4 * (2 * (u : ZMod 8) + 1) := by ring
          have hkeq : k = b ∨ k = 3 * b ∨ k = 5 * b ∨ k = 7 * b := by
            rcases hd1357 with rfl | rfl | rfl | rfl <;> rw [hk_eq, hv3] <;> simp [b, mul_comm]
          have hne_even : k ≠ 4 * b ∧ k ≠ 2 * b ∧ k ≠ 6 * b := by
            rcases hkeq with h | h | h | h <;> omega
          rw [if_neg hne_even.1, if_neg hne_even.2.1, if_neg hne_even.2.2, if_pos hkeq]
          exact ⟨4, d, hd_odd, by norm_num, by simpa using h4d⟩
        · have hv_le4 : v ≤ n - 4 := by omega
          have hdiv_ne : ∀ c : ℕ, c ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) → k ≠ c * b := by
            intro c hc hkc
            have hvc : padicValNat 2 (c * b) ≥ n - 3 := by
              rw [padicValNat.mul (by fin_cases hc <;> omega) hb_pos.ne']
              dsimp only [b]; rw [padicValNat.prime_pow]; omega
            have hv_eq : v = padicValNat 2 (c * b) := by dsimp only [v]; rw [hkc]
            omega
          rw [if_neg (hdiv_ne 4 (by decide)), if_neg (hdiv_ne 2 (by decide)),
            if_neg (hdiv_ne 6 (by decide)),
            if_neg (by
              rintro (h | h | h | h)
              · exact hdiv_ne 1 (by decide) (by simpa using h)
              · exact hdiv_ne 3 (by decide) h
              · exact hdiv_ne 5 (by decide) h
              · exact hdiv_ne 7 (by decide) h)]
          refine ⟨(2 ^ (n - 1 - v) : ℕ), d, hd_odd, rfl, ?_⟩
          simp only [zero_mul, Int.cast_natCast]
          rw [ZMod.natCast_eq_zero_iff]
          have hge3 : 3 ≤ n - 1 - v := by omega
          exact dvd_trans (by decide : 8 ∣ 2 ^ 3) (Nat.pow_dvd_pow 2 hge3)
  have hg_sum : ∑ k ∈ Finset.Icc 1 m, g k = (1 : ZMod 8) := by
    have hsplit : ∀ k : ℕ, g k =
        (if k = 4 * b then (1 : ZMod 8) else 0) +
        (if k = 2 * b then (2 : ZMod 8) else 0) +
        (if k = 6 * b then (6 : ZMod 8) else 0) +
        (if k = b then (4 : ZMod 8) else 0) +
        (if k = 3 * b then (4 : ZMod 8) else 0) +
        (if k = 5 * b then (4 : ZMod 8) else 0) +
        (if k = 7 * b then (4 : ZMod 8) else 0) := by
      intro k
      dsimp only [g]
      by_cases h4 : k = 4 * b
      · simp [h4, show 4 * b ≠ 2 * b by omega, show 4 * b ≠ 6 * b by omega,
          show 4 * b ≠ b by omega, show 4 * b ≠ 3 * b by omega,
          show 4 * b ≠ 5 * b by omega, show 4 * b ≠ 7 * b by omega]
      · by_cases h2 : k = 2 * b
        · simp [h2, show 2 * b ≠ 4 * b by omega, show 2 * b ≠ 6 * b by omega,
            show 2 * b ≠ b by omega, show 2 * b ≠ 3 * b by omega,
            show 2 * b ≠ 5 * b by omega, show 2 * b ≠ 7 * b by omega]
        · by_cases h6 : k = 6 * b
          · simp [h6, show 6 * b ≠ 4 * b by omega, show 6 * b ≠ 2 * b by omega,
              show 6 * b ≠ b by omega, show 6 * b ≠ 3 * b by omega,
              show 6 * b ≠ 5 * b by omega, show 6 * b ≠ 7 * b by omega]
          · by_cases h1 : k = b
            · simp [h1, show b ≠ 4 * b by omega, show b ≠ 2 * b by omega,
                show b ≠ 6 * b by omega, show b ≠ 3 * b by omega,
                show b ≠ 5 * b by omega, show b ≠ 7 * b by omega]
            · by_cases h3 : k = 3 * b
              · simp [h3, show 3 * b ≠ 4 * b by omega, show 3 * b ≠ 2 * b by omega,
                  show 3 * b ≠ 6 * b by omega, show 3 * b ≠ b by omega,
                  show 3 * b ≠ 5 * b by omega, show 3 * b ≠ 7 * b by omega]
              · by_cases h5 : k = 5 * b
                · simp [h5, show 5 * b ≠ 4 * b by omega, show 5 * b ≠ 2 * b by omega,
                    show 5 * b ≠ 6 * b by omega, show 5 * b ≠ b by omega,
                    show 5 * b ≠ 3 * b by omega, show 5 * b ≠ 7 * b by omega]
                · by_cases h7 : k = 7 * b
                  · simp [h7, show 7 * b ≠ 4 * b by omega, show 7 * b ≠ 2 * b by omega,
                      show 7 * b ≠ 6 * b by omega, show 7 * b ≠ b by omega,
                      show 7 * b ≠ 3 * b by omega, show 7 * b ≠ 5 * b by omega]
                  · simp [h4, h2, h6, h1, h3, h5, h7]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    have hm_mem : ∀ c : ℕ, 1 ≤ c → c ≤ 7 → c * b ∈ Finset.Icc 1 m := by
      intro c hc1 hc7
      exact Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩
    have hb_mem : b ∈ Finset.Icc 1 m := by
      simpa only [one_mul] using hm_mem 1 (by omega) (by omega)
    rw [if_pos (hm_mem 4 (by omega) (by omega)), if_pos (hm_mem 2 (by omega) (by omega)),
      if_pos (hm_mem 6 (by omega) (by omega)), if_pos hb_mem,
      if_pos (hm_mem 3 (by omega) (by omega)), if_pos (hm_mem 5 (by omega) (by omega)),
      if_pos (hm_mem 7 (by omega) (by omega))]
    decide
  rwa [hg_sum] at hsum

private lemma sq_twoMod_eight_of_odd {q : ℚ} (h : TwoMod 2 q 1) :
    TwoMod 8 (q ^ 2) 1 := by
  rcases h with ⟨a, b, hb, rfl, hm⟩
  have ha_odd : Odd a := by
    have hb1 : (b : ZMod 2) = 1 := by
      rcases hb with ⟨t, rfl⟩; push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2, zero_mul, zero_add]
    rw [hb1, mul_one] at hm
    rcases Int.even_or_odd a with ⟨t, rfl⟩ | ho
    · exfalso
      have h0 : ((t + t : ℤ) : ZMod 2) = 0 := by
        push_cast
        have h2 : (2 : ZMod 2) = 0 := by decide
        calc (t : ZMod 2) + (t : ZMod 2) = (2 : ZMod 2) * (t : ZMod 2) := by ring
          _ = 0 := by rw [h2, zero_mul]
      rw [h0] at hm
      exact absurd hm (by decide)
    · exact ho
  refine ⟨a ^ 2, b ^ 2, hb.pow, by push_cast; ring, ?_⟩
  have ha2 : ((a ^ 2 : ℤ) : ZMod 8) = 1 := by
    rcases ha_odd with ⟨t, rfl⟩
    push_cast
    have h4 : (4 : ZMod 8) * ((t : ZMod 8) * ((t : ZMod 8) + 1)) = 0 := by
      have hev : Even (t * (t + 1)) := Int.even_mul_succ_self t
      rcases hev with ⟨u, hu⟩
      have hcast : (t : ZMod 8) * ((t : ZMod 8) + 1) = (2 : ZMod 8) * (u : ZMod 8) := by
        have hc := congrArg (Int.cast : ℤ → ZMod 8) hu
        simpa [two_mul] using hc
      rw [hcast]
      have h8 : (8 : ZMod 8) = 0 := by decide
      calc (4 : ZMod 8) * ((2 : ZMod 8) * (u : ZMod 8)) = (8 : ZMod 8) * (u : ZMod 8) := by ring
        _ = 0 := by rw [h8, zero_mul]
    calc (2 * (t : ZMod 8) + 1) ^ 2 = 4 * ((t : ZMod 8) * ((t : ZMod 8) + 1)) + 1 := by ring
      _ = 1 := by rw [h4, zero_add]
  have hb2 : ((b ^ 2 : ℕ) : ZMod 8) = 1 := by
    rcases hb with ⟨t, rfl⟩
    push_cast
    have h4 : (4 : ZMod 8) * ((t : ZMod 8) * ((t : ZMod 8) + 1)) = 0 := by
      have hev : Even (t * (t + 1)) := Nat.even_mul_succ_self t
      rcases hev with ⟨u, hu⟩
      have hcast : (t : ZMod 8) * ((t : ZMod 8) + 1) = (2 : ZMod 8) * (u : ZMod 8) := by
        have hc := congrArg (Nat.cast : ℕ → ZMod 8) hu
        simpa [two_mul] using hc
      rw [hcast]
      have h8 : (8 : ZMod 8) = 0 := by decide
      calc (4 : ZMod 8) * ((2 : ZMod 8) * (u : ZMod 8)) = (8 : ZMod 8) * (u : ZMod 8) := by ring
        _ = 0 := by rw [h8, zero_mul]
    calc (2 * (t : ZMod 8) + 1) ^ 2 = 4 * ((t : ZMod 8) * ((t : ZMod 8) + 1)) + 1 := by ring
      _ = 1 := by rw [h4, zero_add]
  rw [ha2, hb2, one_mul]

private lemma sq_twoMod_sixteen_of_one_mod_eight {q : ℚ} (h : TwoMod 8 q 1) :
    TwoMod 16 (q ^ 2) 1 := by
  rcases h with ⟨a, b, hb, rfl, hm⟩
  have h8dvd : (8 : ℤ) ∣ a - (b : ℤ) := by
    rw [show (8 : ℤ) = ((8 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hm, one_mul, sub_self]
  obtain ⟨t, ht⟩ := h8dvd
  have ha_eq : a = (b : ℤ) + 8 * t := by linarith
  refine ⟨a ^ 2, b ^ 2, hb.pow, by push_cast; ring, ?_⟩
  rw [ha_eq]
  push_cast
  have h16 : (16 : ZMod 16) = 0 := by decide
  calc ((b : ZMod 16) + 8 * (t : ZMod 16)) ^ 2
      = (b : ZMod 16) ^ 2 + (16 : ZMod 16) * ((b : ZMod 16) * (t : ZMod 16) +
        4 * (t : ZMod 16) ^ 2) := by ring
    _ = 1 * (b : ZMod 16) ^ 2 := by rw [h16, zero_mul, add_zero, one_mul]

private lemma scaled_S_eq_diff {n m : ℕ} (hn : 1 ≤ n) :
    (2 : ℚ) ^ (2 * n - 1) * S m =
      ((2 : ℚ) ^ (n - 1) * H1sum m) ^ 2 - (2 : ℚ) ^ (2 * n - 2) * H2sum m := by
  have h2 : (2 : ℚ) ^ (2 * n - 1) = (2 : ℚ) ^ (2 * n - 2) * 2 := by
    conv_lhs => rw [show 2 * n - 1 = (2 * n - 2) + 1 by omega, pow_succ]
  have hsq : ((2 : ℚ) ^ (n - 1)) ^ 2 = (2 : ℚ) ^ (2 * n - 2) := by
    rw [← pow_mul]
    congr 1
    omega
  rw [h2, mul_assoc, two_mul_S_eq, mul_sub, mul_pow, hsq]

private lemma scaled_S_isTwoInt {n m : ℕ} (hn : 2 ≤ n)
    (hm1 : 2 ^ (n - 1) ≤ m) (hm2 : m ≤ 2 ^ n - 1) :
    IsTwoInt ((2 : ℚ) ^ (2 * n - 1) * S m) := by
  have hH1 := dyadic_H1_twoMod_two (by omega) hm1 hm2
  have hH1sq := sq_twoMod_eight_of_odd hH1
  have hH2 : TwoMod 2 ((2 : ℚ) ^ (2 * n - 2) * H2sum m) 1 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    unfold H2sum
    rw [Finset.mul_sum]
    have hmem : 2 ^ (n - 1) ∈ Finset.Icc 1 m :=
      Finset.mem_Icc.mpr ⟨Nat.one_le_pow _ 2 (by omega), hm1⟩
    have hsum : TwoMod 2 (∑ k ∈ Finset.Icc 1 m,
        (2 : ℚ) ^ (2 * n - 2) * ((1 : ℚ) / ((k : ℚ) ^ 2)))
        (∑ k ∈ Finset.Icc 1 m, if k = 2 ^ (n - 1) then (1 : ZMod 2) else 0) := by
      apply twoMod_sum
      intro k hk
      simp only [Finset.mem_Icc] at hk
      obtain ⟨d, hd_odd, hk_eq⟩ := decomp_two_pow hk.1
      set v := padicValNat 2 k
      have hv_le : v ≤ n - 1 := term_val_lt_of_dyadic hm2 hk.1 hk.2
      have hq_eq : (2 : ℚ) ^ (2 * n - 2) * ((1 : ℚ) / ((k : ℚ) ^ 2)) =
          (((2 ^ (2 * (n - 1 - v)) : ℕ) : ℤ) : ℚ) / ((d ^ 2 : ℕ) : ℚ) := by
        rw [hk_eq]; push_cast
        have hpow : (2 : ℚ) ^ (2 * n - 2) = (2 : ℚ) ^ (2 * (n - 1 - v)) * ((2 : ℚ) ^ v) ^ 2 := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        have h2v : ((2 : ℚ) ^ v) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero v (by norm_num))
        have hd_ne : (d : ℚ) ^ 2 ≠ 0 :=
          pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by rcases hd_odd with ⟨t, rfl⟩; omega))
        rw [hpow]; field_simp [h2v, hd_ne]
      rw [hq_eq]
      split_ifs with hkeq
      · have hv_eq : v = n - 1 := by dsimp only [v]; rw [hkeq, padicValNat.prime_pow]
        have hd1 : d = 1 := by
          rw [hv_eq] at hk_eq
          have hpos : 0 < 2 ^ (n - 1) := pow_pos (by omega) (n - 1)
          nlinarith
        rw [hv_eq, Nat.sub_self, mul_zero, pow_zero, hd1]
        exact ⟨1, 1, ⟨0, rfl⟩, by norm_num, by simp⟩
      · have hv_lt : v < n - 1 := by
          by_contra hge
          have hv_eq : v = n - 1 := by omega
          have hd1 : d = 1 := by
            rcases hd_odd with ⟨t, rfl⟩
            have hpow_eq : 2 ^ n = 2 * 2 ^ (n - 1) := by
              conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
            have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
            have hlt2 : 2 ^ (n - 1) * (2 * t + 1) < 2 ^ n := by rw [← hv_eq, ← hk_eq]; omega
            rw [hpow_eq] at hlt2
            have hp0 : 0 < 2 ^ (n - 1) := pow_pos (by omega) (n - 1)
            have ht0 : t = 0 := by nlinarith
            omega
          rw [hv_eq, hd1, mul_one] at hk_eq
          exact hkeq hk_eq
        refine ⟨(2 ^ (2 * (n - 1 - v)) : ℕ), d ^ 2, hd_odd.pow, rfl, ?_⟩
        simp only [zero_mul, Int.cast_natCast]
        rw [ZMod.natCast_eq_zero_iff]
        exact dvd_pow_self 2 (by omega)
    simpa only [Finset.sum_ite_eq', if_pos hmem] using hsum
  have hH1_2 : TwoMod 2 (((2 : ℚ) ^ (n - 1) * H1sum m) ^ 2) 1 := by
    have hm := twoMod_mul hH1 hH1
    simpa only [sq, one_mul] using hm
  rw [scaled_S_eq_diff (by omega)]
  exact twoMod_isTwoInt (twoMod_sub hH1_2 hH2)

private lemma den_val_S_eq {n m : ℕ} (hn : 2 ≤ n)
    (hm1 : 2 ^ (n - 1) ≤ m) (hm2 : m ≤ 2 ^ n - 1) :
    padicValNat 2 (S m).den =
      (2 * n - 1) - padicValNat 2 ((2 : ℚ) ^ (2 * n - 1) * S m).num.natAbs := by
  have hm_ge2 : 2 ≤ m := le_trans (by
    have h1 : 1 ≤ n - 1 := by omega
    exact le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) h1)) hm1
  exact padicValNat_den_of_two_pow_mul (S_pos hm_ge2).ne' (2 * n - 1)
    (scaled_S_isTwoInt hn hm1 hm2)

private lemma lower_half_exact_val {n m : ℕ} (hn : 3 ≤ n)
    (hm1 : 2 ^ (n - 1) ≤ m) (hm2 : m < 3 * 2 ^ (n - 2)) :
    padicValNat 2 (S m).den = 2 * n - 3 := by
  have hm_ub : m ≤ 2 ^ n - 1 := by
    have h4 : 2 ^ n = 4 * 2 ^ (n - 2) := by
      conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
      ring
    have hpos : 1 ≤ 2 ^ (n - 2) := Nat.one_le_pow _ 2 (by omega)
    omega
  have hm_ge2 : 2 ≤ m := le_trans (by
    exact le_trans (by norm_num : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))) hm1
  have hH1sq := sq_twoMod_eight_of_odd (dyadic_H1_twoMod_two (by omega) hm1 hm_ub)
  have hH2 := dyadic_H2_twoMod_eight hn hm1 hm_ub
  rw [if_neg (by omega)] at hH2
  have hU : TwoMod 8 ((2 : ℚ) ^ (2 * n - 1) * S m) 4 := by
    rw [scaled_S_eq_diff (by omega)]
    have hsub := twoMod_sub hH1sq hH2
    simpa only [show (1 : ZMod 8) - 5 = 4 by decide] using hsub
  have hU_pos : 0 < (2 : ℚ) ^ (2 * n - 1) * S m :=
    mul_pos (pow_pos (by norm_num) _) (S_pos hm_ge2)
  rw [den_val_S_eq (by omega) hm1 hm_ub, padicValNat_eq_two_of_twoMod_eight hU_pos hU]
  omega

private lemma top_quarter_exact_val {n m : ℕ} (hn : 4 ≤ n)
    (hm1 : 7 * 2 ^ (n - 3) ≤ m) (hm2 : m ≤ 2 ^ n - 1) :
    padicValNat 2 (S m).den = 2 * n - 4 := by
  have h3_le_7 : 3 * 2 ^ (n - 2) ≤ 7 * 2 ^ (n - 3) := by
    have h2 : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
      conv_lhs => rw [show n - 2 = (n - 3) + 1 by omega, pow_succ']
    omega
  have h2_le_3 : 2 ^ (n - 1) ≤ 3 * 2 ^ (n - 2) := by
    have h2 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
    omega
  have hm_lb : 2 ^ (n - 1) ≤ m := le_trans (le_trans h2_le_3 h3_le_7) hm1
  have hm_ge2 : 2 ≤ m := le_trans (by
    exact le_trans (by norm_num : 2 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega))) hm_lb
  have hH1sq := sq_twoMod_sixteen_of_one_mod_eight (dyadic_H1_twoMod_eight_top_quarter hn hm1 hm2)
  have hH2 := dyadic_H2_twoMod_sixteen hn (le_trans h3_le_7 hm1) hm2
  have hU : TwoMod 16 ((2 : ℚ) ^ (2 * n - 1) * S m) 8 := by
    rw [scaled_S_eq_diff (by omega)]
    have hsub := twoMod_sub hH1sq hH2
    simpa only [show (1 : ZMod 16) - 9 = 8 by decide] using hsub
  have hU_pos : 0 < (2 : ℚ) ^ (2 * n - 1) * S m :=
    mul_pos (pow_pos (by norm_num) _) (S_pos hm_ge2)
  rw [den_val_S_eq (by omega) hm_lb hm2, padicValNat_eq_three_of_twoMod_sixteen hU_pos hU]
  omega

/-! ### Part 4: Consecutive-Pair Ultrametric Separation & Kernel Certifications -/

private lemma consecutive_pair_separation {n t : ℕ} (hn : 2 ≤ n)
    (ht1 : 2 ^ (n - 1) ≤ 2 * t) (ht2 : 2 * t + 1 ≤ 2 ^ n - 1) :
    n - 1 ≤ padicValNat 2 (S (2 * t)).den ∨ n - 1 ≤ padicValNat 2 (S (2 * t + 1)).den := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨h0, h1⟩
  have hstep : S (2 * t + 1) - S (2 * t) = H1sum (2 * t) / ((2 * t + 1 : ℕ) : ℚ) := by
    rw [S_succ]
    ring
  have hH1 := dyadic_H1_twoMod_two (by omega) ht1 (by omega)
  have hdiff_unit : TwoMod 2 ((2 : ℚ) ^ (n - 1) * (S (2 * t + 1) - S (2 * t))) 1 := by
    rw [hstep]
    have heq : (2 : ℚ) ^ (n - 1) * (H1sum (2 * t) / ((2 * t + 1 : ℕ) : ℚ)) =
        ((2 : ℚ) ^ (n - 1) * H1sum (2 * t)) * ((1 : ℤ) / ((2 * t + 1 : ℕ) : ℚ)) := by
      push_cast; ring
    rw [heq]
    have hinv : TwoMod 2 (((1 : ℤ) : ℚ) / ((2 * t + 1 : ℕ) : ℚ)) 1 :=
      ⟨1, 2 * t + 1, ⟨t, rfl⟩, rfl, by
        push_cast
        have h2 : (2 : ZMod 2) = 0 := CharP.cast_eq_zero (ZMod 2) 2
        rw [h2, zero_mul, zero_add, one_mul]⟩
    simpa only [one_mul] using twoMod_mul hH1 hinv
  have hdiff_ne : S (2 * t + 1) - S (2 * t) ≠ 0 := by
    rw [hstep]
    apply div_ne_zero
    · have hpos : 0 < H1sum (2 * t) := by
        unfold H1sum
        apply Finset.sum_pos
        · intro k hk; have hk1 := (Finset.mem_Icc.mp hk).1; positivity
        · exact ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, by
            have := Nat.one_le_pow (n - 1) 2 (by omega); omega⟩⟩
      exact hpos.ne'
    · positivity
  have hval_diff : padicValNat 2 (S (2 * t + 1) - S (2 * t)).den = n - 1 := by
    have hnum_eq := twoMod_num_eq (k := 1) hdiff_unit
    have hodd_den : Odd ((2 : ℚ) ^ (n - 1) * (S (2 * t + 1) - S (2 * t))).den :=
      odd_of_not_two_dvd (twoMod_isTwoInt hdiff_unit)
    have hden1 : (((2 : ℚ) ^ (n - 1) * (S (2 * t + 1) - S (2 * t))).den : ZMod 2) = 1 := by
      rcases hodd_den with ⟨u, hu⟩; rw [hu]; push_cast
      have h2 : (2 : ZMod 2) = 0 := CharP.cast_eq_zero (ZMod 2) 2
      rw [h2, zero_mul, zero_add]
    rw [hden1, mul_one] at hnum_eq
    have hnot2 : ¬ 2 ∣ ((2 : ℚ) ^ (n - 1) * (S (2 * t + 1) - S (2 * t))).num.natAbs := by
      intro hd
      have hi : (2 : ℤ) ∣ ((2 : ℚ) ^ (n - 1) * (S (2 * t + 1) - S (2 * t))).num :=
        Int.natCast_dvd.mpr hd
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hi
      rw [hz] at hnum_eq
      exact zero_ne_one hnum_eq
    rw [padicValNat_den_of_two_pow_mul hdiff_ne (n - 1) (twoMod_isTwoInt hdiff_unit),
      padicValNat.eq_zero_of_not_dvd hnot2, Nat.sub_zero]
  have hdvd_den : (S (2 * t + 1) - S (2 * t)).den ∣ (S (2 * t + 1)).den * (S (2 * t)).den := by
    have hsub : S (2 * t + 1) - S (2 * t) =
        (((S (2 * t + 1)).num * ((S (2 * t)).den : ℤ) -
          (S (2 * t)).num * ((S (2 * t + 1)).den : ℤ) : ℤ) : ℚ) /
        (((S (2 * t + 1)).den * (S (2 * t)).den : ℕ) : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den (S (2 * t + 1)), ← Rat.num_div_den (S (2 * t))]
      have h1ne : ((S (2 * t + 1)).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (S (2 * t + 1)).den_nz
      have h0ne : ((S (2 * t)).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (S (2 * t)).den_nz
      push_cast
      field_simp [h1ne, h0ne]
    have hdiv : S (2 * t + 1) - S (2 * t) =
        Rat.divInt ((S (2 * t + 1)).num * ((S (2 * t)).den : ℤ) -
          (S (2 * t)).num * ((S (2 * t + 1)).den : ℤ))
          (((S (2 * t + 1)).den * (S (2 * t)).den : ℕ) : ℤ) := by
      rw [hsub, Rat.divInt_eq_div, Int.cast_natCast]
    rw [hdiv]
    exact Int.natCast_dvd_natCast.mp (by
      simpa only [Int.natAbs_natCast] using
        Rat.den_dvd ((S (2 * t + 1)).num * ((S (2 * t)).den : ℤ) -
          (S (2 * t)).num * ((S (2 * t + 1)).den : ℤ))
          (((S (2 * t + 1)).den * (S (2 * t)).den : ℕ) : ℤ))
  have h2pow_mul : 2 ^ (n - 1) ∣ (S (2 * t + 1)).den * (S (2 * t)).den := by
    have h1d : 2 ^ (n - 1) ∣ (S (2 * t + 1) - S (2 * t)).den := by
      rw [← hval_diff]; exact pow_padicValNat_dvd
    exact dvd_trans h1d hdvd_den
  have hmax_le : padicValNat 2 (S (2 * t + 1) - S (2 * t)).den ≤
      max (padicValNat 2 (S (2 * t + 1)).den) (padicValNat 2 (S (2 * t)).den) := by
    set K := max (padicValNat 2 (S (2 * t + 1)).den) (padicValNat 2 (S (2 * t)).den)
    have hK1 : IsTwoInt ((2 : ℚ) ^ K * S (2 * t + 1)) := by
      set q1 := S (2 * t + 1)
      have hle1 : padicValNat 2 q1.den ≤ K := le_max_left _ _
      obtain ⟨d1, hd1_odd, hq1_eq⟩ := decomp_two_pow q1.den_pos
      have hmul : (2 : ℚ) ^ K * q1 =
          ((((2 ^ (K - padicValNat 2 q1.den) : ℕ) : ℤ) * q1.num : ℤ) : ℚ) / (d1 : ℚ) := by
        conv_lhs => rw [← Rat.num_div_den q1, hq1_eq]
        push_cast
        have hp : (2 : ℚ) ^ K = (2 : ℚ) ^ (K - padicValNat 2 q1.den) *
            (2 : ℚ) ^ padicValNat 2 q1.den := by
          rw [← pow_add, Nat.sub_add_cancel hle1]
        have h2v : (2 : ℚ) ^ padicValNat 2 q1.den ≠ 0 := pow_ne_zero _ (by norm_num)
        have hdne : (d1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rcases hd1_odd with ⟨u, rfl⟩; omega)
        rw [hp]; field_simp [h2v, hdne]
      rw [hmul]
      exact isTwoInt_of_div hd1_odd
    have hK0 : IsTwoInt ((2 : ℚ) ^ K * S (2 * t)) := by
      set q0 := S (2 * t)
      have hle0 : padicValNat 2 q0.den ≤ K := le_max_right _ _
      obtain ⟨d0, hd0_odd, hq0_eq⟩ := decomp_two_pow q0.den_pos
      have hmul : (2 : ℚ) ^ K * q0 =
          ((((2 ^ (K - padicValNat 2 q0.den) : ℕ) : ℤ) * q0.num : ℤ) : ℚ) / (d0 : ℚ) := by
        conv_lhs => rw [← Rat.num_div_den q0, hq0_eq]
        push_cast
        have hp : (2 : ℚ) ^ K = (2 : ℚ) ^ (K - padicValNat 2 q0.den) *
            (2 : ℚ) ^ padicValNat 2 q0.den := by
          rw [← pow_add, Nat.sub_add_cancel hle0]
        have h2v : (2 : ℚ) ^ padicValNat 2 q0.den ≠ 0 := pow_ne_zero _ (by norm_num)
        have hdne : (d0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rcases hd0_odd with ⟨u, rfl⟩; omega)
        rw [hp]; field_simp [h2v, hdne]
      rw [hmul]
      exact isTwoInt_of_div hd0_odd
    have hKdiff : IsTwoInt ((2 : ℚ) ^ K * (S (2 * t + 1) - S (2 * t))) := by
      rw [mul_sub]
      have hm1 : TwoMod 1 ((2 : ℚ) ^ K * S (2 * t + 1)) 0 :=
        ⟨((2 : ℚ) ^ K * S (2 * t + 1)).num, ((2 : ℚ) ^ K * S (2 * t + 1)).den,
          odd_of_not_two_dvd hK1, (Rat.num_div_den _).symm, Subsingleton.elim _ _⟩
      have hm0 : TwoMod 1 ((2 : ℚ) ^ K * S (2 * t)) 0 :=
        ⟨((2 : ℚ) ^ K * S (2 * t)).num, ((2 : ℚ) ^ K * S (2 * t)).den,
          odd_of_not_two_dvd hK0, (Rat.num_div_den _).symm, Subsingleton.elim _ _⟩
      exact twoMod_isTwoInt (twoMod_sub hm1 hm0)
    rw [padicValNat_den_of_two_pow_mul hdiff_ne K hKdiff]
    exact Nat.sub_le K _
  omega

private lemma certified_a2_a3_a4 :
    a 2 = 0 ∧ a 3 = 1 ∧ a 4 = 1 := by
  have hH0 : H1sum 0 = 0 := by simp [H1sum]
  have hH1 : H1sum 1 = 1 := by rw [H1sum_succ, hH0]; norm_num
  have hH2 : H1sum 2 = 3 / 2 := by rw [H1sum_succ, hH1]; norm_num
  have hH3 : H1sum 3 = 11 / 6 := by rw [H1sum_succ, hH2]; norm_num
  have hH4 : H1sum 4 = 25 / 12 := by rw [H1sum_succ, hH3]; norm_num
  have hH5 : H1sum 5 = 137 / 60 := by rw [H1sum_succ, hH4]; norm_num
  have hH6 : H1sum 6 = 49 / 20 := by rw [H1sum_succ, hH5]; norm_num
  have hH7 : H1sum 7 = 363 / 140 := by rw [H1sum_succ, hH6]; norm_num
  have hH8 : H1sum 8 = 761 / 280 := by rw [H1sum_succ, hH7]; norm_num
  have hH9 : H1sum 9 = 7129 / 2520 := by rw [H1sum_succ, hH8]; norm_num
  have hH10 : H1sum 10 = 7381 / 2520 := by rw [H1sum_succ, hH9]; norm_num
  have hH11 : H1sum 11 = 83711 / 27720 := by rw [H1sum_succ, hH10]; norm_num
  have hH12 : H1sum 12 = 86021 / 27720 := by rw [H1sum_succ, hH11]; norm_num
  have hS0 : S 0 = 0 := by simp [S]
  have hS1 : S 1 = 0 := by rw [S_succ, hS0, hH0]; norm_num
  have hS2 : S 2 = 1 / 2 := by rw [S_succ, hS1, hH1]; norm_num
  have hS3_eq : S 3 = 1 := by rw [S_succ, hS2, hH2]; norm_num
  have hS4 : S 4 = 35 / 24 := by rw [S_succ, hS3_eq, hH3]; norm_num
  have hS5 : S 5 = 15 / 8 := by rw [S_succ, hS4, hH4]; norm_num
  have hS6_eq : S 6 = 203 / 90 := by rw [S_succ, hS5, hH5]; norm_num
  have hS7_eq : S 7 = 469 / 180 := by rw [S_succ, hS6_eq, hH6]; norm_num
  have hS8 : S 8 = 29531 / 10080 := by rw [S_succ, hS7_eq, hH7]; norm_num
  have hS9 : S 9 = 6515 / 2016 := by rw [S_succ, hS8, hH8]; norm_num
  have hS10 : S 10 = 177133 / 50400 := by rw [S_succ, hS9, hH9]; norm_num
  have hS11 : S 11 = 190553 / 50400 := by rw [S_succ, hS10, hH10]; norm_num
  have hS12_eq : S 12 = 1676701 / 415800 := by rw [S_succ, hS11, hH11]; norm_num
  have hS13_eq : S 13 = 63427 / 14850 := by rw [S_succ, hS12_eq, hH12]; norm_num
  have hd3 : (S 3).den = 1 := by rw [hS3_eq]; norm_num
  have hd6 : (S 6).den = 90 := by rw [hS6_eq]; norm_num
  have hd7 : (S 7).den = 180 := by rw [hS7_eq]; norm_num
  have hd12 : (S 12).den = 415800 := by rw [hS12_eq]; norm_num
  have hd13 : (S 13).den = 14850 := by rw [hS13_eq]; norm_num
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hS3 : padicValNat 2 (S 3).den = 0 := by
    rw [hd3, padicValNat_one_right]
  have ha2 : a 2 = 0 := by
    apply le_antisymm _ (Nat.zero_le _)
    unfold a
    exact Nat.sInf_le ⟨3, Finset.mem_Icc.mpr (by norm_num), hS3.symm⟩
  have hS6 : padicValNat 2 (S 6).den = 1 := by
    rw [hd6]
    have h1 := (padicValNat_dvd_iff_le (by omega : 90 ≠ 0)).mp (by omega : 2 ^ 1 ∣ 90)
    have h2 : ¬ 2 ≤ padicValNat 2 90 :=
      fun hle => (by omega : ¬ 2 ^ 2 ∣ 90) ((padicValNat_dvd_iff_le (by omega)).mpr hle)
    omega
  have ha3 : a 3 = 1 := by
    have hle : a 3 ≤ 1 := Nat.sInf_le ⟨6, Finset.mem_Icc.mpr (by norm_num), hS6.symm⟩
    have hge : 1 ≤ a 3 := by
      apply le_csInf
      · exact ⟨1, 6, Finset.mem_Icc.mpr (by norm_num), hS6.symm⟩
      · rintro v ⟨m, hm, rfl⟩
        simp only [Finset.mem_Icc] at hm
        have hlo : 4 ≤ m := by norm_num at hm; exact hm.1
        have hhi : m ≤ 7 := by norm_num at hm; exact hm.2
        interval_cases m
        · rw [lower_half_exact_val (n := 3) (by omega) (by norm_num) (by norm_num)]; omega
        · rw [lower_half_exact_val (n := 3) (by omega) (by norm_num) (by norm_num)]; omega
        · rw [hS6]
        · rw [hd7]
          exact (padicValNat_dvd_iff_le (by omega : 180 ≠ 0)).mp (by omega : 2 ^ 1 ∣ 180)
    omega
  have hS13 : padicValNat 2 (S 13).den = 1 := by
    rw [hd13]
    have h1 := (padicValNat_dvd_iff_le (by omega : 14850 ≠ 0)).mp (by omega : 2 ^ 1 ∣ 14850)
    have h2 : ¬ 2 ≤ padicValNat 2 14850 :=
      fun hle => (by omega : ¬ 2 ^ 2 ∣ 14850) ((padicValNat_dvd_iff_le (by omega)).mpr hle)
    omega
  have ha4 : a 4 = 1 := by
    have hle : a 4 ≤ 1 := Nat.sInf_le ⟨13, Finset.mem_Icc.mpr (by norm_num), hS13.symm⟩
    have hge : 1 ≤ a 4 := by
      apply le_csInf
      · exact ⟨1, 13, Finset.mem_Icc.mpr (by norm_num), hS13.symm⟩
      · rintro v ⟨m, hm, rfl⟩
        simp only [Finset.mem_Icc] at hm
        have hlo : 8 ≤ m := by norm_num at hm; exact hm.1
        have hhi : m ≤ 15 := by norm_num at hm; exact hm.2
        by_cases h1 : m < 12
        · rw [lower_half_exact_val (n := 4) (by omega) (by norm_num; omega) (by norm_num; omega)]
          omega
        · by_cases h2 : 14 ≤ m
          · rw [top_quarter_exact_val (n := 4) (by omega) (by norm_num; omega) (by norm_num; omega)]
            omega
          · have h1213 : m = 12 ∨ m = 13 := by omega
            rcases h1213 with rfl | rfl
            · rw [hd12]
              exact (padicValNat_dvd_iff_le (by omega : 415800 ≠ 0)).mp (by omega : 2 ^ 1 ∣ 415800)
            · rw [hS13]
    omega
  exact ⟨ha2, ha3, ha4⟩

end

theorem main : H1 → H2 → (
    Filter.Tendsto a Filter.atTop Filter.atTop) := by
  intro h1 h2
  have _hsep := fun n t hn ht1 ht2 => consecutive_pair_separation (n := n) (t := t) hn ht1 ht2
  have _hcert := certified_a2_a3_a4
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨N₁, hN₁⟩ := h1 B
  obtain ⟨N₂, hN₂⟩ := h2 B
  refine ⟨max (max N₁ N₂) (B + 4), fun n hn => ?_⟩
  have hn4 : 4 ≤ n := by omega
  have hne : {v : ℕ | ∃ m ∈ Finset.Icc (2 ^ (n - 1)) (2 ^ n - 1),
      v = padicValNat 2 (S m).den}.Nonempty := by
    refine ⟨padicValNat 2 (S (2 ^ (n - 1))).den, 2 ^ (n - 1),
      Finset.mem_Icc.mpr ⟨le_refl _, ?_⟩, rfl⟩
    have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ 2 (by omega)
    omega
  apply le_csInf hne
  rintro v ⟨m, hm, rfl⟩
  simp only [Finset.mem_Icc] at hm
  by_cases hlo : m < 3 * 2 ^ (n - 2)
  · rw [lower_half_exact_val (by omega) hm.1 hlo]
    omega
  · by_cases hhi : 7 * 2 ^ (n - 3) ≤ m
    · rw [top_quarter_exact_val hn4 hhi hm.2]
      omega
    · have hmid : m ∈ Finset.Icc (3 * 2 ^ (n - 2)) (7 * 2 ^ (n - 3) - 1) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [den_val_S_eq (by omega) hm.1 hm.2]
      rcases Nat.even_or_odd m with hev | hodd
      · have hb := hN₁ n (by omega) m hmid hev
        omega
      · have hb := hN₂ n (by omega) m hmid hodd
        omega

end OMA.R_oeis_a079404_R1
