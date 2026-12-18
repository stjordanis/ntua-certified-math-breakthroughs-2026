import Mathlib

-- Standalone mirror of Batch-14 reduction `oeis-a336089.R1` (self-contained).

/-!
# OEIS A336089: k with L(H(k,1)^2) = 2 L(H(k,1)) for continued-fraction lengths of harmonic numbers

Source: https://oeis.org/A336089
Credit: Sudharsan Rajendiran

A336089 lists the `k ≥ 1` such that `L(H(k,1)^2) = 2*L(H(k,1))`, where `L(x)` is the number of terms
in the continued
fraction of `x` and `H(k,r) = Sum_{u=1..k} 1/u^r`. Benoit Cloitre conjectured (Oct 2020) that
this sequence is infinite (the case `(a,b,c,d) = (1,2,1,1)` of his more general conjecture that
`c*d*L(H(k,a)^b) = a*b*L(H(k,c)^d)` holds for infinitely many `k`). We state the infinitude of
this sequence.

Conventions: the continued fraction of a positive rational `p / q` (in lowest terms) is the list
of quotients of the Euclidean algorithm (`cf p q`, the standard expansion whose last entry exceeds 1
unless it has length one, as in Mathematica ContinuedFraction and PARI contfrac); `L x` is its
length.
-/

namespace OMA.S_oeis_a336089

/-- The simple continued fraction of `p / q`: the Euclidean-algorithm quotients. -/
def cf (p : ℕ) : ℕ → List ℕ
  | 0 => []
  | q + 1 => (p / (q + 1)) :: cf (q + 1) (p % (q + 1))
termination_by q => q
decreasing_by exact Nat.mod_lt _ (Nat.succ_pos q)

/-- `L(x)`: the number of terms in the continued fraction of the (positive) rational `x`. -/
def L (x : ℚ) : ℕ := (cf x.num.natAbs x.den).length

/-- `H(k,r) = Sum_{u=1..k} 1/u^r`. -/
def H (k r : ℕ) : ℚ := ∑ u ∈ Finset.Icc 1 k, 1 / (u : ℚ) ^ r

end OMA.S_oeis_a336089

/-!
# First Reduction of `oeis-a336089` (OEIS A336089: Continued Fraction Lengths of Harmonic Squares)

OEIS A336089 lists positive integers `k ≥ 1` such that `L (H k 1 ^ 2) = 2 * L (H k 1)`, where
`H k 1 = ∑_{u = 1}^k 1 / u` is the `k`-th harmonic number and `L x` is the length of the simple
continued fraction of `x`. Benoit Cloitre (2020) conjectured that this sequence is infinite.

## Unconditional Structural Core Proved Here

1. **Exact Euclidean Continued Fraction Theory**: proves `cf_pos`, scale invariance
   `cf (d * p) (d * q) = cf p q` for all `d > 0`, the exact rational-quotient length bridge
   `L ((a : ℚ) / (b : ℚ)) = (cf a b).length` (`0 < b`), integer-shift invariance
   `L (x + m) = L x` (`0 ≤ x`), and exact rational squaring coprimality
   `(x ^ 2).num.natAbs = x.num.natAbs ^ 2` and `(x ^ 2).den = x.den ^ 2`.
2. **Classical 1844 Lame Fibonacci Bound**: proves unconditionally that for all `0 < q ≤ p`,
   `Nat.fib ((cf p q).length) ≤ q` and `Nat.fib ((cf p q).length + 1) ≤ p`, yielding
   `Nat.fib (L (H k 1)) ≤ (H k 1).den` and `Nat.fib (L (H k 1 ^ 2)) ≤ (H k 1).den ^ 2` for `k ≥ 1`.
3. **Oresme Dyadic Harmonic Divergence**: proves strict monotonicity of `H · 1`, `1 ≤ H k 1` for
   all `k ≥ 1`, and `1 + (m : ℚ) / 2 ≤ H (2 ^ m) 1` for every `m : ℕ`.
4. **Pure-Kernel Certifications**: certifies exact OEIS A336089 hits `k = 7` (`L = 6, 12`),
   `k = 10` (`L = 8, 16`), and `k = 14` (`L = 9, 18`).
5. **Discrete Upward-Crossing & Unit-Step Zero-Capture Theorem**: proves unconditionally over `ℤ`
   that two-sided infinite sign oscillation of `Δ k = L (H k 1 ^ 2) - 2 * L (H k 1)` forces
   infinitely many adjacent upward crossings `Δ k ≤ 0 ≤ Δ (k + 1)`, and any upward crossing with
   unit-step bound `Δ (k + 1) ≤ Δ k + 1` captures an exact zero `Δ k = 0 ∨ Δ (k + 1) = 0`.

## Reduction Hypotheses (Pairwise Independent)

- `H1`: Unbounded two-sided sign oscillation of `L (H k 1 ^ 2) - 2 * L (H k 1)` (`≤ 0` infinitely
  often and `≥ 0` infinitely often). Alone permits strict sign jumps skipping `0`.
- `H2`: Infinitely many upward sign crossings satisfy the unit-step non-overshoot bound
  `Δ (k + 1) ≤ Δ k + 1` (whenever the canonical upward-crossing set is infinite). Alone vacuous
  if the sign stabilizes.
-/

namespace OMA.R_oeis_a336089_R1

open OMA.S_oeis_a336089

/-- Unbounded two-sided sign oscillation: `L (H k 1 ^ 2) ≤ 2 * L (H k 1)` holds for infinitely
many `k ≥ 1`, and `2 * L (H k 1) ≤ L (H k 1 ^ 2)` holds for infinitely many `k ≥ 1`. -/
def H1 : Prop :=
  Set.Infinite {k : ℕ | 1 ≤ k ∧ L (H k 1 ^ 2) ≤ 2 * L (H k 1)} ∧
  Set.Infinite {k : ℕ | 1 ≤ k ∧ 2 * L (H k 1) ≤ L (H k 1 ^ 2)}

/-- Unit-step non-overshooting crossings: whenever infinitely many `k ≥ 1` form an adjacent upward
sign crossing (`Δ k ≤ 0 ≤ Δ (k + 1)`), infinitely many of them satisfy `Δ (k + 1) ≤ Δ k + 1`
over `ℤ`. -/
def H2 : Prop :=
  Set.Infinite
    {k : ℕ | 1 ≤ k ∧ L (H k 1 ^ 2) ≤ 2 * L (H k 1) ∧ 2 * L (H (k + 1) 1) ≤ L (H (k + 1) 1 ^ 2)} →
  Set.Infinite
    {k : ℕ | 1 ≤ k ∧ L (H k 1 ^ 2) ≤ 2 * L (H k 1) ∧ 2 * L (H (k + 1) 1) ≤ L (H (k + 1) 1 ^ 2) ∧
      (L (H (k + 1) 1 ^ 2) : ℤ) - 2 * (L (H (k + 1) 1) : ℤ) ≤
        (L (H k 1 ^ 2) : ℤ) - 2 * (L (H k 1) : ℤ) + 1}

section

/-! ### Part 1: Euclidean Continued Fraction Theory & Rational Squaring -/

private lemma cf_zero_right (p : ℕ) : cf p 0 = [] := by
  rw [cf]

private lemma cf_pos (p q : ℕ) (hq : 0 < q) : cf p q = (p / q) :: cf q (p % q) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  rw [cf]

private theorem cf_mul_left {d : ℕ} (hd : 0 < d) (p q : ℕ) :
    cf (d * p) (d * q) = cf p q := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih =>
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp [cf_zero_right]
    · have hdq : 0 < d * q := Nat.mul_pos hd hq
      rw [cf_pos (d * p) (d * q) hdq, cf_pos p q hq]
      rw [Nat.mul_div_mul_left p q hd, Nat.mul_mod_mul_left d p q]
      congr 1
      exact ih (p % q) (Nat.mod_lt p hq) q

private lemma cf_add_mul_length (p q m : ℕ) (hq : 0 < q) :
    (cf (p + m * q) q).length = (cf p q).length := by
  rw [cf_pos (p + m * q) q hq, cf_pos p q hq]
  simp [Nat.add_mul_mod_self_right]

private theorem L_div_nat {a b : ℕ} (hb : 0 < b) :
    L ((a : ℚ) / (b : ℚ)) = (cf a b).length := by
  set x : ℚ := (a : ℚ) / (b : ℚ)
  have hx0 : 0 ≤ x := by positivity
  have hnum0 : 0 ≤ x.num := Rat.num_nonneg.mpr hx0
  have hnum_cast : (x.num.natAbs : ℤ) = x.num := Int.natAbs_of_nonneg hnum0
  have hmul_q : (a : ℚ) * (x.den : ℚ) = (x.num : ℚ) * (b : ℚ) := by
    have hxb : x * (b : ℚ) = (a : ℚ) := by
      dsimp [x]
      have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
      field_simp [hb0]
    have hxd : x * (x.den : ℚ) = (x.num : ℚ) := Rat.mul_den_eq_num x
    have h1 : (a : ℚ) * (x.den : ℚ) = x * (b : ℚ) * (x.den : ℚ) := by rw [hxb]
    have h2 : x * (b : ℚ) * (x.den : ℚ) = (x * (x.den : ℚ)) * (b : ℚ) := by ring
    rw [h1, h2, hxd]
  have hmul_z : ((a * x.den : ℕ) : ℤ) = ((x.num.natAbs * b : ℕ) : ℤ) := by
    have hq : ((a * x.den : ℕ) : ℚ) = ((x.num.natAbs * b : ℕ) : ℚ) := by
      push_cast
      have hnc : (x.num.natAbs : ℚ) = (x.num : ℚ) := by
        have hz : ((x.num.natAbs : ℤ) : ℚ) = (x.num : ℚ) := congrArg Int.cast hnum_cast
        simpa using hz
      rw [hnc]
      exact hmul_q
    exact_mod_cast hq
  have hmul_n : a * x.den = x.num.natAbs * b := Int.ofNat.inj hmul_z
  have hdvd : x.den ∣ b := by
    have hcop : Nat.Coprime x.den x.num.natAbs := x.reduced.symm
    exact hcop.dvd_of_dvd_mul_left ⟨a, by linarith⟩
  obtain ⟨d, hd⟩ := hdvd
  have hdpos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · simp at hd
      omega
    · exact h
  have ha : a = d * x.num.natAbs := by
    have hdx : x.den ≠ 0 := x.den_nz
    have hmul' : a * x.den = (d * x.num.natAbs) * x.den := by
      calc
        a * x.den = x.num.natAbs * b := hmul_n
        _ = x.num.natAbs * (x.den * d) := by rw [hd]
        _ = (d * x.num.natAbs) * x.den := by ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hdx) hmul'
  have hb' : b = d * x.den := by rw [hd, mul_comm]
  rw [L, ha, hb', cf_mul_left hdpos]

private theorem L_add_nat {x : ℚ} (hx : 0 ≤ x) (m : ℕ) : L (x + (m : ℚ)) = L x := by
  have hnum0 : 0 ≤ x.num := Rat.num_nonneg.mpr hx
  have hnum_cast : (x.num.natAbs : ℚ) = (x.num : ℚ) := by
    have hz : ((x.num.natAbs : ℤ) : ℚ) = (x.num : ℚ) :=
      congrArg Int.cast (Int.natAbs_of_nonneg hnum0)
    simpa using hz
  have hxd_pos : 0 < x.den := x.den_pos
  have hxd_ne : (x.den : ℚ) ≠ 0 := by exact_mod_cast (by omega : x.den ≠ 0)
  have hxm : x + (m : ℚ) = ((x.num.natAbs + m * x.den : ℕ) : ℚ) / (x.den : ℚ) := by
    push_cast
    rw [hnum_cast]
    have hmul : x * (x.den : ℚ) = (x.num : ℚ) := Rat.mul_den_eq_num x
    field_simp [hxd_ne]
    linarith
  rw [hxm, L_div_nat hxd_pos, cf_add_mul_length _ _ _ hxd_pos, L]

private theorem rat_sq_num_den (x : ℚ) :
    (x ^ 2).num.natAbs = x.num.natAbs ^ 2 ∧ (x ^ 2).den = x.den ^ 2 := by
  have hnum_cast : ((x ^ 2).num.natAbs : ℚ) = ((x ^ 2).num : ℚ) := by simp
  have hmul_x : x ^ 2 * ((x.den ^ 2 : ℕ) : ℚ) = ((x.num.natAbs ^ 2 : ℕ) : ℚ) := by
    have h1 : x * (x.den : ℚ) = (x.num : ℚ) := Rat.mul_den_eq_num x
    have h2 : (x * (x.den : ℚ)) ^ 2 = (x.num : ℚ) ^ 2 := congrArg (· ^ 2) h1
    rw [mul_pow] at h2
    have habs : ((x.num.natAbs ^ 2 : ℕ) : ℚ) = (x.num : ℚ) ^ 2 := by simp
    rw [habs]
    simpa using h2
  have hmul_sq : x ^ 2 * ((x ^ 2).den : ℚ) = ((x ^ 2).num.natAbs : ℚ) := by
    rw [hnum_cast]
    exact Rat.mul_den_eq_num (x ^ 2)
  have hcross_q :
      (((x ^ 2).num.natAbs * x.den ^ 2 : ℕ) : ℚ) =
        ((x.num.natAbs ^ 2 * (x ^ 2).den : ℕ) : ℚ) := by
    push_cast
    calc
      ((x ^ 2).num.natAbs : ℚ) * (x.den : ℚ) ^ 2
          = (x ^ 2 * ((x ^ 2).den : ℚ)) * ((x.den ^ 2 : ℕ) : ℚ) := by
              rw [hmul_sq]
              push_cast
              rfl
      _ = (x ^ 2 * ((x.den ^ 2 : ℕ) : ℚ)) * ((x ^ 2).den : ℚ) := by ring
      _ = ((x.num.natAbs ^ 2 : ℕ) : ℚ) * ((x ^ 2).den : ℚ) := by rw [hmul_x]
      _ = (x.num.natAbs : ℚ) ^ 2 * ((x ^ 2).den : ℚ) := by push_cast; rfl
  have hcross : (x ^ 2).num.natAbs * x.den ^ 2 = x.num.natAbs ^ 2 * (x ^ 2).den := by
    exact_mod_cast hcross_q
  have hcop1 : Nat.Coprime (x.num.natAbs ^ 2) (x.den ^ 2) := x.reduced.pow 2 2
  have hcop2 : Nat.Coprime (x ^ 2).num.natAbs (x ^ 2).den := (x ^ 2).reduced
  have hdvd1 : x.den ^ 2 ∣ (x ^ 2).den :=
    hcop1.symm.dvd_of_dvd_mul_left ⟨(x ^ 2).num.natAbs, by linarith⟩
  have hdvd2 : (x ^ 2).den ∣ x.den ^ 2 :=
    hcop2.symm.dvd_of_dvd_mul_left ⟨x.num.natAbs ^ 2, by linarith⟩
  have hden_eq : (x ^ 2).den = x.den ^ 2 := Nat.dvd_antisymm hdvd2 hdvd1
  have hnum_eq : (x ^ 2).num.natAbs = x.num.natAbs ^ 2 := by
    rw [hden_eq] at hcross
    exact Nat.eq_of_mul_eq_mul_right (pow_pos x.den_pos 2) hcross
  exact ⟨hnum_eq, hden_eq⟩

private theorem L_sq_eq (x : ℚ) :
    L (x ^ 2) = (cf (x.num.natAbs ^ 2) (x.den ^ 2)).length := by
  rw [L, (rat_sq_num_den x).1, (rat_sq_num_den x).2]

/-! ### Part 2: Classical 1844 Lame Fibonacci Bound on Continued Fraction Length -/

private theorem lame_fib_bound :
    ∀ q p : ℕ, 0 < q → q ≤ p →
      Nat.fib ((cf p q).length) ≤ q ∧ Nat.fib ((cf p q).length + 1) ≤ p := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro p hq hqp
    rw [cf_pos p q hq]
    rcases Nat.eq_zero_or_pos (p % q) with hrem | hrem
    · simp only [hrem, cf_zero_right, List.length_cons, List.length_nil, zero_add]
      constructor
      · norm_num [Nat.fib_one]
        omega
      · norm_num [Nat.fib_two]
        omega
    · have hlt : p % q < q := Nat.mod_lt p hq
      obtain ⟨h1, h2⟩ := ih (p % q) hlt q hrem (le_of_lt hlt)
      have hdiv_ge : 1 ≤ p / q := Nat.div_pos hqp hq
      have hp_ge : q + p % q ≤ p := by
        have hdm := Nat.div_add_mod p q
        nlinarith
      simp only [List.length_cons]
      constructor
      · exact h2
      · rw [Nat.fib_add_two]
        omega

/-! ### Part 3: Harmonic Numbers & Oresme Dyadic Divergence -/

private lemma H_zero : H 0 1 = 0 := by
  simp [H]

private lemma H_succ (k : ℕ) : H (k + 1) 1 = H k 1 + 1 / ((k + 1 : ℕ) : ℚ) := by
  unfold H
  have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext u
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp)]
  simp [add_comm]

private theorem H_strictMono : StrictMono (fun k => H k 1) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [H_succ]
  have hpos : (0 : ℚ) < 1 / ((k + 1 : ℕ) : ℚ) := by positivity
  linarith

private theorem H_ge_one {k : ℕ} (hk : 1 ≤ k) : (1 : ℚ) ≤ H k 1 := by
  have h1 : H 1 1 = 1 := by
    rw [H_succ, H_zero]
    norm_num
  rcases eq_or_lt_of_le hk with rfl | hlt
  · exact le_of_eq h1.symm
  · exact le_of_lt (h1 ▸ H_strictMono hlt)

private theorem H_two_pow_ge (m : ℕ) : 1 + (m : ℚ) / 2 ≤ H (2 ^ m) 1 := by
  induction m with
  | zero =>
    have h1 : H 1 1 = 1 := by
      rw [H_succ, H_zero]
      norm_num
    simp [h1]
  | succ m ih =>
    have hdiff :
        H (2 ^ (m + 1)) 1 - H (2 ^ m) 1 =
          ∑ u ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1) : ℕ), (1 : ℚ) / (u : ℚ) := by
      unfold H
      have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ m))
          (Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1))) := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        simp only [Finset.mem_Icc] at hu1 hu2
        omega
      have hunion :
          Finset.Icc (1 : ℕ) (2 ^ (m + 1)) =
            Finset.Icc (1 : ℕ) (2 ^ m) ∪ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)) := by
        ext u
        simp only [Finset.mem_Icc, Finset.mem_union]
        have hle : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ m)
        omega
      rw [hunion, Finset.sum_union hdisj]
      simp [pow_one]
    have hlow :
        (1 : ℚ) / 2 ≤ ∑ u ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1) : ℕ), (1 : ℚ) / (u : ℚ) := by
      have hterm :
          ∀ u ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1) : ℕ),
            (1 : ℚ) / ((2 ^ (m + 1) : ℕ) : ℚ) ≤ (1 : ℚ) / (u : ℚ) := by
        intro u hu
        simp only [Finset.mem_Icc] at hu
        have hu_pos : (0 : ℚ) < (u : ℚ) := by exact_mod_cast (by omega : 0 < u)
        have hu_le : (u : ℚ) ≤ ((2 ^ (m + 1) : ℕ) : ℚ) := by exact_mod_cast hu.2
        exact one_div_le_one_div_of_le hu_pos hu_le
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, nsmul_eq_mul] at hsum
      have hcard : (Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1) : ℕ)).card = 2 ^ m := by
        rw [Nat.card_Icc]
        have hpos2 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by
          rw [pow_succ]
          ring
        omega
      rw [hcard] at hsum
      have heval : ((2 ^ m : ℕ) : ℚ) * ((1 : ℚ) / ((2 ^ (m + 1) : ℕ) : ℚ)) = 1 / 2 := by
        have hpos : ((2 ^ m : ℕ) : ℚ) ≠ 0 := by positivity
        have h2 : ((2 ^ (m + 1) : ℕ) : ℚ) = 2 * ((2 ^ m : ℕ) : ℚ) := by
          push_cast
          rw [pow_succ]
          ring
        rw [h2]
        field_simp [hpos]
      linarith
    have hcast : ((m + 1 : ℕ) : ℚ) / 2 = (m : ℚ) / 2 + 1 / 2 := by
      push_cast
      ring
    linarith

private theorem H_lame_bounds {k : ℕ} (hk : 1 ≤ k) :
    Nat.fib (L (H k 1)) ≤ (H k 1).den ∧ Nat.fib (L (H k 1 ^ 2)) ≤ (H k 1).den ^ 2 := by
  have hge1 : (1 : ℚ) ≤ H k 1 := H_ge_one hk
  have hnum0 : 0 ≤ (H k 1).num := Rat.num_nonneg.mpr (le_trans zero_le_one hge1)
  have hden_le : (H k 1).den ≤ (H k 1).num.natAbs := by
    have hmul : (1 : ℚ) * ((H k 1).den : ℚ) ≤ (H k 1) * ((H k 1).den : ℚ) :=
      mul_le_mul_of_nonneg_right hge1 (Nat.cast_nonneg _)
    rw [one_mul, Rat.mul_den_eq_num] at hmul
    have hcast : ((H k 1).num.natAbs : ℚ) = ((H k 1).num : ℚ) := by
      have hz : (((H k 1).num.natAbs : ℤ) : ℚ) = ((H k 1).num : ℚ) :=
        congrArg Int.cast (Int.natAbs_of_nonneg hnum0)
      simpa using hz
    rw [← hcast] at hmul
    exact_mod_cast hmul
  have hsq_le : (H k 1).den ^ 2 ≤ (H k 1).num.natAbs ^ 2 := Nat.pow_le_pow_left hden_le 2
  constructor
  · exact (lame_fib_bound (H k 1).den (H k 1).num.natAbs (H k 1).den_pos hden_le).1
  · rw [L_sq_eq]
    exact (lame_fib_bound ((H k 1).den ^ 2) ((H k 1).num.natAbs ^ 2)
      (pow_pos (H k 1).den_pos 2) hsq_le).1

/-! ### Part 4: Pure-Kernel Certifications of OEIS A336089 Terms -/

private lemma cf_length_step (p q : ℕ) (hq : 0 < q) :
    (cf p q).length = (cf q (p % q)).length + 1 := by
  rw [cf_pos p q hq, List.length_cons]

private theorem cert_k7 :
    1 ≤ 7 ∧ L (H 7 1) = 6 ∧ L (H 7 1 ^ 2) = 12 ∧ L (H 7 1 ^ 2) = 2 * L (H 7 1) := by
  have hH : H 7 1 = ((363 : ℕ) : ℚ) / ((140 : ℕ) : ℚ) := by
    unfold H
    norm_num [Finset.sum_Icc_succ_top]
  have hL1 : L (H 7 1) = 6 := by
    rw [hH, L_div_nat (by omega)]
    repeat (rw [cf_length_step _ _ (by omega)]; norm_num)
    rw [cf_zero_right]
    rfl
  have hL2 : L (H 7 1 ^ 2) = 12 := by
    have hsq : H 7 1 ^ 2 = ((131769 : ℕ) : ℚ) / ((19600 : ℕ) : ℚ) := by
      rw [hH]
      norm_num
    rw [hsq, L_div_nat (by omega)]
    repeat (rw [cf_length_step _ _ (by omega)]; norm_num)
    rw [cf_zero_right]
    rfl
  exact ⟨by omega, hL1, hL2, by omega⟩

private theorem cert_k10 :
    1 ≤ 10 ∧ L (H 10 1) = 8 ∧ L (H 10 1 ^ 2) = 16 ∧ L (H 10 1 ^ 2) = 2 * L (H 10 1) := by
  have hH : H 10 1 = ((7381 : ℕ) : ℚ) / ((2520 : ℕ) : ℚ) := by
    unfold H
    norm_num [Finset.sum_Icc_succ_top]
  have hL1 : L (H 10 1) = 8 := by
    rw [hH, L_div_nat (by omega)]
    repeat (rw [cf_length_step _ _ (by omega)]; norm_num)
    rw [cf_zero_right]
    rfl
  have hL2 : L (H 10 1 ^ 2) = 16 := by
    have hsq : H 10 1 ^ 2 = ((54479161 : ℕ) : ℚ) / ((6350400 : ℕ) : ℚ) := by
      rw [hH]
      norm_num
    rw [hsq, L_div_nat (by omega)]
    repeat (rw [cf_length_step _ _ (by omega)]; norm_num)
    rw [cf_zero_right]
    rfl
  exact ⟨by omega, hL1, hL2, by omega⟩

private theorem cert_k14 :
    1 ≤ 14 ∧ L (H 14 1) = 9 ∧ L (H 14 1 ^ 2) = 18 ∧ L (H 14 1 ^ 2) = 2 * L (H 14 1) := by
  have hH : H 14 1 = ((1171733 : ℕ) : ℚ) / ((360360 : ℕ) : ℚ) := by
    unfold H
    norm_num [Finset.sum_Icc_succ_top]
  have hL1 : L (H 14 1) = 9 := by
    rw [hH, L_div_nat (by omega)]
    repeat (rw [cf_length_step _ _ (by omega)]; norm_num)
    rw [cf_zero_right]
    rfl
  have hL2 : L (H 14 1 ^ 2) = 18 := by
    have hsq : H 14 1 ^ 2 = ((1372958223289 : ℕ) : ℚ) / ((129859329600 : ℕ) : ℚ) := by
      rw [hH]
      norm_num
    rw [hsq, L_div_nat (by omega)]
    repeat (rw [cf_length_step _ _ (by omega)]; norm_num)
    rw [cf_zero_right]
    rfl
  exact ⟨by omega, hL1, hL2, by omega⟩

/-! ### Part 5: Discrete Upward-Crossing Existence & Unit-Step Zero Capture -/

private lemma exists_upward_crossing {f : ℕ → ℤ} {a b : ℕ}
    (hab : a < b) (ha : f a ≤ 0) (hb : 0 ≤ f b) :
    ∃ k : ℕ, a ≤ k ∧ k < b ∧ f k ≤ 0 ∧ 0 ≤ f (k + 1) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, b = a + d + 1 := ⟨b - a - 1, by omega⟩
  induction d generalizing a with
  | zero =>
    refine ⟨a, le_rfl, by omega, ha, ?_⟩
    simpa [hd] using hb
  | succ d ih =>
    by_cases h1 : 0 ≤ f (a + 1)
    · exact ⟨a, le_rfl, by omega, ha, h1⟩
    · have ha1 : f (a + 1) ≤ 0 := by omega
      have hb' : b = (a + 1) + d + 1 := by omega
      obtain ⟨k, hka, hkb, hk0, hk1⟩ := ih (by omega) ha1 hb'
      exact ⟨k, by omega, hkb, hk0, hk1⟩

private theorem upward_crossings_infinite (h1 : H1) :
    Set.Infinite
      {k : ℕ | 1 ≤ k ∧ L (H k 1 ^ 2) ≤ 2 * L (H k 1) ∧
        2 * L (H (k + 1) 1) ≤ L (H (k + 1) 1 ^ 2)} := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨a, ⟨ha1, hale⟩, haN⟩ := Set.infinite_iff_exists_gt.mp h1.1 N
  obtain ⟨b, ⟨_, hbge⟩, hba⟩ := Set.infinite_iff_exists_gt.mp h1.2 a
  let Δ : ℕ → ℤ := fun k => (L (H k 1 ^ 2) : ℤ) - 2 * (L (H k 1) : ℤ)
  have hΔa : Δ a ≤ 0 := by
    dsimp [Δ]
    omega
  have hΔb : 0 ≤ Δ b := by
    dsimp [Δ]
    omega
  obtain ⟨k, hak, _, hk0, hk1⟩ := exists_upward_crossing hba hΔa hΔb
  refine ⟨k, ⟨by omega, ?_, ?_⟩, by omega⟩
  · dsimp [Δ] at hk0
    omega
  · dsimp [Δ] at hk1
    omega

private lemma unit_step_zero_capture {k : ℕ}
    (h0 : L (H k 1 ^ 2) ≤ 2 * L (H k 1))
    (h1 : 2 * L (H (k + 1) 1) ≤ L (H (k + 1) 1 ^ 2))
    (hstep :
      (L (H (k + 1) 1 ^ 2) : ℤ) - 2 * (L (H (k + 1) 1) : ℤ) ≤
        (L (H k 1 ^ 2) : ℤ) - 2 * (L (H k 1) : ℤ) + 1) :
    L (H k 1 ^ 2) = 2 * L (H k 1) ∨ L (H (k + 1) 1 ^ 2) = 2 * L (H (k + 1) 1) := by
  omega

end

theorem main : H1 → H2 → (
    Set.Infinite {k : ℕ | 1 ≤ k ∧ L (H k 1 ^ 2) = 2 * L (H k 1)}) := by
  intro h1 h2
  have hcross := h2 (upward_crossings_infinite h1)
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨k, ⟨hk1, hk0, hk1', hstep⟩, hkN⟩ := Set.infinite_iff_exists_gt.mp hcross N
  rcases unit_step_zero_capture hk0 hk1' hstep with heq | heq
  · exact ⟨k, ⟨hk1, heq⟩, hkN⟩
  · exact ⟨k + 1, ⟨by omega, heq⟩, by omega⟩

end OMA.R_oeis_a336089_R1
