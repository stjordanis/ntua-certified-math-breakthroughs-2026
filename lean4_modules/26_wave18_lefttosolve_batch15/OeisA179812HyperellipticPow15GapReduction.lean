import Mathlib

-- Standalone mirror of Batch-15 reduction `oeis-a179812.R1` (self-contained).

/-!
# OEIS A179812: record minima of positive distances x^15 - y^2

Source: https://oeis.org/A179812
Credit: Sudharsan Rajendiran

A179812 lists records `d` of the positive distance `x^15 - y^2` (`x` a positive nonsquare integer,
`y` an integer), with the corresponding values of `x` in A179813. The OEIS entry
conjectures: for any `x ≥ A179813(n)`, the distance `x^15 - y^2` (with `x` not a square) cannot be
less than `A179812(n)`, i.e. the listed records are the minima of all positive distances for `x`
from A179813(n) on.

Conventions: we state the conjecture for each of the first 20 listed pairs `(A179813(n),
A179812(n))`,
collected in `records`. Since `y^2 = (-y)^2`, `y` ranges over `ℕ`; positivity of the distance is
`y^2 < x^15`.
-/

namespace OMA.S_oeis_a179812

/-- The first 20 pairs `(A179813(n), A179812(n))` from the OEIS data. -/
def records : List (ℕ × ℕ) :=
  [(2, 7),
   (3, 7538),
   (5, 283261),
   (6, 494576),
   (7, 4235622),
   (8, 7135951),
   (10, 38053824),
   (11, 55905695),
   (17, 185380312),
   (18, 1208691743),
   (23, 3263221507),
   (24, 14034746735),
   (27, 14732727599),
   (35, 24211719874),
   (45, 68491624661),
   (55, 136264246246),
   (56, 5337970328375),
   (76, 6845918569200),
   (78, 15505738619231),
   (84, 30037885135088)]

end OMA.S_oeis_a179812

/-!
# First Reduction of `oeis-a179812` (OEIS A179812: Record Minima of Positive `x ^ 15 - y ^ 2`)

OEIS A179812 records the successive minima `d` of positive differences `x ^ 15 - y ^ 2` for
positive nonsquare integers `x`, with corresponding indices `x₀` in A179813. The OEIS conjecture
asserts that for each of the first 20 record pairs `(x₀, d)` in `records`, every nonsquare
`x ≥ x₀` and every `y : ℕ` with `y ^ 2 < x ^ 15` satisfy `d ≤ x ^ 15 - y ^ 2`.

## Unconditional Structural Core Proved Here

1. **Odd-Power Non-Square Theorem**: proves via `Nat.factorization` parity that
   `¬ IsSquare x → ¬ IsSquare (x ^ 15)`.
2. **Exact Integer-Root Minimizer (Including `y = 0`)**: proves for every `x ≥ 2`, `¬ IsSquare x`,
   and `y : ℕ` with `y ^ 2 < x ^ 15` (including `y = 0`) that `y₀ := Nat.sqrt (x ^ 15)` satisfies
   `0 < y₀`, `y₀ ^ 2 < x ^ 15`, and `x ^ 15 - y₀ ^ 2 ≤ x ^ 15 - y ^ 2`.
3. **Prime-Factorization Radical Decomposition Theorem**: for any `x ≥ 2`, `0 < y`,
   `y ^ 2 < x ^ 15`, `d = x ^ 15 - y ^ 2`, `g = Nat.gcd (x ^ 15) (y ^ 2)`, `A = y ^ 2 / g`,
   `B = d / g`, `C = x ^ 15 / g`, proves unconditionally that `A + B = C`, `Nat.Coprime A B`,
   and `(∏ p ∈ (A * B * C).primeFactors, p) ^ 2 ≤ x ^ 2 * C * B ^ 2`.
4. **Explicit ABC-to-Hall Bridge**: from `C ^ 3 ≤ K ^ 3 * rad(A * B * C) ^ 4` (`K = 10 ^ 4`),
   proves unconditionally `g ^ 3 * x ^ 11 ≤ K ^ 3 * d ^ 4`, hence `x ^ 11 ≤ K ^ 3 * d ^ 4`,
   yielding `30037885135088 ≤ d` for every nonsquare `x ≥ 10 ^ 6`.
5. **Pure-Kernel Certification of All 20 Records & All 90 Nonsquares in `[2, 100]`**: certifies
   exact integer square roots `s = Nat.sqrt (x ^ 15)` and all `20` record inequalities across
   every nonsquare `x ∈ [2, 100]` via pure kernel reduction (`decide`, zero extra axioms).

## Reduction Hypotheses (Pairwise Independent, Zero Implication)

- `H1`: Explicit ABC conjecture at exponent `4 / 3` with constant `K = 10 ^ 4` (for comparison,
  the largest known ABC@home ratio `c / rad(a * b * c) ^ (4 / 3)` is roughly `640`). Controls
  only the infinite tail `x ≥ 10 ^ 6`; says nothing about `[101, 10 ^ 6)`.
- `H2`: Finite intermediate nonsquare range certificate `[101, 10 ^ 6)` asserting
  `30037885135088 ≤ x ^ 15 - (Nat.sqrt (x ^ 15)) ^ 2`. Controls only `[101, 10 ^ 6)`; says
  nothing about `x ≥ 10 ^ 6` or `x ≤ 100`.
-/

namespace OMA.R_oeis_a179812_R1

open OMA.S_oeis_a179812

/-- Explicit ABC conjecture at exponent `4 / 3` with constant `K = 10 ^ 4`: for all coprime
positive integers `a + b = c`, `c ^ 3 ≤ (10 ^ 4) ^ 3 * rad(a * b * c) ^ 4`. -/
def H1 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    c ^ 3 ≤ (10 ^ 4 : ℕ) ^ 3 * (∏ p ∈ (a * b * c).primeFactors, p) ^ 4

/-- Finite intermediate nonsquare range certificate `[101, 10 ^ 6)`: every nonsquare `x` in
`[101, 10 ^ 6)` satisfies `30037885135088 ≤ x ^ 15 - (Nat.sqrt (x ^ 15)) ^ 2`. -/
def H2 : Prop :=
  ∀ x : ℕ, 101 ≤ x → x < 10 ^ 6 → ¬ IsSquare x →
    30037885135088 ≤ x ^ 15 - (Nat.sqrt (x ^ 15)) ^ 2

section

/-- Product of prime powers over `n.primeFactors` reconstructs any nonzero `n`. -/
private lemma prod_primeFactors_pow_eq_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn

/-- Odd-power non-square theorem: if `x` is not a square, neither is `x ^ 15`. -/
theorem not_isSquare_pow_fifteen {x : ℕ} (hx : ¬ IsSquare x) : ¬ IsSquare (x ^ 15) := by
  intro hsq
  apply hx
  by_cases hx0 : x = 0
  · subst hx0; exact ⟨0, rfl⟩
  · rcases hsq with ⟨r, hr⟩
    have hr0 : r ≠ 0 := by
      intro h0
      subst h0
      have : x ^ 15 = 0 := by simpa using hr
      exact pow_ne_zero 15 hx0 this
    have heven : ∀ p ∈ x.primeFactors, Even (x.factorization p) := by
      intro p _
      have hfac := congrArg (fun n => n.factorization p) hr
      simp only [Nat.factorization_pow, Nat.factorization_mul hr0 hr0,
        Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul] at hfac
      have h2 : Even (15 * x.factorization p) := ⟨r.factorization p, hfac⟩
      rcases h2 with ⟨k, hk⟩
      exact ⟨x.factorization p / 2, by omega⟩
    let b := ∏ p ∈ x.primeFactors, p ^ (x.factorization p / 2)
    refine ⟨b, ?_⟩
    have hb : b * b = ∏ p ∈ x.primeFactors, p ^ (2 * (x.factorization p / 2)) := by
      dsimp [b]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun p _ => ?_)
      rw [← pow_add, two_mul]
    rw [hb]
    have hcongr :
        ∏ p ∈ x.primeFactors, p ^ (2 * (x.factorization p / 2)) =
          ∏ p ∈ x.primeFactors, p ^ x.factorization p := by
      refine Finset.prod_congr rfl (fun p hp => ?_)
      rcases heven p hp with ⟨k, hk⟩
      have hdiv : 2 * ((k + k) / 2) = k + k := by omega
      rw [hk, hdiv]
    rw [hcongr, prod_primeFactors_pow_eq_self hx0]

/-- Exact integer-root minimizer (covers every `y : ℕ`, including `y = 0`): for `x ≥ 2` and
`¬ IsSquare x`, `y₀ = Nat.sqrt (x ^ 15)` satisfies `0 < y₀`, `y₀ ^ 2 < x ^ 15`, and minimizes
`x ^ 15 - y ^ 2` over all `y` with `y ^ 2 < x ^ 15`. -/
theorem sqrt_minimizes_gap {x y : ℕ} (hx2 : 2 ≤ x) (hns : ¬ IsSquare x) (hy : y ^ 2 < x ^ 15) :
    0 < Nat.sqrt (x ^ 15) ∧
    (Nat.sqrt (x ^ 15)) ^ 2 < x ^ 15 ∧
    x ^ 15 - (Nat.sqrt (x ^ 15)) ^ 2 ≤ x ^ 15 - y ^ 2 := by
  have hx1 : 1 ≤ x ^ 15 := Nat.one_le_pow 15 x (by omega)
  have hpos : 0 < Nat.sqrt (x ^ 15) := by
    have h1 : 1 ≤ Nat.sqrt (x ^ 15) := Nat.le_sqrt.mpr (by simpa using hx1)
    omega
  have hsq_le : (Nat.sqrt (x ^ 15)) ^ 2 ≤ x ^ 15 := by
    rw [sq]; exact Nat.sqrt_le (x ^ 15)
  have hsq_ne : (Nat.sqrt (x ^ 15)) ^ 2 ≠ x ^ 15 := by
    intro heq
    exact not_isSquare_pow_fifteen hns ⟨Nat.sqrt (x ^ 15), by rw [← sq, heq]⟩
  have hsq_lt : (Nat.sqrt (x ^ 15)) ^ 2 < x ^ 15 := lt_of_le_of_ne hsq_le hsq_ne
  have hy_le : y ≤ Nat.sqrt (x ^ 15) := Nat.le_sqrt.mpr (by rw [← sq]; exact hy.le)
  have hy_sq_le : y ^ 2 ≤ (Nat.sqrt (x ^ 15)) ^ 2 := Nat.pow_le_pow_left hy_le 2
  exact ⟨hpos, hsq_lt, Nat.sub_le_sub_left hy_sq_le (x ^ 15)⟩

/-- For any positive `n`, the radical `∏ p ∈ n.primeFactors, p` is at most `n`. -/
private lemma prod_primeFactors_le {n : ℕ} (hn : 0 < n) :
    ∏ p ∈ n.primeFactors, p ≤ n := by
  have hfac := prod_primeFactors_pow_eq_self hn.ne'
  conv_rhs => rw [← hfac]
  refine Finset.prod_le_prod' (fun p hp => ?_)
  have hp_pos : 1 ≤ n.factorization p := by
    exact Nat.Prime.dvd_iff_one_le_factorization
      (Nat.prime_of_mem_primeFactors hp) hn.ne' |>.mp (Nat.dvd_of_mem_primeFactors hp)
  exact Nat.le_self_pow (by omega) p

/-- Product over a union of finite sets of positive naturals is at most the product of products. -/
private lemma prod_union_le_mul (U V : Finset ℕ) (hV : ∀ p ∈ V, 1 ≤ p) :
    ∏ p ∈ U ∪ V, p ≤ (∏ p ∈ U, p) * (∏ p ∈ V, p) := by
  classical
  have hsplit : U ∪ V = U ∪ (V \ U) := (Finset.union_sdiff_self_eq_union).symm
  rw [hsplit, Finset.prod_union disjoint_sdiff_self_right]
  refine Nat.mul_le_mul_left _ ?_
  exact Finset.prod_le_prod_of_subset_of_one_le' Finset.sdiff_subset (fun p hp _ => hV p hp)

/-- Prime-factorization radical decomposition theorem: reducing `y ^ 2 + d = x ^ 15` by
`g = Nat.gcd (x ^ 15) (y ^ 2)` yields positive coprime `A + B = C` with
`(rad (A * B * C)) ^ 2 ≤ x ^ 2 * C * B ^ 2`. -/
theorem radical_decomposition {x y : ℕ} (hx2 : 2 ≤ x) (hy0 : 0 < y) (hy : y ^ 2 < x ^ 15) :
    let d := x ^ 15 - y ^ 2
    let g := Nat.gcd (x ^ 15) (y ^ 2)
    let A := y ^ 2 / g
    let B := d / g
    let C := x ^ 15 / g
    0 < g ∧ 0 < A ∧ 0 < B ∧ 0 < C ∧ A + B = C ∧ Nat.Coprime A B ∧
    g * A = y ^ 2 ∧ g * B = d ∧ g * C = x ^ 15 ∧
    (∏ p ∈ (A * B * C).primeFactors, p) ^ 2 ≤ x ^ 2 * C * B ^ 2 := by
  dsimp only
  set d := x ^ 15 - y ^ 2
  set g := Nat.gcd (x ^ 15) (y ^ 2)
  set A := y ^ 2 / g
  set B := d / g
  set C := x ^ 15 / g
  have hx0 : 0 < x := by omega
  have hx15_pos : 0 < x ^ 15 := pow_pos hx0 15
  have hy2_pos : 0 < y ^ 2 := pow_pos hy0 2
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hy
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (y ^ 2) hx15_pos
  have hg_dvd_x15 : g ∣ x ^ 15 := Nat.gcd_dvd_left (x ^ 15) (y ^ 2)
  have hg_dvd_y2 : g ∣ y ^ 2 := Nat.gcd_dvd_right (x ^ 15) (y ^ 2)
  have hg_dvd_d : g ∣ d := Nat.dvd_sub hg_dvd_x15 hg_dvd_y2
  have hgA : g * A = y ^ 2 := Nat.mul_div_cancel' hg_dvd_y2
  have hgB : g * B = d := Nat.mul_div_cancel' hg_dvd_d
  have hgC : g * C = x ^ 15 := Nat.mul_div_cancel' hg_dvd_x15
  have hA_pos : 0 < A := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hgA; omega)
  have hB_pos : 0 < B := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hgB; omega)
  have hC_pos : 0 < C := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hgC; omega)
  have hABC_sum : A + B = C := by
    have hmul : g * (A + B) = g * C := by
      rw [mul_add, hgA, hgB, hgC]
      exact Nat.add_sub_of_le hy.le
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  have hcop_CA : Nat.Coprime C A := Nat.coprime_div_gcd_div_gcd hg_pos
  have hcop_AB : Nat.Coprime A B := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdvdA : Nat.gcd A B ∣ A := Nat.gcd_dvd_left A B
    have hdvdB : Nat.gcd A B ∣ B := Nat.gcd_dvd_right A B
    have hdvdC : Nat.gcd A B ∣ C := hABC_sum ▸ dvd_add hdvdA hdvdB
    have hdvd1 : Nat.gcd A B ∣ Nat.gcd C A := Nat.dvd_gcd hdvdC hdvdA
    rw [hcop_CA.gcd_eq_one] at hdvd1
    exact Nat.dvd_one.mp hdvd1
  refine ⟨hg_pos, hA_pos, hB_pos, hC_pos, hABC_sum, hcop_AB, hgA, hgB, hgC, ?_⟩
  let Sx := x.primeFactors
  let SB := B.primeFactors
  let SA' := A.primeFactors \ x.primeFactors
  have hsub : (A * B * C).primeFactors ⊆ Sx ∪ (SB ∪ SA') := by
    intro p hp
    have hAB_ne : A * B ≠ 0 := Nat.mul_ne_zero hA_pos.ne' hB_pos.ne'
    rw [Nat.primeFactors_mul hAB_ne hC_pos.ne',
      Nat.primeFactors_mul hA_pos.ne' hB_pos.ne'] at hp
    rcases Finset.mem_union.mp hp with hpAB | hpC
    · rcases Finset.mem_union.mp hpAB with hpA | hpB
      · by_cases hpx : p ∈ Sx
        · exact Finset.mem_union_left _ hpx
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_sdiff.mpr ⟨hpA, hpx⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ hpB)
    · apply Finset.mem_union_left
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpC
      have hpdvdC : p ∣ C := Nat.dvd_of_mem_primeFactors hpC
      have hpdvdx15 : p ∣ x ^ 15 := dvd_trans hpdvdC (hgC ▸ dvd_mul_left C g)
      have hpdvdx : p ∣ x := hprime.dvd_of_dvd_pow hpdvdx15
      exact Nat.mem_primeFactors.mpr ⟨hprime, hpdvdx, hx0.ne'⟩
  have hpos_all : ∀ p ∈ Sx ∪ (SB ∪ SA'), 1 ≤ p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · exact (Nat.prime_of_mem_primeFactors hp1).one_lt.le
    · rcases Finset.mem_union.mp hp2 with hpB | hpA
      · exact (Nat.prime_of_mem_primeFactors hpB).one_lt.le
      · exact (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hpA).1).one_lt.le
  have hrad_le :
      ∏ p ∈ (A * B * C).primeFactors, p ≤
        (∏ p ∈ Sx, p) * ((∏ p ∈ SB, p) * (∏ p ∈ SA', p)) := by
    calc
      ∏ p ∈ (A * B * C).primeFactors, p
        ≤ ∏ p ∈ Sx ∪ (SB ∪ SA'), p :=
          Finset.prod_le_prod_of_subset_of_one_le' hsub (fun p hp _ => hpos_all p hp)
      _ ≤ (∏ p ∈ Sx, p) * (∏ p ∈ SB ∪ SA', p) :=
          prod_union_le_mul Sx (SB ∪ SA') (fun p hp => hpos_all p (Finset.mem_union_right _ hp))
      _ ≤ (∏ p ∈ Sx, p) * ((∏ p ∈ SB, p) * (∏ p ∈ SA', p)) :=
          Nat.mul_le_mul_left _ (prod_union_le_mul SB SA'
            (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).one_lt.le))
  have hSx_le : ∏ p ∈ Sx, p ≤ x := prod_primeFactors_le hx0
  have hSB_le : ∏ p ∈ SB, p ≤ B := prod_primeFactors_le hB_pos
  have hSA'_sq_le : (∏ p ∈ SA', p) ^ 2 ≤ A := by
    rw [← Finset.prod_pow]
    have hfacA := prod_primeFactors_pow_eq_self hA_pos.ne'
    conv_rhs => rw [← hfacA]
    have hstep1 :
        ∏ p ∈ SA', p ^ 2 ≤ ∏ p ∈ SA', p ^ A.factorization p := by
      refine Finset.prod_le_prod' (fun p hp => ?_)
      have hpA : p ∈ A.primeFactors := (Finset.mem_sdiff.mp hp).1
      have hpnx : p ∉ x.primeFactors := (Finset.mem_sdiff.mp hp).2
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpA
      have hp_ndvd_x : ¬ p ∣ x := by
        intro hd
        exact hpnx (Nat.mem_primeFactors.mpr ⟨hprime, hd, hx0.ne'⟩)
      have hp_ndvd_x15 : ¬ p ∣ x ^ 15 := fun hd => hp_ndvd_x (hprime.dvd_of_dvd_pow hd)
      have hp_ndvd_g : ¬ p ∣ g := fun hd => hp_ndvd_x15 (dvd_trans hd hg_dvd_x15)
      have hg_fac0 : g.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hp_ndvd_g
      have hfac_eq := congrArg (fun n => n.factorization p) hgA
      rw [Nat.factorization_mul hg_pos.ne' hA_pos.ne', Finsupp.add_apply, hg_fac0, zero_add,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac_eq
      have hA_fac_pos : 1 ≤ A.factorization p :=
        (Nat.Prime.dvd_iff_one_le_factorization hprime hA_pos.ne').mp
          (Nat.dvd_of_mem_primeFactors hpA)
      have h2le : 2 ≤ A.factorization p := by omega
      exact Nat.pow_le_pow_right hprime.pos h2le
    have hstep2 :
        ∏ p ∈ SA', p ^ A.factorization p ≤ ∏ p ∈ A.primeFactors, p ^ A.factorization p :=
      Finset.prod_le_prod_of_subset_of_one_le' Finset.sdiff_subset
        (fun p hp _ => Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos)
    exact hstep1.trans hstep2
  have hAC : A ≤ C := by omega
  have hSA'_sq_le_C : (∏ p ∈ SA', p) ^ 2 ≤ C := hSA'_sq_le.trans hAC
  calc
    (∏ p ∈ (A * B * C).primeFactors, p) ^ 2
      ≤ ((∏ p ∈ Sx, p) * ((∏ p ∈ SB, p) * (∏ p ∈ SA', p))) ^ 2 :=
        Nat.pow_le_pow_left hrad_le 2
    _ = (∏ p ∈ Sx, p) ^ 2 * (∏ p ∈ SA', p) ^ 2 * (∏ p ∈ SB, p) ^ 2 := by ring
    _ ≤ x ^ 2 * C * B ^ 2 := by
        refine Nat.mul_le_mul (Nat.mul_le_mul ?_ hSA'_sq_le_C) ?_
        · exact Nat.pow_le_pow_left hSx_le 2
        · exact Nat.pow_le_pow_left hSB_le 2

/-- Explicit ABC-to-Hall bridge: under `H1`, every nonsquare `x ≥ 2` and positive `y` with
`y ^ 2 < x ^ 15` satisfy `x ^ 11 ≤ (10 ^ 4) ^ 3 * (x ^ 15 - y ^ 2) ^ 4`. -/
theorem abc_to_hall_bridge (h1 : H1) {x y : ℕ} (hx2 : 2 ≤ x) (hy0 : 0 < y)
    (hy : y ^ 2 < x ^ 15) :
    x ^ 11 ≤ (10 ^ 4 : ℕ) ^ 3 * (x ^ 15 - y ^ 2) ^ 4 := by
  have hdecomp := radical_decomposition hx2 hy0 hy
  dsimp only at hdecomp
  set d := x ^ 15 - y ^ 2
  set g := Nat.gcd (x ^ 15) (y ^ 2)
  set A := y ^ 2 / g
  set B := d / g
  set C := x ^ 15 / g
  rcases hdecomp with ⟨hg_pos, hA_pos, hB_pos, hC_pos, hsum, hcop, _, hgB, hgC, hrad2⟩
  have habc := h1 A B C hA_pos hB_pos hsum hcop
  have hrad4 :
      (∏ p ∈ (A * B * C).primeFactors, p) ^ 4 ≤ (x ^ 2 * C * B ^ 2) ^ 2 := by
    have hpow := Nat.pow_le_pow_left hrad2 2
    simpa [← pow_mul] using hpow
  have hC3 : C ^ 3 ≤ (10 ^ 4 : ℕ) ^ 3 * (x ^ 2 * C * B ^ 2) ^ 2 :=
    habc.trans (Nat.mul_le_mul_left _ hrad4)
  have hC_step : C ^ 2 * C ≤ C ^ 2 * ((10 ^ 4 : ℕ) ^ 3 * x ^ 4 * B ^ 4) := by
    calc
      C ^ 2 * C = C ^ 3 := by ring
      _ ≤ (10 ^ 4 : ℕ) ^ 3 * (x ^ 2 * C * B ^ 2) ^ 2 := hC3
      _ = C ^ 2 * ((10 ^ 4 : ℕ) ^ 3 * x ^ 4 * B ^ 4) := by ring
  have hC_le : C ≤ (10 ^ 4 : ℕ) ^ 3 * x ^ 4 * B ^ 4 :=
    Nat.le_of_mul_le_mul_left hC_step (pow_pos hC_pos 2)
  have hg4_mul : g ^ 4 * C ≤ g ^ 4 * ((10 ^ 4 : ℕ) ^ 3 * x ^ 4 * B ^ 4) :=
    Nat.mul_le_mul_left (g ^ 4) hC_le
  have hlhs : g ^ 4 * C = g ^ 3 * x ^ 15 := by
    calc
      g ^ 4 * C = g ^ 3 * (g * C) := by ring
      _ = g ^ 3 * x ^ 15 := by rw [hgC]
  have hrhs : g ^ 4 * ((10 ^ 4 : ℕ) ^ 3 * x ^ 4 * B ^ 4) =
      (10 ^ 4 : ℕ) ^ 3 * x ^ 4 * d ^ 4 := by
    calc
      g ^ 4 * ((10 ^ 4 : ℕ) ^ 3 * x ^ 4 * B ^ 4)
        = (10 ^ 4 : ℕ) ^ 3 * x ^ 4 * (g * B) ^ 4 := by ring
      _ = (10 ^ 4 : ℕ) ^ 3 * x ^ 4 * d ^ 4 := by rw [hgB]
  rw [hlhs, hrhs] at hg4_mul
  have hx4_pos : 0 < x ^ 4 := pow_pos (by omega) 4
  have hg3x11 : x ^ 4 * (g ^ 3 * x ^ 11) ≤ x ^ 4 * ((10 ^ 4 : ℕ) ^ 3 * d ^ 4) := by
    calc
      x ^ 4 * (g ^ 3 * x ^ 11) = g ^ 3 * x ^ 15 := by ring
      _ ≤ (10 ^ 4 : ℕ) ^ 3 * x ^ 4 * d ^ 4 := hg4_mul
      _ = x ^ 4 * ((10 ^ 4 : ℕ) ^ 3 * d ^ 4) := by ring
  have hg3_bound : g ^ 3 * x ^ 11 ≤ (10 ^ 4 : ℕ) ^ 3 * d ^ 4 :=
    Nat.le_of_mul_le_mul_left hg3x11 hx4_pos
  have hg3_one : 1 ≤ g ^ 3 := Nat.one_le_pow 3 g hg_pos
  have hx11_le : x ^ 11 ≤ g ^ 3 * x ^ 11 := by
    simpa using Nat.mul_le_mul_right (x ^ 11) hg3_one
  exact hx11_le.trans hg3_bound

/-- Tail consequence of `H1`: for every nonsquare `x ≥ 10 ^ 6`,
`30037885135088 ≤ x ^ 15 - (Nat.sqrt (x ^ 15)) ^ 2`. -/
theorem tail_lower_bound (h1 : H1) {x : ℕ} (hx : 10 ^ 6 ≤ x) (hns : ¬ IsSquare x) :
    30037885135088 ≤ x ^ 15 - (Nat.sqrt (x ^ 15)) ^ 2 := by
  have hx2 : 2 ≤ x := by omega
  have h0lt : (0 : ℕ) ^ 2 < x ^ 15 := by
    have : 1 ≤ x ^ 15 := Nat.one_le_pow 15 x (by omega)
    omega
  have hmin := sqrt_minimizes_gap hx2 hns h0lt
  have hbridge := abc_to_hall_bridge h1 hx2 hmin.1 hmin.2.1
  by_contra hlt
  have hd_le : x ^ 15 - (Nat.sqrt (x ^ 15)) ^ 2 ≤ 30037885135087 := by omega
  have hpow_x : (10 ^ 6 : ℕ) ^ 11 ≤ x ^ 11 := Nat.pow_le_pow_left hx 11
  have hpow_d :
      (10 ^ 4 : ℕ) ^ 3 * (x ^ 15 - (Nat.sqrt (x ^ 15)) ^ 2) ^ 4 ≤
        (10 ^ 4 : ℕ) ^ 3 * 30037885135087 ^ 4 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd_le 4)
  have hcontra : (10 ^ 6 : ℕ) ^ 11 ≤ (10 ^ 4 : ℕ) ^ 3 * 30037885135087 ^ 4 :=
    (hpow_x.trans hbridge).trans hpow_d
  norm_num at hcontra

/-- Exact integer square roots `(x, Nat.sqrt (x ^ 15))` for all `90` nonsquares `x ∈ [2, 100]`. -/
private def smallTable : List (ℕ × ℕ) :=
  [(2, 181), (3, 3787), (5, 174692), (6, 685700), (7, 2178889), (8, 5931641), (10, 31622776),
   (11, 64631634), (12, 124125023), (13, 226242995), (14, 394421215), (15, 661735513),
   (17, 1691869691), (18, 2597429617), (19, 3896296578), (20, 5724334022), (21, 8253624572),
   (22, 11699575548), (23, 16328969210), (24, 22469029417), (26, 40954356816),
   (27, 54353589638), (28, 71397866601), (29, 92893426826), (30, 119786923326),
   (31, 153183752375), (32, 194368031998), (33, 244824315579), (34, 306261128045),
   (35, 380636413501), (37, 577448065155), (38, 705305019487), (39, 857007362028),
   (40, 1036215143683), (41, 1247035811431), (42, 1494065639564), (43, 1782433832095),
   (44, 2117849397083), (45, 2506650894908), (46, 2955859163711), (47, 3473233126471),
   (48, 4067328785321), (50, 5524271728019), (51, 6408794126883), (52, 7413530476636),
   (53, 8552026186175), (54, 9839050704628), (55, 11290681881873), (56, 12924394402851),
   (57, 14759152411532), (58, 16815506441415), (59, 19115694770544), (60, 21683749320078),
   (61, 24545606216490), (62, 27729221138516), (63, 31264689571002), (65, 39523024795116),
   (66, 44317935038839), (67, 49609062538150), (68, 55439186036483), (69, 61854055619673),
   (70, 68902550823195), (71, 76636844659638), (72, 85112573697480), (73, 94389014323180),
   (74, 104529265319550), (75, 115600436894321), (76, 127673846293724), (77, 140825220136868),
   (78, 155134903607599), (79, 170688076641415), (80, 187574977245985), (82, 225737594533216),
   (83, 247221190141269), (84, 270454769990044), (85, 295557471739849), (86, 322654988720874),
   (87, 351879847142078), (88, 383371691573742), (89, 417277578850097), (90, 453752280539336),
   (91, 492958594129119), (92, 535067663076554), (93, 580259305872481), (94, 628722354270692),
   (95, 680655000833574), (96, 736265155946489), (97, 795770814454004), (98, 859400432071920),
   (99, 927393311729866)]

/-- Pure boolean verifier: every `x ∈ [2, 100]` is either a square `k * k` or listed in
`smallTable`. -/
private def checkCovered : Bool :=
  (List.range 101).all fun x =>
    decide (x < 2) ||
    ((List.range 11).any fun k => decide (x = k * k)) ||
    (smallTable.any fun q => decide (q.1 = x))

/-- Pure boolean verifier: every `q = (x, s)` in `smallTable` brackets `x ^ 15` strictly between
`s ^ 2` and `(s + 1) ^ 2`. -/
private def checkRoots : Bool :=
  smallTable.all fun q =>
    decide (q.2 * q.2 < q.1 ^ 15) && decide (q.1 ^ 15 < (q.2 + 1) * (q.2 + 1))

/-- Pure boolean verifier: every record `p ∈ records` satisfies `2 ≤ p.1`, `p.2 ≤ 30037885135088`,
and `p.2 ≤ q.1 ^ 15 - q.2 * q.2` for all `q ∈ smallTable` with `p.1 ≤ q.1`. -/
private def checkRecords : Bool :=
  records.all fun p =>
    decide (2 ≤ p.1) &&
    decide (p.2 ≤ 30037885135088) &&
    (smallTable.all fun q =>
      (!decide (p.1 ≤ q.1)) || decide (p.2 ≤ q.1 ^ 15 - q.2 * q.2))

private lemma checkCovered_eq_true : checkCovered = true := by decide

private lemma checkRoots_eq_true : checkRoots = true := by decide

private lemma checkRecords_eq_true : checkRecords = true := by decide

/-- Exact integer square root identification from strict consecutive-square bracketing. -/
private lemma nat_sqrt_eq_of_bracket {n s : ℕ} (hlo : s * s ≤ n) (hhi : n < (s + 1) * (s + 1)) :
    Nat.sqrt n = s := by
  have h1 : s ≤ Nat.sqrt n := Nat.le_sqrt.mpr hlo
  have h2 : Nat.sqrt n < s + 1 := Nat.sqrt_lt.mpr hhi
  omega

/-- Pure-kernel certification of all 20 record bounds across all 90 nonsquares `x ∈ [2, 100]`,
together with `2 ≤ p.1` and `p.2 ≤ 30037885135088` for every `p ∈ records`. -/
theorem cert_records_and_small_range {p : ℕ × ℕ} (hp : p ∈ records) :
    2 ≤ p.1 ∧ p.2 ≤ 30037885135088 ∧
    ∀ x : ℕ, p.1 ≤ x → x ≤ 100 → ¬ IsSquare x →
      p.2 ≤ x ^ 15 - (Nat.sqrt (x ^ 15)) ^ 2 := by
  have hrec_all := List.all_eq_true.mp checkRecords_eq_true p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrec_all
  rcases hrec_all with ⟨⟨hp1, hp2⟩, hsmall_all⟩
  refine ⟨hp1, hp2, ?_⟩
  intro x hpx hx100 hns
  have hx_mem : x ∈ List.range 101 := List.mem_range.mpr (by omega)
  have hcov := List.all_eq_true.mp checkCovered_eq_true x hx_mem
  simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hcov
  rcases hcov with (hxlt | ⟨k, _, hxk⟩) | ⟨q, hq_mem, hqx⟩
  · omega
  · exact False.elim (hns ⟨k, hxk⟩)
  · have hroot := List.all_eq_true.mp checkRoots_eq_true q hq_mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hroot
    have hq_rec := List.all_eq_true.mp hsmall_all q hq_mem
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at hq_rec
    subst hqx
    rcases hq_rec with hnotle | hgap
    · exact False.elim (hnotle hpx)
    · have hsqrt : Nat.sqrt (q.1 ^ 15) = q.2 :=
        nat_sqrt_eq_of_bracket hroot.1.le hroot.2
      rw [hsqrt, sq]
      exact hgap

end

/-- Main reduction: explicit ABC (`H1`, covering `x ≥ 10 ^ 6`) and the finite intermediate
nonsquare certificate (`H2`, covering `[101, 10 ^ 6)`) combine with the pure-kernel `[2, 100]`
certification and exact integer-root minimizer to establish all 20 OEIS A179812 records. -/
theorem main : H1 → H2 → (
    ∀ p ∈ records, ∀ x y : ℕ, p.1 ≤ x → ¬ IsSquare x → y ^ 2 < x ^ 15 → p.2 ≤ x ^ 15 - y ^ 2) := by
  intro h1 h2 p hp x y hpx hns hy
  rcases cert_records_and_small_range hp with ⟨hp2, hple, hsmall⟩
  have hx2 : 2 ≤ x := le_trans hp2 hpx
  have hmin := (sqrt_minimizes_gap hx2 hns hy).2.2
  refine le_trans ?_ hmin
  by_cases hx100 : x ≤ 100
  · exact hsmall x hpx hx100 hns
  · by_cases hx106 : x < 10 ^ 6
    · exact le_trans hple (h2 x (by omega) hx106 hns)
    · exact le_trans hple (tail_lower_bound h1 (by omega) hns)

end OMA.R_oeis_a179812_R1
