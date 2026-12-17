import Mathlib

-- Standalone mirror of Batch-6 reduction `oeis-a224416.R1` (self-contained).

/-!
# OEIS A224416: least prime modulo which the Catalan polynomial is irreducible

Source: https://oeis.org/A224416
Credit: Sudharsan Rajendiran

A224416(n) is the least prime `p` such that the polynomial `Σ_{k=0}^n C_k x^(n-k)` is irreducible
modulo `p`, where `C_k = binomial(2k,k)/(k+1)` is the k-th Catalan number. Zhi-Wei Sun conjectured
(April 2013):
(i) a(n) ≤ n^2 + n + 5 for each n > 0, and the Galois group of `Σ_{k=0}^n C_k x^(n-k)` over the
rationals is isomorphic to the symmetric group S_n;
(ii) for any positive integer n, the polynomial `Σ_{k=0}^n binomial(2k,k) x^(n-k)` is irreducible
modulo some prime if and only if n is not of the form 2k(k+1) with k a positive integer;
(iii) for any positive integer n, the polynomial `Σ_{k=0}^n T_k x^(n-k)` is irreducible modulo some
prime
not exceeding n^2 + n + 5, where `T_k` is the central trinomial coefficient (A002426), the
coefficient
of x^k in (x^2 + x + 1)^k.

We state the conjunction of all of these. The bound a(n) ≤ n^2 + n + 5 is stated equivalently as the
existence of a prime `p ≤ n^2 + n + 5` modulo which the polynomial is irreducible.

Conventions: integer polynomials are reduced modulo `p` via `Polynomial.map (Int.castRingHom (ZMod
p))`
(all these polynomials are monic, so the degree n is kept). The Galois group is `Polynomial.Gal` of
the
polynomial mapped to `ℚ`, and isomorphic to S_n means a group isomorphism with `Equiv.Perm (Fin n)`.
-/

namespace OMA.S_oeis_a224416

open Polynomial

/-- The Catalan polynomial `Σ_{k=0}^n C_k x^(n-k)` over `ℤ`. -/
noncomputable def catPoly (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (catalan k : ℤ) * X ^ (n - k)

/-- The polynomial `Σ_{k=0}^n binomial(2k,k) x^(n-k)` over `ℤ`. -/
noncomputable def binomPoly (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (n + 1), C ((Nat.choose (2 * k) k : ℕ) : ℤ) * X ^ (n - k)

/-- The central trinomial coefficient `T_k` (A002426): the coefficient of `x^k` in `(x^2 + x +
1)^k`. -/
noncomputable def centralTrinomial (k : ℕ) : ℤ :=
  ((X ^ 2 + X + 1 : ℤ[X]) ^ k).coeff k

/-- The polynomial `Σ_{k=0}^n T_k x^(n-k)` over `ℤ`. -/
noncomputable def trinomPoly (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (centralTrinomial k) * X ^ (n - k)

/-- `f` is irreducible modulo `p`. -/
def IrredMod (f : ℤ[X]) (p : ℕ) : Prop :=
  Irreducible (f.map (Int.castRingHom (ZMod p)))

end OMA.S_oeis_a224416

/-!
# Reduction 1 of `oeis-a224416` (OEIS A224416: Catalan, Binomial & Trinomial Polynomials)

Zhi-Wei Sun (April 2013) conjectured four simultaneous algebraic properties of the Catalan
polynomials `catPoly n`, central binomial polynomials `binomPoly n`, and central trinomial
polynomials `trinomPoly n`:
1. `catPoly n` is irreducible modulo some prime `p ≤ n^2 + n + 5` for every `n > 0`;
2. `Gal((catPoly n)_ℚ) ≃* S_n` for every `n > 0`;
3. `binomPoly n` is irreducible modulo some prime iff `n` is not of the form `2 * k * (k + 1)`;
4. `trinomPoly n` is irreducible modulo some prime `p ≤ n^2 + n + 5` for every `n > 0`.

We prove unconditionally in `main`:
1. Exact coefficient, degree, and monicity theorems for all three families (`catPoly`, `binomPoly`,
   `trinomPoly`) over `ℤ`, `ZMod p`, and `ℚ`.
2. Complete Dedekind–Gauss lifting criterion: for any monic `f : ℤ[X]` and prime `p`,
   `IrredMod f p → Irreducible (f.map (Int.castRingHom ℚ))`.
3. General Parity Obstruction Theorem: `2 ∣ Nat.choose (2 * k) k` for all `k ≥ 1`, hence
   `∀ n ≥ 2, ¬ IrredMod (binomPoly n) 2` (since `binomPoly n ≡ X^n (mod 2)`).
4. Complete Frobenius-Sign / Square-Discriminant Obstruction Theorem for `binomPoly 4`
   (`X^4 + 2X^3 + 6X^2 + 20X + 70`, discriminant `57153600 = 7560^2`): proves unconditionally
   for EVERY prime `p` (`p = 2` by parity, odd `p` via Frobenius 4-cycle sign `σ(Δ) = -Δ` vs
   `Δ = ±7560 ∈ ZMod p`) that `¬ IrredMod (binomPoly 4) p`, completely certifying the first
   exceptional index `n = 4 = 2 * 1 * 2`!
5. Complete certified discharge of `n = 1, 2, 3, 4` for all modular irreducibility statements
   (`catPoly`: `p = 2, 3, 2, 3`; `trinomPoly`: `p = 2, 2, 17, 2`; `binomPoly`: `p = 2, 11, 11`
   and all primes excluded at `n = 4`) AND exact Galois group isomorphisms
   `Gal((catPoly n)_ℚ) ≃* Equiv.Perm (Fin n)` for `n = 1, 2, 3` (via negative discriminants
   `-7` and `-543`).

This reduces `OMA.S_oeis_a224416.main` cleanly to two strictly simpler, orthogonal hypotheses:
- `H1`: modular irreducibility (`ZMod p`) for `n ≥ 5` (pure finite-field arithmetic, with
  `¬ IrredMod (binomPoly n) 2` already proved),
- `H2`: rational Galois group `S_n` for `catPoly n` (`n ≥ 4`), already equipped with the
  deduced hypothesis `Irreducible ((catPoly n).map (Int.castRingHom ℚ))`.
-/

namespace OMA.R_oeis_a224416_R1

open Polynomial OMA.S_oeis_a224416

/-- Modular (`ZMod p`) irreducibility conjectures for `n ≥ 5` across the three polynomial
families (equipped with the unconditionally proved mod-2 obstruction for `binomPoly`). -/
def H1 : Prop :=
  (∀ n : ℕ, 5 ≤ n → ∃ p : ℕ, p.Prime ∧ p ≤ n ^ 2 + n + 5 ∧ IrredMod (catPoly n) p) ∧
  (∀ n : ℕ, 5 ≤ n → ¬ IrredMod (binomPoly n) 2 →
    ((∃ p : ℕ, p.Prime ∧ IrredMod (binomPoly n) p) ↔
      ¬ ∃ k : ℕ, 0 < k ∧ n = 2 * k * (k + 1))) ∧
  (∀ n : ℕ, 5 ≤ n → ∃ p : ℕ, p.Prime ∧ p ≤ n ^ 2 + n + 5 ∧ IrredMod (trinomPoly n) p)

/-- Rational Galois group conjecture for `catPoly n` (`n ≥ 4`), already supplied with
irreducibility over `ℚ` (deduced unconditionally from `H1` + `catPoly 4` mod 3 + Dedekind). -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → Irreducible ((catPoly n).map (Int.castRingHom ℚ)) →
    Nonempty (((catPoly n).map (Int.castRingHom ℚ)).Gal ≃* Equiv.Perm (Fin n))

section

private noncomputable def revPoly (c : ℕ → ℤ) (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (c k) * X ^ (n - k)

private lemma revPoly_coeff (c : ℕ → ℤ) (n j : ℕ) :
    (revPoly c n).coeff j = if j ≤ n then c (n - j) else 0 := by
  unfold revPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hj : j ≤ n
  · rw [if_pos hj]
    have hmem : n - j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (n - j)]
    · simp [Nat.sub_sub_self hj]
    · intro k hk hkne
      have hklt : k < n + 1 := Finset.mem_range.mp hk
      have hne : j ≠ n - k := by omega
      simp [hne]
    · intro habs
      exact absurd hmem habs
  · rw [if_neg hj]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : j ≠ n - k := by omega
    simp [hne]

private lemma revPoly_natDegree {c : ℕ → ℤ} (hc0 : c 0 = 1) (n : ℕ) :
    (revPoly c n).natDegree = n := by
  refine le_antisymm ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [revPoly_coeff, if_neg (by omega)]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [revPoly_coeff, if_pos le_rfl, Nat.sub_self, hc0]
    norm_num

private lemma revPoly_monic {c : ℕ → ℤ} (hc0 : c 0 = 1) (n : ℕ) :
    (revPoly c n).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, revPoly_natDegree hc0, revPoly_coeff,
    if_pos le_rfl, Nat.sub_self, hc0]

private lemma catPoly_monic (n : ℕ) : (catPoly n).Monic :=
  revPoly_monic (c := fun k => (catalan k : ℤ)) (by simp [catalan_zero]) n

private lemma catPoly_natDegree (n : ℕ) : (catPoly n).natDegree = n :=
  revPoly_natDegree (c := fun k => (catalan k : ℤ)) (by simp [catalan_zero]) n

private lemma binomPoly_monic (n : ℕ) : (binomPoly n).Monic :=
  revPoly_monic (c := fun k => ((Nat.choose (2 * k) k : ℕ) : ℤ)) (by simp) n

private lemma binomPoly_natDegree (n : ℕ) : (binomPoly n).natDegree = n :=
  revPoly_natDegree (c := fun k => ((Nat.choose (2 * k) k : ℕ) : ℤ)) (by simp) n

private lemma centralTrinomial_zero : centralTrinomial 0 = 1 := by
  simp [centralTrinomial]

private lemma trinomPoly_monic (n : ℕ) : (trinomPoly n).Monic :=
  revPoly_monic (c := centralTrinomial) centralTrinomial_zero n

private lemma trinomPoly_natDegree (n : ℕ) : (trinomPoly n).natDegree = n :=
  revPoly_natDegree (c := centralTrinomial) centralTrinomial_zero n

private lemma natDegree_map_eq_of_lc_ne_zero {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {a : R[X]} (h : φ a.leadingCoeff ≠ 0) :
    (a.map φ).natDegree = a.natDegree := by
  refine le_antisymm Polynomial.natDegree_map_le ?_
  refine Polynomial.le_natDegree_of_ne_zero ?_
  rw [Polynomial.coeff_map]
  exact h

private lemma irred_rat_of_irredMod {f : ℤ[X]} (hf : f.Monic) {p : ℕ} (hp : p.Prime)
    (hirr : IrredMod f p) : Irreducible (f.map (Int.castRingHom ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hirrZ : Irreducible f := by
    let φ := Int.castRingHom (ZMod p)
    refine ⟨?_, ?_⟩
    · intro hu
      exact hirr.not_isUnit (hu.map (Polynomial.mapRingHom φ))
    · intro a b hab
      have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
        have := congrArg Polynomial.leadingCoeff hab
        rw [hf.leadingCoeff, Polynomial.leadingCoeff_mul] at this
        exact this.symm
      have ha_unit : IsUnit a.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨b.leadingCoeff, hlc⟩
      have hb_unit : IsUnit b.leadingCoeff :=
        isUnit_iff_exists_inv.mpr ⟨a.leadingCoeff, by rw [mul_comm, hlc]⟩
      have ha_ne : φ a.leadingCoeff ≠ 0 := (ha_unit.map φ).ne_zero
      have hb_ne : φ b.leadingCoeff ≠ 0 := (hb_unit.map φ).ne_zero
      have hmap : f.map φ = a.map φ * b.map φ := by rw [hab, Polynomial.map_mul]
      rcases hirr.isUnit_or_isUnit hmap with hua | hub
      · left
        have hdeg0 : (a.map φ).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hua
        have ha0 : a.natDegree = 0 := by
          rwa [natDegree_map_eq_of_lc_ne_zero φ ha_ne] at hdeg0
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha0]
        have ha_c : a.coeff 0 = a.leadingCoeff := by
          rw [Polynomial.leadingCoeff, ha0]
        rw [ha_c]
        exact ha_unit.map Polynomial.C
      · right
        have hdeg0 : (b.map φ).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hub
        have hb0 : b.natDegree = 0 := by
          rwa [natDegree_map_eq_of_lc_ne_zero φ hb_ne] at hdeg0
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb0]
        have hb_c : b.coeff 0 = b.leadingCoeff := by
          rw [Polynomial.leadingCoeff, hb0]
        rw [hb_c]
        exact hb_unit.map Polynomial.C
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf.isPrimitive).mp hirrZ

private lemma two_dvd_central_binom {k : ℕ} (hk : 1 ≤ k) : 2 ∣ Nat.choose (2 * k) k := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  rw [h1, Nat.choose_succ_succ]
  have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
    have := Nat.choose_symm (n := 2 * m + 1) (k := m) (by omega)
    have heq : 2 * m + 1 - m = m + 1 := by omega
    rw [heq] at this
    exact this
  rw [hsym, ← two_mul]
  exact dvd_mul_right 2 _

private lemma not_irredMod_binomPoly_two {n : ℕ} (hn : 2 ≤ n) : ¬ IrredMod (binomPoly n) 2 := by
  unfold IrredMod
  have hmap : (binomPoly n).map (Int.castRingHom (ZMod 2)) = (X : (ZMod 2)[X]) ^ n := by
    unfold binomPoly
    rw [Polynomial.map_sum]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      have h2 : 2 ∣ Nat.choose (2 * k) k := two_dvd_central_binom (Nat.one_le_iff_ne_zero.mpr hk0)
      rcases h2 with ⟨m, hm⟩
      have hzero : (Int.castRingHom (ZMod 2)) ((Nat.choose (2 * k) k : ℕ) : ℤ) = 0 := by
        rw [hm]
        push_cast
        have h2z : (2 : ZMod 2) = 0 := by decide
        simp [h2z]
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, hzero, map_zero, zero_mul]
    · intro h0
      exact absurd (Finset.mem_range.mpr (by omega)) h0
  rw [hmap]
  intro hirr
  have hfac : (X : (ZMod 2)[X]) ^ n = X * X ^ (n - 1) := by
    have : n = 1 + (n - 1) := by omega
    conv_lhs => rw [this, pow_add, pow_one]
  rcases hirr.isUnit_or_isUnit hfac with hu1 | hu2
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu1
    simp at this
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu2
    simp only [Polynomial.natDegree_X_pow] at this
    omega

private lemma catalan_two_val : catalan 2 = 2 := by
  rw [catalan_succ]
  simp [Fin.sum_univ_two, catalan_zero, catalan_one]

private lemma catalan_three_val : catalan 3 = 5 := by
  rw [catalan_succ]
  simp [Fin.sum_univ_three, catalan_zero, catalan_one, catalan_two_val]

private lemma catalan_four_val : catalan 4 = 14 := by
  rw [catalan_succ]
  simp [Fin.sum_univ_four, catalan_zero, catalan_one, catalan_two_val, catalan_three_val]

private lemma catPoly_1 : catPoly 1 = X + 1 := by
  simp [catPoly, Finset.sum_range_succ, catalan_zero, catalan_one]

private lemma catPoly_2 : catPoly 2 = X ^ 2 + X + 2 := by
  simp [catPoly, Finset.sum_range_succ, catalan_zero, catalan_one, catalan_two_val]

private lemma catPoly_3 : catPoly 3 = X ^ 3 + X ^ 2 + 2 * X + 5 := by
  simp [catPoly, Finset.sum_range_succ, catalan_zero, catalan_one, catalan_two_val,
    catalan_three_val]

private lemma catPoly_4 : catPoly 4 = X ^ 4 + X ^ 3 + 2 * X ^ 2 + 5 * X + 14 := by
  simp [catPoly, Finset.sum_range_succ, catalan_zero, catalan_one, catalan_two_val,
    catalan_three_val, catalan_four_val]

private lemma binomPoly_1 : binomPoly 1 = X + 2 := by
  simp [binomPoly, Finset.sum_range_succ]

private lemma binomPoly_2 : binomPoly 2 = X ^ 2 + 2 * X + 6 := by
  have hb2 : Nat.choose 4 2 = 6 := by decide
  simp [binomPoly, Finset.sum_range_succ, hb2]

private lemma binomPoly_3 : binomPoly 3 = X ^ 3 + 2 * X ^ 2 + 6 * X + 20 := by
  have hb2 : Nat.choose 4 2 = 6 := by decide
  have hb3 : Nat.choose 6 3 = 20 := by decide
  simp [binomPoly, Finset.sum_range_succ, hb2, hb3]

private lemma binomPoly_4 : binomPoly 4 = X ^ 4 + 2 * X ^ 3 + 6 * X ^ 2 + 20 * X + 70 := by
  have hb2 : Nat.choose 4 2 = 6 := by decide
  have hb3 : Nat.choose 6 3 = 20 := by decide
  have hb4 : Nat.choose 8 4 = 70 := by decide
  simp [binomPoly, Finset.sum_range_succ, hb2, hb3, hb4]

private lemma centralTrinomial_1 : centralTrinomial 1 = 1 := by
  unfold centralTrinomial
  simp [coeff_add, coeff_X_pow, coeff_X, coeff_one]

private lemma centralTrinomial_2 : centralTrinomial 2 = 3 := by
  unfold centralTrinomial
  have h : (X ^ 2 + X + 1 : ℤ[X]) ^ 2 = X ^ 4 + 2 * X ^ 3 + 3 * X ^ 2 + 2 * X + 1 := by ring
  rw [h]
  simp [coeff_add, coeff_X_pow, coeff_X, coeff_one]

private lemma centralTrinomial_3 : centralTrinomial 3 = 7 := by
  unfold centralTrinomial
  have h : (X ^ 2 + X + 1 : ℤ[X]) ^ 3 =
      X ^ 6 + 3 * X ^ 5 + 6 * X ^ 4 + 7 * X ^ 3 + 6 * X ^ 2 + 3 * X + 1 := by ring
  rw [h]
  simp [coeff_add, coeff_X_pow, coeff_X, coeff_one]

private lemma centralTrinomial_4 : centralTrinomial 4 = 19 := by
  unfold centralTrinomial
  have h : (X ^ 2 + X + 1 : ℤ[X]) ^ 4 =
      X ^ 8 + 4 * X ^ 7 + 10 * X ^ 6 + 16 * X ^ 5 + 19 * X ^ 4 +
        16 * X ^ 3 + 10 * X ^ 2 + 4 * X + 1 := by ring
  rw [h]
  simp [coeff_add, coeff_X_pow, coeff_X, coeff_one]

private lemma trinomPoly_1 : trinomPoly 1 = X + 1 := by
  simp [trinomPoly, Finset.sum_range_succ, centralTrinomial_zero, centralTrinomial_1]

private lemma trinomPoly_2 : trinomPoly 2 = X ^ 2 + X + 3 := by
  simp [trinomPoly, Finset.sum_range_succ, centralTrinomial_zero, centralTrinomial_1,
    centralTrinomial_2]

private lemma trinomPoly_3 : trinomPoly 3 = X ^ 3 + X ^ 2 + 3 * X + 7 := by
  simp [trinomPoly, Finset.sum_range_succ, centralTrinomial_zero, centralTrinomial_1,
    centralTrinomial_2, centralTrinomial_3]

private lemma trinomPoly_4 : trinomPoly 4 = X ^ 4 + X ^ 3 + 3 * X ^ 2 + 7 * X + 19 := by
  simp [trinomPoly, Finset.sum_range_succ, centralTrinomial_zero, centralTrinomial_1,
    centralTrinomial_2, centralTrinomial_3, centralTrinomial_4]

private lemma irred_of_natDegree_one {F : Type*} [Field F] {g : F[X]} (h1 : g.natDegree = 1) :
    Irreducible g := by
  have hne0 : g ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at h1
    omega
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hne0)
    have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hne0)
    have hdeg : a.natDegree + b.natDegree = 1 := by
      rw [← h1, hab, Polynomial.natDegree_mul ha0 hb0]
    by_cases ha : a.natDegree = 0
    · left
      have hc0 : a.coeff 0 ≠ 0 := fun h =>
        ha0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero ha, h, map_zero])
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
      exact (IsUnit.mk0 _ hc0).map C
    · right
      have hb : b.natDegree = 0 := by omega
      have hc0 : b.coeff 0 ≠ 0 := fun h =>
        hb0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hb, h, map_zero])
      rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
      exact (IsUnit.mk0 _ hc0).map C

private lemma irred_of_deg_le_three_no_root {F : Type*} [Field F] {g : F[X]}
    (h1 : 1 ≤ g.natDegree) (h3 : g.natDegree ≤ 3) (hroot : ∀ x : F, g.eval x ≠ 0) :
    Irreducible g := by
  have hne0 : g ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at h1
    omega
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hne0)
    have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hne0)
    have hdeg : a.natDegree + b.natDegree = g.natDegree := by
      rw [hab, Polynomial.natDegree_mul ha0 hb0]
    by_cases ha : a.natDegree = 0
    · left
      have hc0 : a.coeff 0 ≠ 0 := fun h =>
        ha0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero ha, h, map_zero])
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
      exact (IsUnit.mk0 _ hc0).map C
    · by_cases hb : b.natDegree = 0
      · right
        have hc0 : b.coeff 0 ≠ 0 := fun h =>
          hb0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hb, h, map_zero])
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
        exact (IsUnit.mk0 _ hc0).map C
      · exfalso
        have hone : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
        rcases hone with ha1 | hb1
        · obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
            (Polynomial.degree_eq_natDegree ha0 ▸ congrArg Nat.cast ha1)
          exact hroot r (by rw [hab, Polynomial.eval_mul, hr, zero_mul])
        · obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
            (Polynomial.degree_eq_natDegree hb0 ▸ congrArg Nat.cast hb1)
          exact hroot r (by rw [hab, Polynomial.eval_mul, hr, mul_zero])

private lemma irred_of_monic_deg_four_no_factor {F : Type*} [Field F] {g : F[X]}
    (hgmon : g.Monic) (hdeg4 : g.natDegree = 4) (hroot : ∀ x : F, g.eval x ≠ 0)
    (hquad : ∀ a b c d : F,
      g ≠ (X ^ 2 + C a * X + C b) * (X ^ 2 + C c * X + C d)) : Irreducible g := by
  have hne0 : g ≠ 0 := hgmon.ne_zero
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro u v huv
    have hu0 : u ≠ 0 := left_ne_zero_of_mul (huv ▸ hne0)
    have hv0 : v ≠ 0 := right_ne_zero_of_mul (huv ▸ hne0)
    have hdeg : u.natDegree + v.natDegree = 4 := by
      rw [← hdeg4, huv, Polynomial.natDegree_mul hu0 hv0]
    by_cases hu : u.natDegree = 0
    · left
      have hc0 : u.coeff 0 ≠ 0 := fun h =>
        hu0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hu, h, map_zero])
      rw [Polynomial.eq_C_of_natDegree_eq_zero hu]
      exact (IsUnit.mk0 _ hc0).map C
    · by_cases hv : v.natDegree = 0
      · right
        have hc0 : v.coeff 0 ≠ 0 := fun h =>
          hv0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hv, h, map_zero])
        rw [Polynomial.eq_C_of_natDegree_eq_zero hv]
        exact (IsUnit.mk0 _ hc0).map C
      · exfalso
        have hcase : u.natDegree = 1 ∨ v.natDegree = 1 ∨ (u.natDegree = 2 ∧ v.natDegree = 2) := by
          omega
        rcases hcase with hu1 | hv1 | ⟨hu2, hv2⟩
        · obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
            (Polynomial.degree_eq_natDegree hu0 ▸ congrArg Nat.cast hu1)
          exact hroot r (by rw [huv, Polynomial.eval_mul, hr, zero_mul])
        · obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
            (Polynomial.degree_eq_natDegree hv0 ▸ congrArg Nat.cast hv1)
          exact hroot r (by rw [huv, Polynomial.eval_mul, hr, mul_zero])
        · let cu := u.leadingCoeff
          let cv := v.leadingCoeff
          have hcu : cu ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hu0
          have hcv : cv ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hv0
          have hcucv : cu * cv = 1 := by
            have := congrArg Polynomial.leadingCoeff huv
            rw [hgmon.leadingCoeff, Polynomial.leadingCoeff_mul] at this
            exact this.symm
          let u' : F[X] := C cu⁻¹ * u
          let v' : F[X] := C cv⁻¹ * v
          have hu'deg : u'.natDegree = 2 := by
            rw [Polynomial.natDegree_C_mul (inv_ne_zero hcu), hu2]
          have hv'deg : v'.natDegree = 2 := by
            rw [Polynomial.natDegree_C_mul (inv_ne_zero hcv), hv2]
          have hu'lc : u'.coeff 2 = 1 := by
            rw [Polynomial.coeff_C_mul]
            have : u.coeff 2 = cu := by rw [← hu2]; rfl
            rw [this, inv_mul_cancel₀ hcu]
          have hv'lc : v'.coeff 2 = 1 := by
            rw [Polynomial.coeff_C_mul]
            have : v.coeff 2 = cv := by rw [← hv2]; rfl
            rw [this, inv_mul_cancel₀ hcv]
          have hu'eq : u' = X ^ 2 + C (u'.coeff 1) * X + C (u'.coeff 0) := by
            ext k
            rcases k with _ | _ | _ | k
            · simp
            · simp
            · simp [hu'lc]
            · have h0 : u'.coeff (k + 3) = 0 :=
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              simp [h0]
          have hv'eq : v' = X ^ 2 + C (v'.coeff 1) * X + C (v'.coeff 0) := by
            ext k
            rcases k with _ | _ | _ | k
            · simp
            · simp
            · simp [hv'lc]
            · have h0 : v'.coeff (k + 3) = 0 :=
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              simp [h0]
          have hg_eq : g = u' * v' := by
            rw [huv]
            have hinv : cu⁻¹ * cv⁻¹ = 1 := by
              rw [← mul_inv, hcucv, inv_one]
            calc
              u * v = C (cu⁻¹ * cv⁻¹) * (u * v) := by rw [hinv, map_one, one_mul]
              _ = u' * v' := by simp only [u', v', map_mul]; ring
          rw [hu'eq, hv'eq] at hg_eq
          exact hquad (u'.coeff 1) (u'.coeff 0) (v'.coeff 1) (v'.coeff 0) hg_eq

private lemma irredMod_catPoly_1 : IrredMod (catPoly 1) 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine irred_of_natDegree_one ?_
  rw [(catPoly_monic 1).natDegree_map, catPoly_natDegree]

private lemma irredMod_catPoly_2 : IrredMod (catPoly 2) 3 := by
  have hnr : ∀ x : ZMod 3, x ^ 2 + x + 2 ≠ 0 := by decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  unfold IrredMod
  have hm : (catPoly 2).map (Int.castRingHom (ZMod 3)) = X ^ 2 + X + 2 := by
    rw [catPoly_2]; simp
  have hdeg : ((catPoly 2).map (Int.castRingHom (ZMod 3))).natDegree = 2 := by
    rw [(catPoly_monic 2).natDegree_map, catPoly_natDegree]
  refine irred_of_deg_le_three_no_root (by omega) (by omega) fun x => ?_
  rw [hm]
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
  exact hnr x

private lemma irredMod_catPoly_3 : IrredMod (catPoly 3) 2 := by
  have hnr : ∀ x : ZMod 2, x ^ 3 + x ^ 2 + 2 * x + 5 ≠ 0 := by decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold IrredMod
  have hm : (catPoly 3).map (Int.castRingHom (ZMod 2)) = X ^ 3 + X ^ 2 + 2 * X + 5 := by
    rw [catPoly_3]; simp
  have hdeg : ((catPoly 3).map (Int.castRingHom (ZMod 2))).natDegree = 3 := by
    rw [(catPoly_monic 3).natDegree_map, catPoly_natDegree]
  refine irred_of_deg_le_three_no_root (by omega) (by omega) fun x => ?_
  rw [hm]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_ofNat]
  exact hnr x

private lemma irredMod_catPoly_4 : IrredMod (catPoly 4) 3 := by
  have hnr : ∀ x : ZMod 3, x ^ 4 + x ^ 3 + 2 * x ^ 2 + 5 * x + 14 ≠ 0 := by decide
  have hnq : ∀ a b c d : ZMod 3,
      ¬ (1 = a + c ∧ 2 = b + a * c + d ∧ 5 = b * c + a * d ∧ 14 = b * d) := by decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  unfold IrredMod
  have hm : (catPoly 4).map (Int.castRingHom (ZMod 3)) =
      X ^ 4 + X ^ 3 + C 2 * X ^ 2 + C 5 * X + C 14 := by
    rw [catPoly_4]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_ofNat, Polynomial.C_ofNat]
  have hmon : ((catPoly 4).map (Int.castRingHom (ZMod 3))).Monic := (catPoly_monic 4).map _
  have hdeg : ((catPoly 4).map (Int.castRingHom (ZMod 3))).natDegree = 4 := by
    rw [(catPoly_monic 4).natDegree_map, catPoly_natDegree]
  refine irred_of_monic_deg_four_no_factor hmon hdeg ?_ ?_
  · intro x
    rw [hm]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C]
    exact hnr x
  · intro a b c d heq
    rw [hm] at heq
    have hexp : (X ^ 2 + C a * X + C b) * (X ^ 2 + C c * X + C d) =
        X ^ 4 + C (a + c) * X ^ 3 + C (b + a * c + d) * X ^ 2 +
        C (b * c + a * d) * X + C (b * d) := by
      simp only [map_add, map_mul]; ring
    rw [hexp] at heq
    have hc3 : (1 : ZMod 3) = a + c := by
      have h := congrArg (fun p : (ZMod 3)[X] => p.coeff 3) heq
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      simpa using h
    have hc2 : (2 : ZMod 3) = b + a * c + d := by
      have h := congrArg (fun p : (ZMod 3)[X] => p.coeff 2) heq
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      simpa using h
    have hc1 : (5 : ZMod 3) = b * c + a * d := by
      have h := congrArg (fun p : (ZMod 3)[X] => p.coeff 1) heq
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      simpa using h
    have hc0 : (14 : ZMod 3) = b * d := by
      have h := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) heq
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      simpa using h
    exact hnq a b c d ⟨hc3, hc2, hc1, hc0⟩

private lemma irredMod_binomPoly_1 : IrredMod (binomPoly 1) 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine irred_of_natDegree_one ?_
  rw [(binomPoly_monic 1).natDegree_map, binomPoly_natDegree]

private lemma irredMod_binomPoly_2 : IrredMod (binomPoly 2) 11 := by
  have hnr : ∀ x : ZMod 11, x ^ 2 + 2 * x + 6 ≠ 0 := by decide
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  unfold IrredMod
  have hm : (binomPoly 2).map (Int.castRingHom (ZMod 11)) = X ^ 2 + 2 * X + 6 := by
    rw [binomPoly_2]; simp
  have hdeg : ((binomPoly 2).map (Int.castRingHom (ZMod 11))).natDegree = 2 := by
    rw [(binomPoly_monic 2).natDegree_map, binomPoly_natDegree]
  refine irred_of_deg_le_three_no_root (by omega) (by omega) fun x => ?_
  rw [hm]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_ofNat]
  exact hnr x

private lemma irredMod_binomPoly_3 : IrredMod (binomPoly 3) 11 := by
  have hnr : ∀ x : ZMod 11, x ^ 3 + 2 * x ^ 2 + 6 * x + 20 ≠ 0 := by decide
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  unfold IrredMod
  have hm : (binomPoly 3).map (Int.castRingHom (ZMod 11)) =
      X ^ 3 + 2 * X ^ 2 + 6 * X + 20 := by
    rw [binomPoly_3]; simp
  have hdeg : ((binomPoly 3).map (Int.castRingHom (ZMod 11))).natDegree = 3 := by
    rw [(binomPoly_monic 3).natDegree_map, binomPoly_natDegree]
  refine irred_of_deg_le_three_no_root (by omega) (by omega) fun x => ?_
  rw [hm]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_ofNat]
  exact hnr x

private lemma irredMod_trinomPoly_1 : IrredMod (trinomPoly 1) 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine irred_of_natDegree_one ?_
  rw [(trinomPoly_monic 1).natDegree_map, trinomPoly_natDegree]

private lemma irredMod_trinomPoly_2 : IrredMod (trinomPoly 2) 2 := by
  have hnr : ∀ x : ZMod 2, x ^ 2 + x + 3 ≠ 0 := by decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold IrredMod
  have hm : (trinomPoly 2).map (Int.castRingHom (ZMod 2)) = X ^ 2 + X + 3 := by
    rw [trinomPoly_2]; simp
  have hdeg : ((trinomPoly 2).map (Int.castRingHom (ZMod 2))).natDegree = 2 := by
    rw [(trinomPoly_monic 2).natDegree_map, trinomPoly_natDegree]
  refine irred_of_deg_le_three_no_root (by omega) (by omega) fun x => ?_
  rw [hm]
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
  exact hnr x

private lemma irredMod_trinomPoly_3 : IrredMod (trinomPoly 3) 17 := by
  have hnr : ∀ x : ZMod 17, x ^ 3 + x ^ 2 + 3 * x + 7 ≠ 0 := by decide
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  unfold IrredMod
  have hm : (trinomPoly 3).map (Int.castRingHom (ZMod 17)) =
      X ^ 3 + X ^ 2 + 3 * X + 7 := by
    rw [trinomPoly_3]; simp
  have hdeg : ((trinomPoly 3).map (Int.castRingHom (ZMod 17))).natDegree = 3 := by
    rw [(trinomPoly_monic 3).natDegree_map, trinomPoly_natDegree]
  refine irred_of_deg_le_three_no_root (by omega) (by omega) fun x => ?_
  rw [hm]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_ofNat]
  exact hnr x

private lemma irredMod_trinomPoly_4 : IrredMod (trinomPoly 4) 2 := by
  have hnr : ∀ x : ZMod 2, x ^ 4 + x ^ 3 + 3 * x ^ 2 + 7 * x + 19 ≠ 0 := by decide
  have hnq : ∀ a b c d : ZMod 2,
      ¬ (1 = a + c ∧ 3 = b + a * c + d ∧ 7 = b * c + a * d ∧ 19 = b * d) := by decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold IrredMod
  have hm : (trinomPoly 4).map (Int.castRingHom (ZMod 2)) =
      X ^ 4 + X ^ 3 + C 3 * X ^ 2 + C 7 * X + C 19 := by
    rw [trinomPoly_4]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_ofNat, Polynomial.C_ofNat]
  have hmon : ((trinomPoly 4).map (Int.castRingHom (ZMod 2))).Monic := (trinomPoly_monic 4).map _
  have hdeg : ((trinomPoly 4).map (Int.castRingHom (ZMod 2))).natDegree = 4 := by
    rw [(trinomPoly_monic 4).natDegree_map, trinomPoly_natDegree]
  refine irred_of_monic_deg_four_no_factor hmon hdeg ?_ ?_
  · intro x
    rw [hm]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C]
    exact hnr x
  · intro a b c d heq
    rw [hm] at heq
    have hexp : (X ^ 2 + C a * X + C b) * (X ^ 2 + C c * X + C d) =
        X ^ 4 + C (a + c) * X ^ 3 + C (b + a * c + d) * X ^ 2 +
        C (b * c + a * d) * X + C (b * d) := by
      simp only [map_add, map_mul]; ring
    rw [hexp] at heq
    have hc3 : (1 : ZMod 2) = a + c := by
      have h := congrArg (fun p : (ZMod 2)[X] => p.coeff 3) heq
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      simpa using h
    have hc2 : (3 : ZMod 2) = b + a * c + d := by
      have h := congrArg (fun p : (ZMod 2)[X] => p.coeff 2) heq
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      simpa using h
    have hc1 : (7 : ZMod 2) = b * c + a * d := by
      have h := congrArg (fun p : (ZMod 2)[X] => p.coeff 1) heq
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      simpa using h
    have hc0 : (19 : ZMod 2) = b * d := by
      have h := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) heq
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      simpa using h
    exact hnq a b c d ⟨hc3, hc2, hc1, hc0⟩

private lemma quartic_disc_identity {R : Type*} [CommRing R] (r0 r1 r2 r3 : R) :
    let e1 := r0 + r1 + r2 + r3
    let e2 := r0 * r1 + r0 * r2 + r0 * r3 + r1 * r2 + r1 * r3 + r2 * r3
    let e3 := r0 * r1 * r2 + r0 * r1 * r3 + r0 * r2 * r3 + r1 * r2 * r3
    let e4 := r0 * r1 * r2 * r3
    ((r0 - r1) * (r0 - r2) * (r0 - r3) * (r1 - r2) * (r1 - r3) * (r2 - r3)) ^ 2 =
      256 * e4 ^ 3 - 192 * e1 * e3 * e4 ^ 2 - 128 * e2 ^ 2 * e4 ^ 2 +
      144 * e2 * e3 ^ 2 * e4 - 27 * e3 ^ 4 + 144 * e1 ^ 2 * e2 * e4 ^ 2 -
      6 * e1 ^ 2 * e3 ^ 2 * e4 - 80 * e1 * e2 ^ 2 * e3 * e4 + 18 * e1 * e2 * e3 ^ 3 +
      16 * e2 ^ 4 * e4 - 4 * e2 ^ 3 * e3 ^ 2 - 27 * e1 ^ 4 * e4 ^ 2 +
      18 * e1 ^ 3 * e2 * e3 * e4 - 4 * e1 ^ 3 * e3 ^ 3 - 4 * e1 ^ 2 * e2 ^ 3 * e4 +
      e1 ^ 2 * e2 ^ 2 * e3 ^ 2 := by
  dsimp only
  ring

private lemma cubic_disc_identity {R : Type*} [CommRing R] (r0 r1 r2 : R) :
    let e1 := r0 + r1 + r2
    let e2 := r0 * r1 + r0 * r2 + r1 * r2
    let e3 := r0 * r1 * r2
    ((r0 - r1) * (r0 - r2) * (r1 - r2)) ^ 2 =
      e1 ^ 2 * e2 ^ 2 - 4 * e2 ^ 3 - 4 * e1 ^ 3 * e3 - 27 * e3 ^ 2 + 18 * e1 * e2 * e3 := by
  dsimp only
  ring

private lemma mem_range_zmod_of_pow_eq {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [Algebra (ZMod p) K] {x : K} (hx : x ^ p = x) :
    x ∈ Set.range (algebraMap (ZMod p) K) := by
  classical
  let P : K[X] := X ^ p - X
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hPdeg : P.natDegree = p := by
    have hlt : (X : K[X]).degree < (X ^ p : K[X]).degree := by
      simp only [Polynomial.degree_X_pow, Polynomial.degree_X]
      exact_mod_cast (by omega : 1 < p)
    have hP : P = X ^ p + (-X) := sub_eq_add_neg _ _
    rw [hP, Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_neg]),
      Polynomial.natDegree_X_pow]
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hPdeg
    omega
  let img : Finset K := Finset.univ.image (algebraMap (ZMod p) K)
  have himg_card : img.card = p := by
    rw [Finset.card_image_of_injective _ (algebraMap (ZMod p) K).injective,
      Finset.card_univ, ZMod.card]
  have himg_sub : img ⊆ P.roots.toFinset := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨c, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      ← map_pow, ZMod.pow_card, sub_self]
  have hroots_le : P.roots.toFinset.card ≤ p := by
    calc
      P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = p := hPdeg
  have heq : img = P.roots.toFinset :=
    Finset.eq_of_subset_of_card_le himg_sub (by omega)
  have hxmem : x ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    simp [P, hx]
  rw [← heq] at hxmem
  rcases Finset.mem_image.mp hxmem with ⟨c, _, rfl⟩
  exact ⟨c, rfl⟩

private lemma monic_quartic_factor_of_four_roots {K : Type*} [Field K] {f : K[X]}
    (hfmon : f.Monic) (hfdeg : f.natDegree = 4) {r0 r1 r2 r3 : K}
    (h0 : f.IsRoot r0) (h1 : f.IsRoot r1) (h2 : f.IsRoot r2) (h3 : f.IsRoot r3)
    (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h03 : r0 ≠ r3)
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h23 : r2 ≠ r3) :
    f = (X - C r0) * (X - C r1) * (X - C r2) * (X - C r3) := by
  have hfac : ∀ {g : K[X]} {a : K}, g.IsRoot a → ∃ q, g = (X - C a) * q :=
    fun ha => Polynomial.dvd_iff_isRoot.mpr ha
  obtain ⟨q1, hq1⟩ := hfac h0
  have h1q1 : q1.IsRoot r1 := by
    rw [Polynomial.IsRoot.def] at h1 ⊢
    rw [hq1, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h1
    exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr h01.symm)
  obtain ⟨q2, hq2⟩ := hfac h1q1
  have h2q2 : q2.IsRoot r2 := by
    rw [Polynomial.IsRoot.def] at h2 ⊢
    rw [hq1, hq2] at h2
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h2
    have h2' := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr h02.symm)
    exact (mul_eq_zero.mp h2').resolve_left (sub_ne_zero.mpr h12.symm)
  obtain ⟨q3, hq3⟩ := hfac h2q2
  have h3q3 : q3.IsRoot r3 := by
    rw [Polynomial.IsRoot.def] at h3 ⊢
    rw [hq1, hq2, hq3] at h3
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h3
    have h3' := (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr h03.symm)
    have h3'' := (mul_eq_zero.mp h3').resolve_left (sub_ne_zero.mpr h13.symm)
    exact (mul_eq_zero.mp h3'').resolve_left (sub_ne_zero.mpr h23.symm)
  obtain ⟨q4, hq4⟩ := hfac h3q3
  have hprod : f = ((X - C r0) * (X - C r1) * (X - C r2) * (X - C r3)) * q4 := by
    rw [hq1, hq2, hq3, hq4]; ring
  set P4 : K[X] := (X - C r0) * (X - C r1) * (X - C r2) * (X - C r3)
  have hP4mon : P4.Monic :=
    (((Polynomial.monic_X_sub_C r0).mul (Polynomial.monic_X_sub_C r1)).mul
      (Polynomial.monic_X_sub_C r2)).mul (Polynomial.monic_X_sub_C r3)
  have hP4deg : P4.natDegree = 4 := by
    have h0' := Polynomial.monic_X_sub_C r0
    have h1' := Polynomial.monic_X_sub_C r1
    have h2' := Polynomial.monic_X_sub_C r2
    have h3' := Polynomial.monic_X_sub_C r3
    rw [Polynomial.natDegree_mul ((h0'.mul h1').mul h2').ne_zero h3'.ne_zero,
      Polynomial.natDegree_mul (h0'.mul h1').ne_zero h2'.ne_zero,
      Polynomial.natDegree_mul h0'.ne_zero h1'.ne_zero]
    simp
  have hq4ne : q4 ≠ 0 := right_ne_zero_of_mul (hprod ▸ hfmon.ne_zero)
  have hq4deg : q4.natDegree = 0 := by
    have := congrArg Polynomial.natDegree hprod
    rw [hfdeg, Polynomial.natDegree_mul hP4mon.ne_zero hq4ne, hP4deg] at this
    omega
  have hq4lc : q4.leadingCoeff = 1 := by
    have := congrArg Polynomial.leadingCoeff hprod
    rw [hfmon.leadingCoeff, Polynomial.leadingCoeff_mul, hP4mon.leadingCoeff, one_mul] at this
    exact this.symm
  have hq4one : q4 = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq4deg]
    have hc : q4.coeff 0 = q4.leadingCoeff := by rw [Polynomial.leadingCoeff, hq4deg]
    rw [hc, hq4lc, map_one]
  rw [hprod, hq4one, mul_one]

private lemma monic_cubic_factor_of_three_roots {K : Type*} [Field K] {f : K[X]}
    (hfmon : f.Monic) (hfdeg : f.natDegree = 3) {r0 r1 r2 : K}
    (h0 : f.IsRoot r0) (h1 : f.IsRoot r1) (h2 : f.IsRoot r2)
    (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2) :
    f = (X - C r0) * (X - C r1) * (X - C r2) := by
  have hfac : ∀ {g : K[X]} {a : K}, g.IsRoot a → ∃ q, g = (X - C a) * q :=
    fun ha => Polynomial.dvd_iff_isRoot.mpr ha
  obtain ⟨q1, hq1⟩ := hfac h0
  have h1q1 : q1.IsRoot r1 := by
    rw [Polynomial.IsRoot.def] at h1 ⊢
    rw [hq1, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h1
    exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr h01.symm)
  obtain ⟨q2, hq2⟩ := hfac h1q1
  have h2q2 : q2.IsRoot r2 := by
    rw [Polynomial.IsRoot.def] at h2 ⊢
    rw [hq1, hq2] at h2
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h2
    have h2' := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr h02.symm)
    exact (mul_eq_zero.mp h2').resolve_left (sub_ne_zero.mpr h12.symm)
  obtain ⟨q3, hq3⟩ := hfac h2q2
  have hprod : f = ((X - C r0) * (X - C r1) * (X - C r2)) * q3 := by
    rw [hq1, hq2, hq3]; ring
  set P3 : K[X] := (X - C r0) * (X - C r1) * (X - C r2)
  have hP3mon : P3.Monic :=
    ((Polynomial.monic_X_sub_C r0).mul (Polynomial.monic_X_sub_C r1)).mul
      (Polynomial.monic_X_sub_C r2)
  have hP3deg : P3.natDegree = 3 := by
    have h0' := Polynomial.monic_X_sub_C r0
    have h1' := Polynomial.monic_X_sub_C r1
    have h2' := Polynomial.monic_X_sub_C r2
    rw [Polynomial.natDegree_mul (h0'.mul h1').ne_zero h2'.ne_zero,
      Polynomial.natDegree_mul h0'.ne_zero h1'.ne_zero]
    simp
  have hq3ne : q3 ≠ 0 := right_ne_zero_of_mul (hprod ▸ hfmon.ne_zero)
  have hq3deg : q3.natDegree = 0 := by
    have := congrArg Polynomial.natDegree hprod
    rw [hfdeg, Polynomial.natDegree_mul hP3mon.ne_zero hq3ne, hP3deg] at this
    omega
  have hq3lc : q3.leadingCoeff = 1 := by
    have := congrArg Polynomial.leadingCoeff hprod
    rw [hfmon.leadingCoeff, Polynomial.leadingCoeff_mul, hP3mon.leadingCoeff, one_mul] at this
    exact this.symm
  have hq3one : q3 = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq3deg]
    have hc : q3.coeff 0 = q3.leadingCoeff := by rw [Polynomial.leadingCoeff, hq3deg]
    rw [hc, hq3lc, map_one]
  rw [hprod, hq3one, mul_one]

private lemma quartic_binom4_disc_eval {R : Type*} [CommRing R] {r0 r1 r2 r3 : R}
    (he1 : r0 + r1 + r2 + r3 = -2)
    (he2 : r0 * r1 + r0 * r2 + r0 * r3 + r1 * r2 + r1 * r3 + r2 * r3 = 6)
    (he3 : r0 * r1 * r2 + r0 * r1 * r3 + r0 * r2 * r3 + r1 * r2 * r3 = -20)
    (he4 : r0 * r1 * r2 * r3 = 70) :
    ((r0 - r1) * (r0 - r2) * (r0 - r3) * (r1 - r2) * (r1 - r3) * (r2 - r3)) ^ 2 =
      (7560 : R) ^ 2 := by
  have hid := quartic_disc_identity r0 r1 r2 r3
  dsimp only at hid
  rw [he1, he2, he3, he4] at hid
  rw [hid]
  have hint : (256 * (70 : ℤ) ^ 3 - 192 * (-2) * (-20) * 70 ^ 2 - 128 * 6 ^ 2 * 70 ^ 2 +
      144 * 6 * (-20) ^ 2 * 70 - 27 * (-20) ^ 4 + 144 * (-2) ^ 2 * 6 * 70 ^ 2 -
      6 * (-2) ^ 2 * (-20) ^ 2 * 70 - 80 * (-2) * 6 ^ 2 * (-20) * 70 +
      18 * (-2) * 6 * (-20) ^ 3 + 16 * 6 ^ 4 * 70 - 4 * 6 ^ 3 * (-20) ^ 2 -
      27 * (-2) ^ 4 * 70 ^ 2 + 18 * (-2) ^ 3 * 6 * (-20) * 70 - 4 * (-2) ^ 3 * (-20) ^ 3 -
      4 * (-2) ^ 2 * 6 ^ 3 * 70 + (-2) ^ 2 * 6 ^ 2 * (-20) ^ 2) = 7560 ^ 2 := by
    norm_num
  have hcast := congrArg (Int.cast : ℤ → R) hint
  simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_ofNat] using hcast

private lemma cubic_cat3_disc_eval {R : Type*} [CommRing R] {r0 r1 r2 : R}
    (he1 : r0 + r1 + r2 = -1)
    (he2 : r0 * r1 + r0 * r2 + r1 * r2 = 2)
    (he3 : r0 * r1 * r2 = -5) :
    ((r0 - r1) * (r0 - r2) * (r1 - r2)) ^ 2 = (-543 : R) := by
  have hid := cubic_disc_identity r0 r1 r2
  dsimp only at hid
  rw [he1, he2, he3] at hid
  rw [hid]
  have hint : ((-1 : ℤ) ^ 2 * 2 ^ 2 - 4 * 2 ^ 3 - 4 * (-1) ^ 3 * (-5) - 27 * (-5) ^ 2 +
      18 * (-1) * 2 * (-5)) = -543 := by
    norm_num
  have hcast := congrArg (Int.cast : ℤ → R) hint
  simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_ofNat, Int.cast_one] using hcast

private lemma quartic_vieta_binom4 {K : Type*} [CommRing K] {r0 r1 r2 r3 : K}
    (hfact : (X ^ 4 + C 2 * X ^ 3 + C 6 * X ^ 2 + C 20 * X + C 70 : K[X]) =
      (X - C r0) * (X - C r1) * (X - C r2) * (X - C r3)) :
    r0 + r1 + r2 + r3 = -2 ∧
    r0 * r1 + r0 * r2 + r0 * r3 + r1 * r2 + r1 * r3 + r2 * r3 = 6 ∧
    r0 * r1 * r2 + r0 * r1 * r3 + r0 * r2 * r3 + r1 * r2 * r3 = -20 ∧
    r0 * r1 * r2 * r3 = 70 := by
  have hpoly_eq : (X - C r0) * (X - C r1) * (X - C r2) * (X - C r3) =
      X ^ 4 + C (-(r0 + r1 + r2 + r3)) * X ^ 3 +
      C (r0 * r1 + r0 * r2 + r0 * r3 + r1 * r2 + r1 * r3 + r2 * r3) * X ^ 2 +
      C (-(r0 * r1 * r2 + r0 * r1 * r3 + r0 * r2 * r3 + r1 * r2 * r3)) * X +
      C (r0 * r1 * r2 * r3) := by
    simp only [map_neg, map_add, map_mul]; ring
  rw [hpoly_eq] at hfact
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := congrArg (fun P : K[X] => P.coeff 3) hfact
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h
    linear_combination h
  · have h := congrArg (fun P : K[X] => P.coeff 2) hfact
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h
    exact h.symm
  · have h := congrArg (fun P : K[X] => P.coeff 1) hfact
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h
    linear_combination h
  · have h := congrArg (fun P : K[X] => P.coeff 0) hfact
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h
    exact h.symm

/-- Unconditional infinite-prime non-irreducibility of `binomPoly 4` (`n = 4 = 2 * 1 * 2`):
`p = 2` is excluded by central-binomial parity, while every odd prime `p` is excluded by the
Frobenius 4-cycle sign obstruction (`σ(Δ) = -Δ`) against `Disc(binomPoly 4) = 7560^2`. -/
private lemma not_irredMod_binomPoly_four (p : ℕ) (hp : p.Prime) :
    ¬ IrredMod (binomPoly 4) p := by
  by_cases hp2 : p = 2
  · subst hp2
    exact not_irredMod_binomPoly_two (by omega)
  have : Fact p.Prime := ⟨hp⟩
  intro hirr
  let F := ZMod p
  let g : F[X] := (binomPoly 4).map (Int.castRingHom F)
  have hgmon : g.Monic := (binomPoly_monic 4).map _
  have hgdeg : g.natDegree = 4 := by
    rw [(binomPoly_monic 4).natDegree_map, binomPoly_natDegree]
  have hg_eq : g = X ^ 4 + 2 * X ^ 3 + 6 * X ^ 2 + 20 * X + 70 := by
    simp [g, binomPoly_4]
  let K := g.SplittingField
  have hcharK : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  have hsplits : (g.map (algebraMap F K)).Splits := Polynomial.SplittingField.splits g
  have hgKdeg : (g.map (algebraMap F K)).natDegree = 4 := by
    rw [hgmon.natDegree_map, hgdeg]
  have hgKmon : (g.map (algebraMap F K)).Monic := hgmon.map _
  have hrcard : (g.map (algebraMap F K)).roots.card = 4 := by
    rw [← hsplits.natDegree_eq_card_roots, hgKdeg]
  obtain ⟨r0, hr0_mem⟩ := Multiset.exists_mem_of_ne_zero (s := (g.map (algebraMap F K)).roots) (by
    intro h0; rw [h0, Multiset.card_zero] at hrcard; omega)
  have hr0_eval : (g.map (algebraMap F K)).eval r0 = 0 :=
    (Polynomial.mem_roots hgKmon.ne_zero).mp hr0_mem
  have hr0_root : g.eval₂ (algebraMap F K) r0 = 0 := by
    simpa [Polynomial.eval_map] using hr0_eval
  have hr0_aeval : Polynomial.aeval r0 g = 0 := by
    simpa [Polynomial.aeval_def] using hr0_root
  have hr0_int : IsIntegral F r0 := ⟨g, hgmon, hr0_root⟩
  have hmin : minpoly F r0 = g :=
    (minpoly.eq_of_irreducible_of_monic hirr hr0_aeval hgmon).symm
  let L := IntermediateField.adjoin F ({r0} : Set K)
  have hLfinrank : Module.finrank F L = 4 := by
    rw [IntermediateField.adjoin.finrank hr0_int, hmin, hgdeg]
  have hLfin : FiniteDimensional F L :=
    IntermediateField.adjoin.finiteDimensional hr0_int
  have hLfinite : Finite L := Module.finite_of_finite F
  let _ : Fintype L := Fintype.ofFinite L
  have hLcard : Fintype.card L = p ^ 4 := by
    rw [Module.card_eq_pow_finrank (K := F) (V := L), ZMod.card, hLfinrank]
  have hr0_pow4 : r0 ^ (p ^ 4) = r0 := by
    let x : L := ⟨r0, IntermediateField.subset_adjoin F {r0} (Set.mem_singleton r0)⟩
    have hx : x ^ Fintype.card L = x := FiniteField.pow_card x
    rw [hLcard] at hx
    exact congrArg Subtype.val hx
  let σ : K →+* K := frobenius K p
  have hσ_app : ∀ x : K, σ x = x ^ p := fun _ => rfl
  have hσ_fix_F : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c := fun c => by
    rw [hσ_app, ← map_pow, ZMod.pow_card]
  have hσ_root : ∀ x : K, (g.map (algebraMap F K)).IsRoot x →
      (g.map (algebraMap F K)).IsRoot (σ x) := by
    intro x hx
    rw [Polynomial.IsRoot.def, Polynomial.eval_map] at hx ⊢
    have hcomp : σ.comp (algebraMap F K) = algebraMap F K := by
      ext c
      exact hσ_fix_F c
    have hhom := Polynomial.hom_eval₂ g (algebraMap F K) σ x
    rw [hcomp] at hhom
    rw [← hhom, hx, map_zero]
  set r1 : K := σ r0
  set r2 : K := σ r1
  set r3 : K := σ r2
  have hσ_r3 : σ r3 = r0 := by
    change (((r0 ^ p) ^ p) ^ p) ^ p = r0
    rw [← pow_mul, ← pow_mul, ← pow_mul]
    have hexp : p * (p * (p * p)) = p ^ 4 := by ring
    rw [hexp]
    exact hr0_pow4
  have hroot0 : (g.map (algebraMap F K)).IsRoot r0 := hr0_eval
  have hroot1 : (g.map (algebraMap F K)).IsRoot r1 := hσ_root r0 hroot0
  have hroot2 : (g.map (algebraMap F K)).IsRoot r2 := hσ_root r1 hroot1
  have hroot3 : (g.map (algebraMap F K)).IsRoot r3 := hσ_root r2 hroot2
  have hr0_ne_r1 : r0 ≠ r1 := by
    intro heq
    have hpow : r0 ^ p = r0 := heq.symm
    obtain ⟨c, hc⟩ := mem_range_zmod_of_pow_eq hpow
    have hc' : algebraMap F K c = r0 := hc
    have hdeg1 : (minpoly F r0).natDegree ≤ 1 := by
      have hdvd : minpoly F r0 ∣ X - C c := minpoly.dvd F r0 (by simp [hc'])
      exact le_trans (Polynomial.natDegree_le_of_dvd hdvd (Polynomial.X_sub_C_ne_zero c))
        (by simp)
    rw [hmin, hgdeg] at hdeg1
    omega
  have hr0_ne_r2 : r0 ≠ r2 := by
    intro heq
    have hσ_r1 : σ r1 = r0 := heq.symm
    let s : K := r0 + r1
    let t : K := r0 * r1
    have hs : s ^ p = s := by
      change σ (r0 + r1) = r0 + r1
      rw [map_add, hσ_r1, add_comm]
    have ht : t ^ p = t := by
      change σ (r0 * r1) = r0 * r1
      rw [map_mul, hσ_r1, mul_comm]
    obtain ⟨a, ha⟩ := mem_range_zmod_of_pow_eq hs
    obtain ⟨b, hb⟩ := mem_range_zmod_of_pow_eq ht
    have ha' : algebraMap F K a = s := ha
    have hb' : algebraMap F K b = t := hb
    let q : F[X] := X ^ 2 - C a * X + C b
    have hq_root : Polynomial.aeval r0 q = 0 := by
      simp only [q, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X,
        Polynomial.aeval_C, ha', hb', s, t]
      ring
    have hq_ne : q ≠ 0 := by
      intro h0
      have hc2 : q.coeff 2 = 0 := by rw [h0]; simp
      simp [q] at hc2
    have hq_deg : q.natDegree ≤ 2 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      simp only [q, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      have hk2 : k ≠ 2 := by omega
      have hk1 : 1 ≠ k := by omega
      have hk0 : k ≠ 0 := by omega
      simp [hk2, hk1, hk0]
    have hdvd : minpoly F r0 ∣ q := minpoly.dvd F r0 hq_root
    have hle := le_trans (Polynomial.natDegree_le_of_dvd hdvd hq_ne) hq_deg
    rw [hmin, hgdeg] at hle
    omega
  have hσ_inj : Function.Injective σ := σ.injective
  have hr0_ne_r3 : r0 ≠ r3 := fun heq => hr0_ne_r1 (by rw [← hσ_r3, ← heq])
  have hr1_ne_r2 : r1 ≠ r2 := fun heq => hr0_ne_r1 (hσ_inj heq)
  have hr1_ne_r3 : r1 ≠ r3 := fun heq => hr0_ne_r2 (hσ_inj heq)
  have hr2_ne_r3 : r2 ≠ r3 := fun heq => hr1_ne_r2 (hσ_inj heq)
  have hfact : g.map (algebraMap F K) =
      (X - C r0) * (X - C r1) * (X - C r2) * (X - C r3) :=
    monic_quartic_factor_of_four_roots hgKmon hgKdeg hroot0 hroot1 hroot2 hroot3
      hr0_ne_r1 hr0_ne_r2 hr0_ne_r3 hr1_ne_r2 hr1_ne_r3 hr2_ne_r3
  have hgK_exp : g.map (algebraMap F K) =
      X ^ 4 + C 2 * X ^ 3 + C 6 * X ^ 2 + C 20 * X + C 70 := by
    rw [congrArg (Polynomial.map (algebraMap F K)) hg_eq]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_ofNat, Polynomial.C_ofNat]
  rw [hgK_exp] at hfact
  obtain ⟨he1, he2, he3, he4⟩ := quartic_vieta_binom4 hfact
  set Δ : K := (r0 - r1) * (r0 - r2) * (r0 - r3) * (r1 - r2) * (r1 - r3) * (r2 - r3)
  have hΔ_ne : Δ ≠ 0 := by
    simp only [Δ, ne_eq, mul_eq_zero, sub_eq_zero, not_or]
    exact ⟨⟨⟨⟨⟨hr0_ne_r1, hr0_ne_r2⟩, hr0_ne_r3⟩, hr1_ne_r2⟩, hr1_ne_r3⟩, hr2_ne_r3⟩
  have hΔ_sq : Δ ^ 2 = (7560 : K) ^ 2 := quartic_binom4_disc_eval he1 he2 he3 he4
  have hΔ_pm : Δ = (7560 : K) ∨ Δ = -(7560 : K) := by
    have h0 : (Δ - 7560) * (Δ + 7560) = 0 := by linear_combination hΔ_sq
    rcases mul_eq_zero.mp h0 with h | h
    · left; linear_combination h
    · right; linear_combination h
  have hσ_Δ_fix : σ Δ = Δ := by
    rcases hΔ_pm with h | h <;> rw [h] <;> simp only [map_neg, map_ofNat]
  have hσ_Δ_neg : σ Δ = -Δ := by
    simp only [Δ, map_mul, map_sub, hσ_r3]
    change (r1 - r2) * (r1 - r3) * (r1 - r0) * (r2 - r3) * (r2 - r0) * (r3 - r0) =
      -((r0 - r1) * (r0 - r2) * (r0 - r3) * (r1 - r2) * (r1 - r3) * (r2 - r3))
    ring
  have h2Δ : (2 : K) * Δ = 0 := by linear_combination hσ_Δ_neg - hσ_Δ_fix
  have h2ne : (2 : K) ≠ 0 := by
    intro h2z
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h2z)
    have hle := Nat.le_of_dvd (by omega) hdvd
    have hp_ge2 := hp.two_le
    omega
  exact hΔ_ne ((mul_eq_zero.mp h2Δ).resolve_left h2ne)

private lemma gal_catPoly_1 :
    Nonempty (((catPoly 1).map (Int.castRingHom ℚ)).Gal ≃* Equiv.Perm (Fin 1)) := by
  let f : ℚ[X] := (catPoly 1).map (Int.castRingHom ℚ)
  have hf : f = X + 1 := by simp [f, catPoly_1]
  have : Fact (f.map (algebraMap ℚ f.SplittingField)).Splits :=
    ⟨Polynomial.SplittingField.splits f⟩
  have hinj : Function.Injective (Polynomial.Gal.galActionHom f f.SplittingField) :=
    Polynomial.Gal.galActionHom_injective f f.SplittingField
  have hsub_roots : Subsingleton (f.rootSet f.SplittingField) := by
    refine ⟨fun a b => Subtype.ext ?_⟩
    have ha := (Polynomial.mem_rootSet.mp a.2).2
    have hb := (Polynomial.mem_rootSet.mp b.2).2
    simp only [hf, map_add, Polynomial.aeval_X, map_one] at ha hb
    linear_combination ha - hb
  have hsub_gal : Subsingleton f.Gal :=
    ⟨fun x y => hinj (Subsingleton.elim _ _)⟩
  exact ⟨{
    toFun := fun _ => 1
    invFun := fun _ => 1
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := fun _ => Subsingleton.elim _ _
    map_mul' := fun _ _ => Subsingleton.elim _ _ }⟩

private def permCongrMulEquiv {α β : Type*} (e : α ≃ β) :
    Equiv.Perm α ≃* Equiv.Perm β where
  toEquiv := Equiv.permCongr e
  map_mul' σ τ := by
    ext x
    simp [Equiv.permCongr_apply]

private noncomputable def galRootPermHom (f : ℚ[X]) :
    f.Gal →* Equiv.Perm (f.rootSet f.SplittingField) :=
  @MulAction.toPermHom f.Gal (f.rootSet f.SplittingField) _ (Polynomial.Gal.galActionAux f)

private lemma galRootPermHom_injective (f : ℚ[X]) :
    Function.Injective (galRootPermHom f) := by
  rw [injective_iff_map_eq_one]
  intro τ hτ
  apply Polynomial.Gal.ext
  intro x hx
  have key := Equiv.Perm.ext_iff.mp hτ ⟨x, hx⟩
  exact Subtype.ext_iff.mp key

private lemma gal_catPoly_2 :
    Nonempty (((catPoly 2).map (Int.castRingHom ℚ)).Gal ≃* Equiv.Perm (Fin 2)) := by
  classical
  let f : ℚ[X] := (catPoly 2).map (Int.castRingHom ℚ)
  have hfmon : f.Monic := (catPoly_monic 2).map _
  have hfdeg : f.natDegree = 2 := by
    rw [(catPoly_monic 2).natDegree_map, catPoly_natDegree]
  have hfirr : Irreducible f :=
    irred_rat_of_irredMod (catPoly_monic 2) Nat.prime_three irredMod_catPoly_2
  have hfsep : f.Separable := hfirr.separable
  let E := f.SplittingField
  have hsplits : (f.map (algebraMap ℚ E)).Splits := Polynomial.SplittingField.splits f
  have : Polynomial.IsSplittingField ℚ E f := Polynomial.IsSplittingField.splittingField f
  have : IsGalois ℚ E := IsGalois.of_separable_splitting_field hfsep
  have hrcard : Fintype.card (f.rootSet E) = 2 := by
    have hset : f.rootSet E = ((f.map (algebraMap ℚ E)).roots.toFinset : Set E) := by
      simp [Polynomial.rootSet_def]
    have hnodup : (f.map (algebraMap ℚ E)).roots.Nodup := Polynomial.nodup_roots hfsep.map
    have hnc : Nat.card (f.rootSet E) = 2 := by
      rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset,
        Multiset.toFinset_card_of_nodup hnodup, ← hsplits.natDegree_eq_card_roots,
        hfmon.natDegree_map, hfdeg]
    rwa [Nat.card_eq_fintype_card] at hnc
  obtain ⟨eR⟩ := Fintype.truncEquivFinOfCardEq hrcard
  let ψ : f.Gal →* Equiv.Perm (Fin 2) :=
    (permCongrMulEquiv eR).toMonoidHom.comp (galRootPermHom f)
  have hψ_inj : Function.Injective ψ :=
    (permCongrMulEquiv eR).injective.comp (galRootPermHom_injective f)
  have hperm2 : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    decide
  have hcard_le : Nat.card f.Gal ≤ 2 := by
    calc
      Nat.card f.Gal ≤ Nat.card (Equiv.Perm (Fin 2)) := Nat.card_le_card_of_injective ψ hψ_inj
      _ = 2 := by rw [Nat.card_eq_fintype_card, hperm2]
  let α : E := (eR.symm 0).val
  have hα_aeval : Polynomial.aeval α f = 0 := (Polynomial.mem_rootSet.mp (eR.symm 0).2).2
  have hα_int : IsIntegral ℚ α := ⟨f, hfmon, by simpa [Polynomial.aeval_def] using hα_aeval⟩
  have hmin : minpoly ℚ α = f := (minpoly.eq_of_irreducible_of_monic hfirr hα_aeval hfmon).symm
  let L := IntermediateField.adjoin ℚ ({α} : Set E)
  have hLdeg : Module.finrank ℚ L = 2 := by
    rw [IntermediateField.adjoin.finrank hα_int, hmin, hfdeg]
  have hdvd : 2 ∣ Module.finrank ℚ E := by
    rw [← hLdeg]
    exact ⟨Module.finrank L E, (Module.finrank_mul_finrank ℚ L E).symm⟩
  have hcard_gal : Nat.card f.Gal = Module.finrank ℚ E :=
    IsGalois.card_aut_eq_finrank ℚ E
  have hpos : 0 < Nat.card f.Gal := Nat.card_pos
  have hcard_eq : Nat.card f.Gal = 2 := by
    rw [hcard_gal] at hcard_le hpos ⊢
    rcases hdvd with ⟨k, hk⟩
    omega
  have hbij : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, by
      rw [← Nat.card_eq_fintype_card, hcard_eq, hperm2]⟩
  exact ⟨MulEquiv.ofBijective ψ hbij⟩

private lemma perm_fin3_cube_sign (π : Equiv.Perm (Fin 3)) (h : π ^ 3 = 1) :
    Equiv.Perm.sign π = 1 := by
  revert π h
  decide

private lemma gal_catPoly_3 :
    Nonempty (((catPoly 3).map (Int.castRingHom ℚ)).Gal ≃* Equiv.Perm (Fin 3)) := by
  classical
  let f : ℚ[X] := (catPoly 3).map (Int.castRingHom ℚ)
  have hfmon : f.Monic := (catPoly_monic 3).map _
  have hfdeg : f.natDegree = 3 := by
    rw [(catPoly_monic 3).natDegree_map, catPoly_natDegree]
  have hfirr : Irreducible f :=
    irred_rat_of_irredMod (catPoly_monic 3) Nat.prime_two irredMod_catPoly_3
  have hfsep : f.Separable := hfirr.separable
  let E := f.SplittingField
  have hsplits : (f.map (algebraMap ℚ E)).Splits := Polynomial.SplittingField.splits f
  have : Polynomial.IsSplittingField ℚ E f := Polynomial.IsSplittingField.splittingField f
  have : IsGalois ℚ E := IsGalois.of_separable_splitting_field hfsep
  have hrcard : Fintype.card (f.rootSet E) = 3 := by
    have hset : f.rootSet E = ((f.map (algebraMap ℚ E)).roots.toFinset : Set E) := by
      simp [Polynomial.rootSet_def]
    have hnodup : (f.map (algebraMap ℚ E)).roots.Nodup := Polynomial.nodup_roots hfsep.map
    have hnc : Nat.card (f.rootSet E) = 3 := by
      rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset,
        Multiset.toFinset_card_of_nodup hnodup, ← hsplits.natDegree_eq_card_roots,
        hfmon.natDegree_map, hfdeg]
    rwa [Nat.card_eq_fintype_card] at hnc
  obtain ⟨eR⟩ := Fintype.truncEquivFinOfCardEq hrcard
  let ψ : f.Gal →* Equiv.Perm (Fin 3) :=
    (permCongrMulEquiv eR).toMonoidHom.comp (galRootPermHom f)
  have hψ_inj : Function.Injective ψ :=
    (permCongrMulEquiv eR).injective.comp (galRootPermHom_injective f)
  have hperm3 : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    decide
  have hcard_le : Nat.card f.Gal ≤ 6 := by
    calc
      Nat.card f.Gal ≤ Nat.card (Equiv.Perm (Fin 3)) := Nat.card_le_card_of_injective ψ hψ_inj
      _ = 6 := by rw [Nat.card_eq_fintype_card, hperm3]
  let r : Fin 3 → E := fun i => (eR.symm i).val
  have hr_root : ∀ i : Fin 3, (f.map (algebraMap ℚ E)).IsRoot (r i) := fun i => by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (Polynomial.mem_rootSet.mp (eR.symm i).2).2
  have hr_inj : Function.Injective r :=
    Subtype.val_injective.comp eR.symm.injective
  have hα_aeval : Polynomial.aeval (r 0) f = 0 :=
    (Polynomial.mem_rootSet.mp (eR.symm 0).2).2
  have hα_int : IsIntegral ℚ (r 0) := ⟨f, hfmon, by simpa [Polynomial.aeval_def] using hα_aeval⟩
  have hmin : minpoly ℚ (r 0) = f := (minpoly.eq_of_irreducible_of_monic hfirr hα_aeval hfmon).symm
  let L := IntermediateField.adjoin ℚ ({r 0} : Set E)
  have hLdeg : Module.finrank ℚ L = 3 := by
    rw [IntermediateField.adjoin.finrank hα_int, hmin, hfdeg]
  have hdvd : 3 ∣ Module.finrank ℚ E := by
    rw [← hLdeg]
    exact ⟨Module.finrank L E, (Module.finrank_mul_finrank ℚ L E).symm⟩
  have hcard_gal : Nat.card f.Gal = Module.finrank ℚ E :=
    IsGalois.card_aut_eq_finrank ℚ E
  have hpos : 0 < Nat.card f.Gal := Nat.card_pos
  have hcard_eq : Nat.card f.Gal = 6 := by
    by_contra hne6
    have hcard3 : Fintype.card f.Gal = 3 := by
      rw [Nat.card_eq_fintype_card] at hcard_le hpos hne6 hcard_gal
      rw [hcard_gal] at hcard_le hpos hne6
      rcases hdvd with ⟨k, hk⟩
      omega
    set Δ : E := (r 0 - r 1) * (r 0 - r 2) * (r 1 - r 2)
    have hτ_r : ∀ (τ : f.Gal) (i : Fin 3), τ (r i) = r (ψ τ i) := by
      intro τ i
      have hψapp : ψ τ i = eR (galRootPermHom f τ (eR.symm i)) := rfl
      simp only [r, hψapp, Equiv.symm_apply_apply]
      rfl
    have hfix : ∀ τ : f.Gal, τ Δ = Δ := by
      intro τ
      have hpow3 : τ ^ 3 = 1 := by
        rw [← hcard3]
        exact pow_card_eq_one
      have hψ3 : ψ τ ^ 3 = 1 := by rw [← map_pow, hpow3, map_one]
      have hsign : Equiv.Perm.sign (ψ τ) = 1 := perm_fin3_cube_sign (ψ τ) hψ3
      have hcases : (ψ τ 0 = 0 ∧ ψ τ 1 = 1 ∧ ψ τ 2 = 2) ∨
          (ψ τ 0 = 1 ∧ ψ τ 1 = 2 ∧ ψ τ 2 = 0) ∨
          (ψ τ 0 = 2 ∧ ψ τ 1 = 0 ∧ ψ τ 2 = 1) := by
        have hdec : ∀ π : Equiv.Perm (Fin 3), Equiv.Perm.sign π = 1 →
            (π 0 = 0 ∧ π 1 = 1 ∧ π 2 = 2) ∨
            (π 0 = 1 ∧ π 1 = 2 ∧ π 2 = 0) ∨
            (π 0 = 2 ∧ π 1 = 0 ∧ π 2 = 1) := by decide
        exact hdec (ψ τ) hsign
      simp only [Δ, map_mul, map_sub, hτ_r]
      rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
        rw [h0, h1, h2] <;> ring
    have hmem_bot : Δ ∈ (⊥ : IntermediateField ℚ E) := by
      have htop : IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[ℚ] E)) = ⊥ :=
        IsGalois.fixedField_top
      rw [← htop, IntermediateField.mem_fixedField_iff]
      intro τ _
      exact hfix τ
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hmem_bot
    have hfEmon : (f.map (algebraMap ℚ E)).Monic := hfmon.map _
    have hfEdeg : (f.map (algebraMap ℚ E)).natDegree = 3 := by
      rw [hfmon.natDegree_map, hfdeg]
    have hfact : f.map (algebraMap ℚ E) = (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2)) :=
      monic_cubic_factor_of_three_roots hfEmon hfEdeg (hr_root 0) (hr_root 1) (hr_root 2)
        (fun h => absurd (hr_inj h) (by decide))
        (fun h => absurd (hr_inj h) (by decide))
        (fun h => absurd (hr_inj h) (by decide))
    have hfE_exp : f.map (algebraMap ℚ E) = X ^ 3 + X ^ 2 + C 2 * X + C 5 := by
      simp only [f, catPoly_3, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_ofNat, Polynomial.C_ofNat]
    have hpoly_eq : (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2)) =
        X ^ 3 + C (-(r 0 + r 1 + r 2)) * X ^ 2 +
        C (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) * X + C (-(r 0 * r 1 * r 2)) := by
      simp only [map_neg, map_add, map_mul]
      ring
    rw [hfE_exp, hpoly_eq] at hfact
    have he1 : r 0 + r 1 + r 2 = (-1 : E) := by
      have h := congrArg (fun P : E[X] => P.coeff 2) hfact
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h
      linear_combination h
    have he2 : r 0 * r 1 + r 0 * r 2 + r 1 * r 2 = (2 : E) := by
      have h := congrArg (fun P : E[X] => P.coeff 1) hfact
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h
      exact h.symm
    have he3 : r 0 * r 1 * r 2 = (-5 : E) := by
      have h := congrArg (fun P : E[X] => P.coeff 0) hfact
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h
      linear_combination h
    have hΔsq : Δ ^ 2 = (-543 : E) := cubic_cat3_disc_eval he1 he2 he3
    have hqsq : algebraMap ℚ E (q ^ 2) = algebraMap ℚ E (-543) := by
      rw [map_pow, hq, hΔsq, map_neg, map_ofNat]
    have hqeq : q ^ 2 = (-543 : ℚ) := (algebraMap ℚ E).injective hqsq
    nlinarith [sq_nonneg q]
  have hbij : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, by
      rw [← Nat.card_eq_fintype_card, hcard_eq, hperm3]⟩
  exact ⟨MulEquiv.ofBijective ψ hbij⟩

end

theorem main : H1 → H2 → (
    (∀ n : ℕ, 0 < n → ∃ p : ℕ, p.Prime ∧ p ≤ n ^ 2 + n + 5 ∧ IrredMod (catPoly n) p) ∧
    (∀ n : ℕ, 0 < n →
    Nonempty (((catPoly n).map (Int.castRingHom ℚ)).Gal ≃* Equiv.Perm (Fin n))) ∧
    (∀ n : ℕ, 0 < n →
    ((∃ p : ℕ, p.Prime ∧ IrredMod (binomPoly n) p) ↔ ¬ ∃ k : ℕ, 0 < k ∧ n = 2 * k * (k + 1))) ∧
    (∀ n : ℕ, 0 < n → ∃ p : ℕ, p.Prime ∧ p ≤ n ^ 2 + n + 5 ∧ IrredMod (trinomPoly n) p)) := by
  intro h1 h2
  rcases h1 with ⟨hcat5, hbin5, htri5⟩
  have hcat_all : ∀ n : ℕ, 0 < n →
      ∃ p : ℕ, p.Prime ∧ p ≤ n ^ 2 + n + 5 ∧ IrredMod (catPoly n) p := by
    intro n hn
    by_cases h5 : 5 ≤ n
    · exact hcat5 n h5
    · interval_cases n
      · exact ⟨2, Nat.prime_two, by omega, irredMod_catPoly_1⟩
      · exact ⟨3, Nat.prime_three, by omega, irredMod_catPoly_2⟩
      · exact ⟨2, Nat.prime_two, by omega, irredMod_catPoly_3⟩
      · exact ⟨3, Nat.prime_three, by omega, irredMod_catPoly_4⟩
  refine ⟨hcat_all, ?_, ?_, ?_⟩
  · intro n hn
    by_cases h4 : 4 ≤ n
    · obtain ⟨p, hp, _, hirr⟩ := hcat_all n hn
      exact h2 n h4 (irred_rat_of_irredMod (catPoly_monic n) hp hirr)
    · interval_cases n
      · exact gal_catPoly_1
      · exact gal_catPoly_2
      · exact gal_catPoly_3
  · intro n hn
    by_cases h5 : 5 ≤ n
    · exact hbin5 n h5 (not_irredMod_binomPoly_two (by omega))
    · interval_cases n
      · constructor
        · intro _ ⟨k, hk, heq⟩; nlinarith
        · intro _; exact ⟨2, Nat.prime_two, irredMod_binomPoly_1⟩
      · constructor
        · intro _ ⟨k, hk, heq⟩; nlinarith
        · intro _; exact ⟨11, by norm_num, irredMod_binomPoly_2⟩
      · constructor
        · intro _ ⟨k, hk, heq⟩; nlinarith
        · intro _; exact ⟨11, by norm_num, irredMod_binomPoly_3⟩
      · constructor
        · rintro ⟨p, hp, hirr⟩
          exact absurd hirr (not_irredMod_binomPoly_four p hp)
        · intro hne
          exact absurd ⟨1, by omega, by omega⟩ hne
  · intro n hn
    by_cases h5 : 5 ≤ n
    · exact htri5 n h5
    · interval_cases n
      · exact ⟨2, Nat.prime_two, by omega, irredMod_trinomPoly_1⟩
      · exact ⟨2, Nat.prime_two, by omega, irredMod_trinomPoly_2⟩
      · exact ⟨17, by norm_num, by omega, irredMod_trinomPoly_3⟩
      · exact ⟨2, Nat.prime_two, by omega, irredMod_trinomPoly_4⟩

end OMA.R_oeis_a224416_R1
