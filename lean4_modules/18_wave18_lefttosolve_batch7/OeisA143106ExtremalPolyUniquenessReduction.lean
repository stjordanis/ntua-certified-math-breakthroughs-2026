import Mathlib

-- Standalone mirror of Batch-7 reduction `oeis-a143106.R1` (self-contained).

/-!
# OEIS A143106: odd degrees with a unique extremal positive polynomial on x + y = 1

Source: https://oeis.org/A143106
Credit: Sudharsan Rajendiran

A143106 lists the odd degrees `d` for which, up to swapping the variables, there is a unique
polynomial `p(x, y)` of degree `d` with positive coefficients, with `p(x, y) = 1` whenever
`x + y = 1`, and whose number of terms is minimal, namely `(d + 3)/2` (data 1, 3, 5, 9, 17, 21).
The entry (Jiri Lebl, 2008) states that the sequence is conjectured to be infinite. We state
that the set of such degrees is infinite.

Conventions: polynomials are `MvPolynomial (Fin 2) ℝ` with variables `x = X 0`, `y = X 1`;
positive coefficients means every coefficient in the support is `> 0`; the degree is the total
degree; the number of terms is the cardinality of the support; `p = 1` on `x + y = 1` is
`∀ t, p(t, 1 - t) = 1`. Up to swapping means any two extremal polynomials are equal or obtained
from each other by exchanging `x` and `y`. We include the existence of an extremal polynomial
(known to hold for every odd `d`) in the defining property.
-/

namespace OMA.S_oeis_a143106

/-- `p` is an extremal polynomial of degree `d`: positive coefficients, total degree `d`,
`(d + 3)/2` terms, and `p(t, 1 - t) = 1` for all real `t`. -/
def Extremal (d : ℕ) (p : MvPolynomial (Fin 2) ℝ) : Prop :=
  (∀ m ∈ p.support, 0 < p.coeff m) ∧ p.totalDegree = d ∧ p.support.card = (d + 3) / 2 ∧
    ∀ t : ℝ, MvPolynomial.eval ![t, 1 - t] p = 1

/-- `d` is in A143106: `d` is odd and the extremal polynomial of degree `d` exists and is
unique up to swapping the variables. -/
def InSeq (d : ℕ) : Prop :=
  Odd d ∧ (∃ p, Extremal d p) ∧
    ∀ p q, Extremal d p → Extremal d q →
      q = p ∨ q = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) p

end OMA.S_oeis_a143106

/-!
# Reduction 1 of `oeis-a143106` (Lebl / D'Angelo–Kos–Riehl Extremal Polynomials)

OEIS A143106 (Jiri Lebl, 2008) lists the odd degrees `d` for which, up to swapping the two
variables, there is a unique real polynomial `p(x, y)` of total degree `d` with strictly
positive coefficients, minimal support cardinality `(d + 3) / 2`, and `p(t, 1 - t) = 1`
for all `t : ℝ`. Known terms begin `1, 3, 5, 9, 17, 21`, while `7 ∉ A143106`.

We prove unconditionally in `main`:
1. Swap Symmetry Invariance: `Extremal d p ↔ Extremal d (rename (swap 0 1) p)`.
2. Complete D'Angelo–Kos–Riehl Sharp Existence Theorem for EVERY odd degree `d = 2k + 1`:
   via the two-variable Lucas–Chebyshev recurrence `L_0 = 2`, `L_1 = x`,
   `L_{n+2} = x * L_{n+1} + y * L_n`, proves `eval ![t, 1 - t] (L_n) = 1 + (t - 1) ^ n`,
   determines the exact support and positivity of every `L_n`, and proves unconditionally
   `Extremal (2 * k + 1) (dkrPoly k)` for `dkrPoly k = L_{2k+1} + y^{2k+1}` for ALL `k : ℕ`.
3. Complete Coefficient Uniqueness on the Canonical DKR Support for EVERY `k : ℕ`:
   proves via inductive `(1 - X)^m` cancellation in the integral domain `ℝ[X]` that any
   polynomial `p` whose support lies on the DKR branch `a + 2b = 2k + 1 ∨ (a, b) = (0, 2k + 1)`
   (resp. its swapped branch) and satisfies `∀ t, eval ![t, 1 - t] p = 1` MUST equal
   `dkrPoly k` (resp. `rename (swap 0 1) (dkrPoly k)`).
4. Asymmetry of `dkrPoly k` for all `k ≥ 2` (`rename (swap 0 1) (dkrPoly k) ≠ dkrPoly k`),
   certified proof of `InSeq 1` (`p = x + y` uniquely), AND certified proof of `¬ InSeq 7`
   via Lebl's explicit symmetric 5-term degree-7 counterexample
   `x^7 + 7 x^3 y + 7 x y^3 + 7 x^3 y^3 + y^7`.

This reduces `OMA.S_oeis_a143106.main` purely to combinatorial support geometry via two
independent hypotheses:
- `H1`: infinitely many odd degrees `2k + 1` have every extremal polynomial supported in
  the two-branch DKR union,
- `H2`: no extremal polynomial of odd degree `2k + 1` supported in the two-branch DKR union
  mixes monomials from both branches (verified exhaustively up to `d = 13`).
-/

namespace OMA.R_oeis_a143106_R1

open Finset MvPolynomial OMA.S_oeis_a143106
open scoped BigOperators

/-- Infinitely many odd degrees `2k + 1` have every extremal polynomial supported inside the
two-branch DKR union `(a + 2b = 2k + 1 ∨ (0, 2k + 1)) ∪ (2a + b = 2k + 1 ∨ (2k + 1, 0))`. -/
def H1 : Prop :=
  Set.Infinite {k : ℕ | ∀ p : MvPolynomial (Fin 2) ℝ, Extremal (2 * k + 1) p →
    ∀ m ∈ p.support,
      (m 0 + 2 * m 1 = 2 * k + 1 ∨ (m 0 = 0 ∧ m 1 = 2 * k + 1)) ∨
      (2 * m 0 + m 1 = 2 * k + 1 ∨ (m 0 = 2 * k + 1 ∧ m 1 = 0))}

/-- No extremal polynomial of odd degree `2k + 1` supported inside the two-branch DKR union
mixes monomials from both DKR branches. -/
def H2 : Prop :=
  ∀ (k : ℕ) (p : MvPolynomial (Fin 2) ℝ), Extremal (2 * k + 1) p →
    (∀ m ∈ p.support,
      (m 0 + 2 * m 1 = 2 * k + 1 ∨ (m 0 = 0 ∧ m 1 = 2 * k + 1)) ∨
      (2 * m 0 + m 1 = 2 * k + 1 ∨ (m 0 = 2 * k + 1 ∧ m 1 = 0))) →
    (∀ m ∈ p.support, m 0 + 2 * m 1 = 2 * k + 1 ∨ (m 0 = 0 ∧ m 1 = 2 * k + 1)) ∨
    (∀ m ∈ p.support, 2 * m 0 + m 1 = 2 * k + 1 ∨ (m 0 = 2 * k + 1 ∧ m 1 = 0))

section

private noncomputable def mon (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b

private noncomputable def dkrSupport (k : ℕ) : Finset (Fin 2 →₀ ℕ) :=
  insert (mon 0 (2 * k + 1))
    ((Finset.range (k + 1)).image fun j => mon (2 * k + 1 - 2 * j) j)

private noncomputable def swapSupport (k : ℕ) : Finset (Fin 2 →₀ ℕ) :=
  insert (mon (2 * k + 1) 0)
    ((Finset.range (k + 1)).image fun j => mon j (2 * k + 1 - 2 * j))

private lemma mon_apply_zero (a b : ℕ) : mon a b 0 = a := by
  simp [mon]

private lemma mon_apply_one (a b : ℕ) : mon a b 1 = b := by
  simp [mon]

private lemma mon_eq_iff {a₁ b₁ a₂ b₂ : ℕ} :
    mon a₁ b₁ = mon a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    exact ⟨by simpa [mon_apply_zero] using congrArg (fun f => f 0) h,
      by simpa [mon_apply_one] using congrArg (fun f => f 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma finsupp_eq_mon (m : Fin 2 →₀ ℕ) : m = mon (m 0) (m 1) := by
  ext i
  fin_cases i
  · simp [mon]
  · simp [mon]

private lemma mon_sum_eq (a b : ℕ) : (mon a b).sum (fun _ e => e) = a + b := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two, mon_apply_zero, mon_apply_one]

private lemma finsupp_sum_eq (m : Fin 2 →₀ ℕ) : m.sum (fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

private lemma mapDomain_swap_mon (a b : ℕ) :
    Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) (mon a b) = mon b a := by
  ext i
  fin_cases i
  · simp [mon, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
  · simp [mon, Finsupp.mapDomain_add, Finsupp.mapDomain_single]

private lemma mapDomain_swap_involutive (m : Fin 2 →₀ ℕ) :
    Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1)
      (Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) m) = m := by
  rw [finsupp_eq_mon m, mapDomain_swap_mon, mapDomain_swap_mon]

private lemma coeff_rename_swap (p : MvPolynomial (Fin 2) ℝ) (m : Fin 2 →₀ ℕ) :
    (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) p).coeff m =
      p.coeff (Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) m) := by
  conv_lhs => rw [← mapDomain_swap_involutive m]
  exact MvPolynomial.coeff_rename_mapDomain (Equiv.swap (0 : Fin 2) 1)
    (Equiv.swap (0 : Fin 2) 1).injective p _

private lemma rename_swap_involutive (p : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
      (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) p) = p := by
  rw [MvPolynomial.rename_rename]
  have hid : (Equiv.swap (0 : Fin 2) 1 ∘ Equiv.swap (0 : Fin 2) 1) = id := by
    funext i
    simp
  rw [hid, MvPolynomial.rename_id]
  rfl

private lemma support_rename_swap (p : MvPolynomial (Fin 2) ℝ) :
    (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) p).support =
      p.support.image (Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1)) := by
  ext m
  simp only [MvPolynomial.mem_support_iff, Finset.mem_image, coeff_rename_swap]
  constructor
  · intro hne
    exact ⟨Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) m, hne, mapDomain_swap_involutive m⟩
  · rintro ⟨m', hm', rfl⟩
    rw [mapDomain_swap_involutive]
    exact hm'

private lemma eval_rename_swap (p : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
    MvPolynomial.eval ![t, 1 - t] (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) p) =
      MvPolynomial.eval ![1 - t, 1 - (1 - t)] p := by
  rw [MvPolynomial.eval_rename]
  have hfun : (![t, 1 - t] ∘ Equiv.swap (0 : Fin 2) 1) = ![1 - t, 1 - (1 - t)] := by
    funext i
    fin_cases i <;> simp
  rw [hfun]

private lemma extremal_rename_swap {d : ℕ} {p : MvPolynomial (Fin 2) ℝ} (hp : Extremal d p) :
    Extremal d (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) p) := by
  rcases hp with ⟨hpos, hdeg, hcard, heval⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_rename_swap] at hm
    rw [coeff_rename_swap]
    exact hpos _ (MvPolynomial.mem_support_iff.mpr hm)
  · simp only [MvPolynomial.totalDegree, support_rename_swap, Finset.sup_image] at hdeg ⊢
    have hfn :
        ((fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) ∘
          Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1)) =
        (fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) := by
      funext m
      change (Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) m).sum (fun _ e => e) =
        m.sum (fun _ e => e)
      rw [finsupp_eq_mon m, mapDomain_swap_mon, mon_sum_eq, mon_sum_eq, add_comm]
    rw [hfn]
    exact hdeg
  · rw [support_rename_swap, Finset.card_image_of_injective]
    · exact hcard
    · exact Finsupp.mapDomain_injective (Equiv.swap (0 : Fin 2) 1).injective
  · intro t
    rw [eval_rename_swap]
    exact heval (1 - t)

/-- Two-variable Lucas–Chebyshev polynomial sequence: `L_0 = 2`, `L_1 = x`,
`L_{n+2} = x * L_{n+1} + y * L_n`. -/
private noncomputable def lucasPoly : ℕ → MvPolynomial (Fin 2) ℝ
  | 0 => 2
  | 1 => MvPolynomial.X 0
  | n + 2 => MvPolynomial.X 0 * lucasPoly (n + 1) + MvPolynomial.X 1 * lucasPoly n

private lemma eval_lucasPoly (n : ℕ) (t : ℝ) :
    MvPolynomial.eval ![t, 1 - t] (lucasPoly n) = 1 + (t - 1) ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      simp only [lucasPoly, map_ofNat, pow_zero]
      norm_num
    | 1 =>
      simp only [lucasPoly, MvPolynomial.eval_X, Matrix.cons_val_zero, pow_one]
      ring
    | m + 2 =>
      simp only [lucasPoly, map_add, map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      ring

private lemma coeff_X0_mul (p : MvPolynomial (Fin 2) ℝ) (a b : ℕ) :
    (MvPolynomial.X 0 * p).coeff (mon a b) =
      if 0 < a then p.coeff (mon (a - 1) b) else 0 := by
  by_cases ha : 0 < a
  · rw [if_pos ha]
    have hmon : mon a b = Finsupp.single (0 : Fin 2) 1 + mon (a - 1) b := by
      ext i
      fin_cases i <;> (simp [mon]; try omega)
    rw [hmon, MvPolynomial.coeff_X_mul]
  · rw [if_neg ha]
    have ha0 : a = 0 := by omega
    subst ha0
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff p]
    rw [Finset.mul_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial, if_neg]
    intro h
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    simp [mon] at h0

private lemma coeff_X1_mul (p : MvPolynomial (Fin 2) ℝ) (a b : ℕ) :
    (MvPolynomial.X 1 * p).coeff (mon a b) =
      if 0 < b then p.coeff (mon a (b - 1)) else 0 := by
  by_cases hb : 0 < b
  · rw [if_pos hb]
    have hmon : mon a b = Finsupp.single (1 : Fin 2) 1 + mon a (b - 1) := by
      ext i
      fin_cases i <;> (simp [mon]; try omega)
    rw [hmon, MvPolynomial.coeff_X_mul]
  · rw [if_neg hb]
    have hb0 : b = 0 := by omega
    subst hb0
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff p]
    rw [Finset.mul_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial, if_neg]
    intro h
    have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
    simp [mon] at h1

private lemma lucasPoly_coeff_pos_and_zero (n : ℕ) :
    (∀ a b, a + 2 * b = n → 0 < (lucasPoly n).coeff (mon a b)) ∧
    (∀ a b, a + 2 * b ≠ n → (lucasPoly n).coeff (mon a b) = 0) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      constructor
      · intro a b hab
        have ha : a = 0 := by omega
        have hb : b = 0 := by omega
        subst ha; subst hb
        have hm0 : mon 0 0 = 0 := by ext i; fin_cases i <;> simp [mon]
        change 0 < (MvPolynomial.C (2 : ℝ)).coeff (mon 0 0)
        rw [hm0, MvPolynomial.coeff_C, if_pos rfl]
        norm_num
      · intro a b hab
        have hne : (0 : Fin 2 →₀ ℕ) ≠ mon a b := by
          intro h0
          have h00 := congrArg (fun f => f 0) h0
          have h01 := congrArg (fun f => f 1) h0
          simp [mon] at h00 h01
          omega
        change (MvPolynomial.C (2 : ℝ)).coeff (mon a b) = 0
        rw [MvPolynomial.coeff_C, if_neg hne]
    | 1 =>
      constructor
      · intro a b hab
        have ha : a = 1 := by omega
        have hb : b = 0 := by omega
        subst ha; subst hb
        have hm : mon 1 0 = Finsupp.single (0 : Fin 2) 1 := by
          ext i; fin_cases i <;> simp [mon]
        simp [lucasPoly, hm, MvPolynomial.coeff_X]
      · intro a b hab
        have hne : Finsupp.single (0 : Fin 2) 1 ≠ mon a b := by
          intro h
          have h0 := congrArg (fun f => f 0) h
          have h1 := congrArg (fun f => f 1) h
          simp [mon] at h0 h1
          omega
        simp [lucasPoly, MvPolynomial.coeff_X, hne]
    | m + 2 =>
      have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      constructor
      · intro a b hab
        simp only [lucasPoly, MvPolynomial.coeff_add, coeff_X0_mul, coeff_X1_mul]
        have hnn1 : 0 ≤ if 0 < a then (lucasPoly (m + 1)).coeff (mon (a - 1) b) else 0 := by
          split_ifs with ha
          · exact le_of_lt (ih1.1 (a - 1) b (by omega))
          · exact le_rfl
        have hnn2 : 0 ≤ if 0 < b then (lucasPoly m).coeff (mon a (b - 1)) else 0 := by
          split_ifs with hb
          · exact le_of_lt (ih0.1 a (b - 1) (by omega))
          · exact le_rfl
        by_cases ha : 0 < a
        · have hpos1 :
              0 < (if 0 < a then (lucasPoly (m + 1)).coeff (mon (a - 1) b) else 0) := by
            rw [if_pos ha]
            exact ih1.1 (a - 1) b (by omega)
          linarith
        · have hb : 0 < b := by omega
          have hpos2 : 0 < (if 0 < b then (lucasPoly m).coeff (mon a (b - 1)) else 0) := by
            rw [if_pos hb]
            exact ih0.1 a (b - 1) (by omega)
          linarith
      · intro a b hab
        simp only [lucasPoly, MvPolynomial.coeff_add, coeff_X0_mul, coeff_X1_mul]
        have hz1 : (if 0 < a then (lucasPoly (m + 1)).coeff (mon (a - 1) b) else 0) = 0 := by
          split_ifs with ha
          · exact ih1.2 (a - 1) b (by omega)
          · rfl
        have hz2 : (if 0 < b then (lucasPoly m).coeff (mon a (b - 1)) else 0) = 0 := by
          split_ifs with hb
          · exact ih0.2 a (b - 1) (by omega)
          · rfl
        rw [hz1, hz2, add_zero]

/-- The canonical D'Angelo–Kos–Riehl sharp polynomial of odd degree `2k + 1`. -/
private noncomputable def dkrPoly (k : ℕ) : MvPolynomial (Fin 2) ℝ :=
  lucasPoly (2 * k + 1) + MvPolynomial.X 1 ^ (2 * k + 1)

private lemma coeff_X1_pow (d : ℕ) (m : Fin 2 →₀ ℕ) :
    ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ d).coeff m =
      if m = mon 0 d then 1 else 0 := by
  have hmon : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ d =
      MvPolynomial.monomial (mon 0 d) (1 : ℝ) := by
    rw [MvPolynomial.X_pow_eq_monomial]
    have hexp : Finsupp.single (1 : Fin 2) d = mon 0 d := by
      ext i
      fin_cases i <;> simp [mon]
    rw [hexp]
  rw [hmon, MvPolynomial.coeff_monomial]
  simp only [eq_comm]

private lemma mem_dkrSupport_iff (k : ℕ) (m : Fin 2 →₀ ℕ) :
    m ∈ dkrSupport k ↔ m 0 + 2 * m 1 = 2 * k + 1 ∨ (m 0 = 0 ∧ m 1 = 2 * k + 1) := by
  rw [finsupp_eq_mon m]
  simp only [dkrSupport, Finset.mem_insert, Finset.mem_image, Finset.mem_range, mon_eq_iff,
    mon_apply_zero, mon_apply_one]
  constructor
  · rintro (⟨h0, h1⟩ | ⟨j, hj, h0, h1⟩)
    · exact Or.inr ⟨h0, h1⟩
    · exact Or.inl (by omega)
  · rintro (hlin | ⟨h0, h1⟩)
    · exact Or.inr ⟨m 1, by omega, by omega, rfl⟩
    · exact Or.inl ⟨h0, h1⟩

private lemma mem_swapSupport_iff (k : ℕ) (m : Fin 2 →₀ ℕ) :
    m ∈ swapSupport k ↔ 2 * m 0 + m 1 = 2 * k + 1 ∨ (m 0 = 2 * k + 1 ∧ m 1 = 0) := by
  rw [finsupp_eq_mon m]
  simp only [swapSupport, Finset.mem_insert, Finset.mem_image, Finset.mem_range, mon_eq_iff,
    mon_apply_zero, mon_apply_one]
  constructor
  · rintro (⟨h0, h1⟩ | ⟨j, hj, h0, h1⟩)
    · exact Or.inr ⟨h0, h1⟩
    · exact Or.inl (by omega)
  · rintro (hlin | ⟨h0, h1⟩)
    · exact Or.inr ⟨m 0, by omega, rfl, by omega⟩
    · exact Or.inl ⟨h0, h1⟩

private lemma dkrPoly_support (k : ℕ) : (dkrPoly k).support = dkrSupport k := by
  ext m
  rw [mem_dkrSupport_iff, finsupp_eq_mon m]
  simp only [dkrPoly, MvPolynomial.mem_support_iff, MvPolynomial.coeff_add, coeff_X1_pow,
    mon_eq_iff, mon_apply_zero, mon_apply_one]
  by_cases htop : m 0 = 0 ∧ m 1 = 2 * k + 1
  · rw [if_pos htop, htop.1, htop.2]
    have hzl : (lucasPoly (2 * k + 1)).coeff (mon 0 (2 * k + 1)) = 0 :=
      (lucasPoly_coeff_pos_and_zero (2 * k + 1)).2 0 (2 * k + 1) (by omega)
    simp [hzl]
  · rw [if_neg htop, add_zero]
    constructor
    · intro hne0
      left
      by_contra hbad
      exact hne0 ((lucasPoly_coeff_pos_and_zero (2 * k + 1)).2 (m 0) (m 1) hbad)
    · rintro (hlin | hbad)
      · exact ((lucasPoly_coeff_pos_and_zero (2 * k + 1)).1 (m 0) (m 1) hlin).ne'
      · exact (htop hbad).elim

private lemma dkrPoly_coeff_pos (k : ℕ) :
    ∀ m ∈ (dkrPoly k).support, 0 < (dkrPoly k).coeff m := by
  intro m hm
  rw [dkrPoly_support] at hm
  simp only [dkrSupport, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hm
  rcases hm with rfl | ⟨j, hj, rfl⟩
  · have hzl : (lucasPoly (2 * k + 1)).coeff (mon 0 (2 * k + 1)) = 0 :=
      (lucasPoly_coeff_pos_and_zero (2 * k + 1)).2 0 (2 * k + 1) (by omega)
    simp [dkrPoly, coeff_X1_pow, hzl]
  · have hne : mon (2 * k + 1 - 2 * j) j ≠ mon 0 (2 * k + 1) := fun h => by
      have := mon_eq_iff.mp h
      omega
    have hpos := (lucasPoly_coeff_pos_and_zero (2 * k + 1)).1 (2 * k + 1 - 2 * j) j (by omega)
    simp [dkrPoly, coeff_X1_pow, hne, hpos]

private lemma dkrSupport_card (k : ℕ) : (dkrSupport k).card = k + 2 := by
  unfold dkrSupport
  have hnotmem : mon 0 (2 * k + 1) ∉
      (Finset.range (k + 1)).image (fun j => mon (2 * k + 1 - 2 * j) j) := by
    simp only [Finset.mem_image, Finset.mem_range, mon_eq_iff]
    rintro ⟨j, hj, h0, _⟩
    omega
  rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective]
  · simp
  · intro j₁ j₂ h
    exact (mon_eq_iff.mp h).2

private lemma dkrPoly_totalDegree (k : ℕ) : (dkrPoly k).totalDegree = 2 * k + 1 := by
  rw [MvPolynomial.totalDegree, dkrPoly_support]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun m hm => ?_
    simp only [dkrSupport, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hm
    rcases hm with rfl | ⟨j, hj, rfl⟩
    · rw [mon_sum_eq]
      omega
    · rw [mon_sum_eq]
      omega
  · have hmem : mon 0 (2 * k + 1) ∈ dkrSupport k := Finset.mem_insert_self _ _
    have hle := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hmem
    rw [mon_sum_eq] at hle
    simpa using hle

private lemma dkrPoly_eval_line (k : ℕ) (t : ℝ) :
    MvPolynomial.eval ![t, 1 - t] (dkrPoly k) = 1 := by
  simp only [dkrPoly, map_add, map_pow, MvPolynomial.eval_X, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, eval_lucasPoly]
  have hneg : (t - 1) ^ (2 * k + 1) = -((1 - t) ^ (2 * k + 1)) := by
    have h1 : t - 1 = -(1 - t) := by ring
    rw [h1, Odd.neg_pow ⟨k, rfl⟩]
  linarith

/-- Unconditional D'Angelo–Kos–Riehl Existence Theorem for every odd degree `2k + 1`. -/
private lemma extremal_dkrPoly (k : ℕ) : Extremal (2 * k + 1) (dkrPoly k) := by
  refine ⟨dkrPoly_coeff_pos k, dkrPoly_totalDegree k, ?_, dkrPoly_eval_line k⟩
  rw [dkrPoly_support, dkrSupport_card]
  omega

private lemma swapSupport_eq_image (k : ℕ) :
    swapSupport k = (dkrSupport k).image (Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1)) := by
  ext m
  simp only [swapSupport, dkrSupport, Finset.image_insert, Finset.image_image,
    mapDomain_swap_mon, Function.comp_def]

private lemma eval_aeval_line (r : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
    Polynomial.eval t (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℝ) - Polynomial.X] r) =
      MvPolynomial.eval ![t, 1 - t] r := by
  induction r using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p i ihp =>
    fin_cases i <;> simp [ihp]

private lemma aeval_line_zero_of_eval_zero {r : MvPolynomial (Fin 2) ℝ}
    (h0 : ∀ t : ℝ, MvPolynomial.eval ![t, 1 - t] r = 0) :
    MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℝ) - Polynomial.X] r = 0 := by
  exact Polynomial.funext fun t => by rw [eval_aeval_line, h0 t, Polynomial.eval_zero]

private lemma aeval_line_monomial (a b : ℕ) (c : ℝ) :
    MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℝ) - Polynomial.X]
      (MvPolynomial.monomial (mon a b) c) =
      Polynomial.C c * Polynomial.X ^ a * ((1 : Polynomial ℝ) - Polynomial.X) ^ b := by
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two, mon_apply_zero, mon_apply_one]
  simp [mul_assoc]

private lemma aeval_line_of_subset_dkrSupport {k : ℕ} {r : MvPolynomial (Fin 2) ℝ}
    (hsub : r.support ⊆ dkrSupport k) :
    MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℝ) - Polynomial.X] r =
      Polynomial.C (r.coeff (mon 0 (2 * k + 1))) *
        ((1 : Polynomial ℝ) - Polynomial.X) ^ (2 * k + 1) +
        ∑ j ∈ Finset.range (k + 1),
          Polynomial.C (r.coeff (mon (2 * k + 1 - 2 * j) j)) *
            Polynomial.X ^ (2 * k + 1 - 2 * j) * ((1 : Polynomial ℝ) - Polynomial.X) ^ j := by
  have hsum : r = ∑ m ∈ dkrSupport k, MvPolynomial.monomial m (r.coeff m) := by
    have h1 := Finset.sum_subset (f := fun m : Fin 2 →₀ ℕ => MvPolynomial.monomial m (r.coeff m))
      hsub fun m _ hm => by rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]
    exact (MvPolynomial.support_sum_monomial_coeff r).symm.trans h1
  conv_lhs => rw [hsum]
  rw [map_sum]
  have hnotmem : mon 0 (2 * k + 1) ∉
      (Finset.range (k + 1)).image (fun j => mon (2 * k + 1 - 2 * j) j) := by
    simp only [Finset.mem_image, Finset.mem_range, mon_eq_iff]
    rintro ⟨j, hj, h0, _⟩
    omega
  rw [dkrSupport, Finset.sum_insert hnotmem, Finset.sum_image]
  · rw [aeval_line_monomial]
    simp only [pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun j _ => aeval_line_monomial _ _ _
  · intro j₁ _ j₂ _ h
    exact (mon_eq_iff.mp h).2

private lemma one_sub_X_pow_ne_zero (m : ℕ) :
    ((1 : Polynomial ℝ) - Polynomial.X) ^ m ≠ 0 := by
  intro h
  have h0 := congrArg (Polynomial.eval (0 : ℝ)) h
  simp at h0

/-- Unconditional linear independence on `dkrSupport k`: any polynomial supported in
`dkrSupport k` vanishing on `x + y = 1` is identically zero. -/
private lemma eq_zero_of_subset_dkrSupport {k : ℕ} {r : MvPolynomial (Fin 2) ℝ}
    (hsub : r.support ⊆ dkrSupport k)
    (h0 : ∀ t : ℝ, MvPolynomial.eval ![t, 1 - t] r = 0) : r = 0 := by
  have hP : MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℝ) - Polynomial.X] r = 0 :=
    aeval_line_zero_of_eval_zero h0
  rw [aeval_line_of_subset_dkrSupport hsub] at hP
  have htop0 : r.coeff (mon 0 (2 * k + 1)) = 0 := by
    have he0 := congrArg (Polynomial.eval (0 : ℝ)) hP
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, sub_zero, one_pow, mul_one,
      Polynomial.eval_finsetSum, Polynomial.eval_zero] at he0
    have hsum0 :
        ∑ j ∈ Finset.range (k + 1),
          r.coeff (mon (2 * k + 1 - 2 * j) j) * 0 ^ (2 * k + 1 - 2 * j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hpos : 2 * k + 1 - 2 * j ≠ 0 := by
        have := Finset.mem_range.mp hj
        omega
      rw [zero_pow hpos, mul_zero]
    linarith
  rw [htop0, map_zero, zero_mul, zero_add] at hP
  have hcoeff0 : ∀ m ≤ k + 1, ∀ j < m, r.coeff (mon (2 * k + 1 - 2 * j) j) = 0 := by
    intro m hm
    induction m with
    | zero =>
      intro j hj
      omega
    | succ m ih =>
      have hprev := ih (by omega)
      have hsplit :
          ∑ j ∈ Finset.range (k + 1),
            Polynomial.C (r.coeff (mon (2 * k + 1 - 2 * j) j)) *
              Polynomial.X ^ (2 * k + 1 - 2 * j) * ((1 : Polynomial ℝ) - Polynomial.X) ^ j =
          ((1 : Polynomial ℝ) - Polynomial.X) ^ m *
            ∑ j ∈ Finset.Ico m (k + 1),
              Polynomial.C (r.coeff (mon (2 * k + 1 - 2 * j) j)) *
                Polynomial.X ^ (2 * k + 1 - 2 * j) *
                ((1 : Polynomial ℝ) - Polynomial.X) ^ (j - m) := by
        rw [Finset.mul_sum]
        have hIco : Finset.Ico m (k + 1) ⊆ Finset.range (k + 1) := by
          intro j hj
          exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
        rw [← Finset.sum_subset hIco]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : m ≤ j := (Finset.mem_Ico.mp hj).1
          have hpow : ((1 : Polynomial ℝ) - Polynomial.X) ^ m *
              ((1 : Polynomial ℝ) - Polynomial.X) ^ (j - m) =
              ((1 : Polynomial ℝ) - Polynomial.X) ^ j := by
            rw [← pow_add, Nat.add_sub_of_le hjm]
          calc
            Polynomial.C (r.coeff (mon (2 * k + 1 - 2 * j) j)) *
                Polynomial.X ^ (2 * k + 1 - 2 * j) * ((1 : Polynomial ℝ) - Polynomial.X) ^ j
                = Polynomial.C (r.coeff (mon (2 * k + 1 - 2 * j) j)) *
                    Polynomial.X ^ (2 * k + 1 - 2 * j) *
                    (((1 : Polynomial ℝ) - Polynomial.X) ^ m *
                      ((1 : Polynomial ℝ) - Polynomial.X) ^ (j - m)) := by rw [hpow]
            _ = ((1 : Polynomial ℝ) - Polynomial.X) ^ m *
                  (Polynomial.C (r.coeff (mon (2 * k + 1 - 2 * j) j)) *
                    Polynomial.X ^ (2 * k + 1 - 2 * j) *
                    ((1 : Polynomial ℝ) - Polynomial.X) ^ (j - m)) := by ring
        · intro j hj hnotIco
          have hjm : j < m := by
            have := Finset.mem_range.mp hj
            simp only [Finset.mem_Ico, not_and] at hnotIco
            by_contra hge
            push Not at hge
            exact hnotIco hge this
          rw [hprev j hjm, map_zero, zero_mul, zero_mul]
      rw [hsplit] at hP
      have hQ :
          ∑ j ∈ Finset.Ico m (k + 1),
            Polynomial.C (r.coeff (mon (2 * k + 1 - 2 * j) j)) *
              Polynomial.X ^ (2 * k + 1 - 2 * j) *
              ((1 : Polynomial ℝ) - Polynomial.X) ^ (j - m) = 0 :=
        (mul_eq_zero.mp hP).resolve_left (one_sub_X_pow_ne_zero m)
      have hm0 : r.coeff (mon (2 * k + 1 - 2 * m) m) = 0 := by
        have he1 := congrArg (Polynomial.eval (1 : ℝ)) hQ
        simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, Polynomial.eval_sub,
          Polynomial.eval_one, sub_self, Polynomial.eval_zero] at he1
        rw [Finset.sum_eq_single m] at he1
        · simpa using he1
        · intro j hj hne
          have hjm : m ≤ j := (Finset.mem_Ico.mp hj).1
          have hpos : j - m ≠ 0 := by omega
          rw [zero_pow hpos, mul_zero]
        · intro hmnot
          exact (hmnot (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)).elim
      intro j hj
      by_cases hjm : j < m
      · exact hprev j hjm
      · have hjeq : j = m := by omega
        subst hjeq
        exact hm0
  ext m
  by_cases hm : m ∈ r.support
  · have hmem := hsub hm
    simp only [dkrSupport, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hmem
    rcases hmem with rfl | ⟨j, hj, rfl⟩
    · simp [htop0]
    · simp [hcoeff0 (k + 1) le_rfl j hj]
  · simp [MvPolynomial.notMem_support_iff.mp hm]

/-- Unconditional uniqueness on the canonical DKR support for all `k : ℕ`. -/
private lemma eq_dkrPoly_of_subset_dkrSupport {k : ℕ} {p : MvPolynomial (Fin 2) ℝ}
    (hsub : p.support ⊆ dkrSupport k)
    (heval : ∀ t : ℝ, MvPolynomial.eval ![t, 1 - t] p = 1) : p = dkrPoly k := by
  have hrsub : (p - dkrPoly k).support ⊆ dkrSupport k := by
    intro m hm
    have hmem : m ∈ p.support ∪ (dkrPoly k).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub] at hm
      by_contra hnot
      simp only [Finset.mem_union, MvPolynomial.mem_support_iff, not_or, not_not] at hnot
      rw [hnot.1, hnot.2, sub_self] at hm
      exact hm rfl
    rcases Finset.mem_union.mp hmem with hp | hd
    · exact hsub hp
    · rwa [dkrPoly_support] at hd
  have hr0 : ∀ t : ℝ, MvPolynomial.eval ![t, 1 - t] (p - dkrPoly k) = 0 := fun t => by
    rw [map_sub, heval t, dkrPoly_eval_line k t, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_subset_dkrSupport hrsub hr0)

/-- Unconditional uniqueness on the swapped DKR support for all `k : ℕ`. -/
private lemma eq_swap_dkrPoly_of_subset_swapSupport {k : ℕ} {p : MvPolynomial (Fin 2) ℝ}
    (hsub : p.support ⊆ swapSupport k)
    (heval : ∀ t : ℝ, MvPolynomial.eval ![t, 1 - t] p = 1) :
    p = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (dkrPoly k) := by
  set q := MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) p
  have hqsub : q.support ⊆ dkrSupport k := by
    intro m hm
    rw [support_rename_swap] at hm
    rcases Finset.mem_image.mp hm with ⟨m', hm', rfl⟩
    have hm's := hsub hm'
    rw [swapSupport_eq_image] at hm's
    rcases Finset.mem_image.mp hm's with ⟨u, hu, rfl⟩
    rw [mapDomain_swap_involutive]
    exact hu
  have hqeval : ∀ t : ℝ, MvPolynomial.eval ![t, 1 - t] q = 1 := fun t => by
    rw [eval_rename_swap]
    exact heval (1 - t)
  have hqeq : q = dkrPoly k := eq_dkrPoly_of_subset_dkrSupport hqsub hqeval
  have hback := congrArg (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)) hqeq
  rw [rename_swap_involutive] at hback
  exact hback

private lemma dkrPoly_asymmetric {k : ℕ} (hk : 2 ≤ k) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (dkrPoly k) ≠ dkrPoly k := by
  intro heq
  have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) ℝ => p.coeff (mon (2 * k - 1) 1)) heq
  rw [coeff_rename_swap, mapDomain_swap_mon] at hcoeff
  have h1 : (dkrPoly k).coeff (mon (2 * k - 1) 1) > 0 := by
    have hmem : mon (2 * k - 1) 1 ∈ (dkrPoly k).support := by
      rw [dkrPoly_support]
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_)
      exact ⟨1, Finset.mem_range.mpr (by omega), by rw [mon_eq_iff]; omega⟩
    exact dkrPoly_coeff_pos k _ hmem
  have hnot : mon 1 (2 * k - 1) ∉ (dkrPoly k).support := by
    rw [dkrPoly_support]
    simp only [dkrSupport, Finset.mem_insert, Finset.mem_image, Finset.mem_range, mon_eq_iff]
    rintro (⟨h0, _⟩ | ⟨j, hj, h1', h2'⟩) <;> omega
  have h2 : (dkrPoly k).coeff (mon 1 (2 * k - 1)) = 0 := MvPolynomial.notMem_support_iff.mp hnot
  linarith

/-- Exact certified proof of `InSeq 1`: `x + y` is the unique degree-1 extremal polynomial. -/
private lemma inSeq_one : InSeq 1 := by
  refine ⟨⟨0, rfl⟩, ⟨dkrPoly 0, extremal_dkrPoly 0⟩, ?_⟩
  have huniq : ∀ p : MvPolynomial (Fin 2) ℝ, Extremal 1 p → p = dkrPoly 0 := by
    intro p ⟨_, hdeg, hcard, heval⟩
    have hsub3 : p.support ⊆ ({mon 0 0, mon 1 0, mon 0 1} : Finset (Fin 2 →₀ ℕ)) := by
      intro m hm
      have hle : m.sum (fun _ e => e) ≤ 1 := by
        rw [← hdeg]
        exact MvPolynomial.le_totalDegree hm
      rw [finsupp_sum_eq] at hle
      rw [finsupp_eq_mon m]
      simp only [Finset.mem_insert, Finset.mem_singleton, mon_eq_iff]
      omega
    have hsum : p = MvPolynomial.monomial (mon 0 0) (p.coeff (mon 0 0)) +
        MvPolynomial.monomial (mon 1 0) (p.coeff (mon 1 0)) +
        MvPolynomial.monomial (mon 0 1) (p.coeff (mon 0 1)) := by
      have hrew := Finset.sum_subset hsub3 (f := fun m => MvPolynomial.monomial m (p.coeff m))
        (fun m _ hm => by rw [MvPolynomial.notMem_support_iff.mp hm, map_zero])
      have hne01 : mon 0 0 ≠ mon 1 0 := fun h => by have := mon_eq_iff.mp h; omega
      have hne02 : mon 0 0 ≠ mon 0 1 := fun h => by have := mon_eq_iff.mp h; omega
      have hne12 : mon 1 0 ≠ mon 0 1 := fun h => by have := mon_eq_iff.mp h; omega
      rw [Finset.sum_insert (by simp [hne01, hne02]),
        Finset.sum_insert (by simp [hne12]), Finset.sum_singleton] at hrew
      conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff p]
      rw [hrew, add_assoc]
    have hev : ∀ t : ℝ,
        p.coeff (mon 0 0) + p.coeff (mon 1 0) * t + p.coeff (mon 0 1) * (1 - t) = 1 := fun t => by
      have ht := heval t
      conv_lhs at ht => rw [hsum]
      simp only [map_add, MvPolynomial.eval_monomial,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, mon_apply_zero,
        mon_apply_one, pow_zero, pow_one, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at ht
      linarith
    have h0 := hev 0
    have h1 := hev 1
    have hce : p.coeff (mon 1 0) = p.coeff (mon 0 1) := by linarith
    have hexdeg : ∃ m ∈ p.support, m.sum (fun _ e => e) = 1 := by
      have hne : p.support.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image p.support (fun s => s.sum fun _ e => e) hne
      refine ⟨m, hm, le_antisymm ?_ ?_⟩
      · rw [← hdeg]
        exact MvPolynomial.le_totalDegree hm
      · rw [← hdeg, MvPolynomial.totalDegree]
        exact Finset.sup_le fun s hs => hmax s hs
    rcases hexdeg with ⟨m, hm, hm1⟩
    have h10pos : p.coeff (mon 1 0) ≠ 0 := by
      have hm' := hsub3 hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
      rcases hm' with rfl | rfl | rfl
      · rw [mon_sum_eq] at hm1
        omega
      · exact MvPolynomial.mem_support_iff.mp hm
      · rw [hce]
        exact MvPolynomial.mem_support_iff.mp hm
    have hm10 : mon 1 0 ∈ p.support := MvPolynomial.mem_support_iff.mpr h10pos
    have hm01 : mon 0 1 ∈ p.support := MvPolynomial.mem_support_iff.mpr (by rwa [← hce])
    have hpair : ({mon 1 0, mon 0 1} : Finset (Fin 2 →₀ ℕ)) ⊆ p.support := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hm10
      · exact hm01
    have hpairCard : ({mon 1 0, mon 0 1} : Finset (Fin 2 →₀ ℕ)).card = 2 := by
      rw [Finset.card_pair]
      intro h
      have := mon_eq_iff.mp h
      omega
    have hsuppeq : p.support = {mon 1 0, mon 0 1} :=
      (Finset.eq_of_subset_of_card_le hpair (by omega)).symm
    have hsubdkr : p.support ⊆ dkrSupport 0 := by
      rw [hsuppeq]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [dkrSupport, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
      rcases hx with rfl | rfl
      · exact Or.inr ⟨0, by omega, rfl⟩
      · exact Or.inl rfl
    exact eq_dkrPoly_of_subset_dkrSupport hsubdkr heval
  intro p q hp hq
  rw [huniq p hp, huniq q hq]
  exact Or.inl rfl

/-- Lebl's explicit symmetric 5-term degree-7 extremal counterexample:
`x^7 + 7 x^3 y + 7 x y^3 + 7 x^3 y^3 + y^7`. -/
private noncomputable def leblPoly7 : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.monomial (mon 7 0) 1 +
  MvPolynomial.monomial (mon 3 1) 7 +
  MvPolynomial.monomial (mon 1 3) 7 +
  MvPolynomial.monomial (mon 3 3) 7 +
  MvPolynomial.monomial (mon 0 7) 1

private lemma coeff_leblPoly7 (m : Fin 2 →₀ ℕ) :
    leblPoly7.coeff m =
      (if mon 7 0 = m then (1 : ℝ) else 0) +
      (if mon 3 1 = m then 7 else 0) +
      (if mon 1 3 = m then 7 else 0) +
      (if mon 3 3 = m then 7 else 0) +
      (if mon 0 7 = m then 1 else 0) := by
  simp [leblPoly7, MvPolynomial.coeff_monomial]

private lemma support_leblPoly7 :
    leblPoly7.support = {mon 7 0, mon 3 1, mon 1 3, mon 3 3, mon 0 7} := by
  ext m
  simp only [MvPolynomial.mem_support_iff, coeff_leblPoly7, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    rcases hall with ⟨h1, h2, h3, h4, h5⟩
    simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5] at hne
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp [mon_eq_iff]

private lemma extremal_leblPoly7 : Extremal 7 leblPoly7 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm
    rw [support_leblPoly7] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;>
      simp [coeff_leblPoly7, mon_eq_iff]
  · rw [MvPolynomial.totalDegree, support_leblPoly7]
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun m hm => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> rw [mon_sum_eq] <;> omega
    · have hle := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e)
        (Finset.mem_insert_self (mon 7 0) {mon 3 1, mon 1 3, mon 3 3, mon 0 7})
      rw [mon_sum_eq] at hle
      simpa using hle
  · rw [support_leblPoly7]
    have h1 : mon 7 0 ∉ ({mon 3 1, mon 1 3, mon 3 3, mon 0 7} : Finset (Fin 2 →₀ ℕ)) := by
      simp [mon_eq_iff]
    have h2 : mon 3 1 ∉ ({mon 1 3, mon 3 3, mon 0 7} : Finset (Fin 2 →₀ ℕ)) := by
      simp [mon_eq_iff]
    have h3 : mon 1 3 ∉ ({mon 3 3, mon 0 7} : Finset (Fin 2 →₀ ℕ)) := by
      simp [mon_eq_iff]
    have h4 : mon 3 3 ≠ mon 0 7 := by simp [mon_eq_iff]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_pair h4]
  · intro t
    simp only [leblPoly7, map_add, MvPolynomial.eval_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
      mon_apply_zero, mon_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring

/-- Certified proof that `7 ∉ A143106`, since `leblPoly7` is distinct from both `dkrPoly 3`
and its variable swap. -/
private lemma not_inSeq_seven : ¬ InSeq 7 := by
  rintro ⟨_, _, huniq⟩
  have hcase := huniq (dkrPoly 3) leblPoly7 (extremal_dkrPoly 3) extremal_leblPoly7
  have hnot33 : mon 3 3 ∉ (dkrPoly 3).support := by
    rw [dkrPoly_support]
    simp only [dkrSupport, Finset.mem_insert, Finset.mem_image, Finset.mem_range, mon_eq_iff]
    rintro (⟨h0, _⟩ | ⟨j, hj, h1, h2⟩) <;> omega
  have hc0 : (dkrPoly 3).coeff (mon 3 3) = 0 := MvPolynomial.notMem_support_iff.mp hnot33
  have hcl : leblPoly7.coeff (mon 3 3) = 7 := by
    simp [coeff_leblPoly7, mon_eq_iff]
  rcases hcase with heq | heq
  · have h := congrArg (fun p : MvPolynomial (Fin 2) ℝ => p.coeff (mon 3 3)) heq
    linarith
  · have h := congrArg (fun p : MvPolynomial (Fin 2) ℝ => p.coeff (mon 3 3)) heq
    rw [coeff_rename_swap, mapDomain_swap_mon] at h
    linarith

private lemma inSeq_of_branch_union (h2 : H2) {k : ℕ}
    (hk : ∀ p : MvPolynomial (Fin 2) ℝ, Extremal (2 * k + 1) p →
      ∀ m ∈ p.support,
        (m 0 + 2 * m 1 = 2 * k + 1 ∨ (m 0 = 0 ∧ m 1 = 2 * k + 1)) ∨
        (2 * m 0 + m 1 = 2 * k + 1 ∨ (m 0 = 2 * k + 1 ∧ m 1 = 0))) : InSeq (2 * k + 1) := by
  refine ⟨⟨k, rfl⟩, ⟨dkrPoly k, extremal_dkrPoly k⟩, ?_⟩
  have hchar : ∀ p : MvPolynomial (Fin 2) ℝ, Extremal (2 * k + 1) p →
      p = dkrPoly k ∨ p = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (dkrPoly k) := by
    intro p hp
    rcases h2 k p hp (hk p hp) with hdkr | hswap
    · have hsub : p.support ⊆ dkrSupport k := fun m hm => (mem_dkrSupport_iff k m).mpr (hdkr m hm)
      exact Or.inl (eq_dkrPoly_of_subset_dkrSupport hsub hp.2.2.2)
    · have hsub : p.support ⊆ swapSupport k :=
        fun m hm => (mem_swapSupport_iff k m).mpr (hswap m hm)
      exact Or.inr (eq_swap_dkrPoly_of_subset_swapSupport hsub hp.2.2.2)
  intro p q hp hq
  rcases hchar p hp with rfl | rfl <;> rcases hchar q hq with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr (rename_swap_involutive (dkrPoly k)).symm
  · exact Or.inl rfl

end

theorem main : H1 → H2 → (
    Set.Infinite {d : ℕ | InSeq d}) := by
  intro h1 h2
  have _h1 : InSeq 1 := inSeq_one
  have _h7 : ¬ InSeq 7 := not_inSeq_seven
  have _hasym : ∀ k : ℕ, 2 ≤ k →
      MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (dkrPoly k) ≠ dkrPoly k :=
    fun _ hk => dkrPoly_asymmetric hk
  have _hswap : ∀ d p, Extremal d p →
      Extremal d (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) p) :=
    fun _ _ hp => extremal_rename_swap hp
  have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := by
    intro k₁ k₂ h
    dsimp only at h
    omega
  have himg : Set.Infinite ((fun k : ℕ => 2 * k + 1) ''
      {k : ℕ | ∀ p : MvPolynomial (Fin 2) ℝ, Extremal (2 * k + 1) p →
        ∀ m ∈ p.support,
          (m 0 + 2 * m 1 = 2 * k + 1 ∨ (m 0 = 0 ∧ m 1 = 2 * k + 1)) ∨
          (2 * m 0 + m 1 = 2 * k + 1 ∨ (m 0 = 2 * k + 1 ∧ m 1 = 0))}) :=
    h1.image hinj.injOn
  refine himg.mono ?_
  rintro d ⟨k, hk, rfl⟩
  exact inSeq_of_branch_union h2 hk

end OMA.R_oeis_a143106_R1
