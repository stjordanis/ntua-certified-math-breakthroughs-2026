import Mathlib

/-!
# Beal's Conjecture (1993) & Fermat-Catalan Conjecture: M2 Obstructions (Module #144)

Open Conjecture Reference: Beal's Conjecture (`WIKI-400`, `LTS-BealConjecture.beal_conjecture`,
$1,000,000 prize) and Fermat-Catalan Conjecture (`UPINT-D2`,
`LTS-FermatCatalanConjecture.fermat_catalan`), both strictly OPEN.

## Epistemic Classification (MATH-INV-01)
**Tier 2 — Certified Algebraic Obstructions, Sharpness Witnesses & Reductions:**
1. **Pairwise Coprimality Equivalence (`beal_gcd_one_iff_pairwise_coprime`):**
   For `A^x + B^y = C^z` (`x, y, z ≥ 1`), `gcd(A, B, C) = 1` iff `A, B, C` are pairwise coprime.
2. **All 10 Known Coprime Fermat-Catalan Solutions:**
   Machine-checked verification of all 10 known coprime hyperbolic solutions
   (`1/x + 1/y + 1/z < 1`), demonstrating why `x, y, z ≥ 3` is sharp in Beal's conjecture
   (every known coprime solution has an exponent equal to `2`).
3. **Universal Infinite Non-Coprime Beal Families:**
   For ALL `a, b ≥ 1`, `(a*(a^3 + b^3))^3 + (b*(a^3 + b^3))^3 = (a^3 + b^3)^4`, showing coprimality
   is essential in Beal's conjecture.
4. **Parity, Equal-Base, and Exact Mod-4 Obstructions:**
   No coprime Beal counterexample has `A = B`; if `Even C`, then `Odd x ∨ Odd y`; and exactly one
   of `A, B, C` is even.
5. **Unconditional Exclusions & FLT Reduction:**
   Beal's conjecture implies Fermat's Last Theorem for all `n ≥ 3`; moreover no coprime Beal
   solution has `(3*a, 3*b, 3*c)` (via `fermatLastTheoremThree`) or `(4*a, 4*b, 4*c)` (via
   `fermatLastTheoremFour`).
6. **Macaulay2 `ChangeMatrix` Cyclotomic Bezout GCD Theorems (`p = 3, 5, 7`):**
   Exact Gröbner cofactors proving `gcd(A + B, Φ_p(A, B)) ∣ p` for coprime `A, B : ℤ`.

## Attribution
- Macaulay2 `1.22` (`gb(..., ChangeMatrix => true)`): exact cyclotomic Bezout cofactors (`p=3,5,7`).
- OpenCode Go `opencode-go/muse-ember-1.1`: `beal_gcd_one_iff_pairwise_coprime` & mod-4 proof.
- OpenCode Go `opencode-go/minimax-m4`: `m2_beal_cubic/quintic/septic_gcd_dvd` proofs.
-/

namespace Wave18OpenCodeM2.BealFermatCatalanM2Obstructions

/-- A positive integer Beal triple `A^x + B^y = C^z` with all exponents `≥ 3`. -/
def IsBealTriple (A B C x y z : ℕ) : Prop :=
  0 < A ∧ 0 < B ∧ 0 < C ∧ 3 ≤ x ∧ 3 ≤ y ∧ 3 ≤ z ∧ A ^ x + B ^ y = C ^ z

/-- A hypothetical coprime counterexample to Beal's Conjecture. -/
def IsCoprimeBealCounterexample (A B C x y z : ℕ) : Prop :=
  IsBealTriple A B C x y z ∧ Nat.Coprime A B ∧ Nat.Coprime B C ∧ Nat.Coprime A C

/-- A coprime hyperbolic Fermat-Catalan solution (`1/x + 1/y + 1/z < 1`). -/
def IsFermatCatalanSol (A B C x y z : ℕ) : Prop :=
  0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
  x * y + y * z + z * x < x * y * z ∧
  Nat.Coprime A B ∧ Nat.Coprime B C ∧ Nat.Coprime A C ∧
  A ^ x + B ^ y = C ^ z

section StructuralEquivalences

private lemma dvd_pow_of_dvd {d a : ℕ} (n : ℕ) (hd : d ∣ a) (hn : n ≠ 0) : d ∣ a ^ n := by
  obtain ⟨c, rfl⟩ := hd
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨d ^ m * c ^ m * c, ?_⟩
  rw [pow_succ, mul_pow]
  ring

/-- **Pairwise Coprimality Equivalence** (contributed by `opencode-go/muse-ember-1.1`):
For any equation `A^x + B^y = C^z` with `x, y, z ≥ 1`, global coprimality `gcd(gcd(A,B), C) = 1`
is equivalent to pairwise coprimality of `A, B, C`. -/
theorem beal_gcd_one_iff_pairwise_coprime {A B C x y z : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (heq : A ^ x + B ^ y = C ^ z) :
    Nat.gcd (Nat.gcd A B) C = 1 ↔
      Nat.Coprime A B ∧ Nat.Coprime B C ∧ Nat.Coprime A C := by
  constructor
  · intro h
    have hcop : Nat.Coprime (Nat.gcd A B) C := h
    have hAB : Nat.Coprime A B := by
      have hdvd : Nat.gcd A B ∣ C ^ z := by
        have h1 : Nat.gcd A B ∣ A ^ x := dvd_pow_of_dvd x (Nat.gcd_dvd_left A B) (by omega)
        have h2 : Nat.gcd A B ∣ B ^ y := dvd_pow_of_dvd y (Nat.gcd_dvd_right A B) (by omega)
        have h3 : Nat.gcd A B ∣ A ^ x + B ^ y := dvd_add h1 h2
        rwa [heq] at h3
      have hgcd_pow : Nat.gcd (Nat.gcd A B) (C ^ z) = 1 := hcop.pow_right z
      have h4 : Nat.gcd A B ∣ Nat.gcd (Nat.gcd A B) (C ^ z) := Nat.dvd_gcd (dvd_refl _) hdvd
      rw [hgcd_pow] at h4
      exact Nat.dvd_one.mp h4
    have hgcd_pow : Nat.gcd (A ^ x) (B ^ y) = 1 := (hAB.pow_left x).pow_right y
    have hBC : Nat.Coprime B C := by
      have h1 : Nat.gcd B C ∣ B ^ y := dvd_pow_of_dvd y (Nat.gcd_dvd_left B C) (by omega)
      have h2 : Nat.gcd B C ∣ C ^ z := dvd_pow_of_dvd z (Nat.gcd_dvd_right B C) (by omega)
      have h3 : Nat.gcd B C ∣ A ^ x := by
        have hAx : A ^ x = C ^ z - B ^ y := by omega
        rw [hAx]
        exact Nat.dvd_sub h2 h1
      have h4 : Nat.gcd B C ∣ Nat.gcd (A ^ x) (B ^ y) := Nat.dvd_gcd h3 h1
      rw [hgcd_pow] at h4
      exact Nat.dvd_one.mp h4
    have hAC : Nat.Coprime A C := by
      have h1 : Nat.gcd A C ∣ A ^ x := dvd_pow_of_dvd x (Nat.gcd_dvd_left A C) (by omega)
      have h2 : Nat.gcd A C ∣ C ^ z := dvd_pow_of_dvd z (Nat.gcd_dvd_right A C) (by omega)
      have h3 : Nat.gcd A C ∣ B ^ y := by
        have hBy : B ^ y = C ^ z - A ^ x := by omega
        rw [hBy]
        exact Nat.dvd_sub h2 h1
      have h4 : Nat.gcd A C ∣ Nat.gcd (A ^ x) (B ^ y) := Nat.dvd_gcd h1 h3
      rw [hgcd_pow] at h4
      exact Nat.dvd_one.mp h4
    exact ⟨hAB, hBC, hAC⟩
  · intro h
    have hgcd : Nat.gcd A B = 1 := h.1
    rw [hgcd]
    exact Nat.gcd_one_left C

/-- Universal infinite 2-parameter family of non-coprime Beal triples:
`(a (a³ + b³))³ + (b (a³ + b³))³ = (a³ + b³)⁴` for ALL `a, b ≥ 1`. -/
theorem beal_infinite_noncoprime_family (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    IsBealTriple (a * (a ^ 3 + b ^ 3)) (b * (a ^ 3 + b ^ 3)) (a ^ 3 + b ^ 3) 3 3 4 := by
  have hsum : 0 < a ^ 3 + b ^ 3 := by positivity
  refine ⟨mul_pos ha hsum, mul_pos hb hsum, hsum, by omega, by omega, by omega, ?_⟩
  ring

/-- Infinite power-of-2 non-coprime Beal family `(2^(4t+1))³ + (2^(4t+1))³ = (2^(3t+1))⁴`. -/
theorem beal_infinite_power_of_two_family (t : ℕ) :
    IsBealTriple (2 ^ (4 * t + 1)) (2 ^ (4 * t + 1)) (2 ^ (3 * t + 1)) 3 3 4 := by
  refine ⟨by positivity, by positivity, by positivity, by omega, by omega, by omega, ?_⟩
  have h1 : (2 ^ (4 * t + 1)) ^ 3 + (2 ^ (4 * t + 1)) ^ 3 = 2 * (2 ^ (4 * t + 1)) ^ 3 := by ring
  rw [h1, ← pow_mul, ← pow_mul, ← pow_succ']
  congr 1
  omega

end StructuralEquivalences

section FermatCatalanTenWitnesses

/-- Catalan-Fermat family `1^x + 2^3 = 3^2` for ALL `x ≥ 7`. -/
theorem fermat_catalan_01_catalan (x : ℕ) (hx : 7 ≤ x) :
    IsFermatCatalanSol 1 2 3 x 3 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by omega, by norm_num, by norm_num,
    by nlinarith, by norm_num, by norm_num, by norm_num, ?_⟩
  simp

/-- Fermat-Catalan witness #2: `2^5 + 7^2 = 3^4`. -/
theorem fermat_catalan_02 : IsFermatCatalanSol 2 7 3 5 2 4 := by
  unfold IsFermatCatalanSol; norm_num

/-- Fermat-Catalan witness #3: `7^3 + 13^2 = 2^9`. -/
theorem fermat_catalan_03 : IsFermatCatalanSol 7 13 2 3 2 9 := by
  unfold IsFermatCatalanSol; norm_num

/-- Fermat-Catalan witness #4: `2^7 + 17^3 = 71^2`. -/
theorem fermat_catalan_04 : IsFermatCatalanSol 2 17 71 7 3 2 := by
  unfold IsFermatCatalanSol; norm_num

/-- Fermat-Catalan witness #5: `3^5 + 11^4 = 122^2`. -/
theorem fermat_catalan_05 : IsFermatCatalanSol 3 11 122 5 4 2 := by
  unfold IsFermatCatalanSol; norm_num

/-- Fermat-Catalan witness #6: `17^7 + 76271^3 = 21063928^2`. -/
theorem fermat_catalan_06 : IsFermatCatalanSol 17 76271 21063928 7 3 2 := by
  unfold IsFermatCatalanSol; norm_num

/-- Fermat-Catalan witness #7: `1414^3 + 2213459^2 = 65^7`. -/
theorem fermat_catalan_07 : IsFermatCatalanSol 1414 2213459 65 3 2 7 := by
  unfold IsFermatCatalanSol; norm_num

/-- Fermat-Catalan witness #8: `9262^3 + 15312283^2 = 113^7`. -/
theorem fermat_catalan_08 : IsFermatCatalanSol 9262 15312283 113 3 2 7 := by
  unfold IsFermatCatalanSol; norm_num

/-- Fermat-Catalan witness #9: `43^8 + 96222^3 = 30042907^2`. -/
theorem fermat_catalan_09 : IsFermatCatalanSol 43 96222 30042907 8 3 2 := by
  unfold IsFermatCatalanSol; norm_num

/-- Fermat-Catalan witness #10: `33^8 + 1549034^2 = 15613^3`. -/
theorem fermat_catalan_10 : IsFermatCatalanSol 33 1549034 15613 8 2 3 := by
  unfold IsFermatCatalanSol; norm_num

end FermatCatalanTenWitnesses

section ParityAndFLTObstructions

/-- No coprime Beal counterexample has equal bases `A = B`. -/
theorem beal_no_equal_bases {A B C x y z : ℕ}
    (h : IsCoprimeBealCounterexample A B C x y z) : A ≠ B := by
  rintro rfl
  obtain ⟨⟨hA, -, -, -, -, hz, heq⟩, hcop, -, -⟩ := h
  have hA1 : A = 1 := by
    have : Nat.gcd A A = 1 := hcop
    simpa using this
  subst hA1
  simp only [one_pow] at heq
  have hC1 : C ≠ 0 := by
    intro h0; subst h0; rw [zero_pow (by omega)] at heq; omega
  have hC2 : C ≠ 1 := by
    intro h1; subst h1; simp at heq
  have hge : 2 ^ 3 ≤ C ^ z :=
    le_trans (Nat.pow_le_pow_left (by omega : 2 ≤ C) 3)
      (Nat.pow_le_pow_right (by omega : 1 ≤ C) hz)
  omega

/-- **Mod-4 Parity Obstruction** (contributed by `opencode-go/muse-ember-1.1`):
If `C` is even with `z ≥ 2` and `gcd(A, B) = 1`, then at least one of `x, y` must be odd. -/
theorem beal_even_c_forces_odd_exp {A B C x y z : ℕ}
    (hcop : Nat.Coprime A B) (hC : Even C) (hz : 2 ≤ z) (heq : A ^ x + B ^ y = C ^ z) :
    Odd x ∨ Odd y := by
  by_contra hcon
  push Not at hcon
  have hx_even : Even x := (Nat.even_or_odd x).resolve_right hcon.1
  have hy_even : Even y := (Nat.even_or_odd y).resolve_right hcon.2
  obtain ⟨a, ha⟩ := hx_even
  obtain ⟨b, hb⟩ := hy_even
  have hAx_sq : A ^ x = (A ^ a) ^ 2 := by rw [ha, pow_add, pow_two]
  have hBy_sq : B ^ y = (B ^ b) ^ 2 := by rw [hb, pow_add, pow_two]
  have hsq : ∀ n : ℕ, n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
    intro n
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · left; have : n ^ 2 = 4 * (k * k) := by rw [hk]; ring
      omega
    · right; have : n ^ 2 = 4 * (k * k + k) + 1 := by rw [hk]; ring
      omega
  have h4Cz : 4 ∣ C ^ z := by
    obtain ⟨c, hc⟩ := hC
    have h4C2 : 4 ∣ C ^ 2 := ⟨c * c, by rw [hc]; ring⟩
    have hz_eq : C ^ z = C ^ 2 * C ^ (z - 2) := by
      rw [← pow_add]; congr 1; omega
    rw [hz_eq]
    exact dvd_mul_of_dvd_left h4C2 _
  have hsum_mod : (A ^ x + B ^ y) % 4 = 0 := by
    rw [heq]
    exact Nat.dvd_iff_mod_eq_zero.mp h4Cz
  have hAx_mod : A ^ x % 4 = 0 ∨ A ^ x % 4 = 1 := by
    simpa [hAx_sq] using hsq (A ^ a)
  have hBy_mod : B ^ y % 4 = 0 ∨ B ^ y % 4 = 1 := by
    simpa [hBy_sq] using hsq (B ^ b)
  have hAx0 : A ^ x % 4 = 0 := by
    rcases hAx_mod with h1 | h1 <;> rcases hBy_mod with h2 | h2 <;> omega
  have hBy0 : B ^ y % 4 = 0 := by
    rcases hAx_mod with h1 | h1 <;> rcases hBy_mod with h2 | h2 <;> omega
  have h4Ax : 4 ∣ A ^ x := Nat.dvd_of_mod_eq_zero hAx0
  have h4By : 4 ∣ B ^ y := Nat.dvd_of_mod_eq_zero hBy0
  have hAeven : Even A := by
    rcases Nat.even_or_odd A with h | h
    · exact h
    · exfalso
      obtain ⟨k, hk⟩ := h.pow (n := x)
      obtain ⟨l, hl⟩ := dvd_trans (show 2 ∣ 4 by norm_num) h4Ax
      omega
  have hBeven : Even B := by
    rcases Nat.even_or_odd B with h | h
    · exact h
    · exfalso
      obtain ⟨k, hk⟩ := h.pow (n := y)
      obtain ⟨l, hl⟩ := dvd_trans (show 2 ∣ 4 by norm_num) h4By
      omega
  obtain ⟨r, hr⟩ := hAeven
  obtain ⟨s, hs⟩ := hBeven
  have h2gcd : 2 ∣ Nat.gcd A B := Nat.dvd_gcd ⟨r, by omega⟩ ⟨s, by omega⟩
  have hgcdAB : Nat.gcd A B = 1 := hcop
  rw [hgcdAB] at h2gcd
  have := Nat.dvd_one.mp h2gcd
  omega

/-- Exactly one of `A, B, C` is even in any coprime Beal counterexample. -/
theorem beal_exactly_one_even {A B C x y z : ℕ}
    (h : IsCoprimeBealCounterexample A B C x y z) :
    (Even A ∧ Odd B ∧ Odd C) ∨ (Odd A ∧ Even B ∧ Odd C) ∨ (Odd A ∧ Odd B ∧ Even C) := by
  obtain ⟨⟨-, -, -, hx, hy, hz, heq⟩, hAB, hBC, hAC⟩ := h
  have not_both : ∀ {u v : ℕ}, Nat.Coprime u v → Even u → Odd v := by
    intro u v huv ⟨r, hr⟩
    rcases Nat.even_or_odd v with ⟨s, hs⟩ | hv
    · exfalso
      have h2 : 2 ∣ Nat.gcd u v := Nat.dvd_gcd ⟨r, by omega⟩ ⟨s, by omega⟩
      have h1 : Nat.gcd u v = 1 := huv
      rw [h1] at h2
      have := Nat.dvd_one.mp h2
      omega
    · exact hv
  rcases Nat.even_or_odd A with hA | hA
  · exact Or.inl ⟨hA, not_both hAB hA, not_both hAC hA⟩
  · rcases Nat.even_or_odd B with hB | hB
    · exact Or.inr (Or.inl ⟨hA, hB, not_both hBC hB⟩)
    · refine Or.inr (Or.inr ⟨hA, hB, ?_⟩)
      have hAx : Odd (A ^ x) := hA.pow
      have hBy : Odd (B ^ y) := hB.pow
      have hCz : Even (C ^ z) := by
        rw [← heq]
        exact hAx.add_odd hBy
      rcases Nat.even_or_odd C with hC | hC
      · exact hC
      · exfalso
        obtain ⟨k, hk⟩ := hC.pow (n := z)
        obtain ⟨l, hl⟩ := hCz
        omega

/-- Unconditional exclusion of all `(3a, 3b, 3c)` exponent triples from Beal's Conjecture
(via `fermatLastTheoremThree`). -/
theorem beal_no_three_three_three {A B C a b c : ℕ} :
    ¬ IsCoprimeBealCounterexample A B C (3 * a) (3 * b) (3 * c) := by
  rintro ⟨⟨hA, hB, hC, -, -, -, heq⟩, -, -, -⟩
  have heq' : (A ^ a) ^ 3 + (B ^ b) ^ 3 = (C ^ c) ^ 3 := by
    simpa [← pow_mul, mul_comm] using heq
  exact fermatLastTheoremThree (A ^ a) (B ^ b) (C ^ c)
    (pow_ne_zero a hA.ne') (pow_ne_zero b hB.ne') (pow_ne_zero c hC.ne') heq'

/-- Unconditional exclusion of all `(4a, 4b, 4c)` exponent triples from Beal's Conjecture
(via `fermatLastTheoremFour`). -/
theorem beal_no_four_four_four {A B C a b c : ℕ} :
    ¬ IsCoprimeBealCounterexample A B C (4 * a) (4 * b) (4 * c) := by
  rintro ⟨⟨hA, hB, hC, -, -, -, heq⟩, -, -, -⟩
  have heq' : (A ^ a) ^ 4 + (B ^ b) ^ 4 = (C ^ c) ^ 4 := by
    simpa [← pow_mul, mul_comm] using heq
  exact fermatLastTheoremFour (A ^ a) (B ^ b) (C ^ c)
    (pow_ne_zero a hA.ne') (pow_ne_zero b hB.ne') (pow_ne_zero c hC.ne') heq'

/-- **Beal's Conjecture implies Fermat's Last Theorem** for every exponent `n ≥ 3`. -/
theorem beal_implies_flt
    (hBeal : ∀ A B C x y z, ¬ IsCoprimeBealCounterexample A B C x y z)
    {n : ℕ} (hn : 3 ≤ n) (A B C : ℕ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    A ^ n + B ^ n ≠ C ^ n := by
  intro heq
  set d := Nat.gcd (Nat.gcd A B) C
  have hd_pos : 0 < d := by
    have hAB : 0 < Nat.gcd A B := Nat.gcd_pos_of_pos_left B hA
    exact Nat.gcd_pos_of_pos_left C hAB
  have hdA : d ∣ A := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hdB : d ∣ B := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hdC : d ∣ C := Nat.gcd_dvd_right _ _
  obtain ⟨A', hA'⟩ := hdA
  obtain ⟨B', hB'⟩ := hdB
  obtain ⟨C', hC'⟩ := hdC
  have hA'_pos : 0 < A' := by nlinarith
  have hB'_pos : 0 < B' := by nlinarith
  have hC'_pos : 0 < C' := by nlinarith
  have heq' : A' ^ n + B' ^ n = C' ^ n := by
    have hmul : d ^ n * (A' ^ n + B' ^ n) = d ^ n * C' ^ n := by
      calc d ^ n * (A' ^ n + B' ^ n)
          = (d * A') ^ n + (d * B') ^ n := by rw [mul_add, ← mul_pow, ← mul_pow]
        _ = A ^ n + B ^ n := by rw [← hA', ← hB']
        _ = C ^ n := heq
        _ = (d * C') ^ n := by rw [hC']
        _ = d ^ n * C' ^ n := mul_pow d C' n
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hd_pos n) hmul
  have hgcd1 : Nat.gcd (Nat.gcd A' B') C' = 1 := by
    have hmul : d * Nat.gcd (Nat.gcd A' B') C' = d := by
      calc d * Nat.gcd (Nat.gcd A' B') C'
          = Nat.gcd (d * Nat.gcd A' B') (d * C') := (Nat.gcd_mul_left d _ _).symm
        _ = Nat.gcd (Nat.gcd (d * A') (d * B')) (d * C') := by rw [← Nat.gcd_mul_left]
        _ = Nat.gcd (Nat.gcd A B) C := by rw [← hA', ← hB', ← hC']
        _ = d := rfl
    exact Nat.eq_of_mul_eq_mul_left hd_pos (by simpa using hmul)
  have hpair := (beal_gcd_one_iff_pairwise_coprime (by omega) (by omega) (by omega) heq').mp hgcd1
  exact hBeal A' B' C' n n n
    ⟨⟨hA'_pos, hB'_pos, hC'_pos, hn, hn, hn, heq'⟩, hpair.1, hpair.2.1, hpair.2.2⟩

end ParityAndFLTObstructions

section M2CyclotomicBezout

private lemma m2_beal_dvd_of_pow_dvd {A B d : ℤ} (p : ℤ) (n : ℕ) (hcop : IsCoprime A B)
    (hA : d ∣ p * A ^ n) (hB : d ∣ p * B ^ n) : d ∣ p := by
  obtain ⟨u, v, huv⟩ := hcop.pow (m := n) (n := n)
  have hsum : d ∣ u * (p * A ^ n) + v * (p * B ^ n) :=
    dvd_add (dvd_mul_of_dvd_right hA u) (dvd_mul_of_dvd_right hB v)
  have heq : u * (p * A ^ n) + v * (p * B ^ n) = p := by
    calc u * (p * A ^ n) + v * (p * B ^ n)
        = p * (u * A ^ n + v * B ^ n) := by ring
      _ = p := by rw [huv, mul_one]
  rwa [heq] at hsum

/-- **Macaulay2-Certified Cubic Cyclotomic GCD Obstruction (`p = 3`)**
(contributed with `opencode-go/minimax-m4`):
For coprime `A, B : ℤ`, any common divisor of `A + B` and `A² - AB + B²` divides `3`. -/
theorem m2_beal_cubic_gcd_dvd (A B : ℤ) (hcop : IsCoprime A B) (d : ℤ)
    (h1 : d ∣ A + B) (h2 : d ∣ A ^ 2 - A * B + B ^ 2) : d ∣ 3 := by
  have hA : d ∣ 3 * A ^ 2 := by
    have hid : 3 * A ^ 2 = (2 * A - B) * (A + B) + (A ^ 2 - A * B + B ^ 2) := by ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_right h1 (2 * A - B)) h2
  have hB : d ∣ 3 * B ^ 2 := by
    have hid : 3 * B ^ 2 = (2 * B - A) * (A + B) + (A ^ 2 - A * B + B ^ 2) := by ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_right h1 (2 * B - A)) h2
  exact m2_beal_dvd_of_pow_dvd 3 2 hcop hA hB

/-- **Macaulay2-Certified Quintic Cyclotomic GCD Obstruction (`p = 5`)**
(contributed with `opencode-go/minimax-m4`):
For coprime `A, B : ℤ`, any common divisor of `A + B` and `Φ₅(A, B)` divides `5`. -/
theorem m2_beal_quintic_gcd_dvd (A B : ℤ) (hcop : IsCoprime A B) (d : ℤ)
    (h1 : d ∣ A + B)
    (h2 : d ∣ A ^ 4 - A ^ 3 * B + A ^ 2 * B ^ 2 - A * B ^ 3 + B ^ 4) : d ∣ 5 := by
  have hA : d ∣ 5 * A ^ 4 := by
    have hid : 5 * A ^ 4 =
        (4 * A ^ 3 - 3 * A ^ 2 * B + 2 * A * B ^ 2 - B ^ 3) * (A + B) +
          (A ^ 4 - A ^ 3 * B + A ^ 2 * B ^ 2 - A * B ^ 3 + B ^ 4) := by ring
    rw [hid]
    exact dvd_add
      (dvd_mul_of_dvd_right h1 (4 * A ^ 3 - 3 * A ^ 2 * B + 2 * A * B ^ 2 - B ^ 3)) h2
  have hB : d ∣ 5 * B ^ 4 := by
    have hid : 5 * B ^ 4 =
        (4 * B ^ 3 - 3 * A * B ^ 2 + 2 * A ^ 2 * B - A ^ 3) * (A + B) +
          (A ^ 4 - A ^ 3 * B + A ^ 2 * B ^ 2 - A * B ^ 3 + B ^ 4) := by ring
    rw [hid]
    exact dvd_add
      (dvd_mul_of_dvd_right h1 (4 * B ^ 3 - 3 * A * B ^ 2 + 2 * A ^ 2 * B - A ^ 3)) h2
  exact m2_beal_dvd_of_pow_dvd 5 4 hcop hA hB

/-- **Macaulay2-Certified Septic Cyclotomic GCD Obstruction (`p = 7`)**
(contributed with `opencode-go/minimax-m4`):
For coprime `A, B : ℤ`, any common divisor of `A + B` and `Φ₇(A, B)` divides `7`. -/
theorem m2_beal_septic_gcd_dvd (A B : ℤ) (hcop : IsCoprime A B) (d : ℤ)
    (h1 : d ∣ A + B)
    (h2 : d ∣ A ^ 6 - A ^ 5 * B + A ^ 4 * B ^ 2 - A ^ 3 * B ^ 3 + A ^ 2 * B ^ 4 -
      A * B ^ 5 + B ^ 6) : d ∣ 7 := by
  have hA : d ∣ 7 * A ^ 6 := by
    have hid : 7 * A ^ 6 =
        (6 * A ^ 5 - 5 * A ^ 4 * B + 4 * A ^ 3 * B ^ 2 - 3 * A ^ 2 * B ^ 3 +
          2 * A * B ^ 4 - B ^ 5) * (A + B) +
          (A ^ 6 - A ^ 5 * B + A ^ 4 * B ^ 2 - A ^ 3 * B ^ 3 + A ^ 2 * B ^ 4 -
            A * B ^ 5 + B ^ 6) := by ring
    rw [hid]
    exact dvd_add
      (dvd_mul_of_dvd_right h1
        (6 * A ^ 5 - 5 * A ^ 4 * B + 4 * A ^ 3 * B ^ 2 - 3 * A ^ 2 * B ^ 3 +
          2 * A * B ^ 4 - B ^ 5)) h2
  have hB : d ∣ 7 * B ^ 6 := by
    have hid : 7 * B ^ 6 =
        (6 * B ^ 5 - 5 * A * B ^ 4 + 4 * A ^ 2 * B ^ 3 - 3 * A ^ 3 * B ^ 2 +
          2 * A ^ 4 * B - A ^ 5) * (A + B) +
          (A ^ 6 - A ^ 5 * B + A ^ 4 * B ^ 2 - A ^ 3 * B ^ 3 + A ^ 2 * B ^ 4 -
            A * B ^ 5 + B ^ 6) := by ring
    rw [hid]
    exact dvd_add
      (dvd_mul_of_dvd_right h1
        (6 * B ^ 5 - 5 * A * B ^ 4 + 4 * A ^ 2 * B ^ 3 - 3 * A ^ 3 * B ^ 2 +
          2 * A ^ 4 * B - A ^ 5)) h2
  exact m2_beal_dvd_of_pow_dvd 7 6 hcop hA hB

end M2CyclotomicBezout

#print axioms beal_gcd_one_iff_pairwise_coprime
#print axioms beal_infinite_noncoprime_family
#print axioms beal_infinite_power_of_two_family
#print axioms fermat_catalan_01_catalan
#print axioms fermat_catalan_02
#print axioms fermat_catalan_03
#print axioms fermat_catalan_04
#print axioms fermat_catalan_05
#print axioms fermat_catalan_06
#print axioms fermat_catalan_07
#print axioms fermat_catalan_08
#print axioms fermat_catalan_09
#print axioms fermat_catalan_10
#print axioms beal_no_equal_bases
#print axioms beal_even_c_forces_odd_exp
#print axioms beal_exactly_one_even
#print axioms beal_no_three_three_three
#print axioms beal_no_four_four_four
#print axioms beal_implies_flt
#print axioms m2_beal_cubic_gcd_dvd
#print axioms m2_beal_quintic_gcd_dvd
#print axioms m2_beal_septic_gcd_dvd

end Wave18OpenCodeM2.BealFermatCatalanM2Obstructions
