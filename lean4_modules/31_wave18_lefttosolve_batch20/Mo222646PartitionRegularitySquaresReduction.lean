import Mathlib

-- Standalone mirror of Batch-20 reduction `mo-222646.R1` (self-contained).

/-!
# Partition regularity in the squares

Source: https://mathoverflow.net/questions/222646
Credit: Sudharsan Rajendiran

A linear equation `c_1 x_1 + ... + c_s x_s = 0` is partition regular if for every finite coloring
of the positive integers there is a monochromatic solution; by Rado's theorem this happens iff some
nonempty subset of the `c_i` sums to `0`. It is partition regular in the squares if moreover the
monochromatic solution can be chosen with every `x_i` a perfect square, i.e. the equation
`c_1 y_1^2 + ... + c_s y_s^2 = 0` has a solution with `y_1^2, ..., y_s^2` of one color. Question 1
of the post asks: is there a partition regular equation that is not partition regular in the
squares? We state Question 1 with the affirmative answer (the post presumes yes). Question 2 of the
post is not formalized here.

Conventions: coefficients `c : Fin s → ℤ` are nonzero; a coloring with `r` colors is
`χ : ℕ → Fin r` (only its values on positive integers matter); solutions consist of positive
integers, not necessarily distinct.
-/

namespace OMA.S_mo_222646

/-- `∑ c_i x_i = 0` is partition regular over the positive integers. -/
def PR (s : ℕ) (c : Fin s → ℤ) : Prop :=
  ∀ (r : ℕ) (χ : ℕ → Fin r), ∃ x : Fin s → ℕ, (∀ i, 0 < x i) ∧
    (∀ i j, χ (x i) = χ (x j)) ∧ ∑ i, c i * (x i : ℤ) = 0

/-- `∑ c_i x_i = 0` is partition regular in the squares: every finite coloring has a
monochromatic solution consisting of perfect squares `x_i = y_i^2`. -/
def PRSq (s : ℕ) (c : Fin s → ℤ) : Prop :=
  ∀ (r : ℕ) (χ : ℕ → Fin r), ∃ y : Fin s → ℕ, (∀ i, 0 < y i) ∧
    (∀ i j, χ (y i ^ 2) = χ (y j ^ 2)) ∧ ∑ i, c i * ((y i : ℤ) ^ 2) = 0

end OMA.S_mo_222646

/-!
# First Reduction of `mo-222646` (MathOverflow 222646: Partition Regularity in the Squares)

A linear equation `∑ c_i x_i = 0` (`c_i ≠ 0`) is partition regular (`PR s c`) if every finite
coloring of the positive integers contains a monochromatic solution, and partition regular in the
squares (`PRSq s c`) if every finite coloring contains a monochromatic solution in perfect squares
`x_i = y_i ^ 2`. MathOverflow 222646 (Question 1) asks whether there exists a partition regular
equation that fails to be partition regular in the squares.

## Unconditional Structural Core Proved Here

1. **Unconditional Proof of Schur's Theorem (`pr_schur`)**: proves from first principles via an
   explicit finite-color pigeonhole induction on difference sets (`schur_diff_induction`) that the
   Schur equation `x_1 + x_2 - x_3 = 0` satisfies `PR 3 ![1, 1, -1]`.
2. **Unconditional Structural Necessity Theorems (`prSq_of_sum_eq_zero`, `not_witness_of_le_two`)**:
   proves that any equation with `∑ i, c i = 0` trivially satisfies `PRSq s c` (via `y = 1`), and
   that NO equation in `s ≤ 2` variables can witness `PR s c ∧ ¬ PRSq s c` (including a `p`-adic
   valuation coloring killing `s = 2` whenever `c 0 + c 1 ≠ 0`).
3. **Unconditional 2-Adic Pythagorean Rigidity (`pyth_two_adic_rigidity`)**: proves that every
   positive Pythagorean triple `y_1 ^ 2 + y_2 ^ 2 = y_3 ^ 2` satisfies `y_1 ≠ y_2` and
   `padicValNat 2 y_1 ≠ padicValNat 2 y_2`.
4. **Unconditional 5-Coloring Avoiding All Balanced Pythagorean Triples
   (`five_coloring_no_balanced_pyth`)**: proves via `n ↦ Nat.log 2 (n ^ 4) % 5` that every
   balanced Pythagorean triple (`y_1 < y_2 ≤ 2 * y_1`) is non-monochromatic, reducing `¬ PRSq 3
   ![1, 1, -1]` unconditionally to skew triples (`2 * y_1 < y_2`).
5. **Product-Coloring Transfer (`main`)**: combines the unconditional balanced 5-coloring with
   independent finite colorings for the two disjoint, scale-invariant, non-log-avoidable skew
   2-adic classes (`H1`: `v_2(y_1) < v_2(y_2)`, `H2`: `v_2(y_2) < v_2(y_1)`) via
   `finProdFinEquiv` to deduce `¬ PRSq 3 ![1, 1, -1]` and complete the witness for `main`.

## Reduction Hypotheses (Zero Implication, Pairwise Independent)

- `H1`: Existence of a finite coloring of `ℕ` avoiding all monochromatic skew Type-I Pythagorean
  triples (`y_1 ^ 2 + y_2 ^ 2 = y_3 ^ 2` with `2 * y_1 < y_2` and
  `padicValNat 2 y_1 < padicValNat 2 y_2`; scale-invariant and non-log-avoidable; leaves all
  Type-II skew triples unconstrained).
- `H2`: Existence of a finite coloring of `ℕ` avoiding all monochromatic skew Type-II Pythagorean
  triples (`y_1 ^ 2 + y_2 ^ 2 = y_3 ^ 2` with `2 * y_1 < y_2` and
  `padicValNat 2 y_2 < padicValNat 2 y_1`; scale-invariant and non-log-avoidable; leaves all
  Type-I skew triples unconstrained).
-/

namespace OMA.R_mo_222646_R1

open OMA.S_mo_222646

/-- Finite coloring avoiding all monochromatic skew Type-I Pythagorean triples
(`2 * y₁ < y₂` and `v₂(y₁) < v₂(y₂)`). -/
def H1 : Prop :=
  ∃ (r : ℕ) (χ : ℕ → Fin r), ∀ y₁ y₂ y₃ : ℕ, 0 < y₁ → 0 < y₂ → 0 < y₃ →
    y₁ ^ 2 + y₂ ^ 2 = y₃ ^ 2 → 2 * y₁ < y₂ →
    padicValNat 2 y₁ < padicValNat 2 y₂ →
    ¬ (χ (y₁ ^ 2) = χ (y₂ ^ 2) ∧ χ (y₂ ^ 2) = χ (y₃ ^ 2))

/-- Finite coloring avoiding all monochromatic skew Type-II Pythagorean triples
(`2 * y₁ < y₂` and `v₂(y₂) < v₂(y₁)`). -/
def H2 : Prop :=
  ∃ (r : ℕ) (χ : ℕ → Fin r), ∀ y₁ y₂ y₃ : ℕ, 0 < y₁ → 0 < y₂ → 0 < y₃ →
    y₁ ^ 2 + y₂ ^ 2 = y₃ ^ 2 → 2 * y₁ < y₂ →
    padicValNat 2 y₂ < padicValNat 2 y₁ →
    ¬ (χ (y₁ ^ 2) = χ (y₂ ^ 2) ∧ χ (y₂ ^ 2) = χ (y₃ ^ 2))

section

/-- Pigeonhole induction for Schur's theorem on finite difference sets. -/
theorem schur_diff_induction : ∀ r : ℕ, ∃ N : ℕ, 2 ≤ N ∧
    ∀ (S : Finset ℕ), N ≤ S.card → ∀ (χ : ℕ → Fin r),
      ∃ a b c : ℕ, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a < b ∧ b < c ∧
        χ (b - a) = χ (c - b) ∧ χ (c - b) = χ (c - a) := by
  intro r
  induction r with
  | zero =>
    refine ⟨2, le_refl 2, fun S _ χ => ?_⟩
    exact Fin.elim0 (χ 0)
  | succ r ih =>
    rcases ih with ⟨Nr, hNr2, hNr⟩
    refine ⟨(r + 1) * Nr + 2, by omega, fun S hS χ => ?_⟩
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m : ℕ := S.min' hSne
    have hmS : m ∈ S := Finset.min'_mem S hSne
    let S' : Finset ℕ := S.erase m
    have hS'eq : S'.card = S.card - 1 := Finset.card_erase_of_mem hmS
    have hS'card : (r + 1) * Nr + 1 ≤ S'.card := by omega
    have hsum : ∑ col : Fin (r + 1), (S'.filter (fun x => χ (x - m) = col)).card = S'.card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext x
        simp
      · intro c₁ _ c₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
    have hex_col : ∃ col : Fin (r + 1), Nr ≤ (S'.filter (fun x => χ (x - m) = col)).card := by
      by_contra hall
      push Not at hall
      have hle : ∑ col : Fin (r + 1), (S'.filter (fun x => χ (x - m) = col)).card ≤
          ∑ _col : Fin (r + 1), Nr :=
        Finset.sum_le_sum fun col _ => Nat.le_of_lt (hall col)
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
      omega
    rcases hex_col with ⟨c₀, hc₀⟩
    let T : Finset ℕ := S'.filter (fun x => χ (x - m) = c₀)
    have hTcard : Nr ≤ T.card := hc₀
    have hTS : ∀ x ∈ T, x ∈ S := fun x hx => Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1
    have hm_lt : ∀ x ∈ T, m < x := by
      intro x hx
      have hx' := (Finset.mem_filter.mp hx).1
      have hne : x ≠ m := (Finset.mem_erase.mp hx').1
      have hle : m ≤ x := Finset.min'_le S x (Finset.mem_of_mem_erase hx')
      omega
    by_cases hhit : ∃ b ∈ T, ∃ c ∈ T, b < c ∧ χ (c - b) = c₀
    · rcases hhit with ⟨b, hbT, c, hcT, hbc, hcb⟩
      refine ⟨m, b, c, hmS, hTS b hbT, hTS c hcT, hm_lt b hbT, hbc, ?_, ?_⟩
      · rw [(Finset.mem_filter.mp hbT).2, hcb]
      · rw [hcb, (Finset.mem_filter.mp hcT).2]
    · push Not at hhit
      by_cases hr0 : r = 0
      · subst hr0
        have h2 : 1 < T.card := by omega
        rcases Finset.one_lt_card.mp h2 with ⟨x, hx, y, hy, hxy⟩
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · exact absurd (Fin.ext (by omega : (χ (y - x)).val = c₀.val)) (hhit x hx y hy hlt)
        · exact absurd (Fin.ext (by omega : (χ (x - y)).val = c₀.val)) (hhit y hy x hx hgt)
      · classical
        have hne_fin : ∀ k : Fin (r + 1), k ≠ c₀ → ∃ j : Fin r, c₀.succAbove j = k :=
          fun k hk => Fin.exists_succAbove_eq hk
        let χ' : ℕ → Fin r := fun d =>
          if hd : χ d ≠ c₀ then Classical.choose (hne_fin (χ d) hd) else ⟨0, by omega⟩
        have hχ'_spec : ∀ d : ℕ, χ d ≠ c₀ → c₀.succAbove (χ' d) = χ d := by
          intro d hd
          simp only [χ', dif_pos hd]
          exact Classical.choose_spec (hne_fin (χ d) hd)
        rcases hNr T hTcard χ' with ⟨a, b, c, haT, hbT, hcT, hab, hbc, h1, h2⟩
        have hba : χ (b - a) ≠ c₀ := hhit a haT b hbT hab
        have hcb : χ (c - b) ≠ c₀ := hhit b hbT c hcT hbc
        have hca : χ (c - a) ≠ c₀ := hhit a haT c hcT (lt_trans hab hbc)
        refine ⟨a, b, c, hTS a haT, hTS b hbT, hTS c hcT, hab, hbc, ?_, ?_⟩
        · rw [← hχ'_spec _ hba, ← hχ'_spec _ hcb, h1]
        · rw [← hχ'_spec _ hcb, ← hχ'_spec _ hca, h2]

/-- Unconditional proof of Schur's theorem: `x₁ + x₂ - x₃ = 0` is partition regular. -/
theorem pr_schur : PR 3 ![1, 1, -1] := by
  intro r χ
  rcases schur_diff_induction r with ⟨N, _, hN⟩
  have hcard : N ≤ (Finset.range N).card := by rw [Finset.card_range]
  rcases hN (Finset.range N) hcard χ with ⟨a, b, c, _, _, _, hab, hbc, h1, h2⟩
  refine ⟨![b - a, c - b, c - a], ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp <;> omega
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [h1, h2]
  · simp [Fin.sum_univ_three]
    omega

/-- Any coefficient tuple with `∑ i, c i = 0` is trivially partition regular in the squares. -/
theorem prSq_of_sum_eq_zero {s : ℕ} {c : Fin s → ℤ} (hsum : ∑ i, c i = 0) : PRSq s c := by
  intro r χ
  refine ⟨fun _ => 1, fun _ => Nat.zero_lt_one, fun _ _ => rfl, ?_⟩
  simpa using hsum

/-- No equation in `s = 0` or `s = 1` variables can satisfy `PR s c ∧ ¬ PRSq s c`. -/
theorem not_witness_of_le_one {s : ℕ} (hs : s ≤ 1) {c : Fin s → ℤ} (hc : ∀ i, c i ≠ 0) :
    ¬ (PR s c ∧ ¬ PRSq s c) := by
  rintro ⟨hpr, hnsq⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
  · exact hnsq (prSq_of_sum_eq_zero (by simp))
  · rcases hpr 1 (fun _ => 0) with ⟨x, hpos, _, heq⟩
    simp only [Fin.sum_univ_one] at heq
    have hx0 : (x 0 : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt (hpos 0))
    exact mul_ne_zero (hc 0) hx0 heq

/-- No equation in `s = 2` variables with nonzero coefficients satisfies `PR 2 c ∧ ¬ PRSq 2 c`. -/
theorem not_witness_two {c : Fin 2 → ℤ} (hc : ∀ i, c i ≠ 0) : ¬ (PR 2 c ∧ ¬ PRSq 2 c) := by
  rintro ⟨hpr, hnsq⟩
  have hsum_ne : c 0 + c 1 ≠ 0 := fun h0 => hnsq (prSq_of_sum_eq_zero (by simpa [Fin.sum_univ_two]))
  by_cases habs : (c 0).natAbs = (c 1).natAbs
  · have hsame : c 0 = c 1 := by
      rcases Int.natAbs_eq_natAbs_iff.mp habs with h | h
      · exact h
      · exfalso; omega
    rcases hpr 1 (fun _ => 0) with ⟨x, hpos, _, heq⟩
    simp only [Fin.sum_univ_two, ← hsame] at heq
    have hsum_pos : (0 : ℤ) < (x 0 : ℤ) + (x 1 : ℤ) := by
      have h0 : 0 < x 0 := hpos 0
      have h1 : 0 < x 1 := hpos 1
      omega
    have hfac : c 0 * ((x 0 : ℤ) + (x 1 : ℤ)) = 0 := by linarith
    exact mul_ne_zero (hc 0) (ne_of_gt hsum_pos) hfac
  · let a : ℕ := (c 0).natAbs
    let b : ℕ := (c 1).natAbs
    have ha : a ≠ 0 := Int.natAbs_ne_zero.mpr (hc 0)
    have hb : b ≠ 0 := Int.natAbs_ne_zero.mpr (hc 1)
    have hex_p : ∃ p : ℕ, p.Prime ∧ padicValNat p a ≠ padicValNat p b := by
      by_contra hno
      push Not at hno
      have hfac_eq : a.factorization = b.factorization := by
        ext p
        by_cases hp : p.Prime
        · have : Fact p.Prime := ⟨hp⟩
          rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
          exact hno p hp
        · rw [Nat.factorization_eq_zero_of_not_prime _ hp,
              Nat.factorization_eq_zero_of_not_prime _ hp]
      exact habs (Nat.factorization_inj ha hb hfac_eq)
    rcases hex_p with ⟨p, hp, hvp⟩
    have : Fact p.Prime := ⟨hp⟩
    let d : ℕ := max (padicValNat p a) (padicValNat p b) - min (padicValNat p a) (padicValNat p b)
    have hd : 0 < d := by omega
    let M : ℕ := d + 1
    let χ : ℕ → Fin M := fun n => ⟨padicValNat p n % M, Nat.mod_lt _ (by omega)⟩
    rcases hpr M χ with ⟨x, hpos, hmono, heq⟩
    simp only [Fin.sum_univ_two] at heq
    have hmul_eq : a * x 0 = b * x 1 := by
      have h1 : c 0 * (x 0 : ℤ) = -(c 1 * (x 1 : ℤ)) := by linarith
      have h2 := congrArg Int.natAbs h1
      simpa [a, b, Int.natAbs_mul, Int.natAbs_neg] using h2
    have hv_eq : padicValNat p a + padicValNat p (x 0) = padicValNat p b + padicValNat p (x 1) := by
      have hx0 : x 0 ≠ 0 := ne_of_gt (hpos 0)
      have hx1 : x 1 ≠ 0 := ne_of_gt (hpos 1)
      have hv1 := congrArg (padicValNat p) hmul_eq
      rwa [padicValNat.mul ha hx0, padicValNat.mul hb hx1] at hv1
    have hcol : padicValNat p (x 0) ≡ padicValNat p (x 1) [MOD M] :=
      congrArg Fin.val (hmono 0 1)
    have hdiff_mod : d % M = 0 := by
      by_cases hlt : padicValNat p a < padicValNat p b
      · have hx_eq : padicValNat p (x 0) = padicValNat p (x 1) + d := by omega
        have hme : padicValNat p (x 1) + d ≡ padicValNat p (x 1) + 0 [MOD M] := by
          simpa [hx_eq] using hcol
        exact Nat.ModEq.add_left_cancel' (padicValNat p (x 1)) hme
      · have hx_eq : padicValNat p (x 1) = padicValNat p (x 0) + d := by omega
        have hme : padicValNat p (x 0) + d ≡ padicValNat p (x 0) + 0 [MOD M] := by
          simpa [hx_eq] using hcol.symm
        exact Nat.ModEq.add_left_cancel' (padicValNat p (x 0)) hme
    rw [Nat.mod_eq_of_lt (by omega : d < M)] at hdiff_mod
    omega

/-- Unconditional 2-adic Pythagorean rigidity: every positive Pythagorean triple satisfies
`y₁ ≠ y₂` and `padicValNat 2 y₁ ≠ padicValNat 2 y₂`. -/
theorem pyth_two_adic_rigidity {y₁ y₂ y₃ : ℕ} (h1 : 0 < y₁) (h2 : 0 < y₂)
    (heq : y₁ ^ 2 + y₂ ^ 2 = y₃ ^ 2) :
    y₁ ≠ y₂ ∧ padicValNat 2 y₁ ≠ padicValNat 2 y₂ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv_ne : padicValNat 2 y₁ ≠ padicValNat 2 y₂ := by
    intro hveq
    set a := padicValNat 2 y₁
    have h2a1 : 2 ^ a ∣ y₁ := pow_padicValNat_dvd
    have h2a2 : 2 ^ a ∣ y₂ := hveq ▸ pow_padicValNat_dvd
    rcases h2a1 with ⟨u₁, hu₁⟩
    rcases h2a2 with ⟨u₂, hu₂⟩
    have hu₁_odd : u₁ % 2 = 1 := by
      by_contra hnot
      have h2u : 2 ∣ u₁ := by omega
      have hdvd : 2 ^ (a + 1) ∣ y₁ := by
        rcases h2u with ⟨t, rfl⟩
        exact ⟨t, by rw [hu₁]; ring⟩
      have hle := padicValNat_dvd_iff_le (ne_of_gt h1) |>.mp hdvd
      omega
    have hu₂_odd : u₂ % 2 = 1 := by
      by_contra hnot
      have h2u : 2 ∣ u₂ := by omega
      have hdvd : 2 ^ (a + 1) ∣ y₂ := by
        rcases h2u with ⟨t, rfl⟩
        exact ⟨t, by rw [hu₂]; ring⟩
      have hle := padicValNat_dvd_iff_le (ne_of_gt h2) |>.mp hdvd
      omega
    have hsq_dvd : (2 ^ a) ^ 2 ∣ y₃ ^ 2 := by
      rw [← heq, hu₁, hu₂]
      exact ⟨u₁ ^ 2 + u₂ ^ 2, by ring⟩
    have h2a3 : 2 ^ a ∣ y₃ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hsq_dvd
    rcases h2a3 with ⟨u₃, hu₃⟩
    have hpos_pow : 0 < (2 ^ a) ^ 2 := by positivity
    have hred : u₁ ^ 2 + u₂ ^ 2 = u₃ ^ 2 := by
      have hmul : (2 ^ a) ^ 2 * (u₁ ^ 2 + u₂ ^ 2) = (2 ^ a) ^ 2 * u₃ ^ 2 := by
        calc (2 ^ a) ^ 2 * (u₁ ^ 2 + u₂ ^ 2) = (2 ^ a * u₁) ^ 2 + (2 ^ a * u₂) ^ 2 := by ring
          _ = y₁ ^ 2 + y₂ ^ 2 := by rw [← hu₁, ← hu₂]
          _ = y₃ ^ 2 := heq
          _ = (2 ^ a * u₃) ^ 2 := by rw [hu₃]
          _ = (2 ^ a) ^ 2 * u₃ ^ 2 := by ring
      exact Nat.eq_of_mul_eq_mul_left hpos_pow hmul
    have hmod1 : u₁ ^ 2 % 4 = 1 := by
      have : u₁ = 2 * (u₁ / 2) + 1 := by omega
      rw [this]
      ring_nf
      omega
    have hmod2 : u₂ ^ 2 % 4 = 1 := by
      have : u₂ = 2 * (u₂ / 2) + 1 := by omega
      rw [this]
      ring_nf
      omega
    have hmod3 : u₃ ^ 2 % 4 = 0 ∨ u₃ ^ 2 % 4 = 1 := by
      rcases Nat.even_or_odd u₃ with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · left; ring_nf; omega
      · right; ring_nf; omega
    omega
  exact ⟨fun heq12 => hv_ne (congrArg (padicValNat 2) heq12), hv_ne⟩

/-- Unconditional 5-coloring avoiding all balanced Pythagorean triples (`y₁ < y₂ ≤ 2 * y₁`). -/
theorem five_coloring_no_balanced_pyth :
    ∃ χ : ℕ → Fin 5, ∀ y₁ y₂ y₃ : ℕ, 0 < y₁ → 0 < y₂ → 0 < y₃ →
      y₁ ^ 2 + y₂ ^ 2 = y₃ ^ 2 → y₁ < y₂ → y₂ ≤ 2 * y₁ →
      χ (y₂ ^ 2) ≠ χ (y₃ ^ 2) := by
  let χ : ℕ → Fin 5 := fun n => ⟨Nat.log 2 (n ^ 4) % 5, Nat.mod_lt _ (by decide)⟩
  refine ⟨χ, fun y₁ y₂ y₃ h1 h2 _ heq hlt hbal => ?_⟩
  have hlo : 5 * y₂ ^ 2 ≤ 4 * y₃ ^ 2 := by nlinarith
  have hhi : y₃ ^ 2 < 2 * y₂ ^ 2 := by nlinarith
  have hpow_lo : 2 * (y₂ ^ 2) ^ 4 < (y₃ ^ 2) ^ 4 := by
    have h4 : (5 * y₂ ^ 2) ^ 4 ≤ (4 * y₃ ^ 2) ^ 4 := Nat.pow_le_pow_left hlo 4
    have hpos : 0 < (y₂ ^ 2) ^ 4 := by positivity
    nlinarith
  have hpow_hi : (y₃ ^ 2) ^ 4 < 2 ^ 4 * (y₂ ^ 2) ^ 4 := by
    have h4 : (y₃ ^ 2) ^ 4 < (2 * y₂ ^ 2) ^ 4 := Nat.pow_lt_pow_left hhi (by decide)
    linarith [show (2 * y₂ ^ 2) ^ 4 = 2 ^ 4 * (y₂ ^ 2) ^ 4 by ring]
  set A := (y₂ ^ 2) ^ 4
  set B := (y₃ ^ 2) ^ 4
  have hApos : 0 < A := by positivity
  have hlog_lb : Nat.log 2 A + 1 ≤ Nat.log 2 B := by
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    have hp : 2 ^ Nat.log 2 A ≤ A := Nat.pow_log_le_self 2 (ne_of_gt hApos)
    rw [pow_succ]
    omega
  have hlog_ub : Nat.log 2 B ≤ Nat.log 2 A + 4 := by
    by_contra hgt
    push Not at hgt
    have hp1 : 2 ^ (Nat.log 2 A + 5) ≤ B := by
      calc 2 ^ (Nat.log 2 A + 5) ≤ 2 ^ Nat.log 2 B :=
            Nat.pow_le_pow_right (by decide) hgt
        _ ≤ B := Nat.pow_log_le_self 2 (by positivity)
    have hp2 : A < 2 ^ (Nat.log 2 A + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) A
    have hp3 : 2 ^ 4 * A < 2 ^ (Nat.log 2 A + 5) := by
      have : 2 ^ (Nat.log 2 A + 5) = 2 ^ 4 * 2 ^ (Nat.log 2 A + 1) := by ring
      rw [this]
      exact Nat.mul_lt_mul_of_pos_left hp2 (by decide)
    omega
  intro heq_col
  have hmod : Nat.log 2 A % 5 = Nat.log 2 B % 5 := congrArg Fin.val heq_col
  omega

end

/-- Main reduction theorem for `mo-222646`: combining our unconditional proof of Schur's theorem
(`PR 3 ![1, 1, -1]`), 2-adic Pythagorean rigidity, and the balanced 5-coloring with the two
independent skew 2-adic finite colorings (`H1` and `H2`) via product coloring establishes
`∃ s c, (∀ i, c i ≠ 0) ∧ PR s c ∧ ¬ PRSq s c`. -/
theorem main : H1 → H2 → (
    ∃ (s : ℕ) (c : Fin s → ℤ), (∀ i, c i ≠ 0) ∧ PR s c ∧ ¬ PRSq s c) := by
  intro h1 h2
  refine ⟨3, ![1, 1, -1], ?_, pr_schur, ?_⟩
  · intro i
    fin_cases i <;> decide
  · rcases five_coloring_no_balanced_pyth with ⟨χ₀, hχ₀⟩
    rcases h1 with ⟨r₁, χ₁, hχ₁⟩
    rcases h2 with ⟨r₂, χ₂, hχ₂⟩
    intro hprsq
    let χ : ℕ → Fin (5 * (r₁ * r₂)) := fun n =>
      finProdFinEquiv (χ₀ n, finProdFinEquiv (χ₁ n, χ₂ n))
    rcases hprsq (5 * (r₁ * r₂)) χ with ⟨y, hypos, hymono, hysum⟩
    have hpyth : y 0 ^ 2 + y 1 ^ 2 = y 2 ^ 2 := by
      simp [Fin.sum_univ_three] at hysum
      have hcast : ((y 0 ^ 2 + y 1 ^ 2 : ℕ) : ℤ) = ((y 2 ^ 2 : ℕ) : ℤ) := by
        push_cast
        linarith
      exact Int.ofNat.inj hcast
    have h01 : χ₀ (y 0 ^ 2) = χ₀ (y 1 ^ 2) ∧ χ₁ (y 0 ^ 2) = χ₁ (y 1 ^ 2) ∧
        χ₂ (y 0 ^ 2) = χ₂ (y 1 ^ 2) := by
      have hm := finProdFinEquiv.injective (hymono 0 1)
      have hm2 := finProdFinEquiv.injective (congrArg Prod.snd hm)
      exact ⟨congrArg Prod.fst hm, congrArg Prod.fst hm2, congrArg Prod.snd hm2⟩
    have h12 : χ₀ (y 1 ^ 2) = χ₀ (y 2 ^ 2) ∧ χ₁ (y 1 ^ 2) = χ₁ (y 2 ^ 2) ∧
        χ₂ (y 1 ^ 2) = χ₂ (y 2 ^ 2) := by
      have hm := finProdFinEquiv.injective (hymono 1 2)
      have hm2 := finProdFinEquiv.injective (congrArg Prod.snd hm)
      exact ⟨congrArg Prod.fst hm, congrArg Prod.fst hm2, congrArg Prod.snd hm2⟩
    have h02 : χ₀ (y 0 ^ 2) = χ₀ (y 2 ^ 2) ∧ χ₁ (y 0 ^ 2) = χ₁ (y 2 ^ 2) ∧
        χ₂ (y 0 ^ 2) = χ₂ (y 2 ^ 2) :=
      ⟨h01.1.trans h12.1, h01.2.1.trans h12.2.1, h01.2.2.trans h12.2.2⟩
    have hrig := pyth_two_adic_rigidity (hypos 0) (hypos 1) hpyth
    have hhandle : ∀ u v : ℕ, 0 < u → 0 < v → u ^ 2 + v ^ 2 = y 2 ^ 2 → u < v →
        χ₀ (v ^ 2) = χ₀ (y 2 ^ 2) →
        (χ₁ (u ^ 2) = χ₁ (v ^ 2) ∧ χ₁ (v ^ 2) = χ₁ (y 2 ^ 2)) →
        (χ₂ (u ^ 2) = χ₂ (v ^ 2) ∧ χ₂ (v ^ 2) = χ₂ (y 2 ^ 2)) → False := by
      intro u v hu hv huv hlt hc0 hc1 hc2
      by_cases hbal : v ≤ 2 * u
      · exact hχ₀ u v (y 2) hu hv (hypos 2) huv hlt hbal hc0
      · push Not at hbal
        have hvr := (pyth_two_adic_rigidity hu hv huv).2
        rcases lt_or_gt_of_ne hvr with hlt2 | hgt2
        · exact hχ₁ u v (y 2) hu hv (hypos 2) huv hbal hlt2 hc1
        · exact hχ₂ u v (y 2) hu hv (hypos 2) huv hbal hgt2 hc2
    rcases lt_or_gt_of_ne hrig.1 with hlt | hgt
    · exact hhandle (y 0) (y 1) (hypos 0) (hypos 1) hpyth hlt h12.1 ⟨h01.2.1, h12.2.1⟩
        ⟨h01.2.2, h12.2.2⟩
    · exact hhandle (y 1) (y 0) (hypos 1) (hypos 0) (by linarith) hgt h02.1
        ⟨h01.2.1.symm, h02.2.1⟩ ⟨h01.2.2.symm, h02.2.2⟩

end OMA.R_mo_222646_R1
