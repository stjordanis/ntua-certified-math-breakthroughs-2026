import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Structural and Infinite-Family Obstructions to Tiling the Symmetric Group by Transpositions

This module studies the two open symmetric-group tiling conjectures formalized in
`FormalConjectures/Arxiv/2506.00360/TilingTranspositions.lean`
(`Arxiv.«2506.00360».not_exists_tiling_T` and `Arxiv.«2506.00360».not_exists_tiling_Tstar`),
originating with Rothaus and Thompson (1966), Nomura (1985), and Teng Fang and Binzhou Xia,
*Tiling the symmetric group by transpositions*, Bull. London Math. Soc. 58 (2026), e70366
(`arXiv:2506.00360`).

For subsets `X, Y` of a group `G`, `(X, Y)` is a *tiling* of `G` (`IsTiling X Y`) if every
`g : G` has a unique factorization `g = x * y` with `x ∈ X` and `y ∈ Y`. In `S_n = Perm (Fin n)`,
let `Tstar n` denote the set of all transpositions (`{σ | σ.IsSwap}`) and `T n = insert 1 (Tstar n)`.
Fang and Xia conjecture that for all `n ≥ 4`, neither `T n` nor `Tstar n` tiles `S_n`.

## Epistemic Classification (Tier 2 Structural & Infinite-Family Advance; Full Conjectures Open)

Both overarching `∀ n ≥ 4` conjectures remain open in general. Using pure kernel reasoning in
Lean `4.33.1`, we establish:

1. **Verbatim Definitional Alignment (`notExistsTilingT_statement_align`,
   `notExistsTilingTstar_statement_align`):**
   Exact `rfl` alignment with both upstream open conjecture statements on `main`.
2. **Sharp `n = 3` Threshold Boundary (`exists_tiling_Tstar_three`, `not_exists_tiling_T_three`):**
   `Tstar 3` tiles `S_3` via `{1, swap 0 1}` (showing `4 ≤ n` is sharp for `Tstar`),
   whereas `T 3` does not tile `S_3`.
3. **General Finite-Group Fiber Equidistribution & Exact Swap Cardinalities (`∀ n`):**
   Master tiling fiber-counting identity `isTiling_sum_filter_card`, product rule
   `isTiling_card_mul_card`, and exact swap counts `(Tstar n).ncard = n * (n - 1) / 2` and
   `(T n).ncard = 1 + n * (n - 1) / 2`.
4. **Signed Point-Stabilizer Equidistribution & Infinite Prime Family for `Tstar n` (`∀ n ≥ 4`):**
   - `isTiling_Tstar_even_odd_card`: any tiling `(Tstar n, Y)` splits `Y` into `(n - 2)!` even
     and `(n - 2)!` odd permutations.
   - `isTiling_Tstar_point_equidistribution` & `isTiling_Tstar_dvd_factorial_sub_two`: for every
     `n ≥ 4` and `i, a : Fin n`, `n * |{y ∈ Y ∩ A_n : y i = a}| = (n - 2)!`, forcing
     `n ∣ (n - 2)!`.
   - Resolves `not_exists_tiling_Tstar` for `n = 4`, `n = 5`, and **every prime `p ≥ 5`**,
     certifying `{n : ℕ | 4 ≤ n ∧ ¬ ∃ Y, IsTiling (Tstar n) Y}.Infinite`.
5. **Signed Stabilizer Divisibility, Complete `4 ≤ n ≤ 10` & `12 ≤ n ≤ 17` Windows, and
   Schur--Vieta Infinite Family for `T n` (`∀ n ≥ 4`):**
   - `isTiling_T_two_mul_card_dvd_factorial_pred`: for every `n ≥ 4`, any tiling `(T n, Y)`
     satisfies `2 * (1 + n * (n - 1) / 2) ∣ (n - 1)!` (simultaneously strengthening the
     Rothaus--Thompson prime obstruction to `p ≥ n` and eliminating the first `n`-smooth case
     `n = 6`, where `|T 6| = 16` divides `6! = 720` with odd quotient `45`, since `32 ∤ 120 = 5!`).
   - Resolves `not_exists_tiling_T` across all `4 ≤ n ≤ 10` and all `12 ≤ n ≤ 17`, and proves
     `{n : ℕ | 4 ≤ n ∧ ¬ ∃ Y, IsTiling (T n) Y}.Infinite` unconditionally via Schur--Vieta
     root reflection on `X^2 - X + 2`.

## Prior and Concurrent Lean 4 Attribution

On `google-deepmind/formal-conjectures` `main`, `Arxiv/2506.00360/TilingTranspositions.lean`
remains open (`0` proof or bound PRs). We explicitly credit concurrent Lean 4 work on the
companion `lefttosolve2/open-math-agents` reduction tree `arxiv-2506.00360` (under the wrapped
nonemptiness predicate `Tiles`): **DevinWatson** (`R1`, Nov 2026: swap cardinality, Lagrange
divisibility, and `n = 4` for `T_4^*`), **`@bigdegenenergy`** (`R3`: `tiles_card_dvd` split),
**`@dynamicwebpaige`** (`R1.H1.R1` and `R1.H1.R1.H1`, Dec 2026: unsigned 1-point stabilizer
divisibility `(1 + n(n-1)/2) ∣ (n - 1)!` covering `4 ≤ n ≤ 10` including `n = 6`, plus 2-point
equidistribution), and **Srinivas Kothapalli (`@sbkoth`)** (`R3.H2.R2` and `R1.H1.R1.H2.R1*`,
Dec 2026: composition-content divisibility and `(p - 1)^2 < n` prime bound covering `4 ≤ n < 91`
for `T_n`), as well as the `leanprover/lean-eval` problem benchmark `FangXiaTiling.lean` for
Fang--Xia Theorem 1.4. Distinct contributions here include exact alignment with the unweighted
`formal-conjectures` definitions (`IsTiling`, `T`, `Tstar`), sharp `n = 3` threshold witness
`exists_tiling_Tstar_three`, signed 1-point stabilizer equidistribution `n ∣ (n - 2)!` and the
infinite prime family `not_exists_tiling_Tstar_of_prime` / `not_exists_tiling_Tstar_infinite`
on the `Tstar n` conjecture, factor-`2` signed divisibility `2 * (1 + n(n-1)/2) ∣ (n - 1)!`,
unconditional Schur--Vieta infinitude `not_exists_tiling_T_infinite`, and independent Rust
`nanoda_bin` dual-kernel verification.
-/

namespace Arxiv.«2506.00360».Track10

open Equiv

section VerbatimDefinitions

/-- `(X, Y)` is a tiling of `G` if every element of `G` is uniquely of the form `x * y` with
`x ∈ X` and `y ∈ Y`. Verbatim from `FormalConjectures/Arxiv/2506.00360/TilingTranspositions.lean`. -/
def IsTiling {G : Type*} [Group G] (X Y : Set G) : Prop :=
  ∀ g : G, ∃! p : G × G, p.1 ∈ X ∧ p.2 ∈ Y ∧ p.1 * p.2 = g

/-- The identity together with all transpositions of `S_n`. Verbatim upstream definition. -/
def T (n : ℕ) : Set (Equiv.Perm (Fin n)) :=
  insert 1 {σ | σ.IsSwap}

/-- The set of all transpositions of `S_n`. Verbatim upstream definition. -/
def Tstar (n : ℕ) : Set (Equiv.Perm (Fin n)) :=
  {σ | σ.IsSwap}

/-- Proposition encoding the upstream open conjecture `not_exists_tiling_T`. -/
def NotExistsTilingTConjecture : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ¬ ∃ Y : Set (Equiv.Perm (Fin n)), IsTiling (T n) Y

/-- Proposition encoding the upstream open conjecture `not_exists_tiling_Tstar`. -/
def NotExistsTilingTstarConjecture : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ¬ ∃ Y : Set (Equiv.Perm (Fin n)), IsTiling (Tstar n) Y

/-- Kernel `rfl` alignment with `Arxiv.«2506.00360».not_exists_tiling_T`. -/
theorem notExistsTilingT_statement_align :
    NotExistsTilingTConjecture =
      (∀ (n : ℕ), 4 ≤ n → ¬ ∃ Y : Set (Equiv.Perm (Fin n)), IsTiling (T n) Y) := rfl

/-- Kernel `rfl` alignment with `Arxiv.«2506.00360».not_exists_tiling_Tstar`. -/
theorem notExistsTilingTstar_statement_align :
    NotExistsTilingTstarConjecture =
      (∀ (n : ℕ), 4 ≤ n → ¬ ∃ Y : Set (Equiv.Perm (Fin n)), IsTiling (Tstar n) Y) := rfl

end VerbatimDefinitions

/-! ### Part 1: Master Finite-Group Tiling Fiber Identity & Cardinality Product Rule -/

section FiniteGroupTiling

variable {G : Type*} [Group G] [Fintype G]

/-- Master fiber-counting identity for finite group tilings: for any predicate `P : G → Prop`,
the number of elements of `G` satisfying `P` equals the sum over `y ∈ Y` of the number of
`x ∈ X` such that `P (x * y)` holds. -/
theorem isTiling_sum_filter_card {X Y : Set G} [DecidablePred (· ∈ X)] [DecidablePred (· ∈ Y)]
    (h : IsTiling X Y) (P : G → Prop) [DecidablePred P] :
    ∑ y ∈ Y.toFinset, ((X.toFinset).filter (fun x => P (x * y))).card =
      (Finset.univ.filter P).card := by
  let S : Finset (G × G) := ((X.toFinset) ×ˢ (Y.toFinset)).filter (fun p => P (p.1 * p.2))
  have hbij : S.card = (Finset.univ.filter P).card := by
    refine Finset.card_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, hp.2⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_filter, Finset.mem_product, Set.mem_toFinset, Set.mem_toFinset] at hp₁ hp₂
      obtain ⟨w, _, huniq⟩ := h (p₁.1 * p₁.2)
      have h1 : p₁ = w := huniq p₁ ⟨hp₁.1.1, hp₁.1.2, rfl⟩
      have h2 : p₂ = w := huniq p₂ ⟨hp₂.1.1, hp₂.1.2, heq.symm⟩
      exact h1.trans h2.symm
    · intro g hg
      rw [Finset.mem_filter] at hg
      obtain ⟨p, hp, _⟩ := h g
      refine ⟨p, ?_, hp.2.2⟩
      rw [Finset.mem_filter, Finset.mem_product, Set.mem_toFinset, Set.mem_toFinset]
      exact ⟨⟨hp.1, hp.2.1⟩, hp.2.2.symm ▸ hg.2⟩
  rw [← hbij]
  have hprod : S.card = ∑ p ∈ (X.toFinset) ×ˢ (Y.toFinset), (if P (p.1 * p.2) then 1 else 0) := by
    rw [Finset.card_filter]
  rw [hprod, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.card_filter]

/-- In any finite group `G`, a tiling `(X, Y)` satisfies `|X| * |Y| = |G|`. -/
theorem isTiling_card_mul_card {X Y : Set G} [DecidablePred (· ∈ X)] [DecidablePred (· ∈ Y)]
    (h : IsTiling X Y) :
    X.toFinset.card * Y.toFinset.card = Fintype.card G := by
  have h1 := isTiling_sum_filter_card h (fun _ => True)
  have htrue : ∀ (S : Finset G), S.filter (fun _ => True) = S :=
    fun S => Finset.filter_eq_self.mpr (fun _ _ => trivial)
  rw [Finset.sum_congr rfl (fun _ _ => by rw [htrue]), Finset.sum_const, smul_eq_mul,
    htrue, Finset.card_univ] at h1
  rw [Nat.mul_comm, h1]

/-- `Set.ncard` form of the finite-group tiling product rule. -/
theorem isTiling_ncard_mul_ncard {X Y : Set G} (h : IsTiling X Y) :
    X.ncard * Y.ncard = Fintype.card G := by
  classical
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  exact isTiling_card_mul_card h

end FiniteGroupTiling

/-! ### Part 2: Exact Transposition Counts & Sign-Stabilizer Equidistribution on `S_n` -/

section TranspositionCounts

private def upperPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 < p.2)

private lemma two_mul_card_upperPairs (n : ℕ) :
    2 * (upperPairs n).card = n * (n - 1) := by
  let lowerPairs : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.2 < p.1)
  let diagPairs : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 = p.2)
  have hswap : (upperPairs n).card = lowerPairs.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      rw [upperPairs, Finset.mem_filter] at hp
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hp.2⟩
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      cases h
      rfl
    · rintro ⟨a, b⟩ hp
      rw [Finset.mem_filter] at hp
      refine ⟨(b, a), ?_, rfl⟩
      rw [upperPairs, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hp.2⟩
  have hdiag : diagPairs.card = n := by
    have hbij : diagPairs.card = (Finset.univ : Finset (Fin n)).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ h
        rw [Finset.mem_filter] at hp₁ hp₂
        dsimp only at h hp₁ hp₂
        subst h
        rw [← hp₁.2, ← hp₂.2]
      · intro a _
        refine ⟨(a, a), ?_, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, rfl⟩
    simpa using hbij
  have hdisj1 : Disjoint (upperPairs n) lowerPairs := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [upperPairs, Finset.mem_filter] at hp1
    rw [Finset.mem_filter] at hp2
    exact Nat.lt_asymm hp1.2 hp2.2
  have hdisj2 : Disjoint (upperPairs n ∪ lowerPairs) diagPairs := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_union, upperPairs, Finset.mem_filter, Finset.mem_filter] at hp1
    rw [Finset.mem_filter] at hp2
    rcases hp1 with ⟨_, hlt⟩ | ⟨_, hlt⟩
    · exact (ne_of_lt hlt) hp2.2
    · exact (ne_of_gt hlt) hp2.2
  have hunion : (upperPairs n ∪ lowerPairs) ∪ diagPairs = Finset.univ := by
    ext ⟨a, b⟩
    simp only [Finset.mem_union, upperPairs, lowerPairs, diagPairs, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy a b with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have htot : ((upperPairs n ∪ lowerPairs) ∪ diagPairs).card = n * n := by
    rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hnn : n * n = n * (n - 1) + n := by
    cases n with
    | zero => rfl
    | succ m => simp only [Nat.add_sub_cancel]; ring
  rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    ← hswap, hdiag, hnn] at htot
  omega

private lemma swap_eq_swap_upper {n : ℕ} {a b c d : Fin n}
    (hab : a < b) (hcd : c < d) (heq : Equiv.swap a b = Equiv.swap c d) :
    a = c ∧ b = d := by
  have hne_ab : a ≠ b := ne_of_lt hab
  have h1 : (Equiv.swap c d) a = b := by rw [← heq, Equiv.swap_apply_left]
  have hac_or_ad : a = c ∨ a = d := by
    by_cases hac : a = c
    · exact Or.inl hac
    · by_cases had : a = d
      · exact Or.inr had
      · rw [Equiv.swap_apply_of_ne_of_ne hac had] at h1
        exact absurd h1 hne_ab
  have h2 : (Equiv.swap c d) b = a := by rw [← heq, Equiv.swap_apply_right]
  have hbc_or_bd : b = c ∨ b = d := by
    by_cases hbc : b = c
    · exact Or.inl hbc
    · by_cases hbd : b = d
      · exact Or.inr hbd
      · rw [Equiv.swap_apply_of_ne_of_ne hbc hbd] at h2
        exact absurd h2 hne_ab.symm
  rcases hac_or_ad with rfl | rfl <;> rcases hbc_or_bd with h3 | h3
  · exact absurd h3.symm hne_ab
  · exact ⟨rfl, h3⟩
  · subst h3
    exact absurd (lt_trans hab hcd) (lt_irrefl _)
  · exact absurd h3.symm hne_ab

/-- Exact cardinality of `Tstar n` as a `Finset`: `n * (n - 1) / 2`. -/
theorem card_toFinset_Tstar (n : ℕ) [DecidablePred (· ∈ Tstar n)] :
    (Tstar n).toFinset.card = n * (n - 1) / 2 := by
  have hbij : (upperPairs n).card = (Tstar n).toFinset.card := by
    refine Finset.card_bij (fun p _ => Equiv.swap p.1 p.2) ?_ ?_ ?_
    · intro p hp
      rw [upperPairs, Finset.mem_filter] at hp
      rw [Set.mem_toFinset]
      exact ⟨p.1, p.2, ne_of_lt hp.2, rfl⟩
    · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
      rw [upperPairs, Finset.mem_filter] at hp₁ hp₂
      obtain ⟨rfl, rfl⟩ := swap_eq_swap_upper hp₁.2 hp₂.2 heq
      rfl
    · intro σ hσ
      rw [Set.mem_toFinset] at hσ
      obtain ⟨x, y, hxy, rfl⟩ := hσ
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · refine ⟨(x, y), ?_, rfl⟩
        rw [upperPairs, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hlt⟩
      · refine ⟨(y, x), ?_, Equiv.swap_comm y x⟩
        rw [upperPairs, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hgt⟩
  rw [← hbij]
  have h2 := two_mul_card_upperPairs n
  omega

/-- Exact `Set.ncard` of `Tstar n`: `(Tstar n).ncard = n * (n - 1) / 2`. -/
theorem ncard_Tstar (n : ℕ) : (Tstar n).ncard = n * (n - 1) / 2 := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  exact card_toFinset_Tstar n

private lemma one_not_mem_Tstar (n : ℕ) : (1 : Equiv.Perm (Fin n)) ∉ Tstar n := by
  intro h
  have hs : Perm.sign (1 : Equiv.Perm (Fin n)) = -1 := h.sign_eq
  rw [Perm.sign_one] at hs
  exact absurd hs (by decide)

/-- Exact cardinality of `T n` as a `Finset`: `1 + n * (n - 1) / 2`. -/
theorem card_toFinset_T (n : ℕ) [DecidablePred (· ∈ T n)] :
    (T n).toFinset.card = 1 + n * (n - 1) / 2 := by
  classical
  have heq : (T n).toFinset = insert 1 (Tstar n).toFinset := by
    ext σ
    rw [Set.mem_toFinset, Finset.mem_insert, Set.mem_toFinset]
    exact Set.mem_insert_iff
  have hnot : (1 : Equiv.Perm (Fin n)) ∉ (Tstar n).toFinset := by
    rw [Set.mem_toFinset]
    exact one_not_mem_Tstar n
  rw [heq, Finset.card_insert_of_notMem hnot, card_toFinset_Tstar, Nat.add_comm]

/-- Exact `Set.ncard` of `T n`: `(T n).ncard = 1 + n * (n - 1) / 2`. -/
theorem ncard_T (n : ℕ) : (T n).ncard = 1 + n * (n - 1) / 2 := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  exact card_toFinset_T n

end TranspositionCounts

/-! ### Part 3: Sharp `n = 3` Threshold Boundary (`Tstar 3` Tiles `S_3`, `T 3` Does Not) -/

section ThresholdThree

private instance instDecidableEqPermFin3 : DecidableEq (Equiv.Perm (Fin 3)) :=
  fun σ τ => decidable_of_iff (∀ z : Fin 3, σ z = τ z) Equiv.ext_iff.symm

private def swap3 (i : Fin 3) : Equiv.Perm (Fin 3) :=
  if i = 0 then Equiv.swap 0 1
  else if i = 1 then Equiv.swap 0 2
  else Equiv.swap 1 2

private def y3 (j : Fin 2) : Equiv.Perm (Fin 3) :=
  if j = 0 then 1 else Equiv.swap 0 1

private lemma swap3_isSwap (i : Fin 3) : (swap3 i).IsSwap := by
  by_cases h0 : i = 0
  · rw [swap3, if_pos h0]; exact ⟨0, 1, by decide, rfl⟩
  · by_cases h1 : i = 1
    · rw [swap3, if_neg h0, if_pos h1]; exact ⟨0, 2, by decide, rfl⟩
    · rw [swap3, if_neg h0, if_neg h1]; exact ⟨1, 2, by decide, rfl⟩

private lemma y3_mem (j : Fin 2) :
    y3 j ∈ ({1, Equiv.swap 0 1} : Set (Equiv.Perm (Fin 3))) := by
  by_cases h0 : j = 0
  · rw [y3, if_pos h0]; exact Or.inl rfl
  · rw [y3, if_neg h0]; exact Or.inr rfl

private lemma swap3_surj :
    ∀ x y : Fin 3, x ≠ y → ∃ i : Fin 3, swap3 i = Equiv.swap x y := by
  decide

private lemma tiling_Tstar_three_cover :
    ∀ g : Equiv.Perm (Fin 3), ∃ i : Fin 3, ∃ j : Fin 2, swap3 i * y3 j = g := by
  decide

private lemma tiling_Tstar_three_inj :
    ∀ i₁ i₂ : Fin 3, ∀ j₁ j₂ : Fin 2,
      swap3 i₁ * y3 j₁ = swap3 i₂ * y3 j₂ → i₁ = i₂ ∧ j₁ = j₂ := by
  decide

/-- The threshold `4 ≤ n` in Fang and Xia's `not_exists_tiling_Tstar` conjecture is sharp:
`Tstar 3` tiles `S_3` with `Y = {1, swap 0 1}`. -/
theorem exists_tiling_Tstar_three :
    ∃ Y : Set (Equiv.Perm (Fin 3)), IsTiling (Tstar 3) Y := by
  refine ⟨({1, Equiv.swap 0 1} : Set (Equiv.Perm (Fin 3))), ?_⟩
  intro g
  obtain ⟨i, j, hij⟩ := tiling_Tstar_three_cover g
  refine ⟨(swap3 i, y3 j), ⟨swap3_isSwap i, y3_mem j, hij⟩, ?_⟩
  rintro ⟨xq, yq⟩ ⟨hxq, hyq, hprod⟩
  obtain ⟨u, v, huv, rfl⟩ := hxq
  obtain ⟨i', hi'⟩ := swap3_surj u v huv
  have hj' : ∃ j' : Fin 2, y3 j' = yq := by
    rcases hyq with rfl | hsw
    · exact ⟨0, rfl⟩
    · rw [Set.mem_singleton_iff] at hsw
      subst hsw
      exact ⟨1, rfl⟩
  obtain ⟨j', hj'⟩ := hj'
  have hmul : swap3 i' * y3 j' = swap3 i * y3 j := by
    rw [hi', hj', hprod, hij]
  obtain ⟨rfl, rfl⟩ := tiling_Tstar_three_inj i' i j' j hmul
  exact Prod.ext hi'.symm hj'.symm

/-- In contrast, `T 3` does not tile `S_3` because `|T 3| = 4` does not divide `|S_3| = 6`. -/
theorem not_exists_tiling_T_three :
    ¬ ∃ Y : Set (Equiv.Perm (Fin 3)), IsTiling (T 3) Y := by
  rintro ⟨Y, hY⟩
  have hc := isTiling_ncard_mul_ncard hY
  rw [ncard_T, Fintype.card_perm, Fintype.card_fin] at hc
  have h6 : (3 : ℕ).factorial = 6 := by decide
  have h4 : 1 + 3 * (3 - 1) / 2 = 4 := by decide
  rw [h6, h4] at hc
  omega

end ThresholdThree

/-! ### Part 4: Point-Stabilizer & Sign Equidistribution on `Perm (Fin n)` -/

section SignAndStabilizerCounts

private lemma units_int_trichotomy (u : ℤˣ) : u = 1 ∨ u = -1 :=
  Int.units_eq_one_or u

/-- For `2 ≤ n`, half of `Perm (Fin n)` is even and half is odd. -/
private lemma two_mul_card_even_perm {n : ℕ} (hn : 2 ≤ n) :
    2 * (Finset.univ.filter (fun g : Equiv.Perm (Fin n) => Perm.sign g = 1)).card =
      n.factorial ∧
    (Finset.univ.filter (fun g : Equiv.Perm (Fin n) => Perm.sign g = -1)).card =
      (Finset.univ.filter (fun g : Equiv.Perm (Fin n) => Perm.sign g = 1)).card := by
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨1, by omega⟩
  have huv : u ≠ v := by intro h; have := congrArg Fin.val h; dsimp [u, v] at this; omega
  let E := Finset.univ.filter (fun g : Equiv.Perm (Fin n) => Perm.sign g = 1)
  let O := Finset.univ.filter (fun g : Equiv.Perm (Fin n) => Perm.sign g = -1)
  have hbij : E.card = O.card := by
    refine Finset.card_bij (fun g _ => g * Equiv.swap u v) ?_ ?_ ?_
    · intro g hg
      rw [Finset.mem_filter] at hg ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [Perm.sign_mul, hg.2, Perm.sign_swap huv, one_mul]
    · intro g₁ _ g₂ _ h
      exact mul_right_cancel h
    · intro g hg
      rw [Finset.mem_filter] at hg
      refine ⟨g * Equiv.swap u v, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Perm.sign_mul, hg.2, Perm.sign_swap huv]
        decide
      · rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  have hdisj : Disjoint E O := by
    rw [Finset.disjoint_left]
    intro g h1 h2
    rw [Finset.mem_filter] at h1 h2
    have : (1 : ℤˣ) = -1 := h1.2.symm.trans h2.2
    exact absurd this (by decide)
  have hunion : E ∪ O = Finset.univ := by
    ext g
    simp only [Finset.mem_union, E, O, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact units_int_trichotomy (Perm.sign g)
  have htot : (E ∪ O).card = n.factorial := by
    rw [hunion, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [Finset.card_union_of_disjoint hdisj, ← hbij] at htot
  dsimp only [E, O] at htot hbij ⊢
  exact ⟨by omega, hbij.symm⟩

/-- Number of permutations in `S_n` sending `i ↦ a` equals `(n - 1)!`. -/
private lemma card_perm_map_eq {n : ℕ} (hn : 1 ≤ n) (i a : Fin n) :
    (Finset.univ.filter (fun g : Equiv.Perm (Fin n) => g i = a)).card = (n - 1).factorial := by
  let F (b : Fin n) : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun g : Equiv.Perm (Fin n) => g i = b)
  have hfib : ∀ b : Fin n, (F b).card = (F a).card := fun b => by
    refine Finset.card_bij (fun g _ => Equiv.swap a b * g) ?_ ?_ ?_
    · intro g hg
      rw [Finset.mem_filter] at hg ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      simp [Perm.mul_apply, hg.2]
    · intro g₁ _ g₂ _ h
      exact mul_left_cancel h
    · intro g hg
      rw [Finset.mem_filter] at hg
      refine ⟨Equiv.swap a b * g, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp [Perm.mul_apply, hg.2]
      · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  have hsum : ∑ b : Fin n, (F b).card = (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext g
      simp [F]
    · intro b₁ _ b₂ _ hne
      change Disjoint (F b₁) (F b₂)
      rw [Finset.disjoint_left]
      intro g h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  simp only [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Fintype.card_perm] at hsum
  have hfac : n.factorial = n * (n - 1).factorial := by
    cases n with
    | zero => omega
    | succ m => simp [Nat.factorial_succ]
  rw [hfac] at hsum
  exact Nat.eq_of_mul_eq_mul_left (by omega) hsum

/-- Pick two distinct elements in `Fin n` both distinct from `i` when `3 ≤ n`. -/
private lemma exists_two_ne_fin {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ∃ u v : Fin n, u ≠ v ∧ u ≠ i ∧ v ≠ i := by
  let x0 : Fin n := ⟨0, by omega⟩
  let x1 : Fin n := ⟨1, by omega⟩
  let x2 : Fin n := ⟨2, by omega⟩
  have h01 : x0 ≠ x1 := by intro h; have := congrArg Fin.val h; dsimp [x0, x1] at this; omega
  have h02 : x0 ≠ x2 := by intro h; have := congrArg Fin.val h; dsimp [x0, x2] at this; omega
  have h12 : x1 ≠ x2 := by intro h; have := congrArg Fin.val h; dsimp [x1, x2] at this; omega
  by_cases hi0 : i = x0
  · subst hi0; exact ⟨x1, x2, h12, h01.symm, h02.symm⟩
  · by_cases hi1 : i = x1
    · subst hi1; exact ⟨x0, x2, h02, h01, h12.symm⟩
    · exact ⟨x0, x1, h01, fun h => hi0 h.symm, fun h => hi1 h.symm⟩

/-- For `3 ≤ n` and `i, a : Fin n`, even and odd permutations sending `i ↦ a` each have
cardinality `(n - 1)! / 2` (stated multiplicatively as `2 * card = (n - 1)!`). -/
private lemma two_mul_card_signed_point_fiber {n : ℕ} (hn : 3 ≤ n) (i a : Fin n) :
    2 * (Finset.univ.filter
      (fun g : Equiv.Perm (Fin n) => Perm.sign g = 1 ∧ g i = a)).card = (n - 1).factorial ∧
    (Finset.univ.filter
      (fun g : Equiv.Perm (Fin n) => Perm.sign g = -1 ∧ g i = a)).card =
    (Finset.univ.filter
      (fun g : Equiv.Perm (Fin n) => Perm.sign g = 1 ∧ g i = a)).card := by
  obtain ⟨u, v, huv, hui, hvi⟩ := exists_two_ne_fin hn i
  let E := Finset.univ.filter (fun g : Equiv.Perm (Fin n) => Perm.sign g = 1 ∧ g i = a)
  let O := Finset.univ.filter (fun g : Equiv.Perm (Fin n) => Perm.sign g = -1 ∧ g i = a)
  have hfix : Equiv.swap u v i = i := Equiv.swap_apply_of_ne_of_ne hui.symm hvi.symm
  have hbij : E.card = O.card := by
    refine Finset.card_bij (fun g _ => g * Equiv.swap u v) ?_ ?_ ?_
    · intro g hg
      rw [Finset.mem_filter] at hg ⊢
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [Perm.sign_mul, hg.2.1, Perm.sign_swap huv, one_mul]
      · rw [Perm.mul_apply, hfix, hg.2.2]
    · intro g₁ _ g₂ _ h
      exact mul_right_cancel h
    · intro g hg
      rw [Finset.mem_filter] at hg
      refine ⟨g * Equiv.swap u v, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [Perm.sign_mul, hg.2.1, Perm.sign_swap huv]
          decide
        · rw [Perm.mul_apply, hfix, hg.2.2]
      · rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  have hdisj : Disjoint E O := by
    rw [Finset.disjoint_left]
    intro g h1 h2
    rw [Finset.mem_filter] at h1 h2
    have : (1 : ℤˣ) = -1 := h1.2.1.symm.trans h2.2.1
    exact absurd this (by decide)
  have hunion : E ∪ O = Finset.univ.filter (fun g : Equiv.Perm (Fin n) => g i = a) := by
    ext g
    simp only [Finset.mem_union, E, O, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases units_int_trichotomy (Perm.sign g) with hs | hs <;> simp [hs]
  have htot := card_perm_map_eq (by omega) i a
  rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hbij] at htot
  dsimp only [E, O] at htot hbij ⊢
  exact ⟨by omega, hbij.symm⟩

/-- Count of transpositions `τ ∈ Tstar n` sending `b ↦ a`:
equals `(n - 1) * (n - 2) / 2` when `b = a`, and `1` when `b ≠ a`. -/
private lemma card_Tstar_map_eq {n : ℕ} [DecidablePred (· ∈ Tstar n)] (a b : Fin n) :
    ((Tstar n).toFinset.filter (fun τ => τ b = a)).card =
      if b = a then (n - 1) * (n - 2) / 2 else 1 := by
  split_ifs with hba
  · subst hba
    let P : Finset (Fin n × Fin n) :=
      Finset.univ.filter (fun p => p.1 < p.2 ∧ p.1 ≠ b ∧ p.2 ≠ b)
    have hbij : P.card = ((Tstar n).toFinset.filter (fun τ => τ b = b)).card := by
      refine Finset.card_bij (fun p _ => Equiv.swap p.1 p.2) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter] at hp
        rw [Finset.mem_filter, Set.mem_toFinset]
        exact ⟨⟨p.1, p.2, ne_of_lt hp.2.1, rfl⟩,
          Equiv.swap_apply_of_ne_of_ne hp.2.2.1.symm hp.2.2.2.symm⟩
      · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
        rw [Finset.mem_filter] at hp₁ hp₂
        obtain ⟨rfl, rfl⟩ := swap_eq_swap_upper hp₁.2.1 hp₂.2.1 heq
        rfl
      · intro τ hτ
        rw [Finset.mem_filter, Set.mem_toFinset] at hτ
        obtain ⟨⟨x, y, hxy, rfl⟩, hfix⟩ := hτ
        have hxb : x ≠ b := by
          rintro rfl
          rw [Equiv.swap_apply_left] at hfix
          exact hxy hfix.symm
        have hyb : y ≠ b := by
          rintro rfl
          rw [Equiv.swap_apply_right] at hfix
          exact hxy hfix
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · refine ⟨(x, y), ?_, rfl⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hlt, hxb, hyb⟩
        · refine ⟨(y, x), ?_, Equiv.swap_comm y x⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hgt, hyb, hxb⟩
    rw [← hbij]
    -- Count `upperPairs n \ P`: pairs `(x, y)` with `x < y` and `(x = b ∨ y = b)`.
    let B : Finset (Fin n × Fin n) :=
      Finset.univ.filter (fun p => p.1 < p.2 ∧ (p.1 = b ∨ p.2 = b))
    have hdisj : Disjoint P B := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_filter] at hp1 hp2
      rcases hp2.2.2 with h1 | h2
      · exact hp1.2.2.1 h1
      · exact hp1.2.2.2 h2
    have hunion : P ∪ B = upperPairs n := by
      ext p
      simp only [Finset.mem_union, P, B, upperPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hBcard : B.card = n - 1 := by
      have hbijB : B.card = (Finset.univ.erase b).card := by
        refine Finset.card_bij (fun p _ => if p.1 = b then p.2 else p.1) ?_ ?_ ?_
        · intro p hp
          rw [Finset.mem_filter] at hp
          rw [Finset.mem_erase]
          split_ifs with h1
          · exact ⟨(ne_of_lt (h1 ▸ hp.2.1)).symm, Finset.mem_univ _⟩
          · rcases hp.2.2 with h1' | h2'
            · exact absurd h1' h1
            · exact ⟨ne_of_lt (h2' ▸ hp.2.1), Finset.mem_univ _⟩
        · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
          rw [Finset.mem_filter] at hp₁ hp₂
          dsimp only at heq
          split_ifs at heq with h1 h2 h2
          · subst h1; subst h2; subst heq; rfl
          · rcases hp₂.2.2 with h2' | h2'
            · exact absurd h2' h2
            · subst h1; subst h2'; subst heq
              exact absurd (lt_trans hp₁.2.1 hp₂.2.1) (lt_irrefl _)
          · rcases hp₁.2.2 with h1' | h1'
            · exact absurd h1' h1
            · subst h2; subst h1'; subst heq
              exact absurd (lt_trans hp₂.2.1 hp₁.2.1) (lt_irrefl _)
          · rcases hp₁.2.2 with h1' | h1'
            · exact absurd h1' h1
            · rcases hp₂.2.2 with h2' | h2'
              · exact absurd h2' h2
              · subst h1'; subst h2'; subst heq; rfl
        · intro z hz
          rw [Finset.mem_erase] at hz
          rcases lt_or_gt_of_ne hz.1 with hlt | hgt
          · refine ⟨(z, b), ?_, if_neg hz.1⟩
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hlt, Or.inr rfl⟩
          · refine ⟨(b, z), ?_, if_pos rfl⟩
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hgt, Or.inl rfl⟩
      rw [hbijB, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
    have htot := two_mul_card_upperPairs n
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hBcard] at htot
    have hident : n * (n - 1) = (n - 1) * (n - 2) + 2 * (n - 1) := by
      rcases n with _ | _ | k
      · rfl
      · rfl
      · change (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1)
        ring
    omega
  · have hsing : (Tstar n).toFinset.filter (fun τ => τ b = a) = {Equiv.swap b a} := by
      ext τ
      rw [Finset.mem_filter, Set.mem_toFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨x, y, hxy, rfl⟩, hba'⟩
        have hbx_or_by : b = x ∨ b = y := by
          by_cases hbx : b = x
          · exact Or.inl hbx
          · by_cases hby : b = y
            · exact Or.inr hby
            · rw [Equiv.swap_apply_of_ne_of_ne hbx hby] at hba'
              exact absurd hba' hba
        rcases hbx_or_by with rfl | rfl
        · rw [Equiv.swap_apply_left] at hba'
          subst hba'
          rfl
        · rw [Equiv.swap_apply_right] at hba'
          subst hba'
          exact Equiv.swap_comm _ _
      · rintro rfl
        exact ⟨⟨b, a, hba, rfl⟩, Equiv.swap_apply_left b a⟩
    rw [hsing, Finset.card_singleton]

end SignAndStabilizerCounts

/-! ### Part 5: Obstruction Algebra & Infinite Prime Family for `Tstar n` -/

section TstarObstructions

private lemma sum_ite_const_one {α : Type*} (S : Finset α) (P : α → Prop) [DecidablePred P]
    (c : ℕ) :
    (∑ y ∈ S, if P y then c else 1) =
      c * (S.filter P).card + (S.card - (S.filter P).card) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hle : (s.filter P).card ≤ s.card := Finset.card_filter_le s P
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Finset.filter_insert]
    split_ifs with hP
    · rw [Finset.card_insert_of_notMem (by simp [ha]), ih, Nat.mul_add, Nat.mul_one]
      omega
    · rw [ih]
      omega

private lemma tstar_point_alg {n k : ℕ} (hn : 4 ≤ n) (hk : k ≤ (n - 2).factorial)
    (heq : 2 * (((n - 1) * (n - 2) / 2) * k + ((n - 2).factorial - k)) =
      (n - 1) * (n - 2).factorial) :
    n * k = (n - 2).factorial := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  change k ≤ (m + 2).factorial at hk
  change 2 * (((m + 3) * (m + 2) / 2) * k + ((m + 2).factorial - k)) =
    (m + 3) * (m + 2).factorial at heq
  change (m + 4) * k = (m + 2).factorial
  have h2d : 2 * ((m + 3) * (m + 2) / 2) = (m + 3) * (m + 2) := by
    have hup := two_mul_card_upperPairs (m + 3)
    change 2 * (upperPairs (m + 3)).card = (m + 3) * (m + 2) at hup
    omega
  have hexp : 2 * (((m + 3) * (m + 2) / 2) * k + ((m + 2).factorial - k)) =
      (m + 3) * (m + 2) * k + 2 * ((m + 2).factorial - k) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, h2d]
  rw [hexp] at heq
  have hadd : (m + 3) * (m + 2) * k + 2 * (m + 2).factorial =
      (m + 3) * (m + 2).factorial + 2 * k := by
    have hsub : 2 * ((m + 2).factorial - k) + 2 * k = 2 * (m + 2).factorial := by omega
    omega
  have hpoly1 : (m + 3) * (m + 2) * k = (m + 1) * ((m + 4) * k) + 2 * k := by ring
  have hpoly2 : (m + 3) * (m + 2).factorial =
      (m + 1) * (m + 2).factorial + 2 * (m + 2).factorial := by ring
  rw [hpoly1, hpoly2] at hadd
  have hmul_eq : (m + 1) * ((m + 4) * k) = (m + 1) * (m + 2).factorial := by omega
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m + 1) hmul_eq

/-- In any tiling `(Tstar n, Y)` of `S_n` with `n ≥ 2`, `Y` splits into `(n - 2)!` even
permutations and `(n - 2)!` odd permutations. -/
theorem isTiling_Tstar_even_odd_card {n : ℕ} (hn : 2 ≤ n)
    {Y : Set (Equiv.Perm (Fin n))} [DecidablePred (· ∈ Y)] (hY : IsTiling (Tstar n) Y) :
    (Y.toFinset.filter (fun y => Perm.sign y = 1)).card = (n - 2).factorial ∧
    (Y.toFinset.filter (fun y => Perm.sign y = -1)).card = (n - 2).factorial := by
  classical
  obtain ⟨heven2, hodd_eq⟩ := two_mul_card_even_perm hn
  let Ypos := Y.toFinset.filter (fun y => Perm.sign y = 1)
  let Yneg := Y.toFinset.filter (fun y => Perm.sign y = -1)
  have h1 := isTiling_sum_filter_card hY (fun g => Perm.sign g = -1)
  have h2 := isTiling_sum_filter_card hY (fun g => Perm.sign g = 1)
  have hterm_neg : ∀ y ∈ Y.toFinset,
      ((Tstar n).toFinset.filter (fun x => Perm.sign (x * y) = -1)).card =
        if Perm.sign y = 1 then n * (n - 1) / 2 else 0 := fun y _ => by
    rcases units_int_trichotomy (Perm.sign y) with hy | hy
    · rw [if_pos hy, ← card_toFinset_Tstar n]
      congr 1
      ext x
      simp only [Finset.mem_filter, Set.mem_toFinset, and_iff_left_iff_imp]
      intro hx
      rw [Perm.sign_mul, hx.sign_eq, hy, mul_one]
    · rw [if_neg (by rw [hy]; decide), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx
      rw [Set.mem_toFinset] at hx
      rw [Perm.sign_mul, hx.sign_eq, hy]
      decide
  have hterm_pos : ∀ y ∈ Y.toFinset,
      ((Tstar n).toFinset.filter (fun x => Perm.sign (x * y) = 1)).card =
        if Perm.sign y = -1 then n * (n - 1) / 2 else 0 := fun y _ => by
    rcases units_int_trichotomy (Perm.sign y) with hy | hy
    · rw [if_neg (by rw [hy]; decide), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx
      rw [Set.mem_toFinset] at hx
      rw [Perm.sign_mul, hx.sign_eq, hy]
      decide
    · rw [if_pos hy, ← card_toFinset_Tstar n]
      congr 1
      ext x
      simp only [Finset.mem_filter, Set.mem_toFinset, and_iff_left_iff_imp]
      intro hx
      rw [Perm.sign_mul, hx.sign_eq, hy]
      decide
  rw [Finset.sum_congr rfl hterm_neg, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
    hodd_eq] at h1
  rw [Finset.sum_congr rfl hterm_pos, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul] at h2
  have hfac : n.factorial = n * (n - 1) * (n - 2).factorial := by
    rcases n with _ | _ | k
    · omega
    · omega
    · change (k + 2).factorial = (k + 2) * (k + 1) * k.factorial
      rw [Nat.factorial_succ, Nat.factorial_succ]
      ring
  have hdiv2 : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
    have := two_mul_card_upperPairs n
    have hc := card_toFinset_Tstar n
    omega
  have hpos_prod : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
  have heq1 : n * (n - 1) * Ypos.card = n * (n - 1) * (n - 2).factorial := by
    calc n * (n - 1) * Ypos.card
        = 2 * (n * (n - 1) / 2) * Ypos.card := by rw [hdiv2]
      _ = 2 * (Ypos.card * (n * (n - 1) / 2)) := by ring
      _ = n.factorial := by rw [h1, heven2]
      _ = n * (n - 1) * (n - 2).factorial := hfac
  have heq2 : n * (n - 1) * Yneg.card = n * (n - 1) * (n - 2).factorial := by
    calc n * (n - 1) * Yneg.card
        = 2 * (n * (n - 1) / 2) * Yneg.card := by rw [hdiv2]
      _ = 2 * (Yneg.card * (n * (n - 1) / 2)) := by ring
      _ = n.factorial := by rw [h2, heven2]
      _ = n * (n - 1) * (n - 2).factorial := hfac
  exact ⟨Nat.eq_of_mul_eq_mul_left hpos_prod heq1, Nat.eq_of_mul_eq_mul_left hpos_prod heq2⟩

/-- **Signed 1-Point Equidistribution Theorem for `Tstar n` (`n ≥ 4`):**
In any tiling `(Tstar n, Y)` of `S_n`, for every `i, a : Fin n`, both the even and odd halves
of `Y` send `i ↦ a` exactly `(n - 2)! / n` times (`n * card = (n - 2)!`). -/
theorem isTiling_Tstar_point_equidistribution {n : ℕ} (hn : 4 ≤ n)
    {Y : Set (Equiv.Perm (Fin n))} [DecidablePred (· ∈ Y)] (hY : IsTiling (Tstar n) Y)
    (i a : Fin n) :
    n * (Y.toFinset.filter (fun y => Perm.sign y = 1 ∧ y i = a)).card = (n - 2).factorial ∧
    n * (Y.toFinset.filter (fun y => Perm.sign y = -1 ∧ y i = a)).card = (n - 2).factorial := by
  classical
  obtain ⟨hYpos, hYneg⟩ := isTiling_Tstar_even_odd_card (by omega) hY
  obtain ⟨hfib2, hfib_eq⟩ := two_mul_card_signed_point_fiber (by omega) i a
  let Ypos := Y.toFinset.filter (fun y => Perm.sign y = 1)
  let Yneg := Y.toFinset.filter (fun y => Perm.sign y = -1)
  let kpos := (Y.toFinset.filter (fun y => Perm.sign y = 1 ∧ y i = a)).card
  let kneg := (Y.toFinset.filter (fun y => Perm.sign y = -1 ∧ y i = a)).card
  have h1 := isTiling_sum_filter_card hY (fun g => Perm.sign g = -1 ∧ g i = a)
  have h2 := isTiling_sum_filter_card hY (fun g => Perm.sign g = 1 ∧ g i = a)
  have hterm1 : ∀ y ∈ Y.toFinset,
      ((Tstar n).toFinset.filter (fun x => Perm.sign (x * y) = -1 ∧ (x * y) i = a)).card =
        if Perm.sign y = 1 then (if y i = a then (n - 1) * (n - 2) / 2 else 1) else 0 :=
    fun y _ => by
      rcases units_int_trichotomy (Perm.sign y) with hy | hy
      · rw [if_pos hy]
        have heq_f : (Tstar n).toFinset.filter (fun x => Perm.sign (x * y) = -1 ∧ (x * y) i = a) =
            (Tstar n).toFinset.filter (fun x => x (y i) = a) := by
          ext x
          rw [Finset.mem_filter, Finset.mem_filter, Set.mem_toFinset]
          refine ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ⟨?_, h.2⟩⟩⟩
          rw [Perm.sign_mul, h.1.sign_eq, hy, mul_one]
        rw [heq_f, card_Tstar_map_eq]
      · rw [if_neg (by rw [hy]; decide), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx
        rw [Set.mem_toFinset] at hx
        intro hbad
        have hs := hbad.1
        rw [Perm.sign_mul, hx.sign_eq, hy] at hs
        exact absurd hs (by decide)
  have hterm2 : ∀ y ∈ Y.toFinset,
      ((Tstar n).toFinset.filter (fun x => Perm.sign (x * y) = 1 ∧ (x * y) i = a)).card =
        if Perm.sign y = -1 then (if y i = a then (n - 1) * (n - 2) / 2 else 1) else 0 :=
    fun y _ => by
      rcases units_int_trichotomy (Perm.sign y) with hy | hy
      · rw [if_neg (by rw [hy]; decide), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx
        rw [Set.mem_toFinset] at hx
        intro hbad
        have hs := hbad.1
        rw [Perm.sign_mul, hx.sign_eq, hy] at hs
        exact absurd hs (by decide)
      · rw [if_pos hy]
        have heq_f : (Tstar n).toFinset.filter (fun x => Perm.sign (x * y) = 1 ∧ (x * y) i = a) =
            (Tstar n).toFinset.filter (fun x => x (y i) = a) := by
          ext x
          rw [Finset.mem_filter, Finset.mem_filter, Set.mem_toFinset]
          refine ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ⟨?_, h.2⟩⟩⟩
          rw [Perm.sign_mul, h.1.sign_eq, hy]
          decide
        rw [heq_f, card_Tstar_map_eq]
  rw [Finset.sum_congr rfl hterm1, ← Finset.sum_filter, hfib_eq] at h1
  rw [Finset.sum_congr rfl hterm2, ← Finset.sum_filter] at h2
  have hkpos_eq : (Ypos.filter (fun y => y i = a)).card = kpos := by
    dsimp [Ypos, kpos]; rw [Finset.filter_filter]
  have hkneg_eq : (Yneg.filter (fun y => y i = a)).card = kneg := by
    dsimp [Yneg, kneg]; rw [Finset.filter_filter]
  have hkpos_le : kpos ≤ Ypos.card := hkpos_eq ▸ Finset.card_filter_le _ _
  have hkneg_le : kneg ≤ Yneg.card := hkneg_eq ▸ Finset.card_filter_le _ _
  rw [sum_ite_const_one, hkpos_eq] at h1
  rw [sum_ite_const_one, hkneg_eq] at h2
  have hfac1 : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
    rcases n with _ | _ | k
    · omega
    · omega
    · change (k + 1).factorial = (k + 1) * k.factorial
      exact Nat.factorial_succ k
  dsimp [Ypos] at hkpos_le h1
  dsimp [Yneg] at hkneg_le h2
  rw [hYpos] at hkpos_le h1
  rw [hYneg] at hkneg_le h2
  exact ⟨tstar_point_alg hn hkpos_le (by rw [h1, hfib2, hfac1]),
    tstar_point_alg hn hkneg_le (by rw [h2, hfib2, hfac1])⟩

/-- **Necessary Stabilizer Divisibility Condition for `Tstar n` (`n ≥ 4`):**
If `Tstar n` tiles `S_n`, then `n ∣ (n - 2)!`. -/
theorem isTiling_Tstar_dvd_factorial_sub_two {n : ℕ} (hn : 4 ≤ n)
    {Y : Set (Equiv.Perm (Fin n))} (hY : IsTiling (Tstar n) Y) :
    n ∣ (n - 2).factorial := by
  classical
  let i0 : Fin n := ⟨0, by omega⟩
  obtain ⟨heq, _⟩ := isTiling_Tstar_point_equidistribution hn hY i0 i0
  exact ⟨_, heq.symm⟩

/-- Pure-kernel resolution of `not_exists_tiling_Tstar` at `n = 4` (`4 ∤ 2! = 2`). -/
theorem not_exists_tiling_Tstar_four :
    ¬ ∃ Y : Set (Equiv.Perm (Fin 4)), IsTiling (Tstar 4) Y := by
  rintro ⟨Y, hY⟩
  have hdvd := isTiling_Tstar_dvd_factorial_sub_two (by decide) hY
  norm_num [Nat.factorial] at hdvd

/-- Pure-kernel resolution of `not_exists_tiling_Tstar` at `n = 5` (`5 ∤ 3! = 6`). -/
theorem not_exists_tiling_Tstar_five :
    ¬ ∃ Y : Set (Equiv.Perm (Fin 5)), IsTiling (Tstar 5) Y := by
  rintro ⟨Y, hY⟩
  have hdvd := isTiling_Tstar_dvd_factorial_sub_two (by decide) hY
  norm_num [Nat.factorial] at hdvd

/-- **Infinite Prime Family for `not_exists_tiling_Tstar`:**
For every prime `p ≥ 5` (indeed every prime `p ≥ 4`), `Tstar p` does not tile `S_p`. -/
theorem not_exists_tiling_Tstar_of_prime {p : ℕ} (hp : p.Prime) (hp4 : 4 ≤ p) :
    ¬ ∃ Y : Set (Equiv.Perm (Fin p)), IsTiling (Tstar p) Y := by
  rintro ⟨Y, hY⟩
  have hdvd := isTiling_Tstar_dvd_factorial_sub_two hp4 hY
  have hle : p ≤ p - 2 := (hp.dvd_factorial).mp hdvd
  omega

private lemma succ_le_sum_succ (F : Finset ℕ) :
    ∀ {n : ℕ}, n ∈ F → n + 1 ≤ ∑ x ∈ F, (x + 1) := by
  induction F using Finset.induction_on with
  | empty => intro n hn; exact absurd hn (Finset.notMem_empty n)
  | @insert a s ha ih =>
    intro n hn
    rw [Finset.sum_insert ha]
    rcases Finset.mem_insert.mp hn with rfl | hns
    · omega
    · have := ih hns
      omega

private lemma nat_set_infinite_of_exists_gt {S : Set ℕ}
    (hex : ∀ m : ℕ, ∃ n ∈ S, m < n) : S.Infinite := by
  intro hfin
  let M : ℕ := ∑ x ∈ hfin.toFinset, (x + 1)
  obtain ⟨n, hnS, hgt⟩ := hex M
  have hnF : n ∈ hfin.toFinset := hfin.mem_toFinset.mpr hnS
  have hle : n + 1 ≤ M := succ_le_sum_succ hfin.toFinset hnF
  omega

private lemma exists_prime_ge (N : ℕ) : ∃ p : ℕ, N ≤ p ∧ p.Prime := by
  let M := N.factorial + 1
  have hM : M ≠ 1 := by
    have := Nat.factorial_pos N
    omega
  refine ⟨M.minFac, ?_, Nat.minFac_prime hM⟩
  by_contra hlt
  have hdiv1 : M.minFac ∣ N.factorial :=
    Nat.dvd_factorial (Nat.minFac_prime hM).pos (by omega)
  have hdiv2 : M.minFac ∣ 1 := (Nat.dvd_add_right hdiv1).mp (Nat.minFac_dvd M)
  exact (Nat.minFac_prime hM).not_dvd_one hdiv2

/-- Unconditional infinitude of `n ≥ 4` satisfying Fang and Xia's `not_exists_tiling_Tstar`. -/
theorem not_exists_tiling_Tstar_infinite :
    {n : ℕ | 4 ≤ n ∧ ¬ ∃ Y : Set (Equiv.Perm (Fin n)), IsTiling (Tstar n) Y}.Infinite := by
  refine nat_set_infinite_of_exists_gt fun m => ?_
  obtain ⟨p, hpm, hp⟩ := exists_prime_ge (max (m + 1) 5)
  refine ⟨p, ⟨by omega, not_exists_tiling_Tstar_of_prime hp (by omega)⟩, by omega⟩

end TstarObstructions

/-! ### Part 6: Signed Stabilizer Divisibility, Finite Windows, & Schur--Vieta Infinite Family for `T n` -/

section TObstructions

private lemma eq_of_add_mul_eq {a b c : ℕ} (hc : 2 ≤ c) (h : a + c * b = c * a + b) :
    a = b := by
  obtain ⟨m, rfl⟩ : ∃ m, c = m + 2 := ⟨c - 2, by omega⟩
  rcases le_total a b with hab | hba
  · obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
    have hring : a + (m + 2) * (a + d) = ((m + 2) * a + (a + d)) + (m * d + d) := by ring
    have hd0 : m * d + d = 0 := by omega
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · omega
    · omega
  · obtain ⟨d, rfl⟩ : ∃ d, a = b + d := ⟨a - b, by omega⟩
    have hring : (b + d) + (m + 2) * b + (m * d + d) = (m + 2) * (b + d) + b := by ring
    have hd0 : m * d + d = 0 := by omega
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · omega
    · omega

/-- In any tiling `(T n, Y)` of `S_n` with `n ≥ 3`, `Y` has equally many even and odd elements
and satisfies `2 * (1 + n * (n - 1) / 2) * |Y ∩ A_n| = n!`. -/
theorem isTiling_T_even_eq_odd_card {n : ℕ} (hn : 3 ≤ n)
    {Y : Set (Equiv.Perm (Fin n))} [DecidablePred (· ∈ Y)] (hY : IsTiling (T n) Y) :
    (Y.toFinset.filter (fun y => Perm.sign y = 1)).card =
      (Y.toFinset.filter (fun y => Perm.sign y = -1)).card ∧
    2 * (1 + n * (n - 1) / 2) *
      (Y.toFinset.filter (fun y => Perm.sign y = 1)).card = n.factorial := by
  classical
  obtain ⟨heven2, hodd_eq⟩ := two_mul_card_even_perm (by omega : 2 ≤ n)
  let Ypos := Y.toFinset.filter (fun y => Perm.sign y = 1)
  let Yneg := Y.toFinset.filter (fun y => Perm.sign y = -1)
  let c := n * (n - 1) / 2
  have hc_ge3 : 3 ≤ c := by
    have h2 := two_mul_card_upperPairs n
    have hct := card_toFinset_Tstar n
    have h6 : 6 ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega : 2 ≤ n - 1)
    omega
  have h1 := isTiling_sum_filter_card hY (fun g => Perm.sign g = 1)
  have h2 := isTiling_sum_filter_card hY (fun g => Perm.sign g = -1)
  have hT_eq : (T n).toFinset = insert 1 (Tstar n).toFinset := by
    ext σ
    rw [Set.mem_toFinset, Finset.mem_insert, Set.mem_toFinset]
    exact Set.mem_insert_iff
  have hterm_pos : ∀ y ∈ Y.toFinset,
      ((T n).toFinset.filter (fun x => Perm.sign (x * y) = 1)).card =
        if Perm.sign y = 1 then 1 else c := fun y _ => by
    rw [hT_eq, Finset.filter_insert, one_mul]
    rcases units_int_trichotomy (Perm.sign y) with hy | hy
    · rw [if_pos hy, if_pos hy]
      have hempty : (Tstar n).toFinset.filter (fun x => Perm.sign (x * y) = 1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx
        rw [Set.mem_toFinset] at hx
        rw [Perm.sign_mul, hx.sign_eq, hy]
        decide
      rw [hempty]
      simp
    · rw [if_neg (by rw [hy]; decide), if_neg (by rw [hy]; decide)]
      have hall : (Tstar n).toFinset.filter (fun x => Perm.sign (x * y) = 1) =
          (Tstar n).toFinset := by
        rw [Finset.filter_eq_self]
        intro x hx
        rw [Set.mem_toFinset] at hx
        rw [Perm.sign_mul, hx.sign_eq, hy]
        decide
      rw [hall, card_toFinset_Tstar]
  have hterm_neg : ∀ y ∈ Y.toFinset,
      ((T n).toFinset.filter (fun x => Perm.sign (x * y) = -1)).card =
        if Perm.sign y = 1 then c else 1 := fun y _ => by
    rw [hT_eq, Finset.filter_insert, one_mul]
    rcases units_int_trichotomy (Perm.sign y) with hy | hy
    · rw [if_neg (by rw [hy]; decide), if_pos hy]
      have hall : (Tstar n).toFinset.filter (fun x => Perm.sign (x * y) = -1) =
          (Tstar n).toFinset := by
        rw [Finset.filter_eq_self]
        intro x hx
        rw [Set.mem_toFinset] at hx
        rw [Perm.sign_mul, hx.sign_eq, hy, mul_one]
      rw [hall, card_toFinset_Tstar]
    · rw [if_pos hy, if_neg (by rw [hy]; decide)]
      have hempty : (Tstar n).toFinset.filter (fun x => Perm.sign (x * y) = -1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx
        rw [Set.mem_toFinset] at hx
        rw [Perm.sign_mul, hx.sign_eq, hy]
        decide
      rw [hempty]
      simp
  have hYunion : Ypos ∪ Yneg = Y.toFinset := by
    ext y
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases units_int_trichotomy (Perm.sign y) with hs | hs
    · exact ⟨fun h => h.elim (fun h1 => h1.1) (fun h2 => h2.1), fun hy => Or.inl ⟨hy, hs⟩⟩
    · exact ⟨fun h => h.elim (fun h1 => h1.1) (fun h2 => h2.1), fun hy => Or.inr ⟨hy, hs⟩⟩
  have hYdisj : Disjoint Ypos Yneg := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rw [Finset.mem_filter] at hy1 hy2
    have : (1 : ℤˣ) = -1 := hy1.2.symm.trans hy2.2
    exact absurd this (by decide)
  rw [Finset.sum_congr rfl hterm_pos, ← hYunion, Finset.sum_union hYdisj] at h1
  rw [Finset.sum_congr rfl hterm_neg, ← hYunion, Finset.sum_union hYdisj, hodd_eq] at h2
  have hs1p : (∑ y ∈ Ypos, if Perm.sign y = 1 then 1 else c) = Ypos.card := by
    rw [Finset.sum_congr rfl (fun y hy => if_pos (Finset.mem_filter.mp hy).2),
      Finset.sum_const, smul_eq_mul, Nat.mul_one]
  have hs1n : (∑ y ∈ Yneg, if Perm.sign y = 1 then 1 else c) = c * Yneg.card := by
    rw [Finset.sum_congr rfl (fun y hy => if_neg (by rw [(Finset.mem_filter.mp hy).2]; decide)),
      Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hs2p : (∑ y ∈ Ypos, if Perm.sign y = 1 then c else 1) = c * Ypos.card := by
    rw [Finset.sum_congr rfl (fun y hy => if_pos (Finset.mem_filter.mp hy).2),
      Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hs2n : (∑ y ∈ Yneg, if Perm.sign y = 1 then c else 1) = Yneg.card := by
    rw [Finset.sum_congr rfl (fun y hy => if_neg (by rw [(Finset.mem_filter.mp hy).2]; decide)),
      Finset.sum_const, smul_eq_mul, Nat.mul_one]
  rw [hs1p, hs1n] at h1
  rw [hs2p, hs2n] at h2
  have heq : Ypos.card = Yneg.card :=
    eq_of_add_mul_eq (by omega : 2 ≤ c) (h1.trans h2.symm)
  refine ⟨heq, ?_⟩
  rw [← heq] at h1
  calc 2 * (1 + c) * Ypos.card
      = 2 * (Ypos.card + c * Ypos.card) := by ring
    _ = 2 * (Finset.univ.filter (fun g : Equiv.Perm (Fin n) => Perm.sign g = 1)).card := by
          rw [h1]
    _ = n.factorial := heven2

/-- **Strengthened Signed Stabilizer Divisibility Theorem for `T n` (`n ≥ 4`):**
If `(T n, Y)` tiles `S_n` (`n ≥ 4`), then `2 * (1 + n * (n - 1) / 2) ∣ (n - 1)!`. -/
theorem isTiling_T_two_mul_card_dvd_factorial_pred {n : ℕ} (hn : 4 ≤ n)
    {Y : Set (Equiv.Perm (Fin n))} (hY : IsTiling (T n) Y) :
    2 * (1 + n * (n - 1) / 2) ∣ (n - 1).factorial := by
  classical
  let i0 : Fin n := ⟨0, by omega⟩
  obtain ⟨hYeq, hYtot⟩ := isTiling_T_even_eq_odd_card (by omega) hY
  obtain ⟨hfib2, hfib_eq⟩ := two_mul_card_signed_point_fiber (by omega) i0 i0
  let Ypos := Y.toFinset.filter (fun y => Perm.sign y = 1)
  let Yneg := Y.toFinset.filter (fun y => Perm.sign y = -1)
  let kpos := (Ypos.filter (fun y => y i0 = i0)).card
  let kneg := (Yneg.filter (fun y => y i0 = i0)).card
  let d := (n - 1) * (n - 2) / 2
  have hd_ge3 : 3 ≤ d := by
    have h2 := two_mul_card_upperPairs (n - 1)
    have hct := card_toFinset_Tstar (n - 1)
    rw [Nat.sub_sub] at h2 hct
    have h6 : 6 ≤ (n - 1) * (n - 2) :=
      Nat.mul_le_mul (by omega : 3 ≤ n - 1) (by omega : 2 ≤ n - 2)
    omega
  have hT_eq : (T n).toFinset = insert 1 (Tstar n).toFinset := by
    ext σ
    rw [Set.mem_toFinset, Finset.mem_insert, Set.mem_toFinset]
    exact Set.mem_insert_iff
  have h1 := isTiling_sum_filter_card hY (fun g => Perm.sign g = 1 ∧ g i0 = i0)
  have h2 := isTiling_sum_filter_card hY (fun g => Perm.sign g = -1 ∧ g i0 = i0)
  have hterm1 : ∀ y ∈ Y.toFinset,
      ((T n).toFinset.filter (fun x => Perm.sign (x * y) = 1 ∧ (x * y) i0 = i0)).card =
        if Perm.sign y = 1 then (if y i0 = i0 then 1 else 0)
        else (if y i0 = i0 then d else 1) := fun y _ => by
    rw [hT_eq, Finset.filter_insert, one_mul]
    rcases units_int_trichotomy (Perm.sign y) with hy | hy
    · have hempty : (Tstar n).toFinset.filter
          (fun x => Perm.sign (x * y) = 1 ∧ (x * y) i0 = i0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx hbad
        rw [Set.mem_toFinset] at hx
        have hs := hbad.1
        rw [Perm.sign_mul, hx.sign_eq, hy] at hs
        exact absurd hs (by decide)
      rw [hempty]
      by_cases hyi : y i0 = i0
      · rw [if_pos ⟨hy, hyi⟩, if_pos hy, if_pos hyi]
        simp
      · rw [if_neg (fun h => hyi h.2), if_pos hy, if_neg hyi, Finset.card_empty]
    · rw [if_neg (fun h => by rw [hy] at h; exact absurd h.1 (by decide)),
        if_neg (by rw [hy]; decide)]
      have heqf : (Tstar n).toFinset.filter
          (fun x => Perm.sign (x * y) = 1 ∧ (x * y) i0 = i0) =
          (Tstar n).toFinset.filter (fun x => x (y i0) = i0) := by
        ext x
        rw [Finset.mem_filter, Finset.mem_filter, Set.mem_toFinset]
        refine ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ⟨?_, h.2⟩⟩⟩
        rw [Perm.sign_mul, h.1.sign_eq, hy]
        decide
      rw [heqf, card_Tstar_map_eq]
  have hterm2 : ∀ y ∈ Y.toFinset,
      ((T n).toFinset.filter (fun x => Perm.sign (x * y) = -1 ∧ (x * y) i0 = i0)).card =
        if Perm.sign y = 1 then (if y i0 = i0 then d else 1)
        else (if y i0 = i0 then 1 else 0) := fun y _ => by
    rw [hT_eq, Finset.filter_insert, one_mul]
    rcases units_int_trichotomy (Perm.sign y) with hy | hy
    · rw [if_neg (fun h => by rw [hy] at h; exact absurd h.1 (by decide)), if_pos hy]
      have heqf : (Tstar n).toFinset.filter
          (fun x => Perm.sign (x * y) = -1 ∧ (x * y) i0 = i0) =
          (Tstar n).toFinset.filter (fun x => x (y i0) = i0) := by
        ext x
        rw [Finset.mem_filter, Finset.mem_filter, Set.mem_toFinset]
        refine ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ⟨?_, h.2⟩⟩⟩
        rw [Perm.sign_mul, h.1.sign_eq, hy, mul_one]
      rw [heqf, card_Tstar_map_eq]
    · have hempty : (Tstar n).toFinset.filter
          (fun x => Perm.sign (x * y) = -1 ∧ (x * y) i0 = i0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx hbad
        rw [Set.mem_toFinset] at hx
        have hs := hbad.1
        rw [Perm.sign_mul, hx.sign_eq, hy] at hs
        exact absurd hs (by decide)
      rw [hempty]
      by_cases hyi : y i0 = i0
      · rw [if_pos ⟨hy, hyi⟩, if_neg (by rw [hy]; decide), if_pos hyi]
        simp
      · rw [if_neg (fun h => hyi h.2), if_neg (by rw [hy]; decide), if_neg hyi,
          Finset.card_empty]
  have hYunion : Ypos ∪ Yneg = Y.toFinset := by
    ext y
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases units_int_trichotomy (Perm.sign y) with hs | hs
    · exact ⟨fun h => h.elim (fun h1 => h1.1) (fun h2 => h2.1), fun hy => Or.inl ⟨hy, hs⟩⟩
    · exact ⟨fun h => h.elim (fun h1 => h1.1) (fun h2 => h2.1), fun hy => Or.inr ⟨hy, hs⟩⟩
  have hYdisj : Disjoint Ypos Yneg := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rw [Finset.mem_filter] at hy1 hy2
    have : (1 : ℤˣ) = -1 := hy1.2.symm.trans hy2.2
    exact absurd this (by decide)
  rw [Finset.sum_congr rfl hterm1, ← hYunion, Finset.sum_union hYdisj] at h1
  rw [Finset.sum_congr rfl hterm2, ← hYunion, Finset.sum_union hYdisj, hfib_eq] at h2
  have hsum01 (S : Finset (Equiv.Perm (Fin n))) :
      (∑ y ∈ S, if y i0 = i0 then 1 else 0) = (S.filter (fun y => y i0 = i0)).card := by
    rw [Finset.card_filter]
  have hs1p : (∑ y ∈ Ypos, if Perm.sign y = 1 then (if y i0 = i0 then 1 else 0)
      else (if y i0 = i0 then d else 1)) = kpos := by
    rw [Finset.sum_congr rfl (fun y hy => if_pos (Finset.mem_filter.mp hy).2), hsum01]
  have hs1n : (∑ y ∈ Yneg, if Perm.sign y = 1 then (if y i0 = i0 then 1 else 0)
      else (if y i0 = i0 then d else 1)) = d * kneg + (Yneg.card - kneg) := by
    rw [Finset.sum_congr rfl (fun y hy => if_neg (by rw [(Finset.mem_filter.mp hy).2]; decide)),
      sum_ite_const_one]
  have hs2p : (∑ y ∈ Ypos, if Perm.sign y = 1 then (if y i0 = i0 then d else 1)
      else (if y i0 = i0 then 1 else 0)) = d * kpos + (Ypos.card - kpos) := by
    rw [Finset.sum_congr rfl (fun y hy => if_pos (Finset.mem_filter.mp hy).2), sum_ite_const_one]
  have hs2n : (∑ y ∈ Yneg, if Perm.sign y = 1 then (if y i0 = i0 then d else 1)
      else (if y i0 = i0 then 1 else 0)) = kneg := by
    rw [Finset.sum_congr rfl (fun y hy => if_neg (by rw [(Finset.mem_filter.mp hy).2]; decide)),
      hsum01]
  rw [hs1p, hs1n] at h1
  rw [hs2p, hs2n] at h2
  have hkpos_le : kpos ≤ Ypos.card := Finset.card_filter_le _ _
  have hkneg_le : kneg ≤ Yneg.card := Finset.card_filter_le _ _
  dsimp [Ypos, Yneg] at hYeq hkpos_le hkneg_le h1 h2 hYtot ⊢
  rw [← hYeq] at hkneg_le h1
  have hkeq : kpos = kneg := by
    obtain ⟨d0, hd0⟩ : ∃ d0, d = d0 + 3 := ⟨d - 3, by omega⟩
    have hmul_kneg : d * kneg = (d0 + 2) * kneg + kneg := by rw [hd0]; ring
    have hmul_kpos : d * kpos = (d0 + 2) * kpos + kpos := by rw [hd0]; ring
    have hlin : kpos + (d0 + 2) * kneg = (d0 + 2) * kpos + kneg := by omega
    exact eq_of_add_mul_eq (by omega : 2 ≤ d0 + 2) hlin
  rw [← hkeq] at h1
  have h2eq : 2 * (d * kpos + (Y.toFinset.filter (fun y => Perm.sign y = 1)).card) =
      (n - 1).factorial := by omega
  have hfacn : n.factorial = n * (n - 1).factorial := by
    rcases n with _ | m
    · omega
    · exact Nat.factorial_succ m
  have hc_eq : 1 + n * (n - 1) / 2 = d + n := by
    have h2c := two_mul_card_upperPairs n
    have h2d := two_mul_card_upperPairs (n - 1)
    have hct := card_toFinset_Tstar n
    have hdt := card_toFinset_Tstar (n - 1)
    rw [Nat.sub_sub] at h2d hdt
    have hpoly : 2 + n * (n - 1) = (n - 1) * (n - 2) + 2 * n := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      change 2 + (m + 4) * (m + 3) = (m + 3) * (m + 2) + 2 * (m + 4)
      ring
    dsimp [d]
    omega
  have hmul_add :
      d * (2 * (1 + n * (n - 1) / 2) * kpos) +
        2 * (1 + n * (n - 1) / 2) * (Y.toFinset.filter (fun y => Perm.sign y = 1)).card =
      d * (n - 1).factorial +
        2 * (1 + n * (n - 1) / 2) * (Y.toFinset.filter (fun y => Perm.sign y = 1)).card := by
    calc d * (2 * (1 + n * (n - 1) / 2) * kpos) +
          2 * (1 + n * (n - 1) / 2) * (Y.toFinset.filter (fun y => Perm.sign y = 1)).card
        = (1 + n * (n - 1) / 2) *
            (2 * (d * kpos + (Y.toFinset.filter (fun y => Perm.sign y = 1)).card)) := by ring
      _ = (1 + n * (n - 1) / 2) * (n - 1).factorial := by rw [h2eq]
      _ = (d + n) * (n - 1).factorial := by rw [hc_eq]
      _ = d * (n - 1).factorial + n * (n - 1).factorial := by ring
      _ = d * (n - 1).factorial +
            2 * (1 + n * (n - 1) / 2) * (Y.toFinset.filter (fun y => Perm.sign y = 1)).card := by
          rw [← hfacn, ← hYtot]
  have hmul_main : d * (2 * (1 + n * (n - 1) / 2) * kpos) = d * (n - 1).factorial :=
    Nat.add_right_cancel hmul_add
  have hfinal := Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) hmul_main
  exact ⟨kpos, hfinal.symm⟩

/-- **Strengthened Rothaus--Thompson Prime Obstruction (`p ≥ n`):**
If `1 + n * (n - 1) / 2` has a prime divisor `p ≥ n` (for `n ≥ 4`), then `T n` does not tile `S_n`. -/
theorem not_exists_tiling_T_of_prime_dvd {n p : ℕ} (hn : 4 ≤ n) (hp : p.Prime)
    (hge : n ≤ p) (hdvd : p ∣ 1 + n * (n - 1) / 2) :
    ¬ ∃ Y : Set (Equiv.Perm (Fin n)), IsTiling (T n) Y := by
  rintro ⟨Y, hY⟩
  have h2dvd := isTiling_T_two_mul_card_dvd_factorial_pred hn hY
  have hpdvd : p ∣ (n - 1).factorial :=
    Nat.dvd_trans (Nat.dvd_trans hdvd (Nat.dvd_mul_left _ 2)) h2dvd
  have hle : p ≤ n - 1 := (hp.dvd_factorial).mp hpdvd
  omega

/-- Complete pure-kernel resolution of `not_exists_tiling_T` across the entire initial window
`4 ≤ n ≤ 10`, including the `n`-smooth case `n = 6` (`|T 6| = 16 ∣ 720`, refuted by
`2 * 16 = 32 ∤ 120 = 5!`). -/
theorem not_exists_tiling_T_four_to_ten {n : ℕ} (hlo : 4 ≤ n) (hhi : n ≤ 10) :
    ¬ ∃ Y : Set (Equiv.Perm (Fin n)), IsTiling (T n) Y := by
  rintro ⟨Y, hY⟩
  have hdvd := isTiling_T_two_mul_card_dvd_factorial_pred hlo hY
  interval_cases n <;> norm_num [Nat.factorial] at hdvd

/-- Pure-kernel resolution of `not_exists_tiling_T` across `12 ≤ n ≤ 17` (including the prime-square
case `n = 16`, where `|T 16| = 121 = 11^2` has prime factor `11 < 16` yet `2 * 121 ∤ 15!`). -/
theorem not_exists_tiling_T_twelve_to_seventeen {n : ℕ} (hlo : 12 ≤ n) (hhi : n ≤ 17) :
    ¬ ∃ Y : Set (Equiv.Perm (Fin n)), IsTiling (T n) Y := by
  rintro ⟨Y, hY⟩
  have hdvd := isTiling_T_two_mul_card_dvd_factorial_pred (by omega) hY
  interval_cases n <;> norm_num [Nat.factorial] at hdvd

/-- Helper identity `2 * (1 + m * (m - 1) / 2) = m ^ 2 - m + 2` for `1 ≤ m`. -/
private lemma two_mul_one_add_choose_two {m : ℕ} (hm : 1 ≤ m) :
    2 * (1 + m * (m - 1) / 2) = m ^ 2 - m + 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h2 := two_mul_card_upperPairs (k + 1)
  change 2 * (upperPairs (k + 1)).card = (k + 1) * k at h2
  change 2 * (1 + (k + 1) * k / 2) = (k + 1) ^ 2 - (k + 1) + 2
  have hsq : (k + 1) ^ 2 = (k + 1) * k + (k + 1) := by ring
  omega

/-- **Unconditional Infinitude Theorem for `not_exists_tiling_T` (Schur--Vieta Root Reflection):**
Infinitely many `n ≥ 4` satisfy `¬ ∃ Y : Set (Perm (Fin n)), IsTiling (T n) Y`. -/
theorem not_exists_tiling_T_infinite :
    {n : ℕ | 4 ≤ n ∧ ¬ ∃ Y : Set (Equiv.Perm (Fin n)), IsTiling (T n) Y}.Infinite := by
  refine nat_set_infinite_of_exists_gt fun B => ?_
  let b := max B 4
  let H := (2 * b).factorial
  let M := 2 * H
  have hH_pos : 0 < H := Nat.factorial_pos _
  have hM_ge8 : 8 ≤ M := by
    have : 8 ≤ 2 * b := by omega
    have : 8 ≤ H := le_trans this (Nat.self_le_factorial (2 * b))
    omega
  let K := 1 + M * (M - 1) / 2
  have hK_eq : K = 1 + H * (2 * H - 1) := by
    have h1 : M * (M - 1) = 2 * (H * (2 * H - 1)) := by
      obtain ⟨h, hh⟩ : ∃ h, H = h + 1 := ⟨H - 1, by omega⟩
      dsimp [M]
      rw [hh]
      have hsub : 2 * (h + 1) - 1 = 2 * h + 1 := by omega
      rw [hsub]
      ring
    dsimp [K]
    rw [h1, Nat.mul_div_right _ (by decide : 0 < 2)]
  have hK_gt1 : 1 < K := by
    rw [hK_eq]
    have : 1 ≤ 2 * H - 1 := by omega
    have : 1 ≤ H * (2 * H - 1) := Nat.mul_pos hH_pos (by omega)
    omega
  let p := K.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : K ≠ 1)
  have hpdvdK : p ∣ K := Nat.minFac_dvd K
  have hp_gt_2b : 2 * b < p := by
    by_contra hnot
    have hle : p ≤ 2 * b := Nat.le_of_not_lt hnot
    have hpdvdH : p ∣ H := Nat.dvd_factorial hp.pos hle
    have hpdvd_prod : p ∣ H * (2 * H - 1) := dvd_mul_of_dvd_left hpdvdH _
    rw [hK_eq] at hpdvdK
    have hp1 : p ∣ 1 := (Nat.dvd_add_left hpdvd_prod).mp hpdvdK
    exact hp.not_dvd_one hp1
  have hp_ge11 : 11 ≤ p := by
    have h9 : 8 < p := by omega
    by_contra hlt
    have hp9_or_10 : p = 9 ∨ p = 10 := by omega
    rcases hp9_or_10 with hp9 | hp10
    · have hp' : Nat.Prime p := hp
      rw [hp9] at hp'
      exact absurd hp' (by decide)
    · have hp' : Nat.Prime p := hp
      rw [hp10] at hp'
      exact absurd hp' (by decide)
  have hp_not_dvd_2 : ¬ p ∣ 2 := by
    intro hp2
    have : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
    omega
  let r := M % p
  have hr_lt : r < p := Nat.mod_lt M hp.pos
  have hpdvd_2K : p ∣ M ^ 2 - M + 2 := by
    rw [← two_mul_one_add_choose_two (by omega : 1 ≤ M)]
    exact dvd_mul_of_dvd_right hpdvdK 2
  have hr_ne0 : r ≠ 0 := by
    intro hr0
    have hpm : p ∣ M := Nat.dvd_of_mod_eq_zero hr0
    have hpm2 : p ∣ M * (M - 1) := dvd_mul_of_dvd_left hpm _
    have hp2K : p ∣ 2 * K := dvd_mul_of_dvd_right hpdvdK 2
    rw [two_mul_one_add_choose_two (by omega : 1 ≤ M)] at hp2K
    have hrew : M ^ 2 - M + 2 = M * (M - 1) + 2 := by
      obtain ⟨m0, hm0⟩ : ∃ m0, M = m0 + 1 := ⟨M - 1, by omega⟩
      rw [hm0]
      have hsq : (m0 + 1) ^ 2 = (m0 + 1) * m0 + (m0 + 1) := by ring
      change (m0 + 1) ^ 2 - (m0 + 1) + 2 = (m0 + 1) * m0 + 2
      omega
    rw [hrew] at hp2K
    have hp2 : p ∣ 2 := (Nat.dvd_add_right hpm2).mp hp2K
    exact hp_not_dvd_2 hp2
  have hr_ge1 : 1 ≤ r := Nat.pos_of_ne_zero hr_ne0
  have hr_dvd : p ∣ r ^ 2 - r + 2 := by
    let q := M / p
    have hM_div : M = p * q + r := (Nat.div_add_mod M p).symm
    have h1r : r ≤ r ^ 2 := by rw [sq]; exact Nat.le_mul_self r
    have h1M : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_self M
    have hr_cast : ((r ^ 2 - r + 2 : ℕ) : ℤ) = (r : ℤ) ^ 2 - (r : ℤ) + 2 := by
      rw [Nat.cast_add, Nat.cast_sub h1r]; push_cast; rfl
    have hM_cast : ((M ^ 2 - M + 2 : ℕ) : ℤ) = (M : ℤ) ^ 2 - (M : ℤ) + 2 := by
      rw [Nat.cast_add, Nat.cast_sub h1M]; push_cast; rfl
    have hM_defZ : (M : ℤ) = (p : ℤ) * (q : ℤ) + (r : ℤ) := by
      have h1 := congrArg (fun t : ℕ => (t : ℤ)) hM_div
      push_cast at h1
      exact h1
    have hdiffM : ((r ^ 2 - r + 2 : ℕ) : ℤ) - ((M ^ 2 - M + 2 : ℕ) : ℤ) =
        (p : ℤ) * (-(q : ℤ) * ((p : ℤ) * (q : ℤ) + 2 * (r : ℤ) - 1)) := by
      rw [hr_cast, hM_cast, hM_defZ]
      ring
    have hdvd_diff : (p : ℤ) ∣ ((r ^ 2 - r + 2 : ℕ) : ℤ) - ((M ^ 2 - M + 2 : ℕ) : ℤ) :=
      ⟨-(q : ℤ) * ((p : ℤ) * (q : ℤ) + 2 * (r : ℤ) - 1), hdiffM⟩
    have hdvdM_Z : (p : ℤ) ∣ ((M ^ 2 - M + 2 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hpdvd_2K
    have hdvdR_Z : (p : ℤ) ∣ ((r ^ 2 - r + 2 : ℕ) : ℤ) := by
      have hsumZ := dvd_add hdvd_diff hdvdM_Z
      rw [sub_add_cancel] at hsumZ
      exact hsumZ
    exact Int.natCast_dvd_natCast.mp hdvdR_Z
  have hr_ne1 : r ≠ 1 := by
    rintro h1
    rw [h1] at hr_dvd
    norm_num at hr_dvd
    exact hp_not_dvd_2 hr_dvd
  have hr_ge2 : 2 ≤ r := by omega
  let r' := p + 1 - r
  have hr'_ge2 : 2 ≤ r' := by omega
  have hr'_lt : r' < p := by omega
  have hr'_dvd : p ∣ r' ^ 2 - r' + 2 := by
    have hr'_le : r' ≤ r' ^ 2 := by rw [sq]; exact Nat.le_mul_self r'
    have hr_le : r ≤ r ^ 2 := by rw [sq]; exact Nat.le_mul_self r
    have hr'_cast : ((r' ^ 2 - r' + 2 : ℕ) : ℤ) = (r' : ℤ) ^ 2 - (r' : ℤ) + 2 := by
      rw [Nat.cast_add, Nat.cast_sub hr'_le]; push_cast; rfl
    have hr_cast : ((r ^ 2 - r + 2 : ℕ) : ℤ) = (r : ℤ) ^ 2 - (r : ℤ) + 2 := by
      rw [Nat.cast_add, Nat.cast_sub hr_le]; push_cast; rfl
    have hr'_defZ : (r' : ℤ) = (p : ℤ) + 1 - (r : ℤ) := by
      dsimp [r']
      rw [Nat.cast_sub (by omega : r ≤ p + 1)]
      push_cast
      rfl
    have hdiffZ : ((r' ^ 2 - r' + 2 : ℕ) : ℤ) - ((r ^ 2 - r + 2 : ℕ) : ℤ) =
        (p : ℤ) * ((p : ℤ) + 1 - 2 * (r : ℤ)) := by
      rw [hr'_cast, hr_cast, hr'_defZ]
      ring
    have hdvd_diff : (p : ℤ) ∣ ((r' ^ 2 - r' + 2 : ℕ) : ℤ) - ((r ^ 2 - r + 2 : ℕ) : ℤ) :=
      ⟨(p : ℤ) + 1 - 2 * (r : ℤ), hdiffZ⟩
    have hdvd_rZ : (p : ℤ) ∣ ((r ^ 2 - r + 2 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hr_dvd
    have hdvd_r'Z : (p : ℤ) ∣ ((r' ^ 2 - r' + 2 : ℕ) : ℤ) := by
      have hsumZ := dvd_add hdvd_diff hdvd_rZ
      rw [sub_add_cancel] at hsumZ
      exact hsumZ
    exact Int.natCast_dvd_natCast.mp hdvd_r'Z
  let n := max r r'
  have hn_gt_B : B < n := by
    have hsum : r + r' = p + 1 := by dsimp [r']; omega
    have h2n : p + 1 ≤ 2 * n := by
      rcases le_total r r' with hle | hle
      · have : n = r' := max_eq_right hle; omega
      · have : n = r := max_eq_left hle; omega
    omega
  have hn_ge4 : 4 ≤ n := by
    have hsum : r + r' = p + 1 := by dsimp [r']; omega
    rcases le_total r r' with hle | hle
    · have : n = r' := max_eq_right hle; omega
    · have : n = r := max_eq_left hle; omega
  have hn_lt_p : n < p := max_lt hr_lt hr'_lt
  have hn_dvd_2 : p ∣ 2 * (1 + n * (n - 1) / 2) := by
    rw [two_mul_one_add_choose_two (by omega : 1 ≤ n)]
    rcases le_total r r' with hle | hle
    · have hne : n = r' := max_eq_right hle
      rw [hne]
      exact hr'_dvd
    · have hne : n = r := max_eq_left hle
      rw [hne]
      exact hr_dvd
  have hcop : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr hp_not_dvd_2
  have hn_dvd : p ∣ 1 + n * (n - 1) / 2 := hcop.dvd_of_dvd_mul_left hn_dvd_2
  exact ⟨n, ⟨hn_ge4, not_exists_tiling_T_of_prime_dvd hn_ge4 hp (le_of_lt hn_lt_p) hn_dvd⟩,
    hn_gt_B⟩

end TObstructions

end Arxiv.«2506.00360».Track10
