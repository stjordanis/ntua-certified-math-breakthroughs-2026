import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option linter.style.longLine false

/-!
# Ben Green's Open Problem 1 & Erdős's Sum-Free Subset Theorems

This standalone module formalizes foundational Tier 1 and Tier 2 theorems around
**Ben Green's Open Problem 1** (`FormalConjectures/GreensOpenProblems/1.lean`) and
**Erdős Problem 792** (`FormalConjectures/ErdosProblems/792.lean`).

## Epistemic Classification (`MATH-INV-01`)
- **Tier 1 (Unconditional General Theorems):**
  1. `exists_prime_mod_three_eq_two`: Euclid-style infinitude of primes `p ≡ 2 (mod 3)`.
  2. `erdos_1965_sum_free_int`: Erdős (1965) / Alon–Kleitman (1990) unconditional lower bound —
     every nonempty finite set `A ⊆ ℤ \ {0}` contains a sum-free subset `B ⊆ A` with
     `A.card + 1 ≤ 3 * B.card` (strictly `|B| > |A| / 3`), proved via multiplicative averaging
     over `(ZMod p)ˣ` for a prime `p = 3k + 2 > max |a|`.
  3. `erdos_1965_sum_free_nat` & `erdos_792_alon_kleitman`: Verbatim corollaries for sets of
     positive natural numbers and integers matching `Green1` and `Erdos792`.
  4. `interval_sum_free_upper_bound`, `interval_odds_isSumFree`, `interval_upperHalf_isSumFree`:
     Exact extremal maximum size `(N + 1) / 2` of a sum-free subset of `{1, ..., N}`, with both
     extremal witnesses (odd integers and upper half).
  5. `sharpness_one_two` & `sharpness_one_to_four`: Tight finite witnesses showing why
     `|B| ≥ (|A| + 2) / 3` fails at `A = {1, 2}` and is sharp at `A = {1, 2, 3, 4}`.
- **Tier 2 (Structural Reduction of Ben Green's Problem 1):**
  6. `green1_circle_reduction`: Exact formalization of Equation `(1.1)` from Ben Green's
     *100 Open Problems* — any phase `θ ∈ ℝ` satisfying `∑_{a ∈ A} f(aθ) ≤ -ω` yields an
     explicit sum-free subset `S ⊆ A` with `|S| ≥ |A| / 3 + (2 / 3) * ω`.
     (Note: Bedert's 2025 theorem giving `Ω(n) = c log log n` is not formalized here.)
-/

namespace Wave13.GreenOpenProblem1_SumFreeSubsets

open Finset
open scoped Pointwise

/-- Verbatim `IsSumFree` predicate from `FormalConjecturesForMathlib.Combinatorics.Basic`:
a set `S` is sum-free if `S + S` is disjoint from `S` (allowing `x = y`, so `x + x = z` is
forbidden). -/
def IsSumFree {M : Type*} [Add M] (S : Set M) : Prop :=
  Disjoint (S + S) S

lemma isSumFree_iff {M : Type*} [Add M] {S : Set M} :
    IsSumFree S ↔ ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S := by
  constructor
  · intro h x hx y hy hxy
    exact Set.disjoint_left.mp h (Set.add_mem_add hx hy) hxy
  · intro h
    rw [IsSumFree, Set.disjoint_left]
    rintro z ⟨x, hx, y, hy, rfl⟩ hz
    exact h x hx y hy hz

lemma isSumFree_empty {M : Type*} [Add M] : IsSumFree (∅ : Set M) := by
  rw [isSumFree_iff]
  intro x hx
  exact False.elim hx

lemma isSumFree_subset {M : Type*} [Add M] {S T : Set M} (hST : S ⊆ T) (hT : IsSumFree T) :
    IsSumFree S := by
  rw [isSumFree_iff] at hT ⊢
  intro x hx y hy hxy
  exact hT x (hST hx) y (hST hy) (hST hxy)

lemma isSumFree_preimage_addHom {M N : Type*} [AddZeroClass M] [AddZeroClass N] (f : M →+ N)
    {S : Set M} {T : Set N} (hT : IsSumFree T) (hmap : ∀ x ∈ S, f x ∈ T) :
    IsSumFree S := by
  rw [isSumFree_iff] at hT ⊢
  intro x hx y hy hxy
  have hfx := hmap x hx
  have hfy := hmap y hy
  have hfxy := hmap (x + y) hxy
  rw [map_add] at hfxy
  exact hT (f x) hfx (f y) hfy hfxy

/-! ## Section 1: Infinitude of Primes `p ≡ 2 (mod 3)` -/

/-- Every natural number congruent to `2 (mod 3)` has a prime divisor congruent to `2 (mod 3)`. -/
lemma exists_prime_dvd_mod_three_eq_two :
    ∀ m : ℕ, m % 3 = 2 → ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 3 = 2 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    have hm2 : 2 ≤ m := by omega
    by_cases hp : m.Prime
    · exact ⟨m, hp, dvd_refl m, hm⟩
    · let q := m.minFac
      have hq_prime : q.Prime := Nat.minFac_prime (by omega)
      have hq_dvd : q ∣ m := Nat.minFac_dvd m
      rcases hq_dvd with ⟨k, hk⟩
      have hq_ge : 2 ≤ q := hq_prime.two_le
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk_eq : k = 0 := by omega
        rw [hk_eq, mul_zero] at hk
        omega
      have hk_lt : k < m := by
        calc k = 1 * k := (one_mul k).symm
          _ < q * k := Nat.mul_lt_mul_of_pos_right (by omega) hk_pos
          _ = m := hk.symm
      have hq_mod : q % 3 ≠ 0 := by
        intro hq0
        have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero hq0
        have h3m : 3 ∣ m := dvd_trans h3q ⟨k, hk⟩
        have : m % 3 = 0 := Nat.mod_eq_zero_of_dvd h3m
        omega
      rcases Nat.mod_lt q (by decide : 0 < 3) with hlt
      have hq_cases : q % 3 = 1 ∨ q % 3 = 2 := by omega
      rcases hq_cases with hq1 | hq2
      · have hk_mod : k % 3 = 2 := by
          have hmul : (q * k) % 3 = ((q % 3) * (k % 3)) % 3 := Nat.mul_mod q k 3
          rw [← hk, hm, hq1, one_mul, Nat.mod_mod] at hmul
          exact hmul.symm
        obtain ⟨r, hr_prime, hr_dvd, hr_mod⟩ := ih k hk_lt hk_mod
        exact ⟨r, hr_prime, dvd_trans hr_dvd ⟨q, by rw [hk, mul_comm]⟩, hr_mod⟩
      · exact ⟨q, hq_prime, ⟨k, hk⟩, hq2⟩

/-- Euclid-style theorem: for every `N : ℕ`, there exists a prime `p > N` with `p ≡ 2 (mod 3)`. -/
theorem exists_prime_mod_three_eq_two (N : ℕ) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧ p % 3 = 2 := by
  let K := max N 2
  have hK2 : 2 ≤ K := le_max_right N 2
  have hfac_ge : 2 ≤ K.factorial := by
    calc 2 = (2 : ℕ).factorial := rfl
      _ ≤ K.factorial := Nat.factorial_le hK2
  let M := 3 * K.factorial - 1
  have hM_mod : M % 3 = 2 := by
    have : 3 * K.factorial ≥ 6 := by omega
    omega
  obtain ⟨p, hp_prime, hp_dvd, hp_mod⟩ := exists_prime_dvd_mod_three_eq_two M hM_mod
  have hK_lt_p : K < p := by
    by_contra hle
    push Not at hle
    have hp_dvd_fac : p ∣ K.factorial := Nat.dvd_factorial hp_prime.pos hle
    have hp_dvd_3fac : p ∣ 3 * K.factorial := dvd_mul_of_dvd_right hp_dvd_fac 3
    have hM_add : M + 1 = 3 * K.factorial := by omega
    have hp_dvd_one : p ∣ 1 := by
      have hsub : p ∣ 3 * K.factorial - M := Nat.dvd_sub hp_dvd_3fac hp_dvd
      have heq : 3 * K.factorial - M = 1 := by omega
      rwa [heq] at hsub
    exact hp_prime.not_dvd_one hp_dvd_one
  exact ⟨p, lt_of_le_of_lt (le_max_left N 2) hK_lt_p, hp_prime, hp_mod⟩

/-! ## Section 2: The Sum-Free Middle Third in `ZMod (3k + 2)` -/

/-- The canonical middle-third subset `{k + 1, k + 2, ..., 2k + 1}` inside `ZMod (3k + 2)`. -/
def middleThird (k : ℕ) : Finset (ZMod (3 * k + 2)) :=
  (Finset.Icc (k + 1) (2 * k + 1)).image (fun n : ℕ => (n : ZMod (3 * k + 2)))

lemma middleThird_card (k : ℕ) : (middleThird k).card = k + 1 := by
  unfold middleThird
  rw [Finset.card_image_of_injOn]
  · simp only [Nat.card_Icc]
    omega
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
    have hval := congrArg ZMod.val hab
    have : NeZero (3 * k + 2) := ⟨by omega⟩
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    exact hval

lemma zero_not_mem_middleThird (k : ℕ) : (0 : ZMod (3 * k + 2)) ∉ middleThird k := by
  unfold middleThird
  simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and]
  intro a ha hzero
  have : NeZero (3 * k + 2) := ⟨by omega⟩
  have hval := congrArg ZMod.val hzero
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
  omega

/-- The middle third `{k + 1, ..., 2k + 1}` in `ZMod (3k + 2)` is sum-free. -/
theorem middleThird_isSumFree (k : ℕ) :
    IsSumFree (middleThird k : Set (ZMod (3 * k + 2))) := by
  rw [isSumFree_iff]
  intro x hx y hy hxy
  simp only [Finset.mem_coe, middleThird, Finset.mem_image, Finset.mem_Icc] at hx hy hxy
  rcases hx with ⟨a, ⟨ha1, ha2⟩, rfl⟩
  rcases hy with ⟨b, ⟨hb1, hb2⟩, rfl⟩
  rcases hxy with ⟨c, ⟨hc1, hc2⟩, habc⟩
  have : NeZero (3 * k + 2) := ⟨by omega⟩
  have hval := congrArg ZMod.val habc.symm
  rw [← Nat.cast_add, ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega)] at hval
  by_cases hlt : a + b < 3 * k + 2
  · rw [Nat.mod_eq_of_lt hlt] at hval
    omega
  · have hge : 3 * k + 2 ≤ a + b := by omega
    have hlt2 : a + b - (3 * k + 2) < 3 * k + 2 := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2] at hval
    omega

/-! ## Section 3: Erdős (1965) & Alon–Kleitman (1990) Sum-Free Subset Theorem -/

/-- Auxiliary lemma: for a prime `p = 3k + 2`, if `A ⊆ ℤ` has no multiples of `p`, then
`A` contains a sum-free subset `B` with `(3k + 1) * |B| ≥ (k + 1) * |A|`. -/
lemma exists_sumFree_of_prime_mod_three_eq_two {k : ℕ}
    (hp : Nat.Prime (3 * k + 2)) (A : Finset ℤ)
    (hndvd : ∀ a ∈ A, ((a : ZMod (3 * k + 2)) ≠ 0)) :
    ∃ B ⊆ A, IsSumFree (B : Set ℤ) ∧ (k + 1) * A.card ≤ (3 * k + 1) * B.card := by
  let p := 3 * k + 2
  have : Fact p.Prime := ⟨hp⟩
  let U : Finset (ZMod p) := Finset.univ.erase 0
  have hU_card : U.card = 3 * k + 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card p]
    omega
  let Bfun : ZMod p → Finset ℤ :=
    fun t => A.filter (fun a => t * (a : ZMod p) ∈ middleThird k)
  have hsum : ∑ t ∈ U, (Bfun t).card = A.card * (k + 1) := by
    have hrewrite :
        ∑ t ∈ U, (Bfun t).card =
          ∑ a ∈ A, (U.filter (fun t => t * (a : ZMod p) ∈ middleThird k)).card := by
      simp_rw [Bfun, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hrewrite]
    have hterm : ∀ a ∈ A,
        (U.filter (fun t => t * (a : ZMod p) ∈ middleThird k)).card = k + 1 := by
      intro a ha
      have ha0 : (a : ZMod p) ≠ 0 := hndvd a ha
      have hset : U.filter (fun t => t * (a : ZMod p) ∈ middleThird k) =
          (middleThird k).image (fun m => m * (a : ZMod p)⁻¹) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_image, U, Finset.mem_erase, Finset.mem_univ,
          and_true]
        constructor
        · rintro ⟨_, hmem⟩
          refine ⟨t * (a : ZMod p), hmem, ?_⟩
          rw [mul_assoc, mul_inv_cancel₀ ha0, mul_one]
        · rintro ⟨m, hm, rfl⟩
          refine ⟨?_, ?_⟩
          · intro hzero
            rcases mul_eq_zero.mp hzero with hm0 | hinv0
            · exact zero_not_mem_middleThird k (hm0 ▸ hm)
            · exact inv_ne_zero ha0 hinv0
          · rwa [mul_assoc, inv_mul_cancel₀ ha0, mul_one]
      rw [hset, Finset.card_image_of_injective]
      · exact middleThird_card k
      · intro x y hxy
        exact mul_right_cancel₀ (inv_ne_zero ha0) hxy
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hU_nonempty : U.Nonempty := by
    rw [← Finset.card_pos, hU_card]
    omega
  have hex : ∃ t ∈ U, (k + 1) * A.card ≤ (3 * k + 1) * (Bfun t).card := by
    by_contra hall
    push Not at hall
    have hlt : ∑ t ∈ U, (3 * k + 1) * (Bfun t).card < ∑ _t ∈ U, (k + 1) * A.card :=
      Finset.sum_lt_sum_of_nonempty hU_nonempty hall
    rw [← Finset.mul_sum, hsum, Finset.sum_const, smul_eq_mul, hU_card] at hlt
    linarith
  obtain ⟨t, _, ht⟩ := hex
  refine ⟨Bfun t, Finset.filter_subset _ A, ?_, ht⟩
  let φ : ℤ →+ ZMod p :=
    { toFun := fun a => t * (a : ZMod p)
      map_zero' := by simp
      map_add' := fun x y => by push_cast; ring }
  apply isSumFree_preimage_addHom φ (middleThird_isSumFree k)
  intro x hx
  simp only [Finset.mem_coe, Bfun, Finset.mem_filter] at hx
  exact hx.2

/-- **Erdős (1965) / Alon–Kleitman (1990) Sum-Free Subset Theorem (Tier 1):**
Every nonempty finite set `A` of nonzero integers contains a sum-free subset `B ⊆ A` with
`|A| + 1 ≤ 3 |B|` (equivalently `|B| > |A| / 3`, i.e. `|B| ≥ ⌊|A| / 3⌋ + 1`). -/
theorem erdos_1965_sum_free_int (A : Finset ℤ) (hA : A.Nonempty) (h0 : ∀ a ∈ A, a ≠ 0) :
    ∃ B ⊆ A, IsSumFree (B : Set ℤ) ∧ A.card + 1 ≤ 3 * B.card := by
  let N := A.sup (fun a => a.natAbs)
  obtain ⟨p, hNp, hp_prime, hp_mod⟩ := exists_prime_mod_three_eq_two N
  let k := p / 3
  have hp_eq : p = 3 * k + 2 := by omega
  have hp_prime' : Nat.Prime (3 * k + 2) := hp_eq ▸ hp_prime
  have hndvd : ∀ a ∈ A, ((a : ZMod (3 * k + 2)) ≠ 0) := by
    intro a ha hzero
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hzero
    have hdvd_abs : (3 * k + 2) ∣ a.natAbs := Int.natCast_dvd.mp hzero
    have hpos : 0 < a.natAbs := Int.natAbs_pos.mpr (h0 a ha)
    have hle_N : a.natAbs ≤ N := Finset.le_sup (f := fun x : ℤ => x.natAbs) ha
    have hle_abs : 3 * k + 2 ≤ a.natAbs := Nat.le_of_dvd hpos hdvd_abs
    omega
  obtain ⟨B, hBA, hBsf, hBcard⟩ := exists_sumFree_of_prime_mod_three_eq_two hp_prime' A hndvd
  have hApos : 0 < A.card := Finset.card_pos.mpr hA
  refine ⟨B, hBA, hBsf, ?_⟩
  nlinarith

/-- **Verbatim Corollary for `Erdos792.variants.alon_kleitman` (Tier 1):**
Matches `FormalConjectures/ErdosProblems/792.lean` exactly. -/
theorem erdos_792_alon_kleitman (A : Finset ℤ)
    (h_positive : ∀ a ∈ A, 0 < a) (h_card : 3 ≤ A.card) :
    ∃ B ⊆ A, IsSumFree (B : Set ℤ) ∧ A.card + 1 ≤ 3 * B.card := by
  apply erdos_1965_sum_free_int A
  · exact Finset.card_pos.mp (by omega)
  · intro a ha
    have := h_positive a ha
    omega

/-- **Erdős (1965) Baseline for Ben Green's Open Problem 1 (`Finset ℕ`, Tier 1):**
Every nonempty finite set `A` of positive natural numbers contains a sum-free subset `S ⊆ A`
with `A.card + 1 ≤ 3 * S.card` (hence `(A.card : ℝ) / 3 < (S.card : ℝ)`). -/
theorem erdos_1965_sum_free_nat (A : Finset ℕ) (hA : A.Nonempty) (hpos : ∀ a ∈ A, 0 < a) :
    ∃ S ⊆ A, IsSumFree (S : Set ℕ) ∧ A.card + 1 ≤ 3 * S.card := by
  let A_int : Finset ℤ := A.image (fun n : ℕ => (n : ℤ))
  have hA_int_nonempty : A_int.Nonempty := hA.image _
  have hA_int_nz : ∀ z ∈ A_int, z ≠ 0 := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
    have := hpos a ha
    omega
  have hcard_eq : A_int.card = A.card :=
    Finset.card_image_of_injective A Nat.cast_injective
  obtain ⟨B, hBA, hBsf, hBcard⟩ := erdos_1965_sum_free_int A_int hA_int_nonempty hA_int_nz
  let S : Finset ℕ := A.filter (fun n => (n : ℤ) ∈ B)
  have hSB_eq : S.image (fun n : ℕ => (n : ℤ)) = B := by
    ext z
    simp only [Finset.mem_image, S, Finset.mem_filter]
    constructor
    · rintro ⟨a, ⟨_, haB⟩, rfl⟩
      exact haB
    · intro hzB
      have hzA := hBA hzB
      rcases Finset.mem_image.mp hzA with ⟨a, haA, rfl⟩
      exact ⟨a, ⟨haA, hzB⟩, rfl⟩
  have hScard : S.card = B.card := by
    rw [← hSB_eq, Finset.card_image_of_injective S Nat.cast_injective]
  refine ⟨S, Finset.filter_subset _ A, ?_, ?_⟩
  · let ι : ℕ →+ ℤ :=
      { toFun := Nat.cast
        map_zero' := Nat.cast_zero
        map_add' := Nat.cast_add }
    apply isSumFree_preimage_addHom ι hBsf
    intro n hn
    simp only [Finset.mem_coe, S, Finset.mem_filter] at hn
    exact hn.2
  · omega

/-- Real-valued form matching Ben Green's Problem 1 inequality shape: `|A| / 3 < |S|`. -/
theorem erdos_1965_sum_free_nat_real (A : Finset ℕ) (hA : A.Nonempty) (hpos : ∀ a ∈ A, 0 < a) :
    ∃ S ⊆ A, IsSumFree (S : Set ℕ) ∧ (A.card : ℝ) / 3 < (S.card : ℝ) := by
  obtain ⟨S, hSA, hSsf, hScard⟩ := erdos_1965_sum_free_nat A hA hpos
  refine ⟨S, hSA, hSsf, ?_⟩
  have hcast : ((A.card + 1 : ℕ) : ℝ) ≤ ((3 * S.card : ℕ) : ℝ) := Nat.cast_le.mpr hScard
  push_cast at hcast
  linarith

/-! ## Section 4: Ben Green Problem 1 Fourier/Circle Reduction (Equation 1.1) -/

/-- The circle test function `f` from Equation `(1.1)` of Ben Green's *100 Open Problems*
(using the open middle third `(1/3, 2/3)` so that sum-freeness holds unconditionally without
boundary collisions `1/3 + 1/3 = 2/3`). -/
noncomputable def greenTestFn (x : ℝ) : ℝ :=
  if (1 : ℝ) / 3 < Int.fract x ∧ Int.fract x < (2 : ℝ) / 3 then -1 else (1 : ℝ) / 2

/-- Fractional parts in the open interval `(1/3, 2/3)` form a sum-free set in `ℝ` under
addition modulo `1`. -/
lemma fract_middleThird_sum_free {x y : ℝ}
    (hx1 : (1 : ℝ) / 3 < Int.fract x) (hx2 : Int.fract x < (2 : ℝ) / 3)
    (hy1 : (1 : ℝ) / 3 < Int.fract y) (hy2 : Int.fract y < (2 : ℝ) / 3) :
    ¬ ((1 : ℝ) / 3 < Int.fract (x + y) ∧ Int.fract (x + y) < (2 : ℝ) / 3) := by
  rintro ⟨h1, h2⟩
  have hsum_lo : (2 : ℝ) / 3 < Int.fract x + Int.fract y := by linarith
  have hsum_hi : Int.fract x + Int.fract y < (4 : ℝ) / 3 := by linarith
  have hdecom : x + y = (Int.floor x + Int.floor y : ℤ) + (Int.fract x + Int.fract y) := by
    have hfx := Int.floor_add_fract x
    have hfy := Int.floor_add_fract y
    push_cast
    linarith
  by_cases hlt1 : Int.fract x + Int.fract y < 1
  · have hfl : Int.floor (x + y) = Int.floor x + Int.floor y := by
      rw [Int.floor_eq_iff, hdecom]
      constructor <;> linarith
    have hfr : Int.fract (x + y) = Int.fract x + Int.fract y := by
      rw [Int.fract, hfl, hdecom]
      ring
    linarith
  · have hge1 : 1 ≤ Int.fract x + Int.fract y := not_lt.mp hlt1
    have hfl : Int.floor (x + y) = Int.floor x + Int.floor y + 1 := by
      rw [Int.floor_eq_iff, hdecom]
      push_cast
      constructor <;> linarith
    have hfr : Int.fract (x + y) = Int.fract x + Int.fract y - 1 := by
      rw [Int.fract, hfl, hdecom]
      push_cast
      ring
    linarith

/-- **Ben Green Problem 1 Circle-Averaging Reduction (Tier 2):**
For any finite set `A : Finset ℕ` and any `θ : ℝ`, the dilated middle-third subset
`S_θ = { a ∈ A | fract(aθ) ∈ (1/3, 2/3) }` is unconditionally sum-free and satisfies the
exact identity `∑_{a ∈ A} greenTestFn(aθ) = |A| / 2 - (3 / 2) |S_θ|`.
Consequently, any witness `∑_{a ∈ A} greenTestFn(aθ) ≤ -ω` produces a sum-free subset `S ⊆ A`
of size `|S| ≥ |A| / 3 + (2 / 3) ω`. -/
theorem green1_circle_reduction (A : Finset ℕ) (θ ω : ℝ)
    (hω : ∑ a ∈ A, greenTestFn ((a : ℝ) * θ) ≤ -ω) :
    ∃ S ⊆ A, IsSumFree (S : Set ℕ) ∧ (A.card : ℝ) / 3 + (2 : ℝ) / 3 * ω ≤ (S.card : ℝ) := by
  classical
  let P : ℕ → Prop := fun a =>
    (1 : ℝ) / 3 < Int.fract ((a : ℝ) * θ) ∧ Int.fract ((a : ℝ) * θ) < (2 : ℝ) / 3
  let S : Finset ℕ := A.filter P
  have hSsf : IsSumFree (S : Set ℕ) := by
    rw [isSumFree_iff]
    intro x hx y hy hxy
    simp only [Finset.mem_coe, S, Finset.mem_filter] at hx hy hxy
    have hadd : ((x + y : ℕ) : ℝ) * θ = (x : ℝ) * θ + (y : ℝ) * θ := by
      push_cast
      ring
    have hxy' : (1 : ℝ) / 3 < Int.fract ((x : ℝ) * θ + (y : ℝ) * θ) ∧
        Int.fract ((x : ℝ) * θ + (y : ℝ) * θ) < (2 : ℝ) / 3 := by
      rw [← hadd]
      exact hxy.2
    exact fract_middleThird_sum_free hx.2.1 hx.2.2 hy.2.1 hy.2.2 hxy'
  have hsum_eq :
      ∑ a ∈ A, greenTestFn ((a : ℝ) * θ) =
        (A.card : ℝ) / 2 - (3 : ℝ) / 2 * (S.card : ℝ) := by
    have hsplit : ∑ a ∈ A, greenTestFn ((a : ℝ) * θ) =
        ∑ a ∈ S, greenTestFn ((a : ℝ) * θ) + ∑ a ∈ A.filter (fun a => ¬ P a), greenTestFn ((a : ℝ) * θ) :=
      (Finset.sum_filter_add_sum_filter_not A P (fun a => greenTestFn ((a : ℝ) * θ))).symm
    have hS_sum : ∑ a ∈ S, greenTestFn ((a : ℝ) * θ) = -(S.card : ℝ) := by
      have : ∀ a ∈ S, greenTestFn ((a : ℝ) * θ) = -1 := by
        intro a ha
        simp only [S, Finset.mem_filter] at ha
        unfold greenTestFn
        exact if_pos ha.2
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
      ring
    have hC_sum : ∑ a ∈ A.filter (fun a => ¬ P a), greenTestFn ((a : ℝ) * θ) =
        ((A.filter (fun a => ¬ P a)).card : ℝ) / 2 := by
      have : ∀ a ∈ A.filter (fun a => ¬ P a), greenTestFn ((a : ℝ) * θ) = (1 : ℝ) / 2 := by
        intro a ha
        simp only [Finset.mem_filter] at ha
        unfold greenTestFn
        exact if_neg ha.2
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
      ring
    have hcards : S.card + (A.filter (fun a => ¬ P a)).card = A.card := by
      have h1 := Finset.sum_filter_add_sum_filter_not A P (fun _ => (1 : ℕ))
      simpa [S] using h1
    have hcardsR : (S.card : ℝ) + ((A.filter (fun a => ¬ P a)).card : ℝ) = (A.card : ℝ) := by
      exact_mod_cast hcards
    rw [hsplit, hS_sum, hC_sum]
    linarith
  refine ⟨S, Finset.filter_subset _ A, hSsf, ?_⟩
  linarith

/-! ## Section 5: Exact Extremal Sum-Free Density on `{1, ..., N}` & Tight Witnesses -/

/-- **Extremal Upper Bound on `{1, ..., N}` (Tier 1):**
Every sum-free subset `S ⊆ {1, ..., N}` satisfies `2 * |S| ≤ N + 1` (i.e., `|S| ≤ (N + 1) / 2`). -/
theorem interval_sum_free_upper_bound (N : ℕ) (S : Finset ℕ)
    (hSN : S ⊆ Finset.Icc 1 N) (hSsf : IsSumFree (S : Set ℕ)) :
    2 * S.card ≤ N + 1 := by
  by_cases hne : S.Nonempty
  · let m := S.max' hne
    have hmS : m ∈ S := Finset.max'_mem S hne
    have hm_le_N : m ≤ N := (Finset.mem_Icc.mp (hSN hmS)).2
    have hle_m : ∀ x ∈ S, x ≤ m := fun x hx => Finset.le_max' S x hx
    let T : Finset ℕ := (S.erase m).image (fun x => m - x)
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro y hyS hyT
      rcases Finset.mem_image.mp hyT with ⟨x, hxE, rfl⟩
      have hxS : x ∈ S := Finset.mem_of_mem_erase hxE
      have hxm : x ≤ m := hle_m x hxS
      have hsum : x + (m - x) = m := Nat.add_sub_of_le hxm
      exact isSumFree_iff.mp hSsf x hxS (m - x) hyS (hsum.symm ▸ hmS)
    have hT_sub : T ⊆ Finset.Icc 1 m := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hxE, rfl⟩
      have hxS : x ∈ S := Finset.mem_of_mem_erase hxE
      have hxne : x ≠ m := Finset.ne_of_mem_erase hxE
      have hxm : x ≤ m := hle_m x hxS
      have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (hSN hxS)).1
      rw [Finset.mem_Icc]
      omega
    have hS_sub : S ⊆ Finset.Icc 1 m := by
      intro x hx
      rw [Finset.mem_Icc]
      exact ⟨(Finset.mem_Icc.mp (hSN hx)).1, hle_m x hx⟩
    have hT_card : T.card = S.card - 1 := by
      unfold T
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_erase_of_mem hmS
      · intro a ha b hb hab
        dsimp only at hab
        have haS := Finset.mem_of_mem_erase ha
        have hbS := Finset.mem_of_mem_erase hb
        have ham := hle_m a haS
        have hbm := hle_m b hbS
        omega
    have hunion_sub : S ∪ T ⊆ Finset.Icc 1 m := Finset.union_subset hS_sub hT_sub
    have hunion_card : (S ∪ T).card ≤ (Finset.Icc 1 m).card := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint hdisj, hT_card, Nat.card_Icc] at hunion_card
    have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hne
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Extremal witness 1: the odd numbers in `{1, ..., N}` are sum-free. -/
theorem interval_odds_isSumFree (N : ℕ) :
    IsSumFree (((Finset.Icc 1 N).filter Odd : Finset ℕ) : Set ℕ) := by
  rw [isSumFree_iff]
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_filter] at hx hy hxy
  rcases hx.2 with ⟨a, rfl⟩
  rcases hy.2 with ⟨b, rfl⟩
  rcases hxy.2 with ⟨c, hc⟩
  omega

/-- Extremal witness 1 cardinality: there are `(N + 1) / 2` odd numbers in `{1, ..., N}`. -/
theorem interval_odds_card (N : ℕ) :
    ((Finset.Icc 1 N).filter Odd).card = (N + 1) / 2 := by
  have hbij : (Finset.Icc 1 N).filter Odd = (Finset.range ((N + 1) / 2)).image (fun k => 2 * k + 1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hx1, hxN⟩, ⟨k, rfl⟩⟩
      exact ⟨k, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨by omega, by omega⟩, ⟨k, rfl⟩⟩
  rw [hbij, Finset.card_image_of_injective]
  · exact Finset.card_range _
  · intro a b hab
    dsimp only at hab
    omega

/-- Extremal witness 2: the upper half `{⌊N / 2⌋ + 1, ..., N}` is sum-free of size `(N + 1) / 2`. -/
theorem interval_upperHalf_isSumFree (N : ℕ) :
    IsSumFree ((Finset.Icc (N / 2 + 1) N : Finset ℕ) : Set ℕ) := by
  rw [isSumFree_iff]
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy hxy
  omega

theorem interval_upperHalf_card (N : ℕ) :
    (Finset.Icc (N / 2 + 1) N).card = (N + 1) / 2 := by
  rw [Nat.card_Icc]
  omega

/-- Sharpness witness for `|A| = 2`: every sum-free subset of `{1, 2}` has cardinality `≤ 1`,
showing that `|A| + 1 ≤ 3 |B|` is tight and Bourgain's `(|A| + 2) / 3` requires `|A| ≥ 3`. -/
theorem sharpness_one_two (B : Finset ℤ)
    (hB : B ⊆ ({1, 2} : Finset ℤ)) (hBsf : IsSumFree (B : Set ℤ)) :
    B.card ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hcard_le : B.card ≤ ({1, 2} : Finset ℤ).card := Finset.card_le_card hB
  have hcard_pair : ({1, 2} : Finset ℤ).card = 2 := by decide
  have hBeq : B = {1, 2} := Finset.eq_of_subset_of_card_le hB (by omega)
  rw [hBeq] at hBsf
  exact isSumFree_iff.mp hBsf 1 (by simp) 1 (by simp) (by norm_num)

/-- Sharpness witness for `|A| = 4`: every sum-free subset of `{1, 2, 3, 4}` has cardinality `≤ 2`,
matching both `interval_sum_free_upper_bound` (`(4 + 1) / 2 = 2`) and Bourgain's bound
`(4 + 2) / 3 = 2`. -/
theorem sharpness_one_to_four (B : Finset ℤ)
    (hB : B ⊆ ({1, 2, 3, 4} : Finset ℤ)) (hBsf : IsSumFree (B : Set ℤ)) :
    B.card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  have hsf := isSumFree_iff.mp hBsf
  have h12 : ¬ ((1 : ℤ) ∈ B ∧ (2 : ℤ) ∈ B) := by
    rintro ⟨h1, h2⟩; exact hsf 1 h1 1 h1 (by norm_num; exact h2)
  have h24 : ¬ ((2 : ℤ) ∈ B ∧ (4 : ℤ) ∈ B) := by
    rintro ⟨h2, h4⟩; exact hsf 2 h2 2 h2 (by norm_num; exact h4)
  have h134 : ¬ ((1 : ℤ) ∈ B ∧ (3 : ℤ) ∈ B ∧ (4 : ℤ) ∈ B) := by
    rintro ⟨h1, h3, h4⟩; exact hsf 1 h1 3 h3 (by norm_num; exact h4)
  have hcard_sum : B.card = (if (1 : ℤ) ∈ B then 1 else 0) + (if (2 : ℤ) ∈ B then 1 else 0) +
      (if (3 : ℤ) ∈ B then 1 else 0) + (if (4 : ℤ) ∈ B then 1 else 0) := by
    have hfilter : B = ({1, 2, 3, 4} : Finset ℤ).filter (· ∈ B) := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun hx => ⟨hB hx, hx⟩, fun hx => hx.2⟩
    conv_lhs => rw [hfilter]
    rw [Finset.card_filter]
    rw [Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2, 3, 4} : Finset ℤ))]
    rw [Finset.sum_insert (by decide : (2 : ℤ) ∉ ({3, 4} : Finset ℤ))]
    rw [Finset.sum_insert (by decide : (3 : ℤ) ∉ ({4} : Finset ℤ))]
    rw [Finset.sum_singleton]
    omega
  by_cases h1 : (1 : ℤ) ∈ B <;> by_cases h2 : (2 : ℤ) ∈ B <;>
    by_cases h3 : (3 : ℤ) ∈ B <;> by_cases h4 : (4 : ℤ) ∈ B <;> simp_all

#print axioms exists_prime_mod_three_eq_two
#print axioms erdos_1965_sum_free_int
#print axioms erdos_792_alon_kleitman
#print axioms erdos_1965_sum_free_nat
#print axioms green1_circle_reduction
#print axioms interval_sum_free_upper_bound
#print axioms sharpness_one_two
#print axioms sharpness_one_to_four

end Wave13.GreenOpenProblem1_SumFreeSubsets
