import Mathlib

-- Standalone mirror of Batch-14 reduction `oeis-a387681.R1` (self-contained).

/-!
# OEIS A387681: Numbers with exactly seven representations s_1^x_1 + ... + s_t^x_t

Source: https://oeis.org/A387681
Credit: Sudharsan Rajendiran

A387681 lists the numbers that can be written in exactly seven ways as
`s_1^x_1 + ... + s_t^x_t` with `1 < s_1 < ... < s_t` and `{s_1, ..., s_t} = {x_1, ..., x_t}` for
some `t > 0`. The entry conjectures that the sequence is infinite.

Conventions: a way is a triple `(t, s, x)` with `t > 0`, `s, x : Fin t → ℕ`, `s` strictly
increasing with all values `> 1`, the value sets of `s` and `x` equal, and
`∑ i, s i ^ x i = n`. (The same definition with exactly one or two ways reproduces the data of
A385969 and A386966.)
-/

namespace OMA.S_oeis_a387681

/-- The number of ways to write `n` as `s_1^x_1 + ... + s_t^x_t` with `t > 0`,
`1 < s_1 < ... < s_t` and `{s_1, ..., s_t} = {x_1, ..., x_t}`. -/
noncomputable def ways (n : ℕ) : ℕ :=
  {w : Σ t : ℕ, (Fin t → ℕ) × (Fin t → ℕ) |
    0 < w.1 ∧ StrictMono w.2.1 ∧ (∀ i, 1 < w.2.1 i) ∧ Set.range w.2.1 = Set.range w.2.2 ∧
      ∑ i, w.2.1 i ^ w.2.2 i = n}.ncard

end OMA.S_oeis_a387681

/-!
# First Reduction of `oeis-a387681` (OEIS A387681: Seven-Way Permuted Self-Power Sums)

OEIS A387681 lists positive integers `n` admitting exactly `7` representations of the form
`s₁^{x₁} + ... + sₜ^{xₜ} = n` with `t > 0`, `1 < s₁ < ... < sₜ`, and
`{s₁, ..., sₜ} = {x₁, ..., xₜ}`. It is conjectured that this sequence is infinite.

## Unconditional Structural Core Proved Here

1. **Exact Finiteness & Exponential Height Bounds**: proves unconditionally that every valid
   representation `(t, s, x)` of `n` satisfies `2 ^ (s i) ≤ n`, `s i ≤ n`, `x i ≤ n`, and `t ≤ n`,
   establishing `(RepSet n).Finite` (ruling out infinite-set `Set.ncard = 0` degeneracy).
2. **Strict Power Rearrangement Inequality**: proves unconditionally that for `1 < a < b` and
   `1 < c < d`, `a ^ d + b ^ c < a ^ c + b ^ d`, and deduces by induction on `t` that every
   representation satisfies `∑ i, s i ^ x i ≤ ∑ i, s i ^ s i`.
3. **Binomial Diagonal-Dominance Bounds**:
   - Proves unconditionally for every `M ≥ 3` that `∑ j ∈ Finset.Icc 2 (M - 1), j ^ j < M ^ M`.
   - Proves unconditionally via the elementary two-term binomial bound
     `2 * (M - 1) ^ (M - 1) ≤ M ^ (M - 1)` that for every `M ≥ 4`, any valid representation with
     `∀ i, s i ≤ M` not containing the diagonal pair `(M, M)` satisfies `∑ i, s i ^ x i < M ^ M`.
4. **Exact `M ^ M`-Stability Bijection Theorem (`ways_add_pow_self_eq`)**: proves unconditionally
   that for every `n₀ > 0` and every `M ≥ max 4 (n₀ + 1)`, appending `(M, M)` yields an exact
   bijection between `RepSet n₀` and `{w ∈ RepSet (n₀ + M ^ M) | ∀ i, w.2.1 i ≤ M}`. Consequently
   `ways n₀ ≤ ways (n₀ + M ^ M)` unconditionally, and whenever `n₀ + M ^ M` admits no alien
   representation (`∃ i, M < s i`), `ways (n₀ + M ^ M) = ways n₀`.
5. **Alien-Representation Bipartite Ceiling (`alien_rep_bipartite_ceiling`)**: proves that any
   alien representation of `n₀ + M ^ M` (`n₀ < M ^ M`, `4 ≤ M`) satisfies `∀ i, M < s i → x i < M`,
   `∀ i, 2 ^ (s i) ≤ n₀ + M ^ M`, and `#{i | M < s i} ≤ #{i | s i < M}`.
6. **Pure-Kernel Certifications**: certifies `1 ≤ ways 4` (`2^2 = 4`) and `2 ≤ ways 545`
   (`2^6 + 3^2 + 4^4 + 6^3 = 2^7 + 3^5 + 5^3 + 7^2 = 545`).

## Reduction Hypotheses (Zero-Implication, Pairwise Independent)

- `H1`: Existence of at least one positive base witness `n₀` with `ways n₀ = 7`. Alone gives only
  a single term and does not imply infinitude.
- `H2`: Infinitely many alien-free `M ^ M` shifts for every positive `n₀` (no representation of
  `n₀ + M ^ M` uses a base `> M`). Alone never mentions multiplicity `7` and permits
  `{n | ways n = 7} = ∅`.
-/

namespace OMA.R_oeis_a387681_R1

open OMA.S_oeis_a387681

/-- Existence of a positive base integer admitting exactly seven permuted self-power
representations. -/
def H1 : Prop :=
  ∃ n₀ : ℕ, 0 < n₀ ∧ ways n₀ = 7

/-- Infinitely many alien-free `M ^ M` shifts: for every positive integer `n₀`, infinitely many
`M : ℕ` have the property that every valid representation of `n₀ + M ^ M` uses only bases `≤ M`. -/
def H2 : Prop :=
  ∀ n₀ : ℕ, 0 < n₀ → Set.Infinite
    {M : ℕ | ∀ (t : ℕ) (s x : Fin t → ℕ),
      0 < t → StrictMono s → (∀ i, 1 < s i) → Set.range s = Set.range x →
        ∑ i, s i ^ x i = n₀ + M ^ M → ∀ i, s i ≤ M}

section

/-! ### Part 1: Representation Predicate, Exact Bounds & Finiteness -/

private def RepSet (n : ℕ) : Set (Σ t : ℕ, (Fin t → ℕ) × (Fin t → ℕ)) :=
  {w | 0 < w.1 ∧ StrictMono w.2.1 ∧ (∀ i, 1 < w.2.1 i) ∧ Set.range w.2.1 = Set.range w.2.2 ∧
    ∑ i, w.2.1 i ^ w.2.2 i = n}

private lemma ways_eq_ncard (n : ℕ) : ways n = (RepSet n).ncard := rfl

private lemma mem_repSet_iff {n t : ℕ} {s x : Fin t → ℕ} :
    (⟨t, (s, x)⟩ : Σ t : ℕ, (Fin t → ℕ) × (Fin t → ℕ)) ∈ RepSet n ↔
      0 < t ∧ StrictMono s ∧ (∀ i, 1 < s i) ∧ Set.range s = Set.range x ∧
        ∑ i, s i ^ x i = n :=
  Iff.rfl

private lemma rep_x_gt_one {t : ℕ} {s x : Fin t → ℕ}
    (hs1 : ∀ i, 1 < s i) (hrange : Set.range s = Set.range x) (i : Fin t) :
    1 < x i := by
  have hmem : x i ∈ Set.range s := by
    rw [hrange]
    exact ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := hmem
  rw [← hj]
  exact hs1 j

private lemma rep_x_inj {t : ℕ} {s x : Fin t → ℕ}
    (hs : StrictMono s) (hrange : Set.range s = Set.range x) :
    Function.Injective x := by
  have hsurj_set : Finset.image x Finset.univ = Finset.image s Finset.univ := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have h := Set.ext_iff.mp hrange a
    simpa [Set.mem_range] using h.symm
  have hcard : (Finset.image x Finset.univ).card = (Finset.univ : Finset (Fin t)).card := by
    rw [hsurj_set, Finset.card_image_of_injective _ hs.injective]
  have hinjOn := Finset.card_image_iff.mp hcard
  intro a b hab
  exact hinjOn (Finset.mem_coe.mpr (Finset.mem_univ a))
    (Finset.mem_coe.mpr (Finset.mem_univ b)) hab

private lemma strictMono_ge_add {t : ℕ} {s : Fin t → ℕ} (hs : StrictMono s)
    (hs1 : ∀ i, 1 < s i) (i : Fin t) : i.1 + 2 ≤ s i := by
  rcases i with ⟨k, hk⟩
  dsimp only
  induction k with
  | zero =>
    have := hs1 ⟨0, hk⟩
    omega
  | succ k ih =>
    have hprev := ih (by omega)
    have hlt : s ⟨k, by omega⟩ < s ⟨k + 1, hk⟩ := hs (by simp [Fin.lt_def])
    omega

private theorem rep_height_bounds {n : ℕ} {w : Σ t : ℕ, (Fin t → ℕ) × (Fin t → ℕ)}
    (hw : w ∈ RepSet n) :
    (∀ i, 2 ^ (w.2.1 i) ≤ n) ∧ (∀ i, w.2.1 i ≤ n) ∧ (∀ i, w.2.2 i ≤ n) ∧ w.1 ≤ n := by
  rcases w with ⟨t, s, x⟩
  rw [mem_repSet_iff] at hw
  dsimp only
  rcases hw with ⟨ht, hs, hs1, hrange, hsum⟩
  have h2pow : ∀ i, 2 ^ (s i) ≤ n := by
    intro i
    have hmem : s i ∈ Set.range x := hrange ▸ Set.mem_range_self i
    obtain ⟨j, hj⟩ := hmem
    have hterm : s j ^ x j ≤ n := by
      rw [← hsum]
      exact Finset.single_le_sum (f := fun k => s k ^ x k) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    have h2le : 2 ^ (s i) ≤ s j ^ x j := by
      rw [← hj]
      exact Nat.pow_le_pow_left (hs1 j) (x j)
    exact le_trans h2le hterm
  have hsle : ∀ i, s i ≤ n := fun i => le_trans (Nat.lt_two_pow_self.le) (h2pow i)
  have hxle : ∀ i, x i ≤ n := by
    intro i
    have hmem : x i ∈ Set.range s := hrange.symm ▸ Set.mem_range_self i
    obtain ⟨j, hj⟩ := hmem
    rw [← hj]
    exact hsle j
  have htle : t ≤ n := by
    have hlast := strictMono_ge_add hs hs1 ⟨t - 1, by omega⟩
    dsimp only at hlast
    have hle := hsle ⟨t - 1, by omega⟩
    omega
  exact ⟨h2pow, hsle, hxle, htle⟩

private theorem repSet_finite (n : ℕ) : (RepSet n).Finite := by
  let B := Σ t : Fin (n + 1), (Fin t.1 → Fin (n + 1)) × (Fin t.1 → Fin (n + 1))
  let embed : B → Σ t : ℕ, (Fin t → ℕ) × (Fin t → ℕ) :=
    fun ⟨t, s, x⟩ => ⟨t.1, fun i => (s i).1, fun i => (x i).1⟩
  have hsub : RepSet n ⊆ Set.range embed := by
    intro w hw
    rcases w with ⟨t, s, x⟩
    obtain ⟨_, hsle, hxle, htle⟩ := rep_height_bounds hw
    dsimp only at hsle hxle htle
    refine ⟨⟨⟨t, by omega⟩, (fun i => ⟨s i, by have := hsle i; omega⟩,
      fun i => ⟨x i, by have := hxle i; omega⟩)⟩, rfl⟩
  exact (Set.finite_range embed).subset hsub

/-! ### Part 2: Strict Power Rearrangement Inequality & Diagonal-Dominance Bounds -/

private theorem pow_rearrangement_strict {a b c d : ℕ}
    (ha : 1 < a) (hab : a < b) (hc : 1 < c) (hcd : c < d) :
    a ^ d + b ^ c < a ^ c + b ^ d := by
  obtain ⟨k, hk⟩ : ∃ k, d = c + k ∧ 1 ≤ k := ⟨d - c, by omega, by omega⟩
  rw [hk.1, pow_add, pow_add]
  have hac_lt : a ^ c < b ^ c := Nat.pow_lt_pow_left hab (by omega)
  have hak_lt : a ^ k < b ^ k := Nat.pow_lt_pow_left hab (by omega)
  have hak_pos : 1 < a ^ k := Nat.one_lt_pow (by omega) ha
  have h1 : a ^ c * (a ^ k - 1) < b ^ c * (b ^ k - 1) := by
    have hsub : a ^ k - 1 < b ^ k - 1 := by omega
    have hpos : 0 < a ^ k - 1 := by omega
    calc
      a ^ c * (a ^ k - 1) < b ^ c * (a ^ k - 1) := Nat.mul_lt_mul_of_pos_right hac_lt hpos
      _ < b ^ c * (b ^ k - 1) := Nat.mul_lt_mul_of_pos_left hsub (pow_pos (by omega) c)
  have heqA : a ^ c * (a ^ k - 1) + a ^ c = a ^ c * a ^ k := by
    have : (a ^ k - 1) + 1 = a ^ k := by omega
    calc a ^ c * (a ^ k - 1) + a ^ c = a ^ c * ((a ^ k - 1) + 1) := by ring
      _ = a ^ c * a ^ k := by rw [this]
  have heqB : b ^ c * (b ^ k - 1) + b ^ c = b ^ c * b ^ k := by
    have : (b ^ k - 1) + 1 = b ^ k := by omega
    calc b ^ c * (b ^ k - 1) + b ^ c = b ^ c * ((b ^ k - 1) + 1) := by ring
      _ = b ^ c * b ^ k := by rw [this]
  omega

private theorem sum_le_diag_sum :
    ∀ (t : ℕ) (s x : Fin t → ℕ),
      StrictMono s → (∀ i, 1 < s i) → Set.range s = Set.range x →
        ∑ i, s i ^ x i ≤ ∑ i, s i ^ s i := by
  intro t
  induction t with
  | zero =>
    intro s x _ _ _
    simp
  | succ t ih =>
    intro s x hs hs1 hrange
    have hx_inj : Function.Injective x := rep_x_inj hs hrange
    let last : Fin (t + 1) := Fin.last t
    have hmem : s last ∈ Set.range x := hrange ▸ Set.mem_range_self last
    obtain ⟨j, hj⟩ := hmem
    have hcase_eq : ∀ x' : Fin (t + 1) → ℕ, Set.range s = Set.range x' → x' last = s last →
        ∑ i, s i ^ x' i ≤ ∑ i, s i ^ s i := by
      intro x' hrange' hxlast
      have hx'_inj : Function.Injective x' := rep_x_inj hs hrange'
      let s₀ : Fin t → ℕ := s ∘ Fin.castSucc
      let x₀ : Fin t → ℕ := x' ∘ Fin.castSucc
      have hs₀ : StrictMono s₀ := hs.comp Fin.strictMono_castSucc
      have hs₀1 : ∀ i, 1 < s₀ i := fun i => hs1 (Fin.castSucc i)
      have hrange₀ : Set.range s₀ = Set.range x₀ := by
        ext a
        simp only [Set.mem_range, s₀, x₀, Function.comp_apply]
        constructor
        · rintro ⟨i, rfl⟩
          have hmem' : s (Fin.castSucc i) ∈ Set.range x' := hrange' ▸ Set.mem_range_self _
          obtain ⟨k, hk⟩ := hmem'
          revert hk
          refine Fin.lastCases ?_ (fun k₀ hk => ⟨k₀, hk⟩) k
          intro hk
          exfalso
          have : s (Fin.castSucc i) = s last := by rw [← hk, hxlast]
          have heq := hs.injective this
          exact Fin.castSucc_ne_last i heq
        · rintro ⟨i, rfl⟩
          have hmem' : x' (Fin.castSucc i) ∈ Set.range s := hrange'.symm ▸ Set.mem_range_self _
          obtain ⟨k, hk⟩ := hmem'
          revert hk
          refine Fin.lastCases ?_ (fun k₀ hk => ⟨k₀, hk⟩) k
          intro hk
          exfalso
          have : x' (Fin.castSucc i) = x' last := by rw [← hk, hxlast]
          have heq := hx'_inj this
          exact Fin.castSucc_ne_last i heq
      have hih := ih s₀ x₀ hs₀ hs₀1 hrange₀
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hxlast]
      exact Nat.add_le_add_right hih (s last ^ s last)
    by_cases hjl : j = last
    · exact hcase_eq x hrange (hjl ▸ hj)
    · let x' : Fin (t + 1) → ℕ := x ∘ Equiv.swap j last
      have hrange' : Set.range s = Set.range x' := by
        rw [hrange]
        ext a
        simp only [Set.mem_range, x', Function.comp_apply]
        constructor
        · rintro ⟨k, rfl⟩
          exact ⟨Equiv.swap j last k, by simp⟩
        · rintro ⟨k, rfl⟩
          exact ⟨Equiv.swap j last k, rfl⟩
      have hx'last : x' last = s last := by simp [x', hj]
      have hle' := hcase_eq x' hrange' hx'last
      have hjlt : j < last := lt_of_le_of_ne (Fin.le_last j) hjl
      have hs_lt : s j < s last := hs hjlt
      have hx_lt : x last < x j := by
        rw [hj]
        have hmem_l : x last ∈ Set.range s := hrange.symm ▸ Set.mem_range_self last
        obtain ⟨k, hk⟩ := hmem_l
        rw [← hk]
        have hkl : k ≠ last := by
          intro heq
          rw [heq, ← hj] at hk
          exact hjl (hx_inj hk)
        exact hs (lt_of_le_of_ne (Fin.le_last k) hkl)
      have hstrict := pow_rearrangement_strict (hs1 j) hs_lt (rep_x_gt_one hs1 hrange last) hx_lt
      have hsum_lt : ∑ i, s i ^ x i < ∑ i, s i ^ x' i := by
        have hsplit : ∀ f : Fin (t + 1) → ℕ,
            ∑ i, f i = f j + f last + ∑ i ∈ (Finset.univ.erase last).erase j, f i := by
          intro f
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
          have hjmem : j ∈ Finset.univ.erase last := Finset.mem_erase.mpr ⟨hjl, Finset.mem_univ j⟩
          rw [← Finset.add_sum_erase _ _ hjmem]
          ring
        rw [hsplit (fun i => s i ^ x i), hsplit (fun i => s i ^ x' i)]
        have hrest :
            ∑ i ∈ (Finset.univ.erase last).erase j, s i ^ x i =
              ∑ i ∈ (Finset.univ.erase last).erase j, s i ^ x' i := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          have hil : i ≠ last := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [x', Equiv.swap_apply_of_ne_of_ne hij hil]
        rw [hrest]
        have hxj : x' j = x last := by simp [x']
        have hxl : x' last = x j := by simp [x']
        rw [hxj, hxl]
        omega
      exact le_trans (le_of_lt hsum_lt) hle'

private lemma two_mul_pred_pow_le {M : ℕ} (hM : 2 ≤ M) :
    2 * (M - 1) ^ (M - 1) ≤ M ^ (M - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 2 := ⟨M - 2, by omega⟩
  have hsimp : (k + 2) - 1 = k + 1 := by omega
  rw [hsimp]
  have hbin :
      (k + 2) ^ (k + 1) =
        ∑ i ∈ Finset.range (k + 2), (k + 1) ^ i * 1 ^ (k + 1 - i) * Nat.choose (k + 1) i :=
    add_pow (k + 1) 1 (k + 1)
  rw [hbin]
  simp only [one_pow, mul_one]
  have hmem0 : k ∈ Finset.range (k + 2) := Finset.mem_range.mpr (by omega)
  have hmem1 : k + 1 ∈ Finset.range (k + 2) := Finset.mem_range.mpr (by omega)
  have hsub : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (k + 2) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> assumption
  have hsum := Finset.sum_le_sum_of_subset
    (f := fun i => (k + 1) ^ i * Nat.choose (k + 1) i) hsub
  rw [Finset.sum_pair (by omega : k ≠ k + 1)] at hsum
  simp only [Nat.choose_self, mul_one, Nat.choose_succ_self_right] at hsum
  have hpow : (k + 1) ^ k * (k + 1) = (k + 1) ^ (k + 1) := by rw [pow_succ]
  linarith

private theorem diag_sum_lt_pow_self {M : ℕ} (hM : 3 ≤ M) :
    ∑ j ∈ Finset.Icc 2 (M - 1), j ^ j < M ^ M := by
  have hterm : ∀ j ∈ Finset.Icc 2 (M - 1), j ^ j ≤ (M - 1) ^ (M - 1) := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    calc
      j ^ j ≤ (M - 1) ^ j := Nat.pow_le_pow_left hj.2 j
      _ ≤ (M - 1) ^ (M - 1) := Nat.pow_le_pow_right (by omega) hj.2
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hsum
  have hpow_le : (M - 1) ^ (M - 1) ≤ M ^ (M - 1) := Nat.pow_le_pow_left (by omega) (M - 1)
  have hpow_pos : 0 < M ^ (M - 1) := pow_pos (by omega) (M - 1)
  have hcard_lt : M - 1 + 1 - 2 < M := by omega
  have hstrict : (M - 1 + 1 - 2) * (M - 1) ^ (M - 1) < M * M ^ (M - 1) := by
    calc
      (M - 1 + 1 - 2) * (M - 1) ^ (M - 1) ≤ (M - 1 + 1 - 2) * M ^ (M - 1) :=
        Nat.mul_le_mul_left _ hpow_le
      _ < M * M ^ (M - 1) := Nat.mul_lt_mul_of_pos_right hcard_lt hpow_pos
  have hMM : M * M ^ (M - 1) = M ^ M := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  omega

private theorem non_diag_max_lt {M t : ℕ} {s x : Fin t → ℕ}
    (hM : 4 ≤ M) (ht : 0 < t) (hs : StrictMono s) (hs1 : ∀ i, 1 < s i)
    (hrange : Set.range s = Set.range x) (hle : ∀ i, s i ≤ M)
    (hno : ∀ i, ¬ (s i = M ∧ x i = M)) :
    ∑ i, s i ^ x i < M ^ M := by
  let last : Fin t := ⟨t - 1, by omega⟩
  by_cases hmax : s last < M
  · have hall_lt : ∀ i, s i ≤ M - 1 := by
      intro i
      have hle_last : s i ≤ s last := hs.monotone (by simp [last, Fin.le_def]; omega)
      omega
    have hdiag := sum_le_diag_sum t s x hs hs1 hrange
    have himg : ∑ i, s i ^ s i ≤ ∑ j ∈ Finset.Icc 2 (M - 1), j ^ j := by
      rw [← Finset.sum_image (f := fun j => j ^ j) (g := s) (fun a _ b _ h => hs.injective h)]
      refine Finset.sum_le_sum_of_subset fun a ha => ?_
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha
      obtain ⟨i, rfl⟩ := ha
      simp only [Finset.mem_Icc]
      exact ⟨hs1 i, hall_lt i⟩
    exact lt_of_le_of_lt (le_trans hdiag himg) (diag_sum_lt_pow_self (by omega))
  · have hslast : s last = M := by
      have := hle last
      omega
    have hmem : M ∈ Set.range x := by
      rw [← hrange]
      exact ⟨last, hslast⟩
    obtain ⟨j, hj⟩ := hmem
    have hjl : j ≠ last := by
      intro heq
      rw [heq] at hj
      exact hno last ⟨hslast, hj⟩
    have hsj_le : s j ≤ M - 1 := by
      have hlt : j < last := lt_of_le_of_ne (by simp [last, Fin.le_def]; omega) hjl
      have := hs hlt
      omega
    have hxlast_le : x last ≤ M - 1 := by
      have hne : x last ≠ M := fun heq => hno last ⟨hslast, heq⟩
      have hmeml : x last ∈ Set.range s := hrange.symm ▸ Set.mem_range_self last
      obtain ⟨k, hk⟩ := hmeml
      have := hle k
      omega
    have hsplit :
        ∑ i, s i ^ x i =
          s j ^ x j + s last ^ x last +
            ∑ i ∈ (Finset.univ.erase last).erase j, s i ^ x i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
      have hjmem : j ∈ Finset.univ.erase last := Finset.mem_erase.mpr ⟨hjl, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hjmem]
      ring
    have hterm_j : s j ^ x j ≤ (M - 1) ^ M := by
      rw [hj]
      exact Nat.pow_le_pow_left hsj_le M
    have hterm_last : s last ^ x last ≤ M ^ (M - 1) := by
      rw [hslast]
      exact Nat.pow_le_pow_right (by omega) hxlast_le
    have hcard_rest : ((Finset.univ.erase last).erase j).card ≤ M - 3 := by
      have hsub_img :
          (((Finset.univ.erase last).erase j).image s) ⊆ Finset.Icc 2 (M - 1) := by
        intro a ha
        simp only [Finset.mem_image, Finset.mem_erase] at ha
        obtain ⟨i, ⟨_, hil, _⟩, rfl⟩ := ha
        have hlt : i < last := lt_of_le_of_ne (by simp [last, Fin.le_def]; omega) hil
        have hsi : s i < M := by simpa [hslast] using hs hlt
        simp only [Finset.mem_Icc]
        exact ⟨hs1 i, by omega⟩
      have hnot_sj : s j ∉ (((Finset.univ.erase last).erase j).image s) := by
        simp only [Finset.mem_image, Finset.mem_erase, not_exists, not_and]
        rintro i ⟨hi, -, -⟩ heq
        exact hi (hs.injective heq)
      have hsub2 :
          (((Finset.univ.erase last).erase j).image s) ⊆ (Finset.Icc 2 (M - 1)).erase (s j) := by
        intro a ha
        exact Finset.mem_erase.mpr ⟨fun heq => hnot_sj (heq ▸ ha), hsub_img ha⟩
      have hsj_mem : s j ∈ Finset.Icc 2 (M - 1) := Finset.mem_Icc.mpr ⟨hs1 j, hsj_le⟩
      have hcard_eq :
          (((Finset.univ.erase last).erase j).image s).card =
            ((Finset.univ.erase last).erase j).card :=
        Finset.card_image_of_injective _ hs.injective
      have hcard_er : ((Finset.Icc 2 (M - 1)).erase (s j)).card = M - 3 := by
        rw [Finset.card_erase_of_mem hsj_mem, Nat.card_Icc]
        omega
      rw [← hcard_eq, ← hcard_er]
      exact Finset.card_le_card hsub2
    have hrest_le :
        ∑ i ∈ (Finset.univ.erase last).erase j, s i ^ x i ≤ (M - 3) * (M - 1) ^ (M - 1) := by
      have hbound :
          ∀ i ∈ (Finset.univ.erase last).erase j, s i ^ x i ≤ (M - 1) ^ (M - 1) := by
        intro i hi
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        have hil : i ≠ last := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hsi_le : s i ≤ M - 1 := by
          have hlt : i < last := lt_of_le_of_ne (by simp [last, Fin.le_def]; omega) hil
          have := hs hlt
          omega
        have hxi_le : x i ≤ M - 1 := by
          have hxinj := rep_x_inj hs hrange
          have hxne : x i ≠ M := fun heq => hij (hxinj (heq.trans hj.symm))
          have hmemi : x i ∈ Set.range s := hrange.symm ▸ Set.mem_range_self i
          obtain ⟨k, hk⟩ := hmemi
          have := hle k
          omega
        calc
          s i ^ x i ≤ (M - 1) ^ x i := Nat.pow_le_pow_left hsi_le (x i)
          _ ≤ (M - 1) ^ (M - 1) := Nat.pow_le_pow_right (by omega) hxi_le
      calc
        ∑ i ∈ (Finset.univ.erase last).erase j, s i ^ x i
            ≤ ∑ _i ∈ (Finset.univ.erase last).erase j, (M - 1) ^ (M - 1) := Finset.sum_le_sum hbound
        _ = ((Finset.univ.erase last).erase j).card * (M - 1) ^ (M - 1) := by
              rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (M - 3) * (M - 1) ^ (M - 1) := Nat.mul_le_mul_right _ hcard_rest
    have hpow_split : (M - 1) ^ M = (M - 1) * (M - 1) ^ (M - 1) := by
      symm
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
    have hbin := two_mul_pred_pow_le (by omega : 2 ≤ M)
    have hcomb : (2 * M - 4) * (M - 1) ^ (M - 1) < (M - 1) * M ^ (M - 1) := by
      have hlt_coeff : 2 * M - 4 < 2 * (M - 1) := by omega
      have hpos_pow : 0 < (M - 1) ^ (M - 1) := pow_pos (by omega) (M - 1)
      calc
        (2 * M - 4) * (M - 1) ^ (M - 1) < (2 * (M - 1)) * (M - 1) ^ (M - 1) :=
          Nat.mul_lt_mul_of_pos_right hlt_coeff hpos_pow
        _ = (M - 1) * (2 * (M - 1) ^ (M - 1)) := by ring
        _ ≤ (M - 1) * M ^ (M - 1) := Nat.mul_le_mul_left (M - 1) hbin
    have hMM : (M - 1) * M ^ (M - 1) + M ^ (M - 1) = M ^ M := by
      calc
        (M - 1) * M ^ (M - 1) + M ^ (M - 1) = (M - 1 + 1) * M ^ (M - 1) := by ring
        _ = M * M ^ (M - 1) := by rw [Nat.sub_add_cancel (by omega)]
        _ = M ^ (M - 1) * M := mul_comm _ _
        _ = M ^ (M - 1 + 1) := (pow_succ M (M - 1)).symm
        _ = M ^ M := by rw [Nat.sub_add_cancel (by omega)]
    have hadd_coeff : (M - 1) * (M - 1) ^ (M - 1) + (M - 3) * (M - 1) ^ (M - 1) =
        (2 * M - 4) * (M - 1) ^ (M - 1) := by
      have : (M - 1) + (M - 3) = 2 * M - 4 := by omega
      rw [← add_mul, this]
    omega

/-! ### Part 3: Exact `M ^ M`-Stability Bijection Theorem -/

private def extendRep (M : ℕ) (w : Σ t : ℕ, (Fin t → ℕ) × (Fin t → ℕ)) :
    Σ t : ℕ, (Fin t → ℕ) × (Fin t → ℕ) :=
  ⟨w.1 + 1, (Fin.snoc w.2.1 M, Fin.snoc w.2.2 M)⟩

private theorem extendRep_bijOn {n₀ M : ℕ} (hn₀ : 0 < n₀) (hM4 : 4 ≤ M) (hMn : n₀ < M) :
    Set.BijOn (extendRep M) (RepSet n₀)
      {w ∈ RepSet (n₀ + M ^ M) | ∀ i, w.2.1 i ≤ M} := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    rcases w with ⟨t, s, x⟩
    obtain ⟨_, hsle, _, _⟩ := rep_height_bounds hw
    dsimp only at hsle
    rw [mem_repSet_iff] at hw
    rcases hw with ⟨_, hs, hs1, hrange, hsum⟩
    let s' : Fin (t + 1) → ℕ := Fin.snoc (α := fun _ => ℕ) s M
    let x' : Fin (t + 1) → ℕ := Fin.snoc (α := fun _ => ℕ) x M
    have hsnoc_strict : StrictMono s' := by
      intro a b
      refine Fin.lastCases ?_ (fun a₀ => ?_) a
      · intro hab
        exact absurd hab (not_lt_of_ge (Fin.le_last b))
      · refine Fin.lastCases ?_ (fun b₀ => ?_) b
        · intro _
          simp only [s', Fin.snoc_castSucc, Fin.snoc_last]
          have := hsle a₀
          omega
        · intro hab
          simp only [s', Fin.snoc_castSucc]
          exact hs (Fin.castSucc_lt_castSucc_iff.mp hab)
    have hsnoc_gt1 : ∀ i, 1 < s' i := by
      intro i
      refine Fin.lastCases ?_ (fun i₀ => ?_) i
      · simp only [s', Fin.snoc_last]
        omega
      · simp only [s', Fin.snoc_castSucc]
        exact hs1 i₀
    have hsnoc_range : Set.range s' = Set.range x' := by
      ext a
      simp only [Set.mem_range]
      constructor
      · rintro ⟨i, rfl⟩
        refine Fin.lastCases ?_ (fun i₀ => ?_) i
        · exact ⟨Fin.last t, by simp [s', x', Fin.snoc_last]⟩
        · have hmem : s i₀ ∈ Set.range x := hrange ▸ Set.mem_range_self i₀
          obtain ⟨j, hj⟩ := hmem
          exact ⟨Fin.castSucc j, by simp [s', x', Fin.snoc_castSucc, hj]⟩
      · rintro ⟨i, rfl⟩
        refine Fin.lastCases ?_ (fun i₀ => ?_) i
        · exact ⟨Fin.last t, by simp [s', x', Fin.snoc_last]⟩
        · have hmem : x i₀ ∈ Set.range s := hrange.symm ▸ Set.mem_range_self i₀
          obtain ⟨j, hj⟩ := hmem
          exact ⟨Fin.castSucc j, by simp [s', x', Fin.snoc_castSucc, hj]⟩
    have hsnoc_sum : ∑ i, s' i ^ x' i = n₀ + M ^ M := by
      rw [Fin.sum_univ_castSucc]
      simp only [s', x', Fin.snoc_castSucc, Fin.snoc_last, hsum]
    have hsnoc_le : ∀ i, s' i ≤ M := by
      intro i
      refine Fin.lastCases ?_ (fun i₀ => ?_) i
      · simp only [s', Fin.snoc_last, le_refl]
      · simp only [s', Fin.snoc_castSucc]
        have := hsle i₀
        omega
    refine ⟨?_, hsnoc_le⟩
    exact mem_repSet_iff.mpr ⟨Nat.succ_pos t, hsnoc_strict, hsnoc_gt1, hsnoc_range, hsnoc_sum⟩
  · intro w₁ _ w₂ _ heq
    rcases w₁ with ⟨t₁, s₁, x₁⟩
    rcases w₂ with ⟨t₂, s₂, x₂⟩
    simp only [extendRep, Sigma.mk.inj_iff] at heq
    obtain ⟨hteq, hpeq⟩ := heq
    have ht : t₁ = t₂ := Nat.succ.inj hteq
    subst ht
    have hpeq' := eq_of_heq hpeq
    have hs_eq : s₁ = s₂ := by
      funext i
      have := congrFun (congrArg Prod.fst hpeq') (Fin.castSucc i)
      simpa [Fin.snoc_castSucc] using this
    have hx_eq : x₁ = x₂ := by
      funext i
      have := congrFun (congrArg Prod.snd hpeq') (Fin.castSucc i)
      simpa [Fin.snoc_castSucc] using this
    subst hs_eq
    subst hx_eq
    rfl
  · intro w ⟨hw, hleM⟩
    rcases w with ⟨t, s, x⟩
    rw [mem_repSet_iff] at hw
    dsimp only at hleM
    rcases hw with ⟨ht, hs, hs1, hrange, hsum⟩
    have hex_diag : ∃ i : Fin t, s i = M ∧ x i = M := by
      by_contra hno
      push Not at hno
      have hlt := non_diag_max_lt hM4 ht hs hs1 hrange hleM (fun i => fun h => hno i h.1 h.2)
      omega
    obtain ⟨idg, hsidg, hxidg⟩ := hex_diag
    obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    have hidg_last : idg = Fin.last t' := by
      by_contra hne
      have hlt : idg < Fin.last t' := lt_of_le_of_ne (Fin.le_last idg) hne
      have := hs hlt
      have := hleM (Fin.last t')
      omega
    subst hidg_last
    have ht'_pos : 0 < t' := by
      by_contra h0
      have ht'0 : t' = 0 := by omega
      subst ht'0
      simp only [Fin.sum_univ_one] at hsum
      have h0l : (0 : Fin 1) = Fin.last 0 := rfl
      rw [h0l, hsidg, hxidg] at hsum
      omega
    let s₀ : Fin t' → ℕ := s ∘ Fin.castSucc
    let x₀ : Fin t' → ℕ := x ∘ Fin.castSucc
    have hs₀ : StrictMono s₀ := hs.comp Fin.strictMono_castSucc
    have hs₀1 : ∀ i, 1 < s₀ i := fun i => hs1 (Fin.castSucc i)
    have hxinj : Function.Injective x := rep_x_inj hs hrange
    have hrange₀ : Set.range s₀ = Set.range x₀ := by
      ext a
      simp only [Set.mem_range, s₀, x₀, Function.comp_apply]
      constructor
      · rintro ⟨i, rfl⟩
        have hmem : s (Fin.castSucc i) ∈ Set.range x := hrange ▸ Set.mem_range_self _
        obtain ⟨k, hk⟩ := hmem
        revert hk
        refine Fin.lastCases ?_ (fun k₀ hk => ⟨k₀, hk⟩) k
        intro hk
        exfalso
        have : s (Fin.castSucc i) = s (Fin.last t') := by rw [← hk, hxidg, hsidg]
        exact Fin.castSucc_ne_last i (hs.injective this)
      · rintro ⟨i, rfl⟩
        have hmem : x (Fin.castSucc i) ∈ Set.range s := hrange.symm ▸ Set.mem_range_self _
        obtain ⟨k, hk⟩ := hmem
        revert hk
        refine Fin.lastCases ?_ (fun k₀ hk => ⟨k₀, hk⟩) k
        intro hk
        exfalso
        have : x (Fin.castSucc i) = x (Fin.last t') := by rw [← hk, hsidg, hxidg]
        exact Fin.castSucc_ne_last i (hxinj this)
    have hsum₀ : ∑ i, s₀ i ^ x₀ i = n₀ := by
      rw [Fin.sum_univ_castSucc] at hsum
      simp only [hsidg, hxidg] at hsum
      dsimp [s₀, x₀]
      omega
    refine ⟨⟨t', (s₀, x₀)⟩, ⟨ht'_pos, hs₀, hs₀1, hrange₀, hsum₀⟩, ?_⟩
    simp only [extendRep, Sigma.mk.inj_iff, true_and, heq_eq_eq, Prod.mk.injEq]
    constructor
    · funext i
      refine Fin.lastCases ?_ (fun i₀ => ?_) i
      · simp [Fin.snoc_last, hsidg]
      · simp [Fin.snoc_castSucc, s₀]
    · funext i
      refine Fin.lastCases ?_ (fun i₀ => ?_) i
      · simp [Fin.snoc_last, hxidg]
      · simp [Fin.snoc_castSucc, x₀]

private theorem ways_le_add_pow_self {n₀ M : ℕ} (hn₀ : 0 < n₀) (hM4 : 4 ≤ M) (hMn : n₀ < M) :
    ways n₀ ≤ ways (n₀ + M ^ M) := by
  have hbij := extendRep_bijOn hn₀ hM4 hMn
  have hfin := repSet_finite (n₀ + M ^ M)
  have hsub : {w ∈ RepSet (n₀ + M ^ M) | ∀ i, w.2.1 i ≤ M} ⊆ RepSet (n₀ + M ^ M) :=
    fun _ hw => hw.1
  rw [ways_eq_ncard, ways_eq_ncard]
  calc
    (RepSet n₀).ncard = ({w ∈ RepSet (n₀ + M ^ M) | ∀ i, w.2.1 i ≤ M}).ncard :=
      hbij.ncard_eq
    _ ≤ (RepSet (n₀ + M ^ M)).ncard := Set.ncard_le_ncard hsub hfin

private theorem ways_add_pow_self_eq {n₀ M : ℕ} (hn₀ : 0 < n₀) (hM4 : 4 ≤ M) (hMn : n₀ < M)
    (hno_alien : ∀ (t : ℕ) (s x : Fin t → ℕ),
      0 < t → StrictMono s → (∀ i, 1 < s i) → Set.range s = Set.range x →
        ∑ i, s i ^ x i = n₀ + M ^ M → ∀ i, s i ≤ M) :
    ways (n₀ + M ^ M) = ways n₀ := by
  have hbij := extendRep_bijOn hn₀ hM4 hMn
  have heq : {w ∈ RepSet (n₀ + M ^ M) | ∀ i, w.2.1 i ≤ M} = RepSet (n₀ + M ^ M) := by
    ext ⟨t, s, x⟩
    simp only [Set.mem_sep_iff, and_iff_left_iff_imp]
    intro hw
    exact hno_alien t s x hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2
  rw [ways_eq_ncard, ways_eq_ncard, ← heq]
  exact hbij.ncard_eq.symm

/-! ### Part 4: Alien-Representation Bipartite Ceiling -/

private theorem alien_rep_bipartite_ceiling {n₀ M t : ℕ} {s x : Fin t → ℕ}
    (hM4 : 4 ≤ M) (hn_lt : n₀ < M ^ M)
    (hw : (⟨t, (s, x)⟩ : Σ t : ℕ, (Fin t → ℕ) × (Fin t → ℕ)) ∈ RepSet (n₀ + M ^ M)) :
    (∀ i, 2 ^ (s i) ≤ n₀ + M ^ M) ∧
    (∀ i, M < s i → x i < M) ∧
    ((Finset.univ : Finset (Fin t)).filter (fun i => M < s i)).card ≤
      ((Finset.univ : Finset (Fin t)).filter (fun i => s i < M)).card := by
  obtain ⟨h2pow, _, _, _⟩ := rep_height_bounds hw
  rcases hw with ⟨_, hs, _, hrange, hsum⟩
  have hx_lt : ∀ i, M < s i → x i < M := by
    intro i hsi
    by_contra hge
    have hxi : M ≤ x i := by omega
    have hterm : s i ^ x i ≤ n₀ + M ^ M := by
      rw [← hsum]
      exact Finset.single_le_sum (f := fun k => s k ^ x k) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have h2M : 2 * M ^ M ≤ (M + 1) ^ M := by
      have hbin := two_mul_pred_pow_le (by omega : 2 ≤ M + 1)
      have hsub : M + 1 - 1 = M := by omega
      rwa [hsub] at hbin
    have hpow_ge : (M + 1) ^ M ≤ s i ^ x i := by
      calc
        (M + 1) ^ M ≤ s i ^ M := Nat.pow_le_pow_left hsi M
        _ ≤ s i ^ x i := Nat.pow_le_pow_right (by omega) hxi
    omega
  refine ⟨h2pow, hx_lt, ?_⟩
  have hxinj := rep_x_inj hs hrange
  let f : Fin t → Fin t := fun i =>
    Classical.choose (hrange.symm ▸ Set.mem_range_self i : x i ∈ Set.range s)
  have hf_spec : ∀ i, s (f i) = x i := fun i =>
    Classical.choose_spec (hrange.symm ▸ Set.mem_range_self i : x i ∈ Set.range s)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have : x a = x b := by rw [← hf_spec a, ← hf_spec b, hab]
    exact hxinj this
  refine Finset.card_le_card_of_injOn f ?_ (fun a _ b _ h => hf_inj h)
  intro i hi
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  rw [hf_spec i]
  exact hx_lt i hi

/-! ### Part 5: Pure-Kernel Certifications -/

private theorem cert_ways_4_ge : 1 ≤ ways 4 := by
  rw [ways_eq_ncard]
  have hmem : (⟨1, (fun _ => 2, fun _ => 2)⟩ : Σ t : ℕ, (Fin t → ℕ) × (Fin t → ℕ)) ∈ RepSet 4 := by
    rw [mem_repSet_iff]
    refine ⟨by omega, ?_, fun _ => by omega, rfl, by decide⟩
    intro a b hab
    fin_cases a
    fin_cases b
    exact absurd hab (lt_irrefl _)
  exact Set.ncard_pos (repSet_finite 4) |>.mpr ⟨_, hmem⟩

private theorem cert_ways_545_ge_two : 2 ≤ ways 545 := by
  rw [ways_eq_ncard]
  let s₁ : Fin 4 → ℕ := ![2, 3, 4, 6]
  let x₁ : Fin 4 → ℕ := ![6, 2, 4, 3]
  let s₂ : Fin 4 → ℕ := ![2, 3, 5, 7]
  let x₂ : Fin 4 → ℕ := ![7, 5, 3, 2]
  let w₁ : Σ t : ℕ, (Fin t → ℕ) × (Fin t → ℕ) := ⟨4, (s₁, x₁)⟩
  let w₂ : Σ t : ℕ, (Fin t → ℕ) × (Fin t → ℕ) := ⟨4, (s₂, x₂)⟩
  have hw₁ : w₁ ∈ RepSet 545 := by
    dsimp only [w₁]
    rw [mem_repSet_iff]
    refine ⟨by omega, ?_, ?_, ?_, by decide⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide
    · intro i
      fin_cases i <;> decide
    · ext a
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact ⟨1, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨0, rfl⟩
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact ⟨3, rfl⟩
        · exact ⟨0, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨1, rfl⟩
  have hw₂ : w₂ ∈ RepSet 545 := by
    dsimp only [w₂]
    rw [mem_repSet_iff]
    refine ⟨by omega, ?_, ?_, ?_, by decide⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide
    · intro i
      fin_cases i <;> decide
    · ext a
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact ⟨3, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨0, rfl⟩
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact ⟨3, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨0, rfl⟩
  have hne : w₁ ≠ w₂ := by
    intro heq
    simp only [w₁, w₂, Sigma.mk.inj_iff, true_and, heq_eq_eq, Prod.mk.injEq] at heq
    have h2 : s₁ 2 = s₂ 2 := congrFun heq.1 2
    exact absurd h2 (by decide)
  have hsub : ({w₁, w₂} : Set _) ⊆ RepSet 545 := by
    intro w hw
    rcases hw with rfl | rfl
    · exact hw₁
    · exact hw₂
  have hcard : ({w₁, w₂} : Set _).ncard = 2 := Set.ncard_pair hne
  rw [← hcard]
  exact Set.ncard_le_ncard hsub (repSet_finite 545)

end

theorem main : H1 → H2 → (
    Set.Infinite {n : ℕ | ways n = 7}) := by
  intro h1 h2
  obtain ⟨n₀, hn₀, hways7⟩ := h1
  have hinf := h2 n₀ hn₀
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨M, hM_alien, hM_gt⟩ := Set.infinite_iff_exists_gt.mp hinf (max N (max 4 (n₀ + 1)))
  have hM4 : 4 ≤ M := by omega
  have hMn : n₀ < M := by omega
  have hMN : N < M := by omega
  have hpow_ge : M ≤ M ^ M := Nat.le_self_pow (by omega : M ≠ 0) M
  refine ⟨n₀ + M ^ M, ?_, by omega⟩
  change ways (n₀ + M ^ M) = 7
  rw [ways_add_pow_self_eq hn₀ hM4 hMn hM_alien, hways7]

end OMA.R_oeis_a387681_R1
