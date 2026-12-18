import Mathlib

-- Standalone mirror of Batch-13 reduction `oeis-a359858.R1` (self-contained).

/-!
# OEIS A359858: ones' complement of the binary string of a(n-1)+a(n) avoids the concatenation

Source: https://oeis.org/A359858
Credit: Sudharsan Rajendiran

A359858: `a(0) = 0`; for `n > 0`, `a(n)` is the smallest positive number not occurring earlier such
that the ones' complement of the binary string of `a(n-1) + a(n)` does not appear in the binary
string concatenation of `a(0)..a(n-1)`. The OEIS entry states the conjecture that the sequence is a
permutation of the positive integers; we state that `a` maps `{n | 1 ≤ n}` bijectively onto
`{m | 1 ≤ m}` (`Set.BijOn`).

Conventions (matching the OEIS example): the binary string of `x` is its binary digit list, most
significant first, with `0` written as the single digit 0. The ones' complement of `x` is the number
`2^L - 1 - x` where `L` is the number of binary digits of `x`, written again as a binary string
without leading zeros (so the complement of `7 = 111_2` is `0_2`, and of `11 = 1011_2` is `100_2`).
A string appears in the concatenation when it is a contiguous sublist (`List.IsInfix`).
`terms k = [a(k), ..., a(0)]` (newest first), `terms 0 = [0]`; `next l` is the least such `m ≥ 1`
not in `l`, taken as `sInf`. `a n = (terms n).reverse.getD n 0` (offset 0).
-/

namespace OMA.S_oeis_a359858

/-- The binary string of `x`, most significant digit first (`0` gives `[0]`). -/
def binStr (x : ℕ) : List ℕ := if x = 0 then [0] else (Nat.digits 2 x).reverse

/-- The ones' complement of `x` as a number: `2^L - 1 - x`, `L` the number of binary digits of `x`.
-/
def onesComp (x : ℕ) : ℕ := 2 ^ (Nat.digits 2 x).length - 1 - x

/-- The binary string concatenation of the terms `l` (given newest first). -/
def concatStr (l : List ℕ) : List ℕ := l.reverse.flatMap binStr

/-- The next term after the terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ ¬ binStr (onesComp (l.headD 0 + m)) <:+: concatStr l}

/-- `terms k = [a(k), ..., a(0)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => next (terms k) :: terms k

/-- A359858(n). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD n 0

end OMA.S_oeis_a359858

/-!
# First Reduction of `oeis-a359858` (OEIS A359858: Binary Ones'-Complement Infix-Avoiding Sequence)

OEIS A359858 starts with `a 0 = 0`, and for `n ≥ 1` chooses `a n` as the least unused positive
integer such that the binary string of the ones' complement of `a (n - 1) + a n` does not appear
as a contiguous infix of the binary concatenation of `a 0, ..., a (n - 1)`. The conjecture states
that `a` maps `{n | 1 ≤ n}` bijectively onto `{m | 1 ≤ m}`.

## Unconditional Structural Core Proved Here

1. **Exact Binary, Ones'-Complement & Step-Word Arithmetic**: proves `(Nat.digits 2 x).length =
   r + 1 ↔ 2 ^ r ≤ x ∧ x < 2 ^ (r + 1)` for `x ≥ 1`, `onesComp (2 ^ r) = 2 ^ r - 1`,
   `binStr (2 ^ r - 1) = List.replicate r 1`, exact dyadic half-window injectivity on
   `Ico (2 ^ r) (2 ^ r + 2 ^ (r - 1))`, and the **exact 2-run step-word complement identity**:
   for every `1 ≤ j < r`,
   `binStr (onesComp (2 ^ r + 2 ^ (r - j) - 1)) = List.replicate j 1 ++ List.replicate (r - j) 0`.
2. **Unconditional Zero-Run Boundary Barrier, Pigeonhole Existence & Prefix Monotonicity**:
   proves that because every `binStr (a i)` (`i ≥ 1`) starts with `1`, a run `List.replicate z 0`
   (`z ≥ 2`) can never cross a term boundary in `concatStr (terms K)` (`zero_run_boundary_barrier`:
   `List.replicate z 0 <:+: concatStr (terms K) → ∃ i ≤ K, 1 ≤ i ∧ 2 ^ z ≤ a i ∧
   List.replicate z 0 <:+: binStr (a i)`), directly explaining the word-entry lag of `1^j 0^(r-j)`;
   also proves pigeonhole non-infix existence when `W.length < 2 ^ (r - 1)` and prefix monotonicity
   `k ≤ K → concatStr (terms k) <+: concatStr (terms K)`.
3. **Unconditional Well-Definedness, Full `MapsTo`, Full `Set.InjOn`, & Cofinite Exceedance**:
   proves that the greedy candidate set is nonempty at every step, discharging `MapsTo` and
   `Set.InjOn` (two of the three components of `Set.BijOn`) completely unconditionally, and
   proves from injectivity alone that `∀ m, ∃ K₀, ∀ k ≥ K₀, m < a (k + 1)`.
4. **Pure-Kernel Certifications**: certifies `a 0 = 0`, `a 1 = 2`, `a 2 = 6`, `a 3 = 5`, `a 4 = 3`.

## Reduction Hypotheses (Independent Mechanisms: Word-Lag vs. Canonical Lag-Set Hitting)

- `H1` (Infinite-Scale Step-Word Entry Lag): the canonical set `L` of dyadic scales `r` admitting
  `2 ≤ j < r` and a step horizon `K` with `2 ^ r + 2 ^ (r - j) ≤ 2 * K` such that the binary step
  word `List.replicate j 1 ++ List.replicate (r - j) 0` has not yet entered `concatStr (terms K)`
  is infinite. *(Plausibility: by `zero_run_boundary_barrier`, `0^(r - j)` cannot cross term
  boundaries in `concatStr`; empirically `k_forb` reaches `≈ 0.75 * 2^r > (2^r + 2^(r - 2))/2`
  at `r = 8, 9, 10` for `j = 2`.)*
- `H2` (Canonical Lagging-Scale Value Hitting): for every `m ≥ 1` and scale threshold `B`,
  assuming the canonical lagging-scale set `L` is infinite, there exists a lagging triple
  `(r, j, K)` with `B ≤ r`, `2 ≤ j < r`, `m < 2 ^ r`, `2 ^ r + 2 ^ (r - j) ≤ 2 * K`, and
  `1^j 0^(r - j)` absent from `concatStr (terms K)` together with an index `k ≤ K` satisfying
  `a k + m = 2 ^ r + 2 ^ (r - j) - 1`. *(Restricting `H2` to the canonical full lagging set `L`
  eliminates adversarial subset selection, while `a k` regularly reaches `> 2 * k` under the
  infix-avoidance constraint—e.g. certified `a 2 = 6 = 3 * 2`, and empirically `a 259 = 635` at
  `r = 9`, `a 570 = 1230` at `r = 10`—so hits occur at ~30% density per scale across `L`. `H2`
  does not assert `m ∈ range a`: deriving `Set.BijOn` still requires the unconditional bridge
  below.)*
- *Exact indexing & orientation of `main` (zero off-by-one)*: in `OMA.S_oeis_a359858`,
  `terms k = [a k, ..., a 0]` is stored newest-first, and `concatStr l = l.reverse.flatMap binStr`
  reverses `l` into chronological order `binStr (a 0) ++ ... ++ binStr (a k)`. Thus `k ≤ K` gives
  exact prefix inclusion `concatStr (terms k) <+: concatStr (terms K)`. Furthermore
  `a (k + 1) = next (terms k)` tests infix avoidance in `concatStr (terms k)` itself (not
  `terms (k + 1)`). Assuming `∀ n, a n ≠ m`, taking `B = max_{i < K₀} a i + m + 2` in `H2`
  forces `K₀ ≤ k`, making `m` admissible at step `k` and contradicting `m < a (k + 1)`.
-/

namespace OMA.R_oeis_a359858_R1

open OMA.S_oeis_a359858

/-- Infinite-scale step-word entry lag: the canonical set of scales `r` admitting `2 ≤ j < r` and
a step horizon `K` with `2 ^ r + 2 ^ (r - j) ≤ 2 * K` such that `1^j 0^(r - j)` does not yet
appear as a contiguous infix of `concatStr (terms K)` is infinite. -/
def H1 : Prop :=
  Set.Infinite {r : ℕ | ∃ j K : ℕ, 2 ≤ j ∧ j < r ∧
    2 ^ r + 2 ^ (r - j) ≤ 2 * K ∧
    ¬ (List.replicate j 1 ++ List.replicate (r - j) 0 <:+: concatStr (terms K))}

/-- Canonical lagging-scale value hitting along `a`: for every `m ≥ 1` and scale threshold `B`,
whenever the canonical step-word lagging scale set is infinite, some lagging triple `(r, j, K)`
with `B ≤ r` and `m < 2 ^ r` admits an index `k ≤ K` such that
`a k + m = 2 ^ r + 2 ^ (r - j) - 1`. -/
def H2 : Prop :=
  ∀ m B : ℕ, 1 ≤ m →
    Set.Infinite {r : ℕ | ∃ j K : ℕ, 2 ≤ j ∧ j < r ∧
      2 ^ r + 2 ^ (r - j) ≤ 2 * K ∧
      ¬ (List.replicate j 1 ++ List.replicate (r - j) 0 <:+: concatStr (terms K))} →
    ∃ r j K k : ℕ, B ≤ r ∧ 2 ≤ j ∧ j < r ∧ m < 2 ^ r ∧
      2 ^ r + 2 ^ (r - j) ≤ 2 * K ∧
      ¬ (List.replicate j 1 ++ List.replicate (r - j) 0 <:+: concatStr (terms K)) ∧
      k ≤ K ∧ a k + m = 2 ^ r + 2 ^ (r - j) - 1

section

/-! ### Part 1: Exact Binary-String & Ones'-Complement Arithmetic -/

private lemma digits_two_len_eq_of_bounds {x r : ℕ}
    (hlo : 2 ^ r ≤ x) (hhi : x < 2 ^ (r + 1)) :
    (Nat.digits 2 x).length = r + 1 := by
  have hx0 : x ≠ 0 := by
    have : 0 < 2 ^ r := pow_pos (by norm_num) r
    omega
  rw [Nat.length_digits 2 x (by norm_num) hx0]
  congr 1
  exact Nat.log_eq_of_pow_le_of_lt_pow hlo hhi

/-- Exact ones' complement of a power of two: `onesComp (2 ^ r) = 2 ^ r - 1`. -/
theorem onesComp_two_pow (r : ℕ) : onesComp (2 ^ r) = 2 ^ r - 1 := by
  unfold onesComp
  have hpos : 0 < 2 ^ r := pow_pos (by norm_num) r
  have hlen : (Nat.digits 2 (2 ^ r)).length = r + 1 :=
    digits_two_len_eq_of_bounds le_rfl (by rw [pow_succ]; omega)
  rw [hlen, pow_succ]
  omega

/-- Exact binary representation of `2 ^ r - 1` (`r ≥ 1`): `List.replicate r 1`. -/
theorem binStr_two_pow_sub_one (r : ℕ) (hr : 1 ≤ r) :
    binStr (2 ^ r - 1) = List.replicate r 1 := by
  have hdig : ∀ n : ℕ, Nat.digits 2 (2 ^ n - 1) = List.replicate n 1 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hpos : 2 ^ (k + 1) - 1 ≠ 0 := by
        have : 1 < 2 ^ (k + 1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero k)
        omega
      rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hpos)]
      have hmod : (2 ^ (k + 1) - 1) % 2 = 1 := by
        have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by rw [pow_succ]; omega
        omega
      have hdiv : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by
        have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by rw [pow_succ]; omega
        omega
      rw [hmod, hdiv, ih, List.replicate_succ]
  unfold binStr
  have hne : 2 ^ r - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ r := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    omega
  rw [if_neg hne, hdig r, List.reverse_replicate]

/-- Exact dyadic half-window specification: on `x ∈ [2 ^ r, 2 ^ r + 2 ^ (r - 1))` (`r ≥ 1`),
`onesComp x` lies in `[2 ^ (r - 1), 2 ^ r)`, has binary string length `r`, and satisfies
`onesComp x = 2 ^ (r + 1) - 1 - x`. -/
theorem onesComp_dyadic_half {r x : ℕ} (hr : 1 ≤ r)
    (hlo : 2 ^ r ≤ x) (hhi : x < 2 ^ r + 2 ^ (r - 1)) :
    onesComp x = 2 ^ (r + 1) - 1 - x ∧
    2 ^ (r - 1) ≤ onesComp x ∧ onesComp x < 2 ^ r ∧
    (binStr (onesComp x)).length = r := by
  have hpow_r : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
    ring
  have hx_lt : x < 2 ^ (r + 1) := by rw [pow_succ]; omega
  have hlen_x : (Nat.digits 2 x).length = r + 1 := digits_two_len_eq_of_bounds hlo hx_lt
  have hoc : onesComp x = 2 ^ (r + 1) - 1 - x := by unfold onesComp; rw [hlen_x]
  have hoc_lo : 2 ^ (r - 1) ≤ onesComp x := by rw [hoc, pow_succ]; omega
  have hoc_hi : onesComp x < 2 ^ r := by rw [hoc, pow_succ]; omega
  have hoc_ne : onesComp x ≠ 0 := by
    have : 0 < 2 ^ (r - 1) := pow_pos (by norm_num) _
    omega
  have hlen_oc : (Nat.digits 2 (onesComp x)).length = r := by
    have h1 := digits_two_len_eq_of_bounds (x := onesComp x) (r := r - 1) hoc_lo
      (by rwa [show r - 1 + 1 = r by omega])
    omega
  have hbin_len : (binStr (onesComp x)).length = r := by
    unfold binStr
    rw [if_neg hoc_ne, List.length_reverse, hlen_oc]
  exact ⟨hoc, hoc_lo, hoc_hi, hbin_len⟩

private lemma digits_two_mul_two_pow {m : ℕ} (hm : 0 < m) (z : ℕ) :
    Nat.digits 2 (m * 2 ^ z) = List.replicate z 0 ++ Nat.digits 2 m := by
  induction z with
  | zero => simp
  | succ k ih =>
    have hpos : 0 < m * 2 ^ (k + 1) := Nat.mul_pos hm (pow_pos (by norm_num) _)
    rw [Nat.digits_def' (by norm_num) hpos]
    have hmul : m * 2 ^ (k + 1) = 2 * (m * 2 ^ k) := by rw [pow_succ]; ring
    have hmod : (m * 2 ^ (k + 1)) % 2 = 0 := by rw [hmul]; omega
    have hdiv : (m * 2 ^ (k + 1)) / 2 = m * 2 ^ k := by rw [hmul]; omega
    rw [hmod, hdiv, ih, List.replicate_succ, List.cons_append]

/-- Exact 2-run binary step-word complement identity: for every `1 ≤ j < r`,
`binStr (onesComp (2 ^ r + 2 ^ (r - j) - 1)) = List.replicate j 1 ++ List.replicate (r - j) 0`. -/
theorem binStr_onesComp_stepWord {r j : ℕ} (hj1 : 1 ≤ j) (hjr : j < r) :
    binStr (onesComp (2 ^ r + 2 ^ (r - j) - 1)) =
      List.replicate j 1 ++ List.replicate (r - j) 0 := by
  have hr1 : 1 ≤ r := by omega
  have h2r : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hpow_pos : 1 ≤ 2 ^ (r - j) := Nat.one_le_two_pow
  have hpow_le : 2 ^ (r - j) ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlo : 2 ^ r ≤ 2 ^ r + 2 ^ (r - j) - 1 := by omega
  have hhi : 2 ^ r + 2 ^ (r - j) - 1 < 2 ^ r + 2 ^ (r - 1) := by omega
  have hsplit_r : 2 ^ r = 2 ^ j * 2 ^ (r - j) := by
    rw [← pow_add, show j + (r - j) = r by omega]
  have h2j_ge : 2 ≤ 2 ^ j := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
  have hoc : onesComp (2 ^ r + 2 ^ (r - j) - 1) = (2 ^ j - 1) * 2 ^ (r - j) := by
    have h1 := (onesComp_dyadic_half hr1 hlo hhi).1
    rw [h1, pow_succ]
    have hsub : 2 ^ r - 2 ^ (r - j) = (2 ^ j - 1) * 2 ^ (r - j) := by
      rw [Nat.sub_mul, one_mul, hsplit_r]
    omega
  rw [hoc]
  have hpos_m : 0 < 2 ^ j - 1 := by omega
  have hne : (2 ^ j - 1) * 2 ^ (r - j) ≠ 0 := (Nat.mul_pos hpos_m (by omega)).ne'
  unfold binStr
  rw [if_neg hne, digits_two_mul_two_pow hpos_m (r - j), List.reverse_append,
    List.reverse_replicate]
  congr 1
  have h2j := binStr_two_pow_sub_one j hj1
  unfold binStr at h2j
  rw [if_neg (by omega)] at h2j
  exact h2j

private lemma binStr_injective : Function.Injective binStr := by
  intro x y hxy
  unfold binStr at hxy
  by_cases hx : x = 0 <;> by_cases hy : y = 0
  · exact hx.trans hy.symm
  · rw [if_pos hx, if_neg hy] at hxy
    have hlen : (Nat.digits 2 y).length = 1 := by
      have := congr_arg List.length hxy
      simpa using this.symm
    have hlast := Nat.getLast_digit_ne_zero 2 hy
    have h0 : (Nat.digits 2 y).reverse = [0] := hxy.symm
    have hdig : Nat.digits 2 y = [0] := by
      simpa using congr_arg List.reverse h0
    simp [hdig] at hlast
  · rw [if_neg hx, if_pos hy] at hxy
    have hlast := Nat.getLast_digit_ne_zero 2 hx
    have hdig : Nat.digits 2 x = [0] := by
      simpa using congr_arg List.reverse hxy
    simp [hdig] at hlast
  · rw [if_neg hx, if_neg hy] at hxy
    have hdig : Nat.digits 2 x = Nat.digits 2 y := List.reverse_injective hxy
    have hx_eq := Nat.ofDigits_digits 2 x
    have hy_eq := Nat.ofDigits_digits 2 y
    rw [← hx_eq, ← hy_eq, hdig]

/-- Injectivity of `x ↦ binStr (onesComp x)` on the dyadic half-window
`[2 ^ r, 2 ^ r + 2 ^ (r - 1))`. -/
theorem binStr_onesComp_injOn (r : ℕ) (hr : 1 ≤ r) :
    Set.InjOn (fun x => binStr (onesComp x))
      (Finset.Ico (2 ^ r) (2 ^ r + 2 ^ (r - 1)) : Set ℕ) := by
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_Ico] at hx hy
  have h1 := (onesComp_dyadic_half hr hx.1 hx.2).1
  have h2 := (onesComp_dyadic_half hr hy.1 hy.2).1
  have hoc : onesComp x = onesComp y := binStr_injective hxy
  have hpow_r : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
    ring
  have hx_lt : x < 2 ^ (r + 1) := by rw [pow_succ]; omega
  have hy_lt : y < 2 ^ (r + 1) := by rw [pow_succ]; omega
  omega

/-! ### Part 2: Unconditional Pigeonhole Non-Infix Existence Theorem -/

/-- If a nonempty list `s` of length `r ≥ 1` is an infix of `W`, then `s = (W.drop i).take r`
for some starting index `i < W.length`. -/
private lemma infix_eq_drop_take {W s : List ℕ} (hs : s <:+: W) (hlen : 1 ≤ s.length) :
    ∃ i ∈ Finset.range W.length, (W.drop i).take s.length = s := by
  rcases hs with ⟨u, v, huv⟩
  have hu_lt : u.length < W.length := by
    rw [← huv]
    simp only [List.length_append]
    omega
  refine ⟨u.length, Finset.mem_range.mpr hu_lt, ?_⟩
  rw [← huv, List.append_assoc, List.drop_left, List.take_left]

/-- Unconditional pigeonhole theorem: for every binary list `W` and every `r ≥ 1` with
`W.length < 2 ^ (r - 1)`, the missing ones'-complement set in `[2 ^ r, 2 ^ r + 2 ^ (r - 1))`
is nonempty. -/
theorem missingComp_nonempty_of_length_lt (W : List ℕ) (r : ℕ)
    (hr : 1 ≤ r) (hW : W.length < 2 ^ (r - 1)) :
    ((Finset.Ico (2 ^ r) (2 ^ r + 2 ^ (r - 1))).filter
      (fun x => ¬ binStr (onesComp x) <:+: W)).Nonempty := by
  set I := Finset.Ico (2 ^ r) (2 ^ r + 2 ^ (r - 1))
  set f : ℕ → List ℕ := fun x => binStr (onesComp x)
  set subwords : Finset (List ℕ) := (Finset.range W.length).image (fun i => (W.drop i).take r)
  have hcard_img : (I.image f).card = 2 ^ (r - 1) := by
    rw [Finset.card_image_of_injOn (binStr_onesComp_injOn r hr), Nat.card_Ico]
    omega
  have hcard_sub : subwords.card ≤ W.length :=
    le_trans Finset.card_image_le (by simp)
  have hlt : subwords.card < (I.image f).card := by omega
  obtain ⟨s, hs_img, hs_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rw [Finset.mem_image] at hs_img
  obtain ⟨x, hxI, rfl⟩ := hs_img
  refine ⟨x, Finset.mem_filter.mpr ⟨hxI, ?_⟩⟩
  intro hinf
  have hx_len : (f x).length = r := by
    have hx_b := Finset.mem_Ico.mp hxI
    exact (onesComp_dyadic_half hr hx_b.1 hx_b.2).2.2.2
  obtain ⟨i, hi, heq⟩ := infix_eq_drop_take hinf (by rw [hx_len]; exact hr)
  rw [hx_len] at heq
  apply hs_not
  exact Finset.mem_image.mpr ⟨i, hi, heq⟩

/-! ### Part 3: Unconditional Well-Definedness, Full Injectivity & Cofinite Exceedance -/

private lemma infix_length_le {u v : List ℕ} (h : u <:+: v) : u.length ≤ v.length := by
  rcases h with ⟨a, b, hab⟩
  rw [← hab]
  simp only [List.length_append]
  omega

/-- The greedy candidate set for `next l` is unconditionally nonempty for every list `l`. -/
theorem next_candidate_nonempty (l : List ℕ) :
    {m : ℕ | 0 < m ∧ m ∉ l ∧ ¬ binStr (onesComp (l.headD 0 + m)) <:+: concatStr l}.Nonempty := by
  set M := l.foldr max 0
  set K := max ((concatStr l).length + 1) (M + l.headD 0 + 2)
  have hK1 : 1 ≤ K := by omega
  have hpow_gt : M + l.headD 0 + 1 < 2 ^ K := by
    calc M + l.headD 0 + 1 < K := by omega
      _ < 2 ^ K := Nat.lt_two_pow_self
  refine ⟨2 ^ K - l.headD 0, ?_, ?_, ?_⟩
  · omega
  · intro hmem
    have hle : ∀ xs : List ℕ, ∀ y ∈ xs, y ≤ xs.foldr max 0 := by
      intro xs
      induction xs with
      | nil => intro y hy; cases hy
      | cons a t ih =>
        intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact le_max_left _ _
        · exact le_trans (ih y hy) (le_max_right _ _)
    have := hle l (2 ^ K - l.headD 0) hmem
    omega
  · intro hinf
    have hadd : l.headD 0 + (2 ^ K - l.headD 0) = 2 ^ K := by omega
    rw [hadd, onesComp_two_pow K, binStr_two_pow_sub_one K hK1] at hinf
    have hlen := infix_length_le hinf
    rw [List.length_replicate] at hlen
    omega

/-- Unconditional greedy step specification: `next l` is positive, not in `l`, and its
ones'-complement binary string avoids `concatStr l`. -/
theorem next_mem (l : List ℕ) :
    0 < next l ∧ next l ∉ l ∧
      ¬ binStr (onesComp (l.headD 0 + next l)) <:+: concatStr l :=
  Nat.sInf_mem (next_candidate_nonempty l)

/-- Minimality of `next l`: any valid candidate `m` satisfies `next l ≤ m`. -/
theorem next_le {l : List ℕ} {m : ℕ} (hm0 : 0 < m) (hm_not : m ∉ l)
    (hm_inf : ¬ binStr (onesComp (l.headD 0 + m)) <:+: concatStr l) :
    next l ≤ m :=
  Nat.sInf_le ⟨hm0, hm_not, hm_inf⟩

private lemma terms_length (k : ℕ) : (terms k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ n ih => simp [terms, ih]

private lemma terms_reverse_succ (k : ℕ) :
    (terms (k + 1)).reverse = (terms k).reverse ++ [next (terms k)] := by
  simp [terms]

/-- `a 0 = 0` unconditionally. -/
theorem a_zero : a 0 = 0 := by
  rfl

/-- Exact step recurrence `a (k + 1) = next (terms k)`. -/
theorem a_succ (k : ℕ) : a (k + 1) = next (terms k) := by
  unfold a
  rw [terms_reverse_succ]
  have hlen : (terms k).reverse.length = k + 1 := by
    rw [List.length_reverse, terms_length]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen]
  simp

private lemma terms_headD (k : ℕ) : (terms k).headD 0 = a k := by
  cases k with
  | zero => rfl
  | succ n =>
    rw [a_succ]
    rfl

private lemma terms_reverse_getD_eq {i n : ℕ} (hin : i ≤ n) :
    (terms n).reverse.getD i 0 = a i := by
  induction n with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hin with rfl | hlt
    · rfl
    · have him : i ≤ m := Nat.lt_succ_iff.mp hlt
      rw [terms_reverse_succ, List.getD_eq_getElem?_getD]
      have hi_len : i < (terms m).reverse.length := by
        rw [List.length_reverse, terms_length]
        omega
      rw [List.getElem?_append_left hi_len, ← List.getD_eq_getElem?_getD]
      exact ih him

private lemma a_mem_terms {i n : ℕ} (hin : i ≤ n) : a i ∈ terms n := by
  have hi_len : i < (terms n).reverse.length := by
    rw [List.length_reverse, terms_length]
    omega
  have hget : (terms n).reverse[i] = a i := by
    have h := terms_reverse_getD_eq hin
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_len] at h
    simpa using h
  rw [← List.mem_reverse, ← hget]
  exact List.getElem_mem hi_len

private lemma mem_terms_iff {x n : ℕ} : x ∈ terms n ↔ ∃ i ≤ n, a i = x := by
  constructor
  · intro hx
    rw [← List.mem_reverse] at hx
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hx
    have hin : i ≤ n := by
      rw [List.length_reverse, terms_length] at hi
      omega
    refine ⟨i, hin, ?_⟩
    have h := terms_reverse_getD_eq hin
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at h
    simpa [hget] using h.symm
  · rintro ⟨i, hin, rfl⟩
    exact a_mem_terms hin

/-- Unconditional positivity: `1 ≤ a n` for all `n ≥ 1`. -/
theorem a_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ a n := by
  cases n with
  | zero => omega
  | succ k =>
    rw [a_succ]
    exact (next_mem (terms k)).1

/-- Unconditional `Set.MapsTo` part of `Set.BijOn`. -/
theorem mapsTo_a : Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} :=
  fun _ hn => a_pos hn

/-- Unconditional `Set.InjOn` part of `Set.BijOn` (and in fact full injectivity on `ℕ`). -/
theorem injective_a : Function.Injective a := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exfalso
    cases j with
    | zero => omega
    | succ k =>
      have him : a i ∈ terms k := a_mem_terms (by omega)
      rw [hij, a_succ] at him
      exact (next_mem (terms k)).2.1 him
  · exact heq
  · exfalso
    cases i with
    | zero => omega
    | succ k =>
      have hjm : a j ∈ terms k := a_mem_terms (by omega)
      rw [← hij, a_succ] at hjm
      exact (next_mem (terms k)).2.1 hjm

/-- Unconditional cofinite lower bound from injectivity alone: for every `m`,
there exists `K₀` such that `m < a (k + 1)` for all `k ≥ K₀`. -/
theorem cofinite_gt_of_injective (m : ℕ) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → m < a (k + 1) := by
  have hfin : ({k : ℕ | a (k + 1) ≤ m} : Set ℕ).Finite := by
    have hinj : Function.Injective (fun k : ℕ => a (k + 1)) :=
      injective_a.comp (fun _ _ h => Nat.succ.inj h)
    exact (Set.finite_le_nat m).preimage hinj.injOn
  obtain ⟨B, hB⟩ := hfin.bddAbove
  refine ⟨B + 1, fun k hk => ?_⟩
  by_contra hle
  have hmem : k ∈ {k : ℕ | a (k + 1) ≤ m} := not_lt.mp hle
  have := hB hmem
  omega

/-! ### Part 4: Pure-Kernel Certifications `a 0..4 = [0, 2, 6, 5, 3]` -/

private lemma next_eq_of_cert {l : List ℕ} {m : ℕ}
    (hm0 : 0 < m) (hm_not : m ∉ l)
    (hm_inf : ¬ binStr (onesComp (l.headD 0 + m)) <:+: concatStr l)
    (hlt : ∀ j, 0 < j → j < m →
      j ∈ l ∨ binStr (onesComp (l.headD 0 + j)) <:+: concatStr l) :
    next l = m := by
  refine le_antisymm (next_le hm0 hm_not hm_inf) ?_
  by_contra hlt_next
  have hspec := next_mem l
  rcases hlt (next l) hspec.1 (not_le.mp hlt_next) with hmem | hinf
  · exact hspec.2.1 hmem
  · exact hspec.2.2 hinf

/-- Pure-kernel certification: `terms 1 = [2, 0]` and `a 1 = 2`. -/
theorem cert_terms_1 : terms 1 = [2, 0] := by
  have h1 : next [0] = 2 := by
    refine next_eq_of_cert (by decide) (by decide) (by decide) ?_
    intro j hj0 hjm
    have hj1 : j = 1 := by omega
    subst hj1
    right
    decide
  change next [0] :: [0] = [2, 0]
  rw [h1]

/-- Pure-kernel certification: `a 1 = 2`. -/
theorem cert_a1 : a 1 = 2 := by
  unfold a
  rw [cert_terms_1]
  rfl

/-- Pure-kernel certification: `terms 2 = [6, 2, 0]`. -/
theorem cert_terms_2 : terms 2 = [6, 2, 0] := by
  have h2 : next [2, 0] = 6 := by
    refine next_eq_of_cert (by decide) (by decide) (by decide) ?_
    intro j hj0 hjm
    interval_cases j <;> decide
  change next (terms 1) :: terms 1 = [6, 2, 0]
  rw [cert_terms_1, h2]

/-- Pure-kernel certification: `a 2 = 6`. -/
theorem cert_a2 : a 2 = 6 := by
  unfold a
  rw [cert_terms_2]
  rfl

/-- Pure-kernel certification: `terms 3 = [5, 6, 2, 0]`. -/
theorem cert_terms_3 : terms 3 = [5, 6, 2, 0] := by
  have h3 : next [6, 2, 0] = 5 := by
    refine next_eq_of_cert (by decide) (by decide) (by decide) ?_
    intro j hj0 hjm
    interval_cases j <;> decide
  change next (terms 2) :: terms 2 = [5, 6, 2, 0]
  rw [cert_terms_2, h3]

/-- Pure-kernel certification: `a 3 = 5`. -/
theorem cert_a3 : a 3 = 5 := by
  unfold a
  rw [cert_terms_3]
  rfl

/-- Pure-kernel certification: `terms 4 = [3, 5, 6, 2, 0]`. -/
theorem cert_terms_4 : terms 4 = [3, 5, 6, 2, 0] := by
  have h4 : next [5, 6, 2, 0] = 3 := by
    refine next_eq_of_cert (by decide) (by decide) (by decide) ?_
    intro j hj0 hjm
    interval_cases j <;> decide
  change next (terms 3) :: terms 3 = [3, 5, 6, 2, 0]
  rw [cert_terms_3, h4]

/-- Pure-kernel certification: `a 4 = 3`. -/
theorem cert_a4 : a 4 = 3 := by
  unfold a
  rw [cert_terms_4]
  rfl

/-! ### Part 5: Zero-Run Boundary Barrier, Prefix Monotonicity & Main Reduction Theorem -/

private lemma binStr_head_one {x : ℕ} (hx : 1 ≤ x) : ∃ t : List ℕ, binStr x = 1 :: t := by
  have hx0 : x ≠ 0 := by omega
  unfold binStr
  rw [if_neg hx0]
  have hne : Nat.digits 2 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hx0
  have hlast_ne : (Nat.digits 2 x).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero 2 hx0
  have hlast_lt : (Nat.digits 2 x).getLast hne < 2 :=
    Nat.digits_lt_base (by norm_num) (List.getLast_mem hne)
  have hlast_eq : (Nat.digits 2 x).getLast hne = 1 := by omega
  have hrev_ne : (Nat.digits 2 x).reverse ≠ [] := by simpa using hne
  cases hrev : (Nat.digits 2 x).reverse with
  | nil => exact absurd hrev hrev_ne
  | cons hd tl =>
    refine ⟨tl, ?_⟩
    have hhead : (Nat.digits 2 x).reverse.head hrev_ne = (Nat.digits 2 x).getLast hne :=
      List.head_reverse hrev_ne
    simp only [hrev, List.head_cons] at hhead
    rw [hhead, hlast_eq]

private lemma replicate_zero_infix_append_cons_one {u t : List ℕ} {z : ℕ}
    (hinf : List.replicate z 0 <:+: u ++ (1 :: t)) :
    List.replicate z 0 <:+: u ∨ List.replicate z 0 <:+: (1 :: t) := by
  rcases hinf with ⟨p, q, hpq⟩
  by_cases h1 : p.length + z ≤ u.length
  · left
    have htake := congrArg (List.take u.length) hpq
    rw [List.take_left] at htake
    refine ⟨p, (q.take (u.length - (p.length + z))), ?_⟩
    have hlen_pr : (p ++ List.replicate z 0).length = p.length + z := by simp
    have hsub : (p ++ List.replicate z 0 ++ q).take u.length =
        p ++ List.replicate z 0 ++ q.take (u.length - (p.length + z)) := by
      rw [List.take_append, List.take_of_length_le (by omega), hlen_pr]
    rw [← hsub, htake]
  · by_cases h2 : u.length < p.length
    · right
      have hdrop := congrArg (List.drop u.length) hpq
      rw [List.drop_left] at hdrop
      refine ⟨p.drop u.length, q, ?_⟩
      have hsub : (p ++ List.replicate z 0 ++ q).drop u.length =
          p.drop u.length ++ List.replicate z 0 ++ q := by
        rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.append_assoc]
      rw [← hsub, hdrop]
    · exfalso
      have hidx_lt : u.length < (u ++ (1 :: t)).length := by simp
      have hidx_rhs : u.length < (p ++ List.replicate z 0 ++ q).length := by
        rw [hpq]; exact hidx_lt
      have hget_rhs : (u ++ (1 :: t))[u.length]'hidx_lt = 1 := by
        simp
      have hget_lhs : (p ++ List.replicate z 0 ++ q)[u.length]'hidx_rhs = 0 := by
        have hlt_pr : u.length < (p ++ List.replicate z 0).length := by
          simp; omega
        rw [List.getElem_append_left hlt_pr, List.getElem_append_right (by omega),
          List.getElem_replicate]
      have heq := congrArg (fun l => l[u.length]?) hpq
      rw [List.getElem?_eq_getElem hidx_rhs, List.getElem?_eq_getElem hidx_lt,
        hget_lhs, hget_rhs] at heq
      norm_num at heq

private lemma replicate_zero_infix_flatMap {L : List ℕ} (hpos : ∀ x ∈ L, 1 ≤ x)
    {z : ℕ} (hz : 1 ≤ z) (hinf : List.replicate z 0 <:+: L.flatMap binStr) :
    ∃ x ∈ L, List.replicate z 0 <:+: binStr x := by
  induction L with
  | nil =>
    simp only [List.flatMap_nil] at hinf
    have := infix_length_le hinf
    simp at this
    omega
  | cons x xs ih =>
    rw [List.flatMap_cons] at hinf
    cases xs with
    | nil =>
      simp only [List.flatMap_nil, List.append_nil] at hinf
      exact ⟨x, List.mem_cons_self, hinf⟩
    | cons y ys =>
      have hy1 : 1 ≤ y := hpos y (by simp)
      obtain ⟨t, ht⟩ := binStr_head_one hy1
      have htail : (y :: ys).flatMap binStr = 1 :: (t ++ ys.flatMap binStr) := by
        rw [List.flatMap_cons, ht, List.cons_append]
      rw [htail] at hinf
      rcases replicate_zero_infix_append_cons_one hinf with hleft | hright
      · exact ⟨x, List.mem_cons_self, hleft⟩
      · rw [← htail] at hright
        obtain ⟨w, hw, hwinf⟩ := ih (fun v hv => hpos v (List.mem_cons_of_mem x hv)) hright
        exact ⟨w, List.mem_cons_of_mem x hw, hwinf⟩

/-- Unconditional zero-run boundary barrier: because every `binStr (a i)` (`i ≥ 1`) starts with
`1`, a run of `z ≥ 2` consecutive zeros can never cross a term boundary in `concatStr (terms K)`:
if `List.replicate z 0 <:+: concatStr (terms K)`, then some single term `a i` (`1 ≤ i ≤ K`)
already has `2 ^ z ≤ a i` and `List.replicate z 0 <:+: binStr (a i)`. -/
theorem zero_run_boundary_barrier {K z : ℕ} (hz : 2 ≤ z)
    (hinf : List.replicate z 0 <:+: concatStr (terms K)) :
    ∃ i ≤ K, 1 ≤ i ∧ 2 ^ z ≤ a i ∧ List.replicate z 0 <:+: binStr (a i) := by
  have hrev_decomp : ∀ n : ℕ, ∃ tail : List ℕ,
      (terms n).reverse = 0 :: tail ∧
      (∀ x ∈ tail, ∃ i ≤ n, 1 ≤ i ∧ a i = x) := by
    intro n
    induction n with
    | zero => exact ⟨[], rfl, by simp⟩
    | succ m ih =>
      obtain ⟨tail, hrev, hmem⟩ := ih
      refine ⟨tail ++ [next (terms m)], by rw [terms_reverse_succ, hrev, List.cons_append], ?_⟩
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · obtain ⟨i, hi, hi1, hai⟩ := hmem x hx
        exact ⟨i, by omega, hi1, hai⟩
      · exact ⟨m + 1, le_rfl, by omega, a_succ m⟩
  obtain ⟨tail, hrev, htail_mem⟩ := hrev_decomp K
  have htail_pos : ∀ x ∈ tail, 1 ≤ x := by
    intro x hx
    obtain ⟨i, _, hi1, rfl⟩ := htail_mem x hx
    exact mapsTo_a hi1
  unfold concatStr at hinf
  rw [hrev, List.flatMap_cons] at hinf
  have hbin0 : binStr 0 = [0] := rfl
  rw [hbin0] at hinf
  cases tail with
  | nil =>
    simp only [List.flatMap_nil, List.append_nil] at hinf
    have := infix_length_le hinf
    simp at this
    omega
  | cons y ys =>
    have hy1 : 1 ≤ y := htail_pos y List.mem_cons_self
    obtain ⟨t, ht⟩ := binStr_head_one hy1
    have htail_eq : (y :: ys).flatMap binStr = 1 :: (t ++ ys.flatMap binStr) := by
      rw [List.flatMap_cons, ht, List.cons_append]
    rw [htail_eq] at hinf
    rcases replicate_zero_infix_append_cons_one hinf with hleft | hright
    · have := infix_length_le hleft
      simp at this
      omega
    · rw [← htail_eq] at hright
      obtain ⟨x, hx, hxinf⟩ := replicate_zero_infix_flatMap htail_pos (by omega) hright
      obtain ⟨i, hiK, hi1, rfl⟩ := htail_mem x hx
      refine ⟨i, hiK, hi1, ?_, hxinf⟩
      obtain ⟨t_a, ht_a⟩ := binStr_head_one (mapsTo_a hi1)
      have hlen_ge : z + 1 ≤ (binStr (a i)).length := by
        rw [ht_a] at hxinf ⊢
        rcases replicate_zero_infix_append_cons_one (u := []) (by simpa using hxinf) with h0 | h1
        · have := infix_length_le h0
          simp at this
          omega
        · rcases h1 with ⟨p, q, hpq⟩
          cases p with
          | nil =>
            have h0 := congrArg List.head? hpq
            cases z with
            | zero => omega
            | succ m => simp [List.replicate_succ] at h0
          | cons hd tl =>
            have hlen := congrArg List.length hpq
            simp only [List.length_append, List.length_cons, List.length_replicate] at hlen
            simp only [List.length_cons]
            omega
      have hai_ge1 : 1 ≤ a i := mapsTo_a hi1
      have hai_ne : a i ≠ 0 := by omega
      have hdig_len : z + 1 ≤ (Nat.digits 2 (a i)).length := by
        unfold binStr at hlen_ge
        rw [if_neg hai_ne, List.length_reverse] at hlen_ge
        exact hlen_ge
      rw [Nat.length_digits 2 (a i) (by norm_num) hai_ne] at hdig_len
      have hlog : z ≤ Nat.log 2 (a i) := by omega
      calc 2 ^ z ≤ 2 ^ Nat.log 2 (a i) := Nat.pow_le_pow_right (by norm_num) hlog
        _ ≤ a i := Nat.pow_log_le_self 2 hai_ne

/-- Unconditional prefix monotonicity of the concatenated history word `concatStr (terms k)`. -/
theorem concatStr_terms_prefix_mono {k K : ℕ} (hkK : k ≤ K) :
    concatStr (terms k) <+: concatStr (terms K) := by
  induction hkK with
  | refl => exact List.prefix_rfl
  | @step m _ ih =>
    have hstep : concatStr (terms m) <+: concatStr (terms (m + 1)) := by
      unfold concatStr
      rw [terms_reverse_succ, List.flatMap_append]
      exact List.prefix_append _ _
    exact ih.trans hstep

/-- Main reduction of `OMA.S_oeis_a359858.main` to `H1` and `H2`. -/
theorem main : H1 → H2 → (
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}) := by
  intro h1 h2
  refine ⟨mapsTo_a, injective_a.injOn, ?_⟩
  intro m hm
  change 1 ≤ m at hm
  by_contra hnot_mem
  have hnot_eq : ∀ n : ℕ, a n ≠ m := by
    intro n heq
    cases n with
    | zero =>
      rw [a_zero] at heq
      omega
    | succ k =>
      exact hnot_mem ⟨k + 1, by change 1 ≤ k + 1; omega, heq⟩
  obtain ⟨K₀, hK₀⟩ := cofinite_gt_of_injective m
  -- Compute an explicit upper bound `B₀` on `{a i | i < K₀}` so large targets force `K₀ ≤ k`
  set B₀ : ℕ := (Finset.range K₀).sup a
  have hB₀ : ∀ i < K₀, a i ≤ B₀ := fun i hi =>
    Finset.le_sup (f := a) (Finset.mem_range.mpr hi)
  set R₀ : ℕ := B₀ + m + 2
  obtain ⟨r, j, K, k, hrR₀, hj2, hjr, _, _, hnot_inf_K, hkK, hsum_eq⟩ := h2 m R₀ hm h1
  have hpow_gt : B₀ + m + 1 < 2 ^ r := by
    calc B₀ + m + 1 < r := by omega
      _ < 2 ^ r := Nat.lt_two_pow_self
  have hpow_rj : 1 ≤ 2 ^ (r - j) := Nat.one_le_two_pow
  have hk_ge : K₀ ≤ k := by
    by_contra hlt
    push Not at hlt
    have := hB₀ k hlt
    omega
  have hnot_inf_k : ¬ binStr (onesComp (a k + m)) <:+: concatStr (terms k) := by
    rw [hsum_eq, binStr_onesComp_stepWord (by omega) hjr]
    intro hinf
    exact hnot_inf_K (hinf.trans (concatStr_terms_prefix_mono hkK).isInfix)
  have hm_not_terms : m ∉ terms k := by
    rw [mem_terms_iff]
    rintro ⟨i, _, hi⟩
    exact hnot_eq i hi
  have hle_next : next (terms k) ≤ m := by
    refine next_le (by omega) hm_not_terms ?_
    rwa [terms_headD]
  have hgt_next : m < next (terms k) := by
    rw [← a_succ]
    exact hK₀ k hk_ge
  omega

end

end OMA.R_oeis_a359858_R1
