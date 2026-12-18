import Mathlib

-- Standalone mirror of Batch-19 reduction `oeis-a357432.R1` (self-contained).

/-!
# OEIS A357432: sum of all terms appears in the concatenation of the previous terms

Source: https://oeis.org/A357432
Credit: Sudharsan Rajendiran

A357432: `a(1) = 1`; `a(2) = 2`; for `n > 2`, `a(n)` is the smallest positive number not occurring
earlier such that `a(n)` plus the sum of all previous terms appears in the string concatenation of
`a(1)..a(n-1)` (in decimal). The OEIS entry states the conjecture that the sequence is a permutation
of the positive integers; we state it as `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.

Conventions: `terms k` is the list `[a(k+2), ..., a(2), a(1)]` (newest first); `terms 0 = [2, 1]`.
The concatenation of `a(1)..a(n-1)` is the list of their decimal digits, most significant first, in
order of the terms; the number `x` appears in it when its decimal digit list (most significant
first, no leading zeros) is a contiguous sublist (`List.IsInfix`). `next l` is the least `m ≥ 1`,
not in `l`, with that property for `x = (sum of l) + m`, taken as `sInf` of the set of such `m`
(the conjecture includes that this set is always nonempty).
`a n = (terms n).reverse.getD (n - 1) 0` for `n ≥ 1` (offset 1).
-/

namespace OMA.S_oeis_a357432

/-- Decimal digits of `x`, most significant first. -/
def decStr (x : ℕ) : List ℕ := (Nat.digits 10 x).reverse

/-- The string concatenation of the terms `l` (given newest first), as a digit list. -/
def concatStr (l : List ℕ) : List ℕ := l.reverse.flatMap decStr

/-- The next term after the terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ decStr (l.sum + m) <:+: concatStr l}

/-- `terms k = [a(k+2), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A357432(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

end OMA.S_oeis_a357432

/-!
# First Reduction of `oeis-a357432` (OEIS A357432: Decimal Concatenation Permutation Conjecture)

OEIS A357432 starts with `a(1) = 1`, `a(2) = 2`, and thereafter `a(n)` is the smallest unused
positive integer `m` such that the base-10 digit string of `a(1) + ... + a(n - 1) + m` occurs as
a contiguous substring (`List.IsInfix`) of the decimal concatenation of `a(1), ..., a(n - 1)`.
OEIS A357432 conjectures that `a` is a bijection on `{n : ℕ | 1 ≤ n}`.

## Unconditional Structural Core Proved Here

1. **Base-10 Word & Concatenation Algebra**: proves `decStr` is injective on `ℕ`, `decStr x ≠ []`
   for `x > 0`, `concatStr (x :: l) = concatStr l ++ decStr x`, and strict prefix monotonicity of
   substring containment (`k₁ ≤ k₂ → w <:+: concatStr (terms k₁) → w <:+: concatStr (terms k₂)`).
2. **Exact Prefix & Indexing Equivalence**: proves `(terms k).length = k + 2`,
   `(terms k₁).reverse <+: (terms k₂).reverse` for `k₁ ≤ k₂`, `a 1 = 1`, `a 2 = 2`,
   `a (k + 3) = next (terms k)`, and `x ∈ terms k ↔ ∃ j, 1 ≤ j ∧ j ≤ k + 2 ∧ a j = x`.
3. **Pure-Kernel Prefix Certification**: certifies `terms 1 = [9, 2, 1]`,
   `terms 2 = [17, 9, 2, 1]`, and `terms 3 = [62, 17, 9, 2, 1]`, proving unconditionally
   `a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 9 ∧ a 4 = 17 ∧ a 5 = 62`.
4. **Injectivity & Pigeonhole Surjectivity Bridge**: proves under `H1` that `(terms k).sum` is
   strictly increasing, `a` maps `{n | 1 ≤ n}` injectively into `{m | 1 ≤ m}`, and for every
   `m ≥ 3` the set `{k | next (terms k) < m}` is finite; combines `H1` with `H2` via an explicit
   membership case split to establish `Set.SurjOn a {n | 1 ≤ n} {m | 1 ≤ m}`.

## Reduction Hypotheses (Zero Implication, Pairwise Independent)

- `H1`: Greedy infinite extendability (`∀ k : ℕ, ∃ m : ℕ, 0 < m ∧ m ∉ terms k ∧
  decStr ((terms k).sum + m) <:+: concatStr (terms k)`). Guarantees well-definedness and
  injectivity without implying surjectivity.
- `H2`: Infinite decimal-substring admissibility recurrence (`∀ m : ℕ, 3 ≤ m →
  Set.Infinite {k : ℕ | decStr ((terms k).sum + m) <:+: concatStr (terms k)}`, supported by the
  divergent Borel-Cantelli rate `∑ 2 log_10(k) / k ~ (log N)^2`). Does not imply `H1` or
  injectivity (a stalled prefix appending `0` keeps `(terms k).sum` fixed while `a` fails
  injectivity).
-/

namespace OMA.R_oeis_a357432_R1

open OMA.S_oeis_a357432

/-- Greedy infinite extendability: at every step `k`, an unused positive integer `m` makes
`decStr ((terms k).sum + m)` appear as a contiguous substring of `concatStr (terms k)`. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ m : ℕ, 0 < m ∧ m ∉ terms k ∧
    decStr ((terms k).sum + m) <:+: concatStr (terms k)

/-- Infinite decimal-substring admissibility recurrence for every target `m ≥ 3`. -/
def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m →
    Set.Infinite {k : ℕ | decStr ((terms k).sum + m) <:+: concatStr (terms k)}

section

/-- `decStr` is injective on `ℕ`. -/
theorem decStr_injective : Function.Injective decStr := by
  intro x y hxy
  unfold decStr at hxy
  have hdig : Nat.digits 10 x = Nat.digits 10 y := List.reverse_injective hxy
  have hx := Nat.ofDigits_digits 10 x
  have hy := Nat.ofDigits_digits 10 y
  rw [hdig] at hx
  exact hx.symm.trans hy

/-- Every positive integer has a nonempty decimal digit string. -/
theorem decStr_ne_nil {x : ℕ} (hx : 0 < x) : decStr x ≠ [] := by
  unfold decStr
  intro h
  have hdig : Nat.digits 10 x = [] := List.reverse_eq_nil_iff.mp h
  have hx0 : x = 0 := by
    have := Nat.ofDigits_digits 10 x
    rw [hdig] at this
    simpa using this.symm
  omega

/-- Prepending a new term appends its decimal string to `concatStr`. -/
theorem concatStr_cons (x : ℕ) (l : List ℕ) :
    concatStr (x :: l) = concatStr l ++ decStr x := by
  simp [concatStr]

/-- Substring containment in `concatStr (terms k)` is monotone in `k`. -/
theorem infix_concatStr_mono {w : List ℕ} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (h : w <:+: concatStr (terms k₁)) : w <:+: concatStr (terms k₂) := by
  induction hle with
  | refl => exact h
  | @step m _ ih =>
    rw [terms, concatStr_cons]
    exact ih.trans (List.prefix_append ..).isInfix

/-- Length invariant: `(terms k).length = k + 2`. -/
theorem terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

/-- Prefix monotonicity of `(terms k).reverse`. -/
theorem terms_reverse_prefix {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    (terms k₁).reverse <+: (terms k₂).reverse := by
  induction hle with
  | refl => exact List.prefix_refl _
  | @step m _ ih =>
    rw [terms, List.reverse_cons]
    exact ih.trans (List.prefix_append _ _)

private lemma getD_of_prefix {l₁ l₂ : List ℕ} (hp : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₂.getD i 0 = l₁.getD i 0 := by
  rcases hp with ⟨t, rfl⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Exact indexing stability: for `i < k + 2` and `k ≤ m`, `(terms m).reverse.getD i 0` equals
`(terms k).reverse.getD i 0`. -/
theorem terms_reverse_getD_of_le {k m i : ℕ} (hkm : k ≤ m) (hi : i < k + 2) :
    (terms m).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  have hlen : i < (terms k).reverse.length := by rw [List.length_reverse, terms_length]; exact hi
  exact getD_of_prefix (terms_reverse_prefix hkm) hlen

/-- Unconditional base values `a 1 = 1` and `a 2 = 2`. -/
theorem a_one_two : a 1 = 1 ∧ a 2 = 2 := by
  constructor
  · unfold a
    have h01 : (0 : ℕ) ≤ 1 := Nat.zero_le 1
    rw [terms_reverse_getD_of_le h01 (by omega)]
    rfl
  · unfold a
    have h02 : (0 : ℕ) ≤ 2 := Nat.zero_le 2
    rw [terms_reverse_getD_of_le h02 (by omega)]
    rfl

/-- Exact step formula: `a (k + 3) = next (terms k)` for every `k : ℕ`. -/
theorem a_add_three (k : ℕ) : a (k + 3) = next (terms k) := by
  unfold a
  have hle : k + 1 ≤ k + 3 := by omega
  have hi : k + 3 - 1 < (k + 1) + 2 := by omega
  rw [terms_reverse_getD_of_le hle hi]
  have hlen : (terms k).reverse.length = k + 2 := by rw [List.length_reverse, terms_length]
  rw [terms, List.reverse_cons]
  have hidx : k + 3 - 1 = (terms k).reverse.length := by omega
  rw [hidx]
  simp [List.getD_eq_getElem?_getD]

/-- Exact membership characterization: `x ∈ terms k ↔ ∃ j, 1 ≤ j ∧ j ≤ k + 2 ∧ a j = x`. -/
theorem mem_terms_iff (k x : ℕ) :
    x ∈ terms k ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k + 2 ∧ a j = x := by
  induction k with
  | zero =>
    constructor
    · intro hx
      have hcases : x = 2 ∨ x = 1 := by simpa [terms] using hx
      rcases hcases with rfl | rfl
      · exact ⟨2, by omega, by omega, a_one_two.2⟩
      · exact ⟨1, by omega, by omega, a_one_two.1⟩
    · rintro ⟨j, hj1, hj2, rfl⟩
      have hcases : j = 1 ∨ j = 2 := by omega
      rcases hcases with rfl | rfl
      · rw [a_one_two.1]; simp [terms]
      · rw [a_one_two.2]; simp [terms]
  | succ k ih =>
    rw [terms, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨j, hj1, hj2, rfl⟩)
      · exact ⟨k + 3, by omega, by omega, a_add_three k⟩
      · exact ⟨j, hj1, by omega, rfl⟩
    · rintro ⟨j, hj1, hj2, rfl⟩
      by_cases htop : j = k + 3
      · subst htop; exact Or.inl (a_add_three k)
      · exact Or.inr ⟨j, hj1, by omega, rfl⟩

private lemma next_eq_of_cert (l : List ℕ) (c : ℕ)
    (hc : 0 < c ∧ c ∉ l ∧ decStr (l.sum + c) <:+: concatStr l)
    (hmin : ∀ m ∈ Finset.range c, ¬ (0 < m ∧ m ∉ l ∧ decStr (l.sum + m) <:+: concatStr l)) :
    next l = c := by
  unfold next
  refine le_antisymm (Nat.sInf_le hc) (le_csInf ⟨c, hc⟩ ?_)
  intro m hm
  by_contra hlt
  exact hmin m (Finset.mem_range.mpr (by omega)) hm

/-- Pure-kernel certification of the first five terms `a 1..5 = [1, 2, 9, 17, 62]`. -/
theorem first_five_terms :
    terms 1 = [9, 2, 1] ∧ terms 2 = [17, 9, 2, 1] ∧ terms 3 = [62, 17, 9, 2, 1] ∧
      a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 9 ∧ a 4 = 17 ∧ a 5 = 62 := by
  have ht0 : terms 0 = [2, 1] := rfl
  have hn0 : next [2, 1] = 9 :=
    next_eq_of_cert [2, 1] 9 (by decide) (by decide)
  have ht1 : terms 1 = [9, 2, 1] := by rw [terms, ht0, hn0]
  have hn1 : next [9, 2, 1] = 17 :=
    next_eq_of_cert [9, 2, 1] 17 (by decide) (by decide)
  have ht2 : terms 2 = [17, 9, 2, 1] := by rw [terms, ht1, hn1]
  have hn2 : next [17, 9, 2, 1] = 62 :=
    next_eq_of_cert [17, 9, 2, 1] 62 (by decide) (by decide)
  have ht3 : terms 3 = [62, 17, 9, 2, 1] := by rw [terms, ht2, hn2]
  refine ⟨ht1, ht2, ht3, a_one_two.1, a_one_two.2, ?_, ?_, ?_⟩
  · simpa [a_add_three 0, ht0] using hn0
  · simpa [a_add_three 1, ht1] using hn1
  · simpa [a_add_three 2, ht2] using hn2

/-- Under `H1`, `next (terms k)` satisfies positivity, novelty, and substring containment. -/
theorem next_spec_of_H1 (h1 : H1) (k : ℕ) :
    0 < next (terms k) ∧ next (terms k) ∉ terms k ∧
      decStr ((terms k).sum + next (terms k)) <:+: concatStr (terms k) :=
  Nat.sInf_mem (h1 k)

/-- Under `H1`, the prefix sums `(terms k).sum` are strictly increasing. -/
theorem terms_sum_strictMono_of_H1 (h1 : H1) : StrictMono (fun k => (terms k).sum) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have hpos : 0 < next (terms k) := (next_spec_of_H1 h1 k).1
  rw [terms, List.sum_cons]
  omega

/-- Under `H1`, `a` maps `{n | 1 ≤ n}` into `{m | 1 ≤ m}` and is injective on `{n | 1 ≤ n}`. -/
theorem mapsTo_and_injOn_of_H1 (h1 : H1) :
    Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧ Set.InjOn a {n : ℕ | 1 ≤ n} := by
  constructor
  · intro n hn
    have hn1 : 1 ≤ n := hn
    by_cases h1n : n = 1
    · subst h1n; simp [a_one_two.1]
    · by_cases h2n : n = 2
      · subst h2n; simp [a_one_two.2]
      · have h3 : 3 ≤ n := by omega
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h3
        rw [a_add_three k]
        exact (next_spec_of_H1 h1 k).1
  · intro i hi j hj hij
    have hi1 : 1 ≤ i := hi
    have hj1 : 1 ≤ j := hj
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this hj hi hij.symm hj1 hi1 (Ne.symm hne) (by omega)
    by_cases hj2 : j = 2
    · have hi_eq : i = 1 := by omega
      subst hi_eq; subst hj2
      rw [a_one_two.1, a_one_two.2] at hij
      omega
    · have hj3 : 3 ≤ j := by omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj3
      have hnot : next (terms k) ∉ terms k := (next_spec_of_H1 h1 k).2.1
      have hmem : a i ∈ terms k := (mem_terms_iff k (a i)).mpr ⟨i, hi1, by omega, rfl⟩
      rw [hij, a_add_three k] at hmem
      exact hnot hmem

/-- Under `H1`, for every `m`, only finitely many indices `k` satisfy `next (terms k) < m`. -/
theorem finite_next_lt_of_H1 (h1 : H1) (m : ℕ) :
    {k : ℕ | next (terms k) < m}.Finite := by
  have hinj := (mapsTo_and_injOn_of_H1 h1).2
  have hinj_next : Function.Injective (fun k => next (terms k)) := by
    intro k₁ k₂ hEq
    dsimp only at hEq
    have ha : a (k₁ + 3) = a (k₂ + 3) := by rw [a_add_three, a_add_three, hEq]
    have h3 := hinj (by simp : 1 ≤ k₁ + 3) (by simp : 1 ≤ k₂ + 3) ha
    omega
  have hpre : ((fun k => next (terms k)) ⁻¹' (Finset.range m : Set ℕ)).Finite :=
    (Finset.finite_toSet (Finset.range m)).preimage hinj_next.injOn
  simpa [Set.preimage, Finset.mem_range] using hpre

end

/-- Main reduction theorem for `oeis-a357432`: greedy infinite extendability (`H1`) and infinite
decimal-substring admissibility recurrence (`H2`) jointly imply `a` is a bijection on `ℕ_{≥ 1}`. -/
theorem main : H1 → H2 → (
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}) := by
  intro h1 h2
  obtain ⟨hmaps, hinj⟩ := mapsTo_and_injOn_of_H1 h1
  refine ⟨hmaps, hinj, ?_⟩
  intro m hm
  have hm1_le : 1 ≤ m := hm
  by_cases hm1 : m = 1
  · subst hm1; exact ⟨1, by simp, a_one_two.1⟩
  · by_cases hm2 : m = 2
    · subst hm2; exact ⟨2, by simp, a_one_two.2⟩
    · have hm3 : 3 ≤ m := by omega
      by_cases happ : ∃ k : ℕ, m ∈ terms k
      · rcases happ with ⟨k, hk⟩
        obtain ⟨j, hj1, _, hj_eq⟩ := (mem_terms_iff k m).mp hk
        exact ⟨j, hj1, hj_eq⟩
      · exfalso
        push Not at happ
        have hinf : Set.Infinite {k : ℕ | decStr ((terms k).sum + m) <:+: concatStr (terms k)} :=
          h2 m hm3
        have hfin : {k : ℕ | next (terms k) < m}.Finite := finite_next_lt_of_H1 h1 m
        obtain ⟨k, hk_adm, hk_not_lt⟩ := (hinf.sdiff hfin).nonempty
        have hmem_adm : 0 < m ∧ m ∉ terms k ∧
            decStr ((terms k).sum + m) <:+: concatStr (terms k) :=
          ⟨by omega, happ k, hk_adm⟩
        have hle : next (terms k) ≤ m := Nat.sInf_le hmem_adm
        have hge : m ≤ next (terms k) := by
          simp only [Set.mem_ofPred_eq] at hk_not_lt
          omega
        have heq : next (terms k) = m := le_antisymm hle hge
        have hm_in : m ∈ terms (k + 1) := by
          rw [terms, heq]
          exact List.mem_cons_self ..
        exact happ (k + 1) hm_in

end OMA.R_oeis_a357432_R1
