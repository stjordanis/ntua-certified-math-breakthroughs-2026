import Mathlib

-- Standalone mirror of Batch-7 reduction `oeis-a394416.R1` (self-contained).

/-!
# OEIS A394416: greatest smaller unused term sharing a factor, with new rad of adjacent products

Source: https://oeis.org/A394416
Credit: Sudharsan Rajendiran

A394416: `a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` is the greatest unused number `< a(n-1)`
such that it shares a factor with `a(n-1)` while `rad(a(n) a(n-1))` has not previously occurred as
the rad value of the product of adjacent terms, where `rad(k) = A007947(k)`. If no such number
exists then `a(n)` is the smallest number `> a(n-1)` satisfying the same criteria. The sequence is
conjectured to be a permutation of the positive numbers (Scott R. Shannon, Mar 2026); this is
what we state. (The fixed points found in the first `10^6` terms are an observation only.)

Conventions: `rad k = ∏ p ∈ k.primeFactors, p`. `terms k = [a(k+2), ..., a(1)]` (newest first).
The rad values that have occurred are those of all adjacent products among the terms so far,
`adjRads l` (this includes `rad(a(1) a(2)) = 2`, which is what makes `a(3) = 6` in the data).
`next l` is the `sSup` of the admissible numbers below the head `h` of `l` if there is one, and
otherwise the `sInf` of the admissible numbers above `h` (such a number always exists, e.g. `h q`
for a large prime `q`). The permutation claim is `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`
(offset 1; `a 0` is a junk value).
-/

namespace OMA.S_oeis_a394416

/-- The squarefree kernel A007947. -/
def rad (k : ℕ) : ℕ := ∏ p ∈ k.primeFactors, p

/-- The rad values of the products of adjacent entries of `l`. -/
def adjRads (l : List ℕ) : List ℕ := (l.zip l.tail).map fun x => rad (x.1 * x.2)

/-- `m` is admissible after the terms `l` (newest first, head `h`): positive, unused, sharing a
factor with `h`, and `rad(m h)` not among the previous adjacent rad values. -/
def Admissible (l : List ℕ) (m : ℕ) : Prop :=
  0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.headD 0) ∧ rad (m * l.headD 0) ∉ adjRads l

open Classical in
/-- The next term after the terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  if ∃ m, m < l.headD 0 ∧ Admissible l m then sSup {m | m < l.headD 0 ∧ Admissible l m}
  else sInf {m | l.headD 0 < m ∧ Admissible l m}

/-- `terms k = [a(k+2), ..., a(2), a(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A394416(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

end OMA.S_oeis_a394416

/-!
# Reduction 1 of `oeis-a394416` (Greedy Adjacent-Radical Permutation Conjecture)

OEIS A394416 (Scott R. Shannon, 2026) begins `a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` is
the greatest unused positive integer `< a(n - 1)` sharing a factor with `a(n - 1)` such that
`rad(a(n) * a(n - 1))` has not previously occurred as an adjacent-product radical, or else the
smallest unused integer `> a(n - 1)` satisfying the same criteria. The sequence is conjectured
to be a bijection on `{n : ℕ | 1 ≤ n}`.

We prove unconditionally in `main`:
1. Complete arithmetic of the squarefree kernel `rad`: positivity `0 < rad k` and the exact
   new-prime multiplication law `rad (h * q * h) = q * rad h` whenever `0 < h`, `q.Prime`,
   and `¬ q ∣ h`.
2. Unconditional Admissible-Successor Existence Theorem: for any history list `l` with
   `1 < l.headD 0`, Euclid's theorem yields a prime `q` strictly exceeding every entry of `l`,
   every entry of `adjRads l`, and `l.headD 0`, for which `m = l.headD 0 * q` satisfies
   `l.headD 0 < m` and `Admissible l m`.
3. Full well-definedness of `next` across BOTH branches: `Admissible l (next l)` and
   `1 < next l` hold whenever `1 < l.headD 0` (using `Nat.sSup_mem` on the bounded finite
   downward set and `Nat.sInf_mem` on the nonempty upward set).
4. Complete inductive structural invariant for `terms k`: length `k + 2`, `1 < (terms k).headD 0`,
   `(terms k).Nodup`, `(adjRads (terms k)).Nodup`, positivity of all entries, and reverse-prefix
   stabilization.
5. Full unconditional proofs of TWO of the three `Set.BijOn` obligations:
   - `Set.MapsTo a {n | 1 ≤ n} {m | 1 ≤ m}`,
   - `Set.InjOn a {n | 1 ≤ n}`,
   together with certified evaluation of the first five terms `a 1 = 1`, `a 2 = 2`, `a 3 = 6`,
   `a 4 = 10` (upward `sInf` steps), and `a 5 = 8` (first downward `sSup` step).

This reduces `OMA.S_oeis_a394416.main` cleanly to two disjoint surjectivity hypotheses:
- `H1`: every prime `p` appears in the sequence `a`,
- `H2`: every composite integer `m ≥ 2` appears in the sequence `a`.
-/

namespace OMA.R_oeis_a394416_R1

open OMA.S_oeis_a394416
open scoped BigOperators

/-- Every prime integer occurs as a term of A394416. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ n : ℕ, 1 ≤ n ∧ a n = p

/-- Every composite integer `m ≥ 2` occurs as a term of A394416. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ¬ m.Prime → ∃ n : ℕ, 1 ≤ n ∧ a n = m

section

private def listMax : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (listMax xs)

private lemma le_listMax {x : ℕ} {l : List ℕ} (hx : x ∈ l) : x ≤ listMax l := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

private lemma rad_pos (k : ℕ) : 0 < rad k := by
  unfold rad
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma primeFactors_mul_prime_mul_self {h q : ℕ} (hh : 0 < h) (hq : q.Prime) :
    (h * q * h).primeFactors = insert q h.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_insert, ne_eq]
  have hne : h * q * h ≠ 0 := mul_ne_zero (mul_ne_zero hh.ne' hq.ne_zero) hh.ne'
  have hhne : h ≠ 0 := hh.ne'
  constructor
  · rintro ⟨hp, hdvd, _⟩
    have hd1 : p ∣ h * q ∨ p ∣ h := hp.dvd_mul.mp hdvd
    rcases hd1 with hhq | hh'
    · rcases hp.dvd_mul.mp hhq with hh'' | hq'
      · exact Or.inr ⟨hp, hh'', hhne⟩
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq).mp hq')
    · exact Or.inr ⟨hp, hh', hhne⟩
  · rintro (hpq | ⟨hp, hdvd, _⟩)
    · subst hpq
      refine ⟨hq, ?_, hne⟩
      exact dvd_mul_of_dvd_left (dvd_mul_left p h) h
    · refine ⟨hp, ?_, hne⟩
      exact dvd_mul_of_dvd_right hdvd (h * q)

private lemma rad_mul_prime_mul_self {h q : ℕ} (hh : 0 < h) (hq : q.Prime) (hndvd : ¬ q ∣ h) :
    rad (h * q * h) = q * rad h := by
  unfold rad
  rw [primeFactors_mul_prime_mul_self hh hq]
  have hnotmem : q ∉ h.primeFactors := by
    intro hmem
    exact hndvd (Nat.dvd_of_mem_primeFactors hmem)
  exact Finset.prod_insert hnotmem

/-- Euclid's theorem yields an arbitrarily large admissible successor `h * q > h` whenever
`1 < l.headD 0`. -/
private lemma exists_gt_admissible (l : List ℕ) (hh : 1 < l.headD 0) :
    ∃ m : ℕ, l.headD 0 < m ∧ Admissible l m := by
  set h := l.headD 0
  have hh0 : 0 < h := by omega
  set B := max (max (listMax l) (listMax (adjRads l))) h + 1
  obtain ⟨q, hqB, hqPrime⟩ := Nat.exists_infinite_primes B
  have hql : listMax l < q := by omega
  have hqr : listMax (adjRads l) < q := by omega
  have hqh : h < q := by omega
  have hqgt1 : 1 < q := hqPrime.one_lt
  have hndvd : ¬ q ∣ h := fun hd => by
    have := Nat.le_of_dvd hh0 hd
    omega
  refine ⟨h * q, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      h = h * 1 := (mul_one h).symm
      _ < h * q := Nat.mul_lt_mul_of_pos_left hqgt1 hh0
  · exact Nat.mul_pos hh0 hqPrime.pos
  · intro hmem
    have hle : h * q ≤ listMax l := le_listMax hmem
    have hqle : q ≤ h * q := Nat.le_mul_of_pos_left q hh0
    omega
  · have hgcd : Nat.gcd (h * q) h = h := Nat.gcd_eq_right (dvd_mul_right h q)
    simpa [h, hgcd] using hh
  · intro hmem
    have hle : rad (h * q * h) ≤ listMax (adjRads l) := le_listMax hmem
    rw [rad_mul_prime_mul_self hh0 hqPrime hndvd] at hle
    have hqle : q ≤ q * rad h := Nat.le_mul_of_pos_right q (rad_pos h)
    omega

private lemma next_admissible (l : List ℕ) (hh : 1 < l.headD 0) :
    Admissible l (next l) := by
  unfold next
  split_ifs with hdown
  · have hne : {m : ℕ | m < l.headD 0 ∧ Admissible l m}.Nonempty := hdown
    have hbdd : BddAbove {m : ℕ | m < l.headD 0 ∧ Admissible l m} :=
      ⟨l.headD 0, fun _ hm => le_of_lt hm.1⟩
    exact (Nat.sSup_mem hne hbdd).2
  · have hne : {m : ℕ | l.headD 0 < m ∧ Admissible l m}.Nonempty :=
      exists_gt_admissible l hh
    exact (Nat.sInf_mem hne).2

private lemma one_lt_of_admissible {l : List ℕ} {m : ℕ} (hadm : Admissible l m) : 1 < m := by
  have hgcd : 1 < Nat.gcd m (l.headD 0) := hadm.2.2.1
  have hle : Nat.gcd m (l.headD 0) ≤ m := Nat.gcd_le_left (l.headD 0) hadm.1
  omega

private lemma adjRads_cons_cons (x y : ℕ) (xs : List ℕ) :
    adjRads (x :: y :: xs) = rad (x * y) :: adjRads (y :: xs) := by
  rfl

private structure TermsInv (k : ℕ) : Prop where
  len : (terms k).length = k + 2
  head_gt_one : 1 < (terms k).headD 0
  nodup : (terms k).Nodup
  rads_nodup : (adjRads (terms k)).Nodup
  pos : ∀ x ∈ terms k, 0 < x

private lemma terms_inv (k : ℕ) : TermsInv k := by
  induction k with
  | zero =>
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · simp [terms, adjRads]
    · intro x hx
      simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
  | succ k ih =>
    have hadm : Admissible (terms k) (next (terms k)) := next_admissible (terms k) ih.head_gt_one
    have hgt1 : 1 < next (terms k) := one_lt_of_admissible hadm
    have hne : terms k ≠ [] := by
      intro hemp
      have hlen := ih.len
      rw [hemp] at hlen
      simp at hlen
    obtain ⟨y, ys, htk⟩ := List.exists_cons_of_ne_nil hne
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [terms, ih.len]
    · simpa [terms] using hgt1
    · simp [terms, List.nodup_cons, hadm.2.1, ih.nodup]
    · have hhead : (terms k).headD 0 = y := by simp [htk]
      have hradnot : rad (next (y :: ys) * y) ∉ adjRads (y :: ys) := by
        simpa [htk, hhead] using hadm.2.2.2
      have hrnod : (adjRads (y :: ys)).Nodup := by simpa [htk] using ih.rads_nodup
      change (adjRads (next (terms k) :: terms k)).Nodup
      rw [htk, adjRads_cons_cons, List.nodup_cons]
      exact ⟨hradnot, hrnod⟩
    · intro x hx
      simp only [terms, List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact hadm.1
      · exact ih.pos x hmem

private lemma terms_reverse_succ (k : ℕ) :
    (terms (k + 1)).reverse = (terms k).reverse ++ [next (terms k)] := by
  simp [terms]

private lemma terms_reverse_getElem_of_le {k m i : ℕ} (hkm : k ≤ m)
    (hi : i < (terms k).reverse.length) :
    (terms m).reverse[i]'(lt_of_lt_of_le hi (by
      simp only [List.length_reverse, (terms_inv k).len, (terms_inv m).len]
      omega)) = (terms k).reverse[i]'hi := by
  induction hkm with
  | refl => rfl
  | @step m hle ih =>
    have hlen_k : (terms k).reverse.length = k + 2 := by
      simp only [List.length_reverse, (terms_inv k).len]
    have hlen_m : (terms m).reverse.length = m + 2 := by
      simp only [List.length_reverse, (terms_inv m).len]
    have him : i < (terms m).reverse.length :=
      lt_of_lt_of_le hi (by rw [hlen_k, hlen_m]; exact Nat.add_le_add_right hle 2)
    have hget : ((terms m).reverse ++ [next (terms m)])[i]'(by
        simp only [List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt him) =
        (terms m).reverse[i]'him := List.getElem_append_left him
    simpa [terms_reverse_succ] using hget.trans ih

private lemma a_eq_getElem (n m : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) :
    a n = (terms m).reverse[n - 1]'(by
      simp only [List.length_reverse, (terms_inv m).len]
      omega) := by
  have hi : n - 1 < (terms n).reverse.length := by
    simp only [List.length_reverse, (terms_inv n).len]
    omega
  have ha : a n = (terms n).reverse[n - 1]'hi := by
    unfold a
    rw [List.getD_eq_getElem _ _ hi]
  rw [ha, terms_reverse_getElem_of_le hnm hi]

private lemma a_mapsTo : Set.MapsTo a {n | 1 ≤ n} {m | 1 ≤ m} := by
  intro n hn
  rw [Set.mem_ofPred_eq] at hn ⊢
  have hlt : n - 1 < (terms n).reverse.length := by
    simp only [List.length_reverse, (terms_inv n).len]
    omega
  rw [a_eq_getElem n n hn le_rfl]
  have hmem : (terms n).reverse[n - 1]'hlt ∈ (terms n).reverse := List.getElem_mem hlt
  rw [List.mem_reverse] at hmem
  exact (terms_inv n).pos _ hmem

private lemma a_injOn : Set.InjOn a {n | 1 ≤ n} := by
  intro n₁ hn₁ n₂ hn₂ heq
  rw [Set.mem_ofPred_eq] at hn₁ hn₂
  set m := max n₁ n₂
  have h1 : n₁ ≤ m := le_max_left n₁ n₂
  have h2 : n₂ ≤ m := le_max_right n₁ n₂
  rw [a_eq_getElem n₁ m hn₁ h1, a_eq_getElem n₂ m hn₂ h2] at heq
  have hnod : (terms m).reverse.Nodup := List.nodup_reverse.mpr (terms_inv m).nodup
  have hidx : n₁ - 1 = n₂ - 1 := (List.Nodup.getElem_inj_iff hnod).mp heq
  omega

private lemma rad_two_pow (e : ℕ) (he : e ≠ 0) : rad (2 ^ e) = 2 := by
  unfold rad
  rw [Nat.primeFactors_pow 2 he, Nat.Prime.primeFactors Nat.prime_two]
  simp

private lemma rad_two_three_pow (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    rad (2 ^ a * 3 ^ b) = 6 := by
  unfold rad
  rw [Nat.primeFactors_mul (pow_ne_zero a (by norm_num)) (pow_ne_zero b (by norm_num)),
    Nat.primeFactors_pow 2 ha, Nat.primeFactors_pow 3 hb,
    Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three]
  decide

private lemma rad_2 : rad 2 = 2 := by
  simpa using rad_two_pow 1 (by norm_num)

private lemma rad_8 : rad 8 = 2 := by
  simpa using rad_two_pow 3 (by norm_num)

private lemma rad_12 : rad 12 = 6 := by
  simpa using rad_two_three_pow 2 1 (by norm_num) (by norm_num)

private lemma rad_18 : rad 18 = 6 := by
  simpa using rad_two_three_pow 1 2 (by norm_num) (by norm_num)

private lemma rad_24 : rad 24 = 6 := by
  simpa using rad_two_three_pow 3 1 (by norm_num) (by norm_num)

private lemma rad_48 : rad 48 = 6 := by
  simpa using rad_two_three_pow 4 1 (by norm_num) (by norm_num)

private lemma rad_54 : rad 54 = 6 := by
  simpa using rad_two_three_pow 1 3 (by norm_num) (by norm_num)

private lemma rad_60 : rad 60 = 30 := by
  have h60 : (60 : ℕ) = 2 ^ 2 * 3 ^ 1 * 5 ^ 1 := by norm_num
  unfold rad
  rw [h60,
    Nat.primeFactors_mul (mul_ne_zero (pow_ne_zero 2 (by norm_num)) (pow_ne_zero 1 (by norm_num)))
      (pow_ne_zero 1 (by norm_num)),
    Nat.primeFactors_mul (pow_ne_zero 2 (by norm_num)) (pow_ne_zero 1 (by norm_num)),
    Nat.primeFactors_pow 2 (by norm_num), Nat.primeFactors_pow 3 (by norm_num),
    Nat.primeFactors_pow 5 (by norm_num),
    Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three,
    Nat.Prime.primeFactors (by decide : Nat.Prime 5)]
  decide

private lemma rad_80 : rad 80 = 10 := by
  have h80 : (80 : ℕ) = 2 ^ 4 * 5 ^ 1 := by norm_num
  unfold rad
  rw [h80, Nat.primeFactors_mul (pow_ne_zero 4 (by norm_num)) (pow_ne_zero 1 (by norm_num)),
    Nat.primeFactors_pow 2 (by norm_num), Nat.primeFactors_pow 5 (by norm_num),
    Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors (by decide : Nat.Prime 5)]
  decide

private lemma next_terms_zero : next [2, 1] = 6 := by
  have hnodown : ¬ ∃ m : ℕ, m < ([2, 1] : List ℕ).headD 0 ∧ Admissible [2, 1] m := by
    rintro ⟨m, hlt, hmpos, hmnot, _, _⟩
    simp only [List.headD_cons] at hlt
    have hm1 : m = 1 := by omega
    subst hm1
    exact hmnot (by simp)
  unfold next
  rw [if_neg hnodown]
  refine le_antisymm ?_ ?_
  · refine Nat.sInf_le ?_
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    simp [adjRads, rad_2, rad_12]
  · refine le_csInf ?_ ?_
    · refine ⟨6, by decide, by decide, by decide, by decide, ?_⟩
      simp [adjRads, rad_2, rad_12]
    · intro m hm
      rcases hm with ⟨hgt, _, _, hgcd, hrad⟩
      simp only [List.headD_cons] at hgt hgcd hrad
      by_contra hlt6
      push Not at hlt6
      have hcases : m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hcases with rfl | rfl | rfl
      · norm_num at hgcd
      · exact hrad (by simp [adjRads, rad_2, rad_8])
      · norm_num at hgcd

private lemma next_terms_one : next [6, 2, 1] = 10 := by
  have hnodown : ¬ ∃ m : ℕ, m < ([6, 2, 1] : List ℕ).headD 0 ∧ Admissible [6, 2, 1] m := by
    rintro ⟨m, hlt, hmpos, hmnot, hgcd, hrad⟩
    simp only [List.headD_cons] at hlt hgcd hrad
    have hcases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact hmnot (by simp)
    · exact hmnot (by simp)
    · exact hrad (by simp [adjRads, rad_2, rad_12, rad_18])
    · exact hrad (by simp [adjRads, rad_2, rad_12, rad_24])
    · norm_num at hgcd
  unfold next
  rw [if_neg hnodown]
  refine le_antisymm ?_ ?_
  · refine Nat.sInf_le ?_
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    simp [adjRads, rad_2, rad_12, rad_60]
  · refine le_csInf ?_ ?_
    · refine ⟨10, by decide, by decide, by decide, by decide, ?_⟩
      simp [adjRads, rad_2, rad_12, rad_60]
    · intro m hm
      rcases hm with ⟨hgt, _, _, hgcd, hrad⟩
      simp only [List.headD_cons] at hgt hgcd hrad
      by_contra hlt10
      push Not at hlt10
      have hcases : m = 7 ∨ m = 8 ∨ m = 9 := by omega
      rcases hcases with rfl | rfl | rfl
      · norm_num at hgcd
      · exact hrad (by simp [adjRads, rad_2, rad_12, rad_48])
      · exact hrad (by simp [adjRads, rad_2, rad_12, rad_54])

private lemma next_terms_two : next [10, 6, 2, 1] = 8 := by
  have h8 : 8 < ([10, 6, 2, 1] : List ℕ).headD 0 ∧ Admissible [10, 6, 2, 1] 8 := by
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    simp [adjRads, rad_2, rad_12, rad_60, rad_80]
  have hdown : ∃ m : ℕ, m < ([10, 6, 2, 1] : List ℕ).headD 0 ∧ Admissible [10, 6, 2, 1] m :=
    ⟨8, h8⟩
  unfold next
  rw [if_pos hdown]
  refine le_antisymm ?_ ?_
  · refine csSup_le hdown ?_
    intro m hm
    rcases hm with ⟨hlt, _, _, hgcd, _⟩
    simp only [List.headD_cons] at hlt hgcd
    by_contra hgt8
    push Not at hgt8
    have hm9 : m = 9 := by omega
    subst hm9
    norm_num at hgcd
  · exact le_csSup ⟨10, fun _ hm => le_of_lt hm.1⟩ h8

private lemma terms_one_eq : terms 1 = [6, 2, 1] := by
  simp [terms, next_terms_zero]

private lemma terms_two_eq : terms 2 = [10, 6, 2, 1] := by
  change next (terms 1) :: terms 1 = [10, 6, 2, 1]
  rw [terms_one_eq, next_terms_one]

private lemma terms_three_eq : terms 3 = [8, 10, 6, 2, 1] := by
  change next (terms 2) :: terms 2 = [8, 10, 6, 2, 1]
  rw [terms_two_eq, next_terms_two]

private lemma a_one : a 1 = 1 := by
  rw [a_eq_getElem 1 3 (by omega) (by omega)]
  simp [terms_three_eq]

private lemma a_two : a 2 = 2 := by
  rw [a_eq_getElem 2 3 (by omega) (by omega)]
  simp [terms_three_eq]

private lemma a_three : a 3 = 6 := by
  rw [a_eq_getElem 3 3 (by omega) (by omega)]
  simp [terms_three_eq]

private lemma a_four : a 4 = 10 := by
  rw [a_eq_getElem 4 4 (by omega) (by omega)]
  have h3 : (terms 3).reverse.length = 5 := by simp [terms_three_eq]
  have hi : 3 < (terms 3).reverse.length := by omega
  rw [terms_reverse_getElem_of_le (k := 3) (m := 4) (by omega) hi]
  simp [terms_three_eq]

private lemma a_five : a 5 = 8 := by
  rw [a_eq_getElem 5 5 (by omega) (by omega)]
  have h3 : (terms 3).reverse.length = 5 := by simp [terms_three_eq]
  have hi : 4 < (terms 3).reverse.length := by omega
  rw [terms_reverse_getElem_of_le (k := 3) (m := 5) (by omega) hi]
  simp [terms_three_eq]

end

theorem main : H1 → H2 → (
    Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}) := by
  intro h1 h2
  have _ha2 : a 2 = 2 := a_two
  have _ha3 : a 3 = 6 := a_three
  have _ha4 : a 4 = 10 := a_four
  have _ha5 : a 5 = 8 := a_five
  refine ⟨a_mapsTo, a_injOn, ?_⟩
  intro m hm
  rw [Set.mem_ofPred_eq] at hm
  by_cases hm1 : m = 1
  · subst hm1
    exact ⟨1, by simp, a_one⟩
  · have hm2 : 2 ≤ m := by omega
    by_cases hp : m.Prime
    · rcases h1 m hp with ⟨n, hn, han⟩
      exact ⟨n, hn, han⟩
    · rcases h2 m hm2 hp with ⟨n, hn, han⟩
      exact ⟨n, hn, han⟩

end OMA.R_oeis_a394416_R1
