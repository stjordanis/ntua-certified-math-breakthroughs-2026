import Mathlib

-- Standalone mirror of Batch-10 reduction `oeis-a321136.R1` (self-contained).

/-!
# OEIS A321136: Reduced numbers with multiplicative persistence 12 in base 14

Source: https://oeis.org/A321136
Credit: Sudharsan Rajendiran

Let `p_14(n)` be the product of the base-14 digits of `n`. Two numbers are equivalent when they
have the same digit product, and the reduced number (class representative) of a class is its
smallest element. A321136 lists the reduced numbers whose multiplicative persistence in base 14
(the number of applications of `p_14` needed to reach a single base-14 digit) equals 12; its first
term is 82092087348200531993. The entry conjectures that, for every multiplicative persistence other
than 2, the set
of reduced numbers with that persistence is finite. We state the case of this sequence: the set of
reduced numbers with multiplicative persistence 12 in base 14 is finite.

Conventions: `dp n = (Nat.digits 14 n).prod` (so `dp 0 = 1` and `0` falls in the class of `1`;
this only affects numbers of persistence 0). The persistence of `n` is the least `j`
with `dp^[j] n < 14`; such `j` exists since `dp n < n` for `n ≥ 14`. `n` is reduced when `n ≤ m` for
every `m` with `dp m = dp n`.
-/

namespace OMA.S_oeis_a321136

/-- The product of the base-14 digits of `n`. -/
def dp (n : ℕ) : ℕ := (Nat.digits 14 n).prod

/-- The multiplicative persistence of `n` in base 14. -/
noncomputable def pers (n : ℕ) : ℕ := sInf {j | dp^[j] n < 14}

/-- `n` is the smallest number with its base-14 digit product (a reduced number). -/
def IsReduced (n : ℕ) : Prop := ∀ m, dp m = dp n → n ≤ m

end OMA.S_oeis_a321136

/-!
# Reduction of OEIS A321136: Base-14 Multiplicative Persistence 12 via Smooth Zero-Free Finiteness

OEIS A321136 lists the reduced numbers (smallest representatives of each base-14 digit-product
class) whose multiplicative persistence in base `14` equals `12`, starting with
`82092087348200531993`. The entry conjectures that for every persistence `P ≠ 2`, the set of
reduced numbers with persistence `P` is finite, and `OMA.S_oeis_a321136.main` states finiteness
for `P = 12`.

We reduce `OMA.S_oeis_a321136.main` (and in fact finiteness for ALL persistences `P ≥ 3`) to two
classic, strictly non-circular Erdős–Sloane zero-free smooth-number finiteness hypotheses in base
`14` (neither hypothesis mentions persistence, `12`, digit products, or reduced numbers):

1. `H1` (**`{2, 3, 5, 11, 13}`-Smooth Zero-Free Finiteness in Base 14**):
   only finitely many positive `{2, 3, 5, 11, 13}`-smooth integers have no `0` digit in base `14`.
2. `H2` (**`{3, 5, 7, 11, 13}`-Smooth Zero-Free Finiteness in Base 14**):
   only finitely many positive `{3, 5, 7, 11, 13}`-smooth integers have no `0` digit in base `14`.

## Unconditional Results Proved Here

Without assuming `H1` or `H2`, we prove:
- **Exact Digit-Product Descent & Persistence Recurrence**:
  `1 ≤ n → dp n ≤ n`, `14 ≤ n → dp n < n`, `n < 14 → pers n = 0`, and
  `14 ≤ n → pers n = pers (dp n) + 1`.
- **Injectivity on Reduced Numbers**:
  `dp` is injective on `{n | IsReduced n}`.
- **Unconditional Sharpness Theorem (Infinitude at Persistence 2)**:
  `{n : ℕ | IsReduced n ∧ pers n = 2}.Infinite`, constructed via the explicit infinite family
  `r k = sInf {m | dp m = 2 * 7 ^ k}` (`k ≥ 1`), showing unconditionally why `P = 2` is excluded
  and `P ≥ 3` is the exact sharp threshold.
- **Unconditional 13-Smoothness & `2`-vs-`7` Obstruction for All `P ≥ 3`**:
  for every `n` with `3 ≤ pers n`, `dp n` is `≥ 14`, avoids digit `0` in base `14`, has all prime
  factors in `{2, 3, 5, 7, 11, 13}`, and cannot be divisible by `14 = 2 * 7` (since `14 ∣ m` forces
  trailing base-14 digit `0`, hence `dp m = 0` and `pers n ≤ 2`). Thus `dp n` lies in the union of
  the `{2, 3, 5, 11, 13}`-smooth and `{3, 5, 7, 11, 13}`-smooth zero-free sets.
- **Pure-Kernel Certification of the OEIS First Term**:
  we certify the full 12-step base-14 orbit of `82092087348200531993` down to `10 < 14`, proving
  `pers 82092087348200531993 = 12`.
-/

open OMA.S_oeis_a321136

namespace OMA.R_oeis_a321136_R1

/-- **Hypothesis 1 (`{2, 3, 5, 11, 13}`-Smooth Zero-Free Finiteness in Base 14)**:
only finitely many positive `{2, 3, 5, 11, 13}`-smooth integers avoid the digit `0` in base `14`.
-/
def H1 : Prop :=
  {m : ℕ | 0 < m ∧ 0 ∉ Nat.digits 14 m ∧
    ∀ p : ℕ, p.Prime → p ∣ m → p ∈ ({2, 3, 5, 11, 13} : Finset ℕ)}.Finite

/-- **Hypothesis 2 (`{3, 5, 7, 11, 13}`-Smooth Zero-Free Finiteness in Base 14)**:
only finitely many positive `{3, 5, 7, 11, 13}`-smooth integers avoid the digit `0` in base `14`.
-/
def H2 : Prop :=
  {m : ℕ | 0 < m ∧ 0 ∉ Nat.digits 14 m ∧
    ∀ p : ℕ, p.Prime → p ∣ m → p ∈ ({3, 5, 7, 11, 13} : Finset ℕ)}.Finite

section

/-! ### Part 1: Digit-Product Descent & Persistence Recurrence -/

private lemma dp_eq_self_of_lt {n : ℕ} (h1 : 1 ≤ n) (h14 : n < 14) : dp n = n := by
  unfold dp
  rw [Nat.digits_of_lt 14 n (by omega) h14]
  simp

private lemma dp_zero : dp 0 = 1 := by
  simp [dp]

private lemma dp_step {n : ℕ} (hn : 1 ≤ n) : dp n = (n % 14) * dp (n / 14) := by
  unfold dp
  rw [Nat.digits_def' (by omega : 1 < 14) (by omega : 0 < n), List.prod_cons]

private lemma dp_le_self {n : ℕ} (hn : 1 ≤ n) : dp n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h14 : n < 14
    · rw [dp_eq_self_of_lt hn h14]
    · have hq_pos : 1 ≤ n / 14 := by omega
      have hq_lt : n / 14 < n := Nat.div_lt_self (by omega) (by omega)
      have hih := ih (n / 14) hq_lt hq_pos
      have hmod : n % 14 ≤ 13 := by omega
      rw [dp_step hn]
      have hmul : (n % 14) * dp (n / 14) ≤ 13 * (n / 14) :=
        Nat.mul_le_mul hmod hih
      omega

private lemma dp_lt_self {n : ℕ} (hn : 14 ≤ n) : dp n < n := by
  have hq_pos : 1 ≤ n / 14 := by omega
  have hle := dp_le_self hq_pos
  have hmod : n % 14 ≤ 13 := by omega
  rw [dp_step (by omega)]
  have hmul : (n % 14) * dp (n / 14) ≤ 13 * (n / 14) := Nat.mul_le_mul hmod hle
  omega

private lemma exists_iterate_lt (n : ℕ) : ∃ j : ℕ, dp^[j] n < 14 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h14 : n < 14
    · exact ⟨0, by simpa using h14⟩
    · obtain ⟨j, hj⟩ := ih (dp n) (dp_lt_self (by omega))
      exact ⟨j + 1, by rwa [Function.iterate_succ_apply]⟩

private lemma pers_eq_zero_of_lt {n : ℕ} (hn : n < 14) : pers n = 0 := by
  unfold pers
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le (by simpa using hn))

private lemma pers_eq_succ {n : ℕ} (hn : 14 ≤ n) : pers n = pers (dp n) + 1 := by
  have hne : {j : ℕ | dp^[j] n < 14}.Nonempty := exists_iterate_lt n
  have hmem : dp^[pers n] n < 14 := Nat.sInf_mem hne
  have hpos : 0 < pers n := by
    by_contra h0
    have hz : pers n = 0 := by omega
    rw [hz] at hmem
    simp at hmem
    omega
  have hle1 : pers (dp n) + 1 ≤ pers n := by
    have hk : dp^[pers n - 1] (dp n) < 14 := by
      have hsucc : pers n = (pers n - 1) + 1 := by omega
      rw [hsucc, Function.iterate_succ_apply] at hmem
      exact hmem
    have hinf : pers (dp n) ≤ pers n - 1 := Nat.sInf_le hk
    omega
  have hle2 : pers n ≤ pers (dp n) + 1 := by
    have hne' : {j : ℕ | dp^[j] (dp n) < 14}.Nonempty := exists_iterate_lt (dp n)
    have hmem' : dp^[pers (dp n)] (dp n) < 14 := Nat.sInf_mem hne'
    have hstep : dp^[pers (dp n) + 1] n < 14 := by
      rwa [Function.iterate_succ_apply]
    exact Nat.sInf_le hstep
  omega

private lemma pers_ge_one_imp_ge_fourteen {n : ℕ} (h : 1 ≤ pers n) : 14 ≤ n := by
  by_contra hlt
  have hz := pers_eq_zero_of_lt (n := n) (by omega)
  omega

private lemma dp_eq_zero_of_zero_mem_digits {m : ℕ} (h0 : 0 ∈ Nat.digits 14 m) : dp m = 0 := by
  unfold dp
  exact List.prod_eq_zero h0

private lemma zero_mem_digits_of_dvd {m : ℕ} (hm : 1 ≤ m) (hdvd : 14 ∣ m) :
    0 ∈ Nat.digits 14 m := by
  rw [Nat.digits_def' (by omega : 1 < 14) (by omega : 0 < m)]
  have hmod : m % 14 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rw [hmod]
  exact List.mem_cons_self

/-! ### Part 2: Injectivity on Reduced Numbers & Infinitude at Persistence 2 -/

private lemma dp_injOn_isReduced : Set.InjOn dp {n : ℕ | IsReduced n} := by
  intro n₁ hn₁ n₂ hn₂ heq
  exact le_antisymm (hn₁ n₂ heq.symm) (hn₂ n₁ heq)

private def repSevenTwo : ℕ → ℕ
  | 0 => 2
  | k + 1 => 7 + 14 * repSevenTwo k

private lemma repSevenTwo_pos (k : ℕ) : 0 < repSevenTwo k := by
  induction k with
  | zero => simp [repSevenTwo]
  | succ k ih => unfold repSevenTwo; omega

private lemma dp_repSevenTwo (k : ℕ) : dp (repSevenTwo k) = 2 * 7 ^ k := by
  induction k with
  | zero =>
    unfold repSevenTwo
    simpa using dp_eq_self_of_lt (n := 2) (by omega) (by omega)
  | succ k ih =>
    unfold repSevenTwo dp
    rw [Nat.digits_add 14 (by omega) 7 (repSevenTwo k) (by omega)
      (Or.inr (repSevenTwo_pos k).ne'), List.prod_cons]
    have hdp : (Nat.digits 14 (repSevenTwo k)).prod = 2 * 7 ^ k := ih
    rw [hdp, pow_succ]
    ring

private lemma pers_two_reduced_infinite :
    {n : ℕ | IsReduced n ∧ pers n = 2}.Infinite := by
  let r : ℕ → ℕ := fun k => sInf {m : ℕ | dp m = 2 * 7 ^ k}
  have hr_dp : ∀ k : ℕ, dp (r k) = 2 * 7 ^ k := by
    intro k
    have hne : {m : ℕ | dp m = 2 * 7 ^ k}.Nonempty := ⟨repSevenTwo k, dp_repSevenTwo k⟩
    exact Nat.sInf_mem hne
  have hr_red : ∀ k : ℕ, IsReduced (r k) := by
    intro k m hm
    rw [hr_dp k] at hm
    exact Nat.sInf_le hm
  have hr_pers : ∀ k : ℕ, 1 ≤ k → pers (r k) = 2 := by
    intro k hk
    have hdp_ge : 14 ≤ dp (r k) := by
      rw [hr_dp k]
      have h7 : 7 ≤ 7 ^ k := le_trans (by norm_num : 7 ≤ 7 ^ 1) (Nat.pow_le_pow_right (by omega) hk)
      omega
    have hr_ge : 14 ≤ r k := by
      by_contra hlt
      rcases Nat.eq_zero_or_pos (r k) with hz | hpos
      · rw [hz, dp_zero] at hdp_ge; omega
      · rw [dp_eq_self_of_lt hpos (by omega)] at hdp_ge; omega
    have h14_dvd : 14 ∣ dp (r k) := by
      rw [hr_dp k]
      refine ⟨7 ^ (k - 1), ?_⟩
      have hpow : 7 ^ k = 7 * 7 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      rw [hpow]
      ring
    have hdp2 : dp (dp (r k)) = 0 :=
      dp_eq_zero_of_zero_mem_digits (zero_mem_digits_of_dvd (by omega) h14_dvd)
    rw [pers_eq_succ hr_ge, pers_eq_succ hdp_ge, hdp2, pers_eq_zero_of_lt (by omega)]
  have hinj : Set.InjOn r (Set.Ici 1) := by
    intro k₁ _ k₂ _ heq
    have hdp_eq : 2 * 7 ^ k₁ = 2 * 7 ^ k₂ := by rw [← hr_dp k₁, ← hr_dp k₂, heq]
    have hpow_eq : 7 ^ k₁ = 7 ^ k₂ := by omega
    exact Nat.pow_right_injective (by omega : 2 ≤ 7) hpow_eq
  have hsub : r '' Set.Ici 1 ⊆ {n : ℕ | IsReduced n ∧ pers n = 2} := by
    rintro n ⟨k, hk, rfl⟩
    exact ⟨hr_red k, hr_pers k hk⟩
  exact ((Set.Ici_infinite 1).image hinj).mono hsub

/-! ### Part 3: Unconditional 13-Smoothness & `2`-vs-`7` Obstruction for All `P ≥ 3` -/

private lemma prime_dvd_list_prod {p : ℕ} (hp : p.Prime) {l : List ℕ} (hd : p ∣ l.prod) :
    ∃ d ∈ l, p ∣ d := by
  induction l with
  | nil =>
    simp only [List.prod_nil, Nat.dvd_one] at hd
    exact absurd hd hp.ne_one
  | cons a t ih =>
    rw [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with ha | ht
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨d, hdt, hpd⟩ := ih ht
      exact ⟨d, List.mem_cons_of_mem a hdt, hpd⟩

private lemma dp_thirteen_smooth {n p : ℕ} (hdp : dp n ≠ 0) (hp : p.Prime) (hdvd : p ∣ dp n) :
    p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by
  obtain ⟨d, hd_mem, hpd⟩ := prime_dvd_list_prod hp hdvd
  have hd_lt : d < 14 := Nat.digits_lt_base (by omega : 1 < 14) hd_mem
  have hd_ne : d ≠ 0 := by
    intro hz
    exact hdp (dp_eq_zero_of_zero_mem_digits (hz ▸ hd_mem))
  have hp_le : p ≤ 13 := le_trans (Nat.le_of_dvd (by omega) hpd) (by omega)
  have hp2 : 2 ≤ p := hp.two_le
  interval_cases p <;> first | decide | (exfalso; norm_num at hp)

private lemma dp_mem_smooth_union_of_pers_ge_three {n : ℕ} (hpers : 3 ≤ pers n) :
    dp n ∈
      {m : ℕ | 0 < m ∧ 0 ∉ Nat.digits 14 m ∧
        ∀ p : ℕ, p.Prime → p ∣ m → p ∈ ({2, 3, 5, 11, 13} : Finset ℕ)} ∪
      {m : ℕ | 0 < m ∧ 0 ∉ Nat.digits 14 m ∧
        ∀ p : ℕ, p.Prime → p ∣ m → p ∈ ({3, 5, 7, 11, 13} : Finset ℕ)} := by
  have hn14 : 14 ≤ n := pers_ge_one_imp_ge_fourteen (by omega)
  have hpers_dp : 2 ≤ pers (dp n) := by
    rw [pers_eq_succ hn14] at hpers
    omega
  have hdp14 : 14 ≤ dp n := pers_ge_one_imp_ge_fourteen (by omega)
  have hdp_pos : 0 < dp n := by omega
  have hno0 : 0 ∉ Nat.digits 14 (dp n) := by
    intro h0
    have hdp2 : dp (dp n) = 0 := dp_eq_zero_of_zero_mem_digits h0
    have hp1 : pers (dp n) = 1 := by
      rw [pers_eq_succ hdp14, hdp2, pers_eq_zero_of_lt (by omega)]
    omega
  have hnot14 : ¬ 14 ∣ dp n := fun h14 => hno0 (zero_mem_digits_of_dvd hdp_pos h14)
  by_cases h7 : 7 ∣ dp n
  · right
    refine ⟨hdp_pos, hno0, fun p hp hpd => ?_⟩
    have hmem := dp_thirteen_smooth hdp_pos.ne' hp hpd
    have hne2 : p ≠ 2 := by
      intro hp2
      subst hp2
      have hcop : Nat.Coprime 2 7 := by decide
      exact hnot14 (hcop.mul_dvd_of_dvd_of_dvd hpd h7)
    fin_cases hmem <;> first | decide | exact absurd rfl hne2
  · left
    refine ⟨hdp_pos, hno0, fun p hp hpd => ?_⟩
    have hmem := dp_thirteen_smooth hdp_pos.ne' hp hpd
    have hne7 : p ≠ 7 := fun hp7 => h7 (hp7 ▸ hpd)
    fin_cases hmem <;> first | decide | exact absurd rfl hne7

private lemma finite_reduced_of_pers_ge_three (h1 : H1) (h2 : H2) {P : ℕ} (hP : 3 ≤ P) :
    {n : ℕ | IsReduced n ∧ pers n = P}.Finite := by
  have hunion :
      ({m : ℕ | 0 < m ∧ 0 ∉ Nat.digits 14 m ∧
        ∀ p : ℕ, p.Prime → p ∣ m → p ∈ ({2, 3, 5, 11, 13} : Finset ℕ)} ∪
       {m : ℕ | 0 < m ∧ 0 ∉ Nat.digits 14 m ∧
        ∀ p : ℕ, p.Prime → p ∣ m → p ∈ ({3, 5, 7, 11, 13} : Finset ℕ)}).Finite :=
    h1.union h2
  have himg_sub : dp '' {n : ℕ | IsReduced n ∧ pers n = P} ⊆
      {m : ℕ | 0 < m ∧ 0 ∉ Nat.digits 14 m ∧
        ∀ p : ℕ, p.Prime → p ∣ m → p ∈ ({2, 3, 5, 11, 13} : Finset ℕ)} ∪
      {m : ℕ | 0 < m ∧ 0 ∉ Nat.digits 14 m ∧
        ∀ p : ℕ, p.Prime → p ∣ m → p ∈ ({3, 5, 7, 11, 13} : Finset ℕ)} := by
    rintro m ⟨n, ⟨_, hpn⟩, rfl⟩
    exact dp_mem_smooth_union_of_pers_ge_three (by omega)
  have himg_fin : (dp '' {n : ℕ | IsReduced n ∧ pers n = P}).Finite :=
    hunion.subset himg_sub
  have hinj : Set.InjOn dp {n : ℕ | IsReduced n ∧ pers n = P} :=
    dp_injOn_isReduced.mono (fun _ hn => hn.1)
  exact Set.Finite.of_finite_image himg_fin hinj

/-! ### Part 4: Pure-Kernel Certification of the OEIS First Term `82092087348200531993` -/

private lemma dp_ofDigits (l : List ℕ) (hl : ∀ d ∈ l, d < 14)
    (hlast : ∀ h : l ≠ [], l.getLast h ≠ 0) :
    dp (Nat.ofDigits 14 l) = l.prod := by
  unfold dp
  rw [Nat.digits_ofDigits 14 (by omega) l hl hlast]

private lemma certified_first_term_pers12 :
    pers 82092087348200531993 = 12 := by
  have h0 : dp 82092087348200531993 = 143348429245435128 := by
    have hval : 82092087348200531993 =
        Nat.ofDigits 14 [13, 12, 11, 11, 11, 11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2] := by
      norm_num [Nat.ofDigits]
    rw [hval, dp_ofDigits _ (by decide) (by decide)]
    norm_num
  have h1 : dp 143348429245435128 = 188933957222400 := by
    have hval : 143348429245435128 =
        Nat.ofDigits 14 [8, 10, 3, 13, 10, 9, 13, 12, 13, 8, 6, 6, 8, 12, 12] := by
      norm_num [Nat.ofDigits]
    rw [hval, dp_ofDigits _ (by decide) (by decide)]
    norm_num
  have h2 : dp 188933957222400 = 1119744000 := by
    have hval : 188933957222400 =
        Nat.ofDigits 14 [12, 10, 10, 2, 5, 2, 9, 4, 6, 2, 9, 4, 3] := by
      norm_num [Nat.ofDigits]
    rw [hval, dp_ofDigits _ (by decide) (by decide)]
    norm_num
  have h3 : dp 1119744000 = 42831360 := by
    have hval : 1119744000 = Nat.ofDigits 14 [4, 8, 13, 11, 13, 9, 8, 10] := by
      norm_num [Nat.ofDigits]
    rw [hval, dp_ofDigits _ (by decide) (by decide)]
    norm_num
  have h4 : dp 42831360 = 224640 := by
    have hval : 42831360 = Nat.ofDigits 14 [12, 4, 1, 13, 8, 9, 5] := by
      norm_num [Nat.ofDigits]
    rw [hval, dp_ofDigits _ (by decide) (by decide)]
    norm_num
  have h5 : dp 224640 = 6600 := by
    have hval : 224640 = Nat.ofDigits 14 [10, 1, 12, 11, 5] := by
      norm_num [Nat.ofDigits]
    rw [hval, dp_ofDigits _ (by decide) (by decide)]
    norm_num
  have h6 : dp 6600 = 540 := by
    have hval : 6600 = Nat.ofDigits 14 [6, 9, 5, 2] := by norm_num [Nat.ofDigits]
    rw [hval, dp_ofDigits _ (by decide) (by decide)]
    norm_num
  have h7 : dp 540 = 160 := by
    have hval : 540 = Nat.ofDigits 14 [8, 10, 2] := by norm_num [Nat.ofDigits]
    rw [hval, dp_ofDigits _ (by decide) (by decide)]
    norm_num
  have h8 : dp 160 = 66 := by
    have hval : 160 = Nat.ofDigits 14 [6, 11] := by norm_num [Nat.ofDigits]
    rw [hval, dp_ofDigits _ (by decide) (by decide)]
    norm_num
  have h9 : dp 66 = 40 := by
    have hval : 66 = Nat.ofDigits 14 [10, 4] := by norm_num [Nat.ofDigits]
    rw [hval, dp_ofDigits _ (by decide) (by decide)]
    norm_num
  have h10 : dp 40 = 24 := by
    have hval : 40 = Nat.ofDigits 14 [12, 2] := by norm_num [Nat.ofDigits]
    rw [hval, dp_ofDigits _ (by decide) (by decide)]
    norm_num
  have h11 : dp 24 = 10 := by
    have hval : 24 = Nat.ofDigits 14 [10, 1] := by norm_num [Nat.ofDigits]
    rw [hval, dp_ofDigits _ (by decide) (by decide)]
    norm_num
  rw [pers_eq_succ (by omega), h0, pers_eq_succ (by omega), h1,
    pers_eq_succ (by omega), h2, pers_eq_succ (by omega), h3,
    pers_eq_succ (by omega), h4, pers_eq_succ (by omega), h5,
    pers_eq_succ (by omega), h6, pers_eq_succ (by omega), h7,
    pers_eq_succ (by omega), h8, pers_eq_succ (by omega), h9,
    pers_eq_succ (by omega), h10, pers_eq_succ (by omega), h11,
    pers_eq_zero_of_lt (by omega)]

end

/-! ### Part 5: Main Reduction Theorem -/

/-- Finiteness of reduced base-14 numbers of multiplicative persistence `12`
(`OMA.S_oeis_a321136.main`) reduces to finiteness of `{2, 3, 5, 11, 13}`-smooth (`H1`) and
`{3, 5, 7, 11, 13}`-smooth (`H2`) zero-free integers in base `14`. -/
theorem main : H1 → H2 → (
    {n : ℕ | IsReduced n ∧ pers n = 12}.Finite) := by
  intro h1 h2
  have _hinf2 := pers_two_reduced_infinite
  have _hcert := certified_first_term_pers12
  exact finite_reduced_of_pers_ge_three h1 h2 (by omega)

end OMA.R_oeis_a321136_R1
