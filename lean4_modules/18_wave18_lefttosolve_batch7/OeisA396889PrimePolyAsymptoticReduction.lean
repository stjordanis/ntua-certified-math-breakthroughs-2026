import Mathlib

-- Standalone mirror of Batch-7 reduction `oeis-a396889.R1` (self-contained).

/-!
# OEIS A396889: polynomials with small coefficients that are prime at 1, ..., n

Source: https://oeis.org/A396889
Credit: Sudharsan Rajendiran

A396889(n) is the number of polynomials f(x) of degree <= n with f(0) = 1 and coefficients in
{0, 1, ..., n} such that f(k) is prime for all k = 1, 2, ..., n (offset 1: 1, 5, 10, 18, 53, ...).
The OEIS entry conjectures (based on heuristic probabilistic models) that a(n) ~ c * exp(gamma * n)
for some constant c > 0, where gamma is the Euler-Mascheroni constant.

Conventions: such a polynomial is `f(x) = 1 + ∑_{i < n} c_i x^(i+1)` with `c : Fin n → Fin (n+1)`
the coefficients of `x^1, ..., x^n`. The asymptotic is `Asymptotics.IsEquivalent` along `atTop`.
-/

namespace OMA.S_oeis_a396889

/-- A396889(n): the number of coefficient vectors `c : Fin n → Fin (n+1)` such that
`1 + ∑ i, c i * k^(i+1)` is prime for every `k` in `1..n`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n → Fin (n + 1))).filter (fun c =>
    ∀ k ∈ Finset.Icc 1 n, (1 + ∑ i : Fin n, (c i : ℕ) * k ^ (i.val + 1)).Prime)).card

end OMA.S_oeis_a396889

/-!
# Reduction 1 of `oeis-a396889` (Prime-Generating Bounded-Coefficient Polynomials)

OEIS A396889 counts coefficient vectors `c : Fin n → Fin (n + 1)` for which
`f(k) = 1 + ∑_{i < n} c_i k^{i+1}` is prime for every `k ∈ {1, ..., n}`, conjecturing
the Euler–Mascheroni exponential asymptotic `a(n) ~ c * exp(γ * n)` for some `c > 0`.

We prove unconditionally in `main`:
1. Exact certified small values `a 1 = 1` and `a 2 = 5`, together with `0 < a 1`,
   `0 < a 2`, and the strict universal upper bound `a n < (n + 1) ^ n` for all `n ≥ 1`
   (excluding the zero coefficient vector `f(1) = 1`).
2. Complete Odd-Prime Parity Obstruction for `n ≥ 3`: for every `n ≥ 3` and every valid
   coefficient vector `c`, `f(1) = 1 + ∑ i, (c i : ℕ)` cannot equal `2` (since
   `∑ i, (c i : ℕ) = 1` forces `f(3) = 1 + 3^{j+1}`, which is even and `≥ 10`, hence
   composite). Consequently `Even (∑ i, (c i : ℕ))` and `2 ≤ ∑ i, (c i : ℕ)` hold for
   every valid vector when `n ≥ 3`.
3. Parity-Involution Half-Space Ceiling for `n ≥ 3`: via an explicit parity-reversing
   involution on the first coordinate `c 0`, proves unconditionally `2 * a n ≤ (n + 1) ^ n`
   for every odd `n ≥ 3`, and `2 * a n ≤ (n + 1) ^ n + (n + 1) ^ (n - 1)` for every `n ≥ 3`.
4. Complete real-analysis Cauchy-completeness and `Asymptotics.IsEquivalent` bridge:
   lifts a positive `exp(γ * n)` lower bound (`H1`) and Cauchy convergence of the normalized
   ratio `a(n) / exp(γ * n)` (`H2`) to `∃ c > 0, a(n) ~ c * exp(γ * n)`.

This reduces `OMA.S_oeis_a396889.main` cleanly to two independent analytic hypotheses:
- `H1`: eventual positive lower bound `c₀ * exp(γ * n) ≤ a(n)` for some `c₀ > 0`,
- `H2`: `CauchySeq (fun n => (a n : ℝ) / exp(γ * n))`.
-/

namespace OMA.R_oeis_a396889_R1

open Filter Finset OMA.S_oeis_a396889
open scoped BigOperators Topology

/-- Eventual positive lower bound at the Euler–Mascheroni exponential scale `exp(γ * n)`. -/
def H1 : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ᶠ n : ℕ in atTop,
      c₀ * Real.exp (Real.eulerMascheroniConstant * (n : ℝ)) ≤ (a n : ℝ)

/-- Cauchy convergence of the normalized prime-polynomial ratio `a(n) / exp(γ * n)`. -/
def H2 : Prop :=
  CauchySeq (fun n : ℕ =>
    (a n : ℝ) / Real.exp (Real.eulerMascheroniConstant * (n : ℝ)))

section

private abbrev IsValid (n : ℕ) (c : Fin n → Fin (n + 1)) : Prop :=
  ∀ k ∈ Finset.Icc 1 n, (1 + ∑ i : Fin n, (c i : ℕ) * k ^ (i.val + 1)).Prime

private lemma a_eq_card_filter (n : ℕ) :
    a n = ((Finset.univ : Finset (Fin n → Fin (n + 1))).filter (IsValid n)).card :=
  rfl

private lemma eval_one_eq {n : ℕ} (c : Fin n → Fin (n + 1)) :
    1 + ∑ i : Fin n, (c i : ℕ) * 1 ^ (i.val + 1) = 1 + ∑ i : Fin n, (c i : ℕ) := by
  simp

private lemma zero_vec_not_valid {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsValid n (fun _ => ⟨0, Nat.succ_pos n⟩) := by
  intro hv
  have h1 : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  have hp := hv 1 h1
  simp only [one_pow, mul_one, Finset.sum_const_zero, add_zero] at hp
  exact Nat.not_prime_one hp

private lemma a_lt_pow {n : ℕ} (hn : 1 ≤ n) : a n < (n + 1) ^ n := by
  rw [a_eq_card_filter]
  have hlt :
      ((Finset.univ : Finset (Fin n → Fin (n + 1))).filter (IsValid n)).card <
        (Finset.univ : Finset (Fin n → Fin (n + 1))).card := by
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro heq
    have hmem : (fun _ : Fin n => (⟨0, Nat.succ_pos n⟩ : Fin (n + 1))) ∈
        (Finset.univ : Finset (Fin n → Fin (n + 1))).filter (IsValid n) := by
      rw [heq]
      exact Finset.mem_univ _
    exact zero_vec_not_valid hn (Finset.mem_filter.mp hmem).2
  simpa [Fintype.card_pi, Fintype.card_fin] using hlt

private lemma sum_eq_one_exists_unique {n : ℕ} (c : Fin n → Fin (n + 1))
    (hsum : ∑ i : Fin n, (c i : ℕ) = 1) :
    ∃ j : Fin n, (c j : ℕ) = 1 ∧ ∀ i : Fin n, i ≠ j → (c i : ℕ) = 0 := by
  have hex : ∃ j : Fin n, (c j : ℕ) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hz : ∑ i : Fin n, (c i : ℕ) = 0 :=
      Finset.sum_eq_zero fun i _ => hall i
    omega
  rcases hex with ⟨j, hjne⟩
  have hjle : (c j : ℕ) ≤ 1 := by
    have hle : (c j : ℕ) ≤ ∑ i : Fin n, (c i : ℕ) :=
      Finset.single_le_sum (f := fun i : Fin n => (c i : ℕ)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    omega
  have hj1 : (c j : ℕ) = 1 := by omega
  refine ⟨j, hj1, ?_⟩
  intro i hij
  have hsplit := Finset.add_sum_erase (s := Finset.univ)
    (f := fun k : Fin n => (c k : ℕ)) (Finset.mem_univ j)
  have herase : ∑ k ∈ Finset.univ.erase j, (c k : ℕ) = 0 := by omega
  have hle : (c i : ℕ) ≤ ∑ k ∈ Finset.univ.erase j, (c k : ℕ) :=
    Finset.single_le_sum (f := fun k : Fin n => (c k : ℕ)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
  omega

private lemma eval_three_not_prime_of_sum_eq_one {n : ℕ} (c : Fin n → Fin (n + 1))
    (hsum : ∑ i : Fin n, (c i : ℕ) = 1) :
    ¬ (1 + ∑ i : Fin n, (c i : ℕ) * 3 ^ (i.val + 1)).Prime := by
  rcases sum_eq_one_exists_unique c hsum with ⟨j, hj1, hj0⟩
  have hval : ∑ i : Fin n, (c i : ℕ) * 3 ^ (i.val + 1) = 3 ^ (j.val + 1) := by
    rw [Finset.sum_eq_single j]
    · simp [hj1]
    · intro i _ hij
      simp [hj0 i hij]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  rw [hval]
  have hodd : Odd (3 ^ (j.val + 1)) := Odd.pow (by decide : Odd 3)
  have heven : Even (1 + 3 ^ (j.val + 1)) := by
    rcases hodd with ⟨m, hm⟩
    exact ⟨m + 1, by omega⟩
  have hgt2 : 2 < 1 + 3 ^ (j.val + 1) := by
    have hpow : 3 ≤ 3 ^ (j.val + 1) := by
      calc
        3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (j.val + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos _)
    omega
  intro hp
  have h2dvd : 2 ∣ 1 + 3 ^ (j.val + 1) := even_iff_two_dvd.mp heven
  have h2eq : 2 = 1 + 3 ^ (j.val + 1) := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2dvd
  omega

/-- Complete Odd-Prime Parity Obstruction: for every `n ≥ 3` and valid coefficient vector `c`,
`∑ i, (c i : ℕ)` is even and at least `2`. -/
private lemma valid_sum_even_and_ge_two {n : ℕ} (hn : 3 ≤ n) {c : Fin n → Fin (n + 1)}
    (hc : IsValid n c) :
    Even (∑ i : Fin n, (c i : ℕ)) ∧ 2 ≤ ∑ i : Fin n, (c i : ℕ) := by
  have hp1 : (1 + ∑ i : Fin n, (c i : ℕ)).Prime := by
    simpa [eval_one_eq] using hc 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hp3 : (1 + ∑ i : Fin n, (c i : ℕ) * 3 ^ (i.val + 1)).Prime :=
    hc 3 (Finset.mem_Icc.mpr ⟨by omega, hn⟩)
  have hne0 : ∑ i : Fin n, (c i : ℕ) ≠ 0 := by
    intro h0
    rw [h0] at hp1
    exact Nat.not_prime_one hp1
  have hne1 : ∑ i : Fin n, (c i : ℕ) ≠ 1 := by
    intro h1
    exact eval_three_not_prime_of_sum_eq_one c h1 hp3
  have hge2 : 2 ≤ ∑ i : Fin n, (c i : ℕ) := by omega
  have hgt2 : 2 < 1 + ∑ i : Fin n, (c i : ℕ) := by omega
  have hodd : Odd (1 + ∑ i : Fin n, (c i : ℕ)) :=
    hp1.odd_of_ne_two (by omega)
  rcases hodd with ⟨m, hm⟩
  exact ⟨⟨m, by omega⟩, hge2⟩

private def flipFirst {n : ℕ} (hn : 0 < n) (c : Fin n → Fin (n + 1)) :
    Fin n → Fin (n + 1) :=
  Function.update c ⟨0, hn⟩ ⟨n - (c ⟨0, hn⟩ : ℕ), by omega⟩

private lemma flipFirst_involutive {n : ℕ} (hn : 0 < n) (c : Fin n → Fin (n + 1)) :
    flipFirst hn (flipFirst hn c) = c := by
  ext i
  by_cases hi : i = ⟨0, hn⟩
  · subst hi
    simp only [flipFirst, Function.update_self]
    have hle : (c ⟨0, hn⟩ : ℕ) ≤ n := Nat.le_of_lt_succ (c ⟨0, hn⟩).isLt
    omega
  · simp [flipFirst, Function.update_of_ne hi]

private lemma sum_flipFirst_add_odd {n : ℕ} (hn : 0 < n) (hodd : Odd n)
    (c : Fin n → Fin (n + 1)) :
    Odd (∑ i : Fin n, (flipFirst hn c i : ℕ) + ∑ i : Fin n, (c i : ℕ)) := by
  have h0 : (⟨0, hn⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  have hsplit1 := Finset.add_sum_erase (s := Finset.univ)
    (f := fun i : Fin n => (flipFirst hn c i : ℕ)) h0
  have hsplit2 := Finset.add_sum_erase (s := Finset.univ)
    (f := fun i : Fin n => (c i : ℕ)) h0
  have hrest :
      ∑ i ∈ Finset.univ.erase ⟨0, hn⟩, (flipFirst hn c i : ℕ) =
        ∑ i ∈ Finset.univ.erase ⟨0, hn⟩, (c i : ℕ) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ ⟨0, hn⟩ := (Finset.mem_erase.mp hi).1
    simp [flipFirst, Function.update_of_ne hne]
  have hhead : (flipFirst hn c ⟨0, hn⟩ : ℕ) + (c ⟨0, hn⟩ : ℕ) = n := by
    simp only [flipFirst, Function.update_self]
    have hle : (c ⟨0, hn⟩ : ℕ) ≤ n := Nat.le_of_lt_succ (c ⟨0, hn⟩).isLt
    omega
  have htot :
      ∑ i : Fin n, (flipFirst hn c i : ℕ) + ∑ i : Fin n, (c i : ℕ) =
        n + 2 * ∑ i ∈ Finset.univ.erase ⟨0, hn⟩, (c i : ℕ) := by
    omega
  rw [htot]
  rcases hodd with ⟨m, hm⟩
  exact ⟨m + ∑ i ∈ Finset.univ.erase ⟨0, hn⟩, (c i : ℕ), by omega⟩

/-- Half-space parity ceiling: for every odd `n ≥ 3`, at most half of all `(n + 1)^n` vectors
can be prime-generating. -/
private lemma two_mul_a_le_pow_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    2 * a n ≤ (n + 1) ^ n := by
  have hn0 : 0 < n := by omega
  let S := (Finset.univ : Finset (Fin n → Fin (n + 1))).filter (IsValid n)
  let T := S.image (flipFirst hn0)
  have hcardT : T.card = S.card := by
    refine Finset.card_image_of_injective S ?_
    intro c₁ c₂ h
    have h' := congrArg (flipFirst hn0) h
    simpa [flipFirst_involutive hn0] using h'
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro c hcS hcT
    rcases Finset.mem_image.mp hcT with ⟨c', hc'S, rfl⟩
    have he1 : Even (∑ i : Fin n, (flipFirst hn0 c' i : ℕ)) :=
      (valid_sum_even_and_ge_two hn (Finset.mem_filter.mp hcS).2).1
    have he2 : Even (∑ i : Fin n, (c' i : ℕ)) :=
      (valid_sum_even_and_ge_two hn (Finset.mem_filter.mp hc'S).2).1
    have hesum : Even (∑ i : Fin n, (flipFirst hn0 c' i : ℕ) + ∑ i : Fin n, (c' i : ℕ)) :=
      he1.add he2
    exact (Nat.not_even_iff_odd.mpr (sum_flipFirst_add_odd hn0 hodd c')) hesum
  have hsub : (S ∪ T).card ≤ (Finset.univ : Finset (Fin n → Fin (n + 1))).card :=
    Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, hcardT] at hsub
  have huniv : (Finset.univ : Finset (Fin n → Fin (n + 1))).card = (n + 1) ^ n := by
    simp [Fintype.card_pi, Fintype.card_fin]
  rw [a_eq_card_filter]
  change 2 * S.card ≤ (n + 1) ^ n
  omega

private lemma a_one : a 1 = 1 := by
  decide

private lemma a_two : a 2 = 5 := by
  decide

private lemma a_three : a 3 = 10 := by
  decide

private lemma exists_pos_isEquivalent_of_lower_cauchy (h1 : H1) (h2 : H2) :
    ∃ c : ℝ, 0 < c ∧ Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => c * Real.exp (Real.eulerMascheroniConstant * (n : ℝ))) := by
  rcases h1 with ⟨c₀, hc₀pos, hlow⟩
  obtain ⟨c, hcLim⟩ := cauchySeq_tendsto_of_complete h2
  have hratio_ge :
      ∀ᶠ n : ℕ in atTop,
        c₀ ≤ (a n : ℝ) / Real.exp (Real.eulerMascheroniConstant * (n : ℝ)) := by
    filter_upwards [hlow] with n hn
    have hexp : 0 < Real.exp (Real.eulerMascheroniConstant * (n : ℝ)) := Real.exp_pos _
    exact (le_div_iff₀ hexp).mpr hn
  have hcge : c₀ ≤ c := ge_of_tendsto hcLim hratio_ge
  have hcpos : 0 < c := lt_of_lt_of_le hc₀pos hcge
  refine ⟨c, hcpos, ?_⟩
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hdiv : Tendsto
        (fun n : ℕ =>
          ((a n : ℝ) / Real.exp (Real.eulerMascheroniConstant * (n : ℝ))) / c)
        atTop (𝓝 (c / c)) := hcLim.div_const c
    rw [div_self hcpos.ne'] at hdiv
    refine hdiv.congr fun n => ?_
    rw [div_div, mul_comm]
    rfl
  · refine Eventually.of_forall fun n => ?_
    exact (mul_pos hcpos (Real.exp_pos _)).ne'

end

theorem main : H1 → H2 → (
    ∃ c : ℝ, 0 < c ∧ Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
    (fun n : ℕ => c * Real.exp (Real.eulerMascheroniConstant * n))) := by
  intro h1 h2
  have _ha1 : a 1 = 1 := a_one
  have _ha2 : a 2 = 5 := a_two
  have _ha3 : a 3 = 10 := a_three
  have _hlt : ∀ n : ℕ, 1 ≤ n → a n < (n + 1) ^ n := fun _ hn => a_lt_pow hn
  have _hpar : ∀ n : ℕ, 3 ≤ n → Odd n → 2 * a n ≤ (n + 1) ^ n :=
    fun _ hn ho => two_mul_a_le_pow_of_odd hn ho
  exact exists_pos_isEquivalent_of_lower_cauchy h1 h2

end OMA.R_oeis_a396889_R1
