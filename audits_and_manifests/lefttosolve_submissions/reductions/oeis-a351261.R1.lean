import OMAStatements.S_oeis_a351261
import Mathlib

namespace OMA.R_oeis_a351261_R1

open scoped BigOperators

private lemma ad_zero : OMA.S_oeis_a351261.ad 0 = 0 := by
  simp [OMA.S_oeis_a351261.ad]

private lemma ad_one : OMA.S_oeis_a351261.ad 1 = 0 := by
  simp [OMA.S_oeis_a351261.ad]

private lemma ad_prime {p : ℕ} (hp : p.Prime) : OMA.S_oeis_a351261.ad p = 1 := by
  unfold OMA.S_oeis_a351261.ad
  rw [hp.primeFactors, Finset.sum_singleton, hp.factorization_self, Nat.div_self hp.pos, mul_one]

/-- Coprime Leibniz rule for the arithmetic derivative `ad`. -/
theorem ad_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    OMA.S_oeis_a351261.ad (a * b) =
      OMA.S_oeis_a351261.ad a * b + a * OMA.S_oeis_a351261.ad b := by
  unfold OMA.S_oeis_a351261.ad
  rw [Nat.primeFactors_mul ha hb]
  have hdisj : Disjoint a.primeFactors b.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpa hpb
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpa
    have hd1 : p ∣ a := Nat.dvd_of_mem_primeFactors hpa
    have hd2 : p ∣ b := Nat.dvd_of_mem_primeFactors hpb
    have hd12 : p ∣ Nat.gcd a b := Nat.dvd_gcd hd1 hd2
    rw [hcop.gcd_eq_one] at hd12
    exact hp.not_dvd_one hd12
  rw [Finset.sum_union hdisj, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun p hp => ?_)
    have hpa : p ∣ a := Nat.dvd_of_mem_primeFactors hp
    have hpnotb : p ∉ b.primeFactors := Finset.disjoint_left.mp hdisj hp
    have hnb : ¬ p ∣ b := by
      intro hpb
      exact hpnotb (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpb, hb⟩)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnb, add_zero, ← Nat.div_mul_right_comm hpa, mul_assoc]
  · refine Finset.sum_congr rfl (fun p hp => ?_)
    have hpb : p ∣ b := Nat.dvd_of_mem_primeFactors hp
    have hpnota : p ∉ a.primeFactors := Finset.disjoint_right.mp hdisj hp
    have hna : ¬ p ∣ a := by
      intro hpa
      exact hpnota (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpa, ha⟩)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hna, zero_add, Nat.mul_div_assoc a hpb]
    ring

/-- For any finite set of primes `S`, `∏ p ∈ S, p` is squarefree and its arithmetic-derivative
ratio equals the sum of reciprocals of `S`. -/
theorem ad_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) ∧ (∏ p ∈ S, p) ≠ 0 ∧
      ((OMA.S_oeis_a351261.ad (∏ p ∈ S, p) : ℕ) : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) =
        ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨squarefree_one, by norm_num, ?_⟩
    simp [ad_one]
  | @insert p s hps ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rcases ih hs with ⟨hsqf, hne, hratio⟩
    set M : ℕ := ∏ q ∈ s, q
    have hcop : p.Coprime M := by
      refine Nat.Coprime.prod_right (fun q hq => ?_)
      have hq' : q.Prime := hs q hq
      have hnepq : p ≠ q := fun heq => hps (heq ▸ hq)
      exact (Nat.coprime_primes hp hq').mpr hnepq
    rw [Finset.prod_insert hps, Finset.sum_insert hps]
    refine ⟨(Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hsqf⟩, mul_ne_zero hp.ne_zero hne, ?_⟩
    rw [ad_mul_of_coprime hp.ne_zero hne hcop, ad_prime hp, one_mul]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne
    have hcalc : ((M : ℝ) + (p : ℝ) * (OMA.S_oeis_a351261.ad M : ℝ)) / ((p : ℝ) * (M : ℝ)) =
        (1 : ℝ) / (p : ℝ) + (OMA.S_oeis_a351261.ad M : ℝ) / (M : ℝ) := by
      field_simp [hpR, hMR]
    rw [hcalc, hratio]

private lemma ad_iter_zero_of_ge_three {x : ℕ} (had : (OMA.S_oeis_a351261.ad x).Prime) :
    ∀ k : ℕ, 3 ≤ k → OMA.S_oeis_a351261.ad^[k] x = 0 := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  induction m with
  | zero =>
    change OMA.S_oeis_a351261.ad (OMA.S_oeis_a351261.ad (OMA.S_oeis_a351261.ad x)) = 0
    rw [ad_prime had, ad_one]
  | succ m ih =>
    rw [show m + 1 + 3 = (m + 3) + 1 by omega, Function.iterate_succ_apply',
      ih (by omega), ad_zero]

/-- Three-step extinction and `pathMax` lower bound when `ad x` is prime. -/
theorem reachesZero_and_ad_le_pathMax {x : ℕ} (had : (OMA.S_oeis_a351261.ad x).Prime) :
    OMA.S_oeis_a351261.ReachesZero x ∧
      OMA.S_oeis_a351261.ad x ≤ OMA.S_oeis_a351261.pathMax x := by
  have h3 : OMA.S_oeis_a351261.ad^[3] x = 0 := ad_iter_zero_of_ge_three had 3 le_rfl
  refine ⟨⟨3, by omega, h3⟩, ?_⟩
  unfold OMA.S_oeis_a351261.pathMax
  have hbdd : BddAbove (Set.range fun k => OMA.S_oeis_a351261.ad^[k] x) := by
    refine ⟨max x (max (OMA.S_oeis_a351261.ad x) 1), ?_⟩
    rintro y ⟨k, rfl⟩
    match k with
    | 0 => simp
    | 1 => simp
    | 2 =>
      change OMA.S_oeis_a351261.ad (OMA.S_oeis_a351261.ad x) ≤ _
      rw [ad_prime had]
      omega
    | k + 3 =>
      dsimp only
      rw [ad_iter_zero_of_ge_three had (k + 3) (by omega)]
      exact Nat.zero_le _
  exact le_csSup hbdd ⟨1, rfl⟩

def H1 : Prop :=
  ∀ C : ℝ, ∃ N : ℕ, 2 ≤ N ∧
    C < ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)

def H2 : Prop :=
  ∀ M : ℕ, Squarefree M → 2 ∣ M →
    ∃ q : ℕ, q.Prime ∧ ¬ q ∣ M ∧ (OMA.S_oeis_a351261.ad M * q + M).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351261.main := by
  intro h1 h2 C
  rcases h1 C with ⟨N, hN2, hC⟩
  set S : Finset ℕ := (Finset.Icc 2 N).filter Nat.Prime
  have hS : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  rcases ad_prod_primes S hS with ⟨hsqf, hMne, hratio⟩
  set M : ℕ := ∏ p ∈ S, p
  have h2mem : 2 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hN2⟩, Nat.prime_two⟩
  have h2dvd : 2 ∣ M := Finset.dvd_prod_of_mem (fun p => p) h2mem
  rcases h2 M hsqf h2dvd with ⟨q, hq, hqndvd, hprime⟩
  have hcop : M.Coprime q := (hq.coprime_iff_not_dvd.mpr hqndvd).symm
  have hadMq : OMA.S_oeis_a351261.ad (M * q) = OMA.S_oeis_a351261.ad M * q + M := by
    rw [ad_mul_of_coprime hMne hq.ne_zero hcop, ad_prime hq, mul_one]
  have hadPrime : (OMA.S_oeis_a351261.ad (M * q)).Prime := hadMq.symm ▸ hprime
  rcases reachesZero_and_ad_le_pathMax hadPrime with ⟨hreach, hle⟩
  have hMpos : 0 < M := Nat.pos_of_ne_zero hMne
  have hx1 : 1 ≤ M * q := Nat.mul_pos hMpos hq.pos
  refine ⟨M * q, hx1, hreach, ?_⟩
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  have hCM : C * (M : ℝ) < (OMA.S_oeis_a351261.ad M : ℝ) := by
    rw [← hratio] at hC
    exact (lt_div_iff₀ hMposR).mp hC
  have hCMq : C * ((M * q : ℕ) : ℝ) < (OMA.S_oeis_a351261.ad (M * q) : ℝ) := by
    rw [hadMq]
    push_cast
    have hmul : C * (M : ℝ) * (q : ℝ) < (OMA.S_oeis_a351261.ad M : ℝ) * (q : ℝ) :=
      mul_lt_mul_of_pos_right hCM hqposR
    linarith
  have hleR : (OMA.S_oeis_a351261.ad (M * q) : ℝ) ≤ (OMA.S_oeis_a351261.pathMax (M * q) : ℝ) := by
    exact_mod_cast hle
  exact hCMq.trans_le hleR

end OMA.R_oeis_a351261_R1
