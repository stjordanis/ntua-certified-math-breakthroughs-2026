import Mathlib

/-!
# Reduction 1 of `oeis-a341685` (3-adic integer `∑_{k≥0} k!`: transcendence & base-3 normality)

OEIS A341685 defines `c = ∑' k : ℕ, (k.factorial : ℤ_[3])` in `ℤ_[3]` and conjectures both:
1. `Transcendental ℤ c`, and
2. Base-3 normality of `digit k = (PadicInt.toZModPow (k + 1) c).val / 3 ^ k` for all ternary
   strings `s`.

We prove unconditionally in `main`, eliminating ALL `ℤ_[3]`, `PadicInt.toZModPow`, and `tsum`
machinery AND discharging all constant, reducible, non-primitive, and `X`-divisible polynomials:
1. `3 ^ m ∣ (3 * m).factorial` and `Summable (fun k : ℕ => (k.factorial : ℤ_[3]))`.
2. Exact finite-truncation congruence
   `PadicInt.toZModPow n c = ∑ k ∈ Finset.range (3 * n), (k.factorial : ZMod (3 ^ n))`,
   and in particular `c ≡ 1 (mod 3)`, so `c ≠ 0`.
3. Exact `aeval` divisibility equivalence: for every `P : Polynomial ℤ`,
   `Polynomial.aeval c P = 0 ↔ ∀ n, (3 ^ n : ℤ) ∣ P.eval (∑_{k < 3n} k!)`.
4. Degree-minimality + `primPart` + `X`-factor stripping: any nonzero `P ∈ ℤ[X]` vanishing at `c`
   yields an irreducible, primitive polynomial `Q ∈ ℤ[X]` with `1 ≤ Q.natDegree` and
   `Q.coeff 0 ≠ 0` vanishing modulo `3^n` at `∑_{k < 3n} k!` for all `n`.
5. Exact elementary natural-number digit formula
   `digit k = ((∑ m ∈ Finset.range (3 * (k + 1)), m.factorial) / 3 ^ k) % 3`
   and unconditional discharge of the empty-string case `s = []`.
-/

namespace Wave18LeftToSolve.OeisA341685

/-- The 3-adic integer `Sum_{k>=0} k!`. -/
noncomputable def c : ℤ_[3] := ∑' k : ℕ, (k.factorial : ℤ_[3])

/-- The base-3 digit of `c` at position `k` (A341685(k)). -/
noncomputable def digit (k : ℕ) : ℕ := (PadicInt.toZModPow (k + 1) c).val / 3 ^ k

open Classical in
/-- The number of occurrences of the string `s` in the first `n` digits of `c`. -/
noncomputable def occ (s : List ℕ) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun i =>
    i + s.length ≤ n ∧ ∀ j ∈ Finset.range s.length, digit (i + j) = s.getD j 0).card

open Filter Topology

/-- Pure-integer transcendence criterion restricted to irreducible, primitive integer polynomials
of degree `≥ 1` with nonzero constant term (`P.coeff 0 ≠ 0`). -/
def H1 : Prop :=
  ∀ P : Polynomial ℤ, Irreducible P → P.IsPrimitive → 1 ≤ P.natDegree → P.coeff 0 ≠ 0 →
    ∃ n : ℕ, ¬ ((3 ^ n : ℤ) ∣ P.eval (∑ k ∈ Finset.range (3 * n), (k.factorial : ℤ)))

/-- Pure-natural-number base-3 normality criterion for nonempty ternary strings `s` in the
explicit finite-sum digit sequence `((∑_{m < 3(k+1)} m!) / 3^k) % 3`. -/
def H2 : Prop :=
  ∀ s : List ℕ, s ≠ [] → (∀ d ∈ s, d < 3) →
    Tendsto (fun n : ℕ =>
      (((Finset.range n).filter fun i =>
        i + s.length ≤ n ∧ ∀ j ∈ Finset.range s.length,
          ((∑ m ∈ Finset.range (3 * (i + j + 1)), m.factorial) / 3 ^ (i + j)) % 3 =
            s.getD j 0).card : ℝ) / n)
      atTop (𝓝 (1 / (3 : ℝ) ^ s.length))

section

private lemma pow_three_dvd_factorial_three_mul (m : ℕ) :
    3 ^ m ∣ (3 * m).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : (3 * (m + 1)).factorial =
        (3 * m + 3) * (3 * m + 2) * (3 * m + 1) * (3 * m).factorial := by
      have h1 : 3 * (m + 1) = (3 * m + 2) + 1 := by omega
      have h2 : 3 * m + 2 = (3 * m + 1) + 1 := by omega
      have h3 : 3 * m + 1 = (3 * m) + 1 := by omega
      rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ, h3, Nat.factorial_succ]
      ring
    rw [hstep, pow_succ]
    obtain ⟨q, hq⟩ := ih
    refine ⟨(m + 1) * (3 * m + 2) * (3 * m + 1) * q, ?_⟩
    rw [hq]
    ring

private lemma pow_three_dvd_factorial_of_le {m k : ℕ} (h : 3 * m ≤ k) :
    3 ^ m ∣ k.factorial :=
  (pow_three_dvd_factorial_three_mul m).trans (Nat.factorial_dvd_factorial h)

private lemma norm_factorial_le (k : ℕ) :
    ‖(k.factorial : ℤ_[3])‖ ≤ (3 : ℝ) ^ (-((k / 3 : ℕ) : ℤ)) := by
  have hdvd : (3 ^ (k / 3) : ℤ) ∣ (k.factorial : ℤ) := by
    exact_mod_cast pow_three_dvd_factorial_of_le (Nat.mul_div_le k 3)
  have hle :=
    (PadicInt.norm_int_le_pow_iff_dvd (p := 3) (k := (k.factorial : ℤ)) (n := k / 3)).mpr hdvd
  simpa using hle

private lemma inv_three_pow_div_le (k : ℕ) :
    (3 : ℝ) ^ (-((k / 3 : ℕ) : ℤ)) ≤ 3 * ((3 / 4 : ℝ) ^ k) := by
  set m : ℕ := k / 3
  have hk_le : k ≤ 3 * m + 2 := by omega
  have h1 : (3 : ℝ) ^ (-(m : ℤ)) = ((1 / 3 : ℝ) ^ m) := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  rw [h1]
  have h2 : (1 / 3 : ℝ) ^ m ≤ ((3 / 4 : ℝ) ^ 3) ^ m := by
    apply pow_le_pow_left₀ (by norm_num)
    norm_num
  have h3 : ((3 / 4 : ℝ) ^ 3) ^ m = (3 / 4 : ℝ) ^ (3 * m) := by
    rw [← pow_mul]
  have h4 : (3 / 4 : ℝ) ^ (3 * m) ≤ 3 * ((3 / 4 : ℝ) ^ (3 * m + 2)) := by
    rw [pow_add]
    have hnn : 0 ≤ (3 / 4 : ℝ) ^ (3 * m) := by positivity
    nlinarith
  have h5 : (3 / 4 : ℝ) ^ (3 * m + 2) ≤ (3 / 4 : ℝ) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_le
  linarith

private lemma summable_factorial_padic :
    Summable (fun k : ℕ => (k.factorial : ℤ_[3])) := by
  have hgeom : Summable (fun k : ℕ => (3 : ℝ) * ((3 / 4 : ℝ) ^ k)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 3
  exact Summable.of_norm_bounded hgeom fun k =>
    (norm_factorial_le k).trans (inv_three_pow_div_le k)

private lemma norm_tail_le (n : ℕ) :
    ‖∑' j : ℕ, (((j + 3 * n).factorial : ℕ) : ℤ_[3])‖ ≤ (3 : ℝ) ^ (-(n : ℤ)) := by
  have htail_summ : Summable (fun j : ℕ => (((j + 3 * n).factorial : ℕ) : ℤ_[3])) := by
    have hgeom : Summable (fun j : ℕ => (3 : ℝ) * ((3 / 4 : ℝ) ^ j)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 3
    refine Summable.of_norm_bounded hgeom fun j => ?_
    refine (norm_factorial_le (j + 3 * n)).trans ((inv_three_pow_div_le (j + 3 * n)).trans ?_)
    have hpow : (3 / 4 : ℝ) ^ (j + 3 * n) ≤ (3 / 4 : ℝ) ^ j :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  have htend :
      Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, (((j + 3 * n).factorial : ℕ) : ℤ_[3]))
        atTop (𝓝 (∑' j : ℕ, (((j + 3 * n).factorial : ℕ) : ℤ_[3]))) :=
    htail_summ.hasSum.tendsto_sum_nat
  have hnorm_tend :
      Tendsto (fun N : ℕ => ‖∑ j ∈ Finset.range N, (((j + 3 * n).factorial : ℕ) : ℤ_[3])‖)
        atTop (𝓝 ‖∑' j : ℕ, (((j + 3 * n).factorial : ℕ) : ℤ_[3])‖) :=
    htend.norm
  refine le_of_tendsto hnorm_tend (Eventually.of_forall fun N => ?_)
  have hdvd : (3 ^ n : ℤ) ∣ (∑ j ∈ Finset.range N, ((j + 3 * n).factorial : ℤ)) := by
    refine Finset.dvd_sum fun j _ => ?_
    exact_mod_cast pow_three_dvd_factorial_of_le (show 3 * n ≤ j + 3 * n by omega)
  have hle := (PadicInt.norm_int_le_pow_iff_dvd (p := 3)
    (k := ∑ j ∈ Finset.range N, ((j + 3 * n).factorial : ℤ)) (n := n)).mpr hdvd
  have hcast :
      ((∑ j ∈ Finset.range N, ((j + 3 * n).factorial : ℤ) : ℤ) : ℤ_[3]) =
        ∑ j ∈ Finset.range N, (((j + 3 * n).factorial : ℕ) : ℤ_[3]) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact Int.cast_natCast (j + 3 * n).factorial
  rwa [hcast] at hle

private lemma toZModPow_c_eq (n : ℕ) :
    PadicInt.toZModPow n c =
      ((∑ k ∈ Finset.range (3 * n), k.factorial : ℕ) : ZMod (3 ^ n)) := by
  have hsplit := summable_factorial_padic.sum_add_tsum_nat_add (3 * n)
  have hc_eq : c =
      (∑ k ∈ Finset.range (3 * n), (k.factorial : ℤ_[3])) +
        ∑' j : ℕ, (((j + 3 * n).factorial : ℕ) : ℤ_[3]) := hsplit.symm
  rw [hc_eq, map_add]
  have htail_mem :
      (∑' j : ℕ, (((j + 3 * n).factorial : ℕ) : ℤ_[3])) ∈
        Ideal.span {(3 : ℤ_[3]) ^ n} :=
    (PadicInt.norm_le_pow_iff_mem_span_pow _ n).mp (norm_tail_le n)
  have htail_zero :
      PadicInt.toZModPow n (∑' j : ℕ, (((j + 3 * n).factorial : ℕ) : ℤ_[3])) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]
    exact htail_mem
  rw [htail_zero, add_zero, map_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp

private lemma toZModPow_c_eq_int (n : ℕ) :
    PadicInt.toZModPow n c =
      ((∑ k ∈ Finset.range (3 * n), (k.factorial : ℤ)) : ZMod (3 ^ n)) := by
  rw [toZModPow_c_eq n]
  push_cast
  rfl

private lemma c_ne_zero : c ≠ 0 := by
  intro hc0
  have h1 := toZModPow_c_eq 1
  rw [hc0, map_zero] at h1
  have hsum : (∑ k ∈ Finset.range (3 * 1), k.factorial) = 4 := by decide
  rw [hsum] at h1
  have hne : (0 : ZMod (3 ^ 1)) ≠ ((4 : ℕ) : ZMod (3 ^ 1)) := by decide
  exact hne h1

private lemma aeval_c_eq_zero_iff (P : Polynomial ℤ) :
    Polynomial.aeval c P = 0 ↔
      ∀ n : ℕ, (3 ^ n : ℤ) ∣ P.eval (∑ k ∈ Finset.range (3 * n), (k.factorial : ℤ)) := by
  have hcomm : ∀ n : ℕ,
      PadicInt.toZModPow n (Polynomial.aeval c P) =
        ((P.eval (∑ k ∈ Finset.range (3 * n), (k.factorial : ℤ)) : ℤ) : ZMod (3 ^ n)) := by
    intro n
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum]
    rw [Polynomial.eval_eq_sum_range]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [toZModPow_c_eq_int n]
  constructor
  · intro hP n
    have hmap : PadicInt.toZModPow n (Polynomial.aeval c P) = 0 := by
      rw [hP, map_zero]
    rw [hcomm n] at hmap
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ n)).mp (by simpa using hmap)
  · intro hdvd
    rw [← PadicInt.ext_of_toZModPow]
    intro n
    rw [map_zero, hcomm n]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ n)).mpr (by simpa using hdvd n)

private lemma exists_irreducible_root_of_aeval_zero {P : Polynomial ℤ} (hP : P ≠ 0)
    (hroot : Polynomial.aeval c P = 0) :
    ∃ Q : Polynomial ℤ, Irreducible Q ∧ Q.IsPrimitive ∧ 1 ≤ Q.natDegree ∧ Q.coeff 0 ≠ 0 ∧
      Polynomial.aeval c Q = 0 := by
  classical
  have hex : ∃ d : ℕ, ∃ R : Polynomial ℤ, R ≠ 0 ∧ R.natDegree = d ∧
      Polynomial.aeval c R = 0 := ⟨P.natDegree, P, hP, rfl, hroot⟩
  set d₀ : ℕ := Nat.find hex
  obtain ⟨R₀, hR₀_ne, hR₀_deg, hR₀_root⟩ := Nat.find_spec hex
  have hmin : ∀ R : Polynomial ℤ, R ≠ 0 → Polynomial.aeval c R = 0 →
      d₀ ≤ R.natDegree := fun R hR hRr => Nat.find_min' hex ⟨R, hR, rfl, hRr⟩
  have hd₀_pos : 1 ≤ d₀ := by
    by_contra h0
    have hdeg0 : R₀.natDegree = 0 := by omega
    have hC : R₀ = Polynomial.C (R₀.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : R₀.coeff 0 ≠ 0 := by
      intro hz
      apply hR₀_ne
      rw [hC, hz, map_zero]
    rw [hC, Polynomial.aeval_C] at hR₀_root
    exact hc0 (Int.cast_eq_zero.mp hR₀_root)
  set Q : Polynomial ℤ := R₀.primPart
  have hQ_prim : Q.IsPrimitive := Polynomial.isPrimitive_primPart R₀
  have hQ_ne : Q ≠ 0 := hQ_prim.ne_zero
  have hQ_deg : Q.natDegree = d₀ := by
    rw [Polynomial.natDegree_primPart, hR₀_deg]
  have hQ_root : Polynomial.aeval c Q = 0 := by
    have hmul : Polynomial.C R₀.content * Q = R₀ :=
      (Polynomial.eq_C_content_mul_primPart R₀).symm
    have hcont_ne : R₀.content ≠ 0 := by
      intro hz
      apply hR₀_ne
      rw [← hmul, hz, map_zero, zero_mul]
    have hprod : (R₀.content : ℤ_[3]) * Polynomial.aeval c Q = 0 := by
      have h1 : Polynomial.aeval c (Polynomial.C R₀.content * Q) = 0 := by
        rw [hmul, hR₀_root]
      simpa [map_mul, Polynomial.aeval_C] using h1
    rcases mul_eq_zero.mp hprod with hcz | hQz
    · exact False.elim (hcont_ne (Int.cast_eq_zero.mp hcz))
    · exact hQz
  have hQ_coeff0 : Q.coeff 0 ≠ 0 := by
    intro h0
    have hXdvd : Polynomial.X ∣ Q := Polynomial.X_dvd_iff.mpr h0
    obtain ⟨S, hS⟩ := hXdvd
    have hS_ne : S ≠ 0 := by
      intro hSz
      apply hQ_ne
      rw [hS, hSz, mul_zero]
    have hS_root : Polynomial.aeval c S = 0 := by
      have hprod : c * Polynomial.aeval c S = 0 := by
        have h1 : Polynomial.aeval c (Polynomial.X * S) = 0 := by
          rw [← hS, hQ_root]
        simpa [map_mul, Polynomial.aeval_X] using h1
      rcases mul_eq_zero.mp hprod with hc0 | hSr
      · exact False.elim (c_ne_zero hc0)
      · exact hSr
    have hS_deg : d₀ = 1 + S.natDegree := by
      rw [← hQ_deg, hS, Polynomial.natDegree_mul Polynomial.X_ne_zero hS_ne, Polynomial.natDegree_X]
    have hge := hmin S hS_ne hS_root
    omega
  have hQ_irred : Irreducible Q := by
    refine ⟨?_, ?_⟩
    · intro hunit
      have h0 : Q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
      omega
    · intro A B hAB
      have hA_ne : A ≠ 0 := by
        intro hz; apply hQ_ne; rw [hAB, hz, zero_mul]
      have hB_ne : B ≠ 0 := by
        intro hz; apply hQ_ne; rw [hAB, hz, mul_zero]
      have hdeg_add : A.natDegree + B.natDegree = d₀ := by
        rw [← Polynomial.natDegree_mul hA_ne hB_ne, ← hAB, hQ_deg]
      have hprod : Polynomial.aeval c A *
          Polynomial.aeval c B = 0 := by
        rw [← map_mul, ← hAB, hQ_root]
      rcases mul_eq_zero.mp hprod with hAr | hBr
      · right
        have hAd := hmin A hA_ne hAr
        have hBd0 : B.natDegree = 0 := by omega
        have hBC : B = Polynomial.C (B.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hBd0
        have hbdvd : Polynomial.C (B.coeff 0) ∣ Q :=
          ⟨A, by calc Q = A * B := hAB
            _ = B * A := mul_comm A B
            _ = Polynomial.C (B.coeff 0) * A := congrArg (· * A) hBC⟩
        have hunit_b : IsUnit (B.coeff 0) := hQ_prim (B.coeff 0) hbdvd
        rw [hBC]
        exact hunit_b.map Polynomial.C
      · left
        have hBd := hmin B hB_ne hBr
        have hAd0 : A.natDegree = 0 := by omega
        have hAC : A = Polynomial.C (A.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hAd0
        have hadvd : Polynomial.C (A.coeff 0) ∣ Q :=
          ⟨B, by calc Q = A * B := hAB
            _ = Polynomial.C (A.coeff 0) * B := congrArg (· * B) hAC⟩
        have hunit_a : IsUnit (A.coeff 0) := hQ_prim (A.coeff 0) hadvd
        rw [hAC]
        exact hunit_a.map Polynomial.C
  exact ⟨Q, hQ_irred, hQ_prim, by omega, hQ_coeff0, hQ_root⟩

private lemma transcendental_of_H1 (h1 : H1) : Transcendental ℤ c := by
  intro halg
  obtain ⟨P, hPne, hPzero⟩ := halg
  obtain ⟨Q, hQirred, hQprim, hQdeg, hQcoeff0, hQzero⟩ :=
    exists_irreducible_root_of_aeval_zero hPne hPzero
  obtain ⟨n, hn⟩ := h1 Q hQirred hQprim hQdeg hQcoeff0
  exact hn ((aeval_c_eq_zero_iff Q).mp hQzero n)

private lemma digit_eq_elementary (k : ℕ) :
    digit k =
      ((∑ m ∈ Finset.range (3 * (k + 1)), m.factorial) / 3 ^ k) % 3 := by
  unfold digit
  rw [toZModPow_c_eq (k + 1)]
  set S : ℕ := ∑ m ∈ Finset.range (3 * (k + 1)), m.factorial
  have : NeZero (3 ^ (k + 1)) := ⟨pow_ne_zero (k + 1) (by decide)⟩
  rw [ZMod.val_natCast]
  have hmod : (S % 3 ^ (k + 1)) / 3 ^ k = (S / 3 ^ k) % 3 := by
    rw [pow_succ', Nat.mod_mul_left_div_self]
  exact hmod

private lemma occ_nil_tendsto :
    Tendsto (fun n : ℕ => (occ [] n : ℝ) / n)
      atTop (𝓝 (1 / (3 : ℝ) ^ ([] : List ℕ).length)) := by
  have h1 : (1 / (3 : ℝ) ^ ([] : List ℕ).length) = 1 := by simp
  rw [h1]
  refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hcard : occ [] n = n := by
    unfold occ
    have hfilt :
        ((Finset.range n).filter fun i =>
          i + ([] : List ℕ).length ≤ n ∧
            ∀ j ∈ Finset.range ([] : List ℕ).length,
              digit (i + j) = ([] : List ℕ).getD j 0) = Finset.range n := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, List.length_nil, add_zero,
        Finset.range_zero, Finset.notMem_empty, false_implies, implies_true, and_true,
        and_iff_left_iff_imp]
      omega
    rw [hfilt, Finset.card_range]
  rw [hcard]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  field_simp [hn_ne]

end

theorem main : H1 → H2 → (Transcendental ℤ c ∧
    ∀ s : List ℕ, (∀ d ∈ s, d < 3) →
      Tendsto (fun n : ℕ => (occ s n : ℝ) / n) atTop (𝓝 (1 / (3 : ℝ) ^ s.length))) := by
  intro h1 h2
  refine ⟨transcendental_of_H1 h1, ?_⟩
  intro s hs
  by_cases hnil : s = []
  · subst hnil
    exact occ_nil_tendsto
  · have h := h2 s hnil hs
    refine h.congr fun n => ?_
    congr 2
    unfold occ
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, hlen, hall⟩
      refine ⟨hi, hlen, fun j hj => ?_⟩
      rw [digit_eq_elementary (i + j)]
      exact hall j hj
    · rintro ⟨hi, hlen, hall⟩
      refine ⟨hi, hlen, fun j hj => ?_⟩
      rw [← digit_eq_elementary (i + j)]
      exact hall j hj

end Wave18LeftToSolve.OeisA341685
