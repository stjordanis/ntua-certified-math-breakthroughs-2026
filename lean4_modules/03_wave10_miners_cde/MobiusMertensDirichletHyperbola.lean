/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Floor Möbius Inversion, Meissel–Mertens Identities, Chebyshev–Factorial Inversion, and Dirichlet's 1849 Divisor Problem (UPINT-F1)

Machine-checked analytic and multiplicative number theory theorems bridging `ArithmeticFunction.moebius`,
`Chebyshev.psi`, `ArithmeticFunction.sigma 0`, `harmonic`, and `Real.eulerMascheroniConstant`.

## Epistemic Classification (MATH-INV-01)
- **Tier 2: Certified Classical Analytic & Combinatorial Identities + Explicit Quantitative Bounds**
  connecting to `CORPUS-ANTHROPIC-IEANTN`, `CORPUS-ANTHROPIC-GRH-LEAN`, `WOLFRAM-MERTENSTHEOREM`,
  and Richard Guy's **UPINT-F1** (Dirichlet Divisor Problem).
- Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.

## Main Results
1. `sum_Icc_div_eq_sum_divisors`: Master lattice-hyperbola reindexing bijection
   `∑ d ∈ Icc 1 N, ∑ k ∈ Icc 1 (N / d), g d (d * k) = ∑ m ∈ Icc 1 N, ∑ d ∈ m.divisors, g d m`.
2. `moebius_floor_inversion`: Generalized floor-argument Möbius inversion in any `AddCommGroup G`:
   if `∀ n ≥ 1, F n = ∑ k ∈ Icc 1 n, f (n / k)`, then `∀ N ≥ 1, ∑ d ∈ Icc 1 N, μ d • F (N / d) = f N`.
3. `moebius_sum_floor_eq_one`, `mertens_meissel_identity`, `mertens_recurrence`:
   Exact Meissel–Mertens identities `∑_{d=1}^N μ(d) ⌊N/d⌋ = 1`, `∑_{d=1}^N M(⌊N/d⌋) = 1`, and
   `M(N) = 1 - ∑_{d=2}^N M(⌊N/d⌋)` for all `N ≥ 1`.
4. `chebyshev_psi_sum_floor_eq_log_factorial` & `chebyshev_psi_eq_moebius_log_factorial`:
   Exact Chebyshev–von Mangoldt–factorial identities `∑_{k=1}^N ψ(⌊N/k⌋) = log(N!)` and
   `ψ(N) = ∑_{d=1}^N μ(d) log(⌊N/d⌋!)` for all `N ≥ 1`.
5. `dirichlet_hyperbola_divisor_sum`: Exact Dirichlet hyperbola identity
   `∑_{n=1}^N σ₀(n) = 2 ∑_{d=1}^{⌊√N⌋} ⌊N/d⌋ - ⌊√N⌋²`.
6. `dirichlet_divisor_problem_explicit_sqrt_bound`: Explicit quantitative proof of **Dirichlet's
   1849 Divisor Theorem (UPINT-F1)**: for EVERY `N ≥ 1`,
   `|∑_{n=1}^N σ₀(n) - N log N - (2γ - 1) N| ≤ 5 √N`.
-/

set_option linter.style.longLine false

namespace Wave10.MobiusMertensDirichletHyperbola

open ArithmeticFunction Chebyshev Finset Nat Real

/-! ## Section 1: Master Lattice-Hyperbola Bijection & Generalized Floor Möbius Inversion -/

/-- The Mertens summatory function `M(N) = ∑_{n=1}^N μ(n)`. -/
def mertens (N : ℕ) : ℤ :=
  ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.moebius n

/-- The divisor summatory function `D(N) = ∑_{n=1}^N σ₀(n)`. -/
def divisorSummatory (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.sigma 0 n

/-- **Master Lattice-Hyperbola Bijection**:
For every `N : ℕ` and every `g : ℕ → ℕ → G`,
`∑ d ∈ Icc 1 N, ∑ k ∈ Icc 1 (N / d), g d (d * k) = ∑ m ∈ Icc 1 N, ∑ d ∈ m.divisors, g d m`. -/
theorem sum_Icc_div_eq_sum_divisors {G : Type*} [AddCommMonoid G] (N : ℕ) (g : ℕ → ℕ → G) :
    ∑ d ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (N / d), g d (d * k) =
      ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ m.divisors, g d m := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨d, k⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    obtain ⟨⟨hd1, _⟩, ⟨hk1, hkN⟩⟩ := hp
    have hdk_pos : 1 ≤ d * k := Nat.mul_pos hd1 hk1
    have hdk_le : d * k ≤ N := (Nat.mul_le_mul_left d hkN).trans (Nat.mul_div_le N d)
    exact ⟨⟨hdk_pos, hdk_le⟩, dvd_mul_right d k, by omega⟩
  · rintro ⟨d₁, k₁⟩ hp₁ ⟨d₂, k₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    obtain ⟨hmul, rfl⟩ := heq
    have hk : k₁ = k₂ := Nat.eq_of_mul_eq_mul_left hp₁.1.1 hmul
    subst hk; rfl
  · rintro ⟨m, d⟩ hmd
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hmd
    obtain ⟨⟨hm1, hmN⟩, hdvd, hm0⟩ := hmd
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd hm1
    have hd_le_m : d ≤ m := Nat.le_of_dvd hm1 hdvd
    have hq_pos : 1 ≤ m / d := Nat.div_pos hd_le_m hd_pos
    have hq_le : m / d ≤ N / d := Nat.div_le_div_right hmN
    refine ⟨⟨d, m / d⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc]
      exact ⟨⟨hd_pos, hd_le_m.trans hmN⟩, ⟨hq_pos, hq_le⟩⟩
    · simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
      exact Nat.mul_div_cancel' hdvd
  · rintro ⟨d, k⟩ _; rfl

/-- Divisor sum of Möbius function: `∑ d ∈ m.divisors, μ d = if m = 1 then 1 else 0`. -/
lemma sum_divisors_moebius (m : ℕ) :
    ∑ d ∈ m.divisors, ArithmeticFunction.moebius d = if m = 1 then 1 else 0 := by
  have h := congr_arg (fun a : ArithmeticFunction ℤ => a m) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
    ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero] at h
  rw [← Nat.sum_divisorsAntidiagonal (f := fun d _ => ArithmeticFunction.moebius d)]
  have hclean : ∑ x ∈ m.divisorsAntidiagonal,
      ArithmeticFunction.moebius x.1 * (if x.2 = 0 then (0 : ℤ) else 1) =
      ∑ x ∈ m.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx2 : x.2 ≠ 0 := by
      have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
      have hm0 := (Nat.mem_divisorsAntidiagonal.mp hx).2
      intro hz; rw [hz, mul_zero] at hmul; exact hm0 hmul.symm
    simp [hx2]
  rw [← hclean]
  exact h

/-- **Generalized Floor-Argument Möbius Inversion**:
In ANY additive commutative group `G`, if `F n = ∑ k ∈ Icc 1 n, f (n / k)` for all `n ≥ 1`,
then for every `N ≥ 1`,
$$\sum_{d = 1}^N \mu(d) \cdot F(\lfloor N / d \rfloor) = f(N).$$ -/
theorem moebius_floor_inversion {G : Type*} [AddCommGroup G]
    (f F : ℕ → G) (hF : ∀ n : ℕ, 1 ≤ n → F n = ∑ k ∈ Finset.Icc 1 n, f (n / k))
    {N : ℕ} (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.moebius d • F (N / d) = f N := by
  have h1 : ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.moebius d • F (N / d) =
      ∑ d ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (N / d),
        ArithmeticFunction.moebius d • f (N / (d * k)) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mem_Icc] at hd
    have hdiv_pos : 1 ≤ N / d := Nat.div_pos hd.2 hd.1
    rw [hF (N / d) hdiv_pos, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.div_div_eq_div_mul]
  rw [h1, sum_Icc_div_eq_sum_divisors N (fun d m => ArithmeticFunction.moebius d • f (N / m))]
  have h2 : ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ m.divisors, ArithmeticFunction.moebius d • f (N / m) =
      ∑ m ∈ Finset.Icc 1 N, (if m = 1 then (1 : ℤ) else 0) • f (N / m) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_smul, sum_divisors_moebius]
  rw [h2, Finset.sum_eq_single 1]
  · simp
  · intro m _ hm1; simp [hm1]
  · intro h1not; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩) h1not

/-! ## Section 2: Meissel–Mertens Identities -/

/-- **Exact Meissel–Möbius Floor Identity**:
For every `N ≥ 1`, `∑_{d=1}^N μ(d) ⌊N / d⌋ = 1`. -/
theorem moebius_sum_floor_eq_one {N : ℕ} (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.moebius d * ((N / d : ℕ) : ℤ) = 1 := by
  have h := moebius_floor_inversion (G := ℤ) (f := fun _ => (1 : ℤ))
    (F := fun n => (n : ℤ)) (fun n _ => by simp) hN
  simpa [zsmul_eq_mul] using h

/-- **Exact Meissel–Mertens Identity**:
For every `N ≥ 1`, `∑_{d=1}^N M(⌊N / d⌋) = 1`, where `M(x) = ∑_{n ≤ x} μ(n)`. -/
theorem mertens_meissel_identity {N : ℕ} (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, mertens (N / d) = 1 := by
  have h1 : ∑ d ∈ Finset.Icc 1 N, mertens (N / d) =
      ∑ d ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (N / d), ArithmeticFunction.moebius k := rfl
  have hcomm : ∑ d ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (N / d), ArithmeticFunction.moebius k =
      ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N / k), ArithmeticFunction.moebius k := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨d, k⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
      obtain ⟨⟨hd1, _⟩, ⟨hk1, hkN⟩⟩ := hp
      have hdk : d * k ≤ N := (Nat.mul_le_mul_left d hkN).trans (Nat.mul_div_le N d)
      exact ⟨⟨hk1, (Nat.le_mul_of_pos_left k hd1).trans hdk⟩,
        ⟨hd1, (Nat.le_div_iff_mul_le hk1).mpr hdk⟩⟩
    · rintro ⟨d₁, k₁⟩ _ ⟨d₂, k₂⟩ _ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨rfl, rfl⟩ := heq; rfl
    · rintro ⟨k, d⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      obtain ⟨⟨hk1, _⟩, ⟨hd1, hdN⟩⟩ := hp
      have hdk : d * k ≤ N := (Nat.le_div_iff_mul_le hk1).mp hdN
      refine ⟨⟨d, k⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_Icc]
      exact ⟨⟨hd1, (Nat.le_mul_of_pos_right d hk1).trans hdk⟩,
        ⟨hk1, (Nat.le_div_iff_mul_le hd1).mpr (by rw [mul_comm]; exact hdk)⟩⟩
    · rintro ⟨d, k⟩ _; rfl
  rw [h1, hcomm]
  have hsim : ∑ k ∈ Finset.Icc 1 N, ∑ _d ∈ Finset.Icc 1 (N / k), ArithmeticFunction.moebius k =
      ∑ k ∈ Finset.Icc 1 N, ArithmeticFunction.moebius k * ((N / k : ℕ) : ℤ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
  rw [hsim]
  exact moebius_sum_floor_eq_one hN

/-- **Exact Mertens Recurrence**:
For every `N ≥ 1`, `M(N) = 1 - ∑_{d=2}^N M(⌊N / d⌋)`. -/
theorem mertens_recurrence {N : ℕ} (hN : 1 ≤ N) :
    mertens N = 1 - ∑ d ∈ Finset.Icc 2 N, mertens (N / d) := by
  have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : (1 : ℕ) ∉ Finset.Icc 2 N := by simp
  have hM := mertens_meissel_identity hN
  rw [hsplit, Finset.sum_insert hnot, Nat.div_one] at hM
  linarith

/-! ## Section 3: Exact Chebyshev–von Mangoldt–Factorial–Möbius Identities -/

/-- `Chebyshev.psi (N : ℝ) = ∑ n ∈ Icc 1 N, Λ n`. -/
lemma chebyshev_psi_nat_eq_sum_Icc (N : ℕ) :
    Chebyshev.psi (N : ℝ) = ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n := by
  unfold Chebyshev.psi
  rw [Nat.floor_natCast]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega

/-- `∑ m ∈ Icc 1 N, Real.log m = Real.log (N.factorial : ℝ)`. -/
lemma sum_Icc_log_eq_log_factorial (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, Real.log (m : ℝ) = Real.log (N.factorial : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hsplit, Finset.sum_insert hnot, ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]

/-- **Exact Chebyshev–Factorial Identity**:
For every `N ≥ 1`, `∑_{k=1}^N ψ(⌊N / k⌋) = log(N!)`. -/
theorem chebyshev_psi_sum_floor_eq_log_factorial {N : ℕ} (_hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, Chebyshev.psi ((N / k : ℕ) : ℝ) = Real.log (N.factorial : ℝ) := by
  have h1 : ∑ k ∈ Finset.Icc 1 N, Chebyshev.psi ((N / k : ℕ) : ℝ) =
      ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N / k), ArithmeticFunction.vonMangoldt d := by
    refine Finset.sum_congr rfl fun k _ => chebyshev_psi_nat_eq_sum_Icc (N / k)
  have hcomm : ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N / k), ArithmeticFunction.vonMangoldt d =
      ∑ d ∈ Finset.Icc 1 N, ∑ _k ∈ Finset.Icc 1 (N / d), ArithmeticFunction.vonMangoldt d := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨k, d⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
      obtain ⟨⟨hk1, _⟩, ⟨hd1, hdN⟩⟩ := hp
      have hkd : k * d ≤ N := (Nat.mul_le_mul_left k hdN).trans (Nat.mul_div_le N k)
      exact ⟨⟨hd1, (Nat.le_mul_of_pos_left d hk1).trans hkd⟩,
        ⟨hk1, (Nat.le_div_iff_mul_le hd1).mpr hkd⟩⟩
    · rintro ⟨k₁, d₁⟩ _ ⟨k₂, d₂⟩ _ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨rfl, rfl⟩ := heq; rfl
    · rintro ⟨d, k⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      obtain ⟨⟨hd1, _⟩, ⟨hk1, hkN⟩⟩ := hp
      have hkd : k * d ≤ N := (Nat.le_div_iff_mul_le hd1).mp hkN
      refine ⟨⟨k, d⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_Icc]
      exact ⟨⟨hk1, (Nat.le_mul_of_pos_right k hd1).trans hkd⟩,
        ⟨hd1, (Nat.le_div_iff_mul_le hk1).mpr (by rw [mul_comm]; exact hkd)⟩⟩
    · rintro ⟨k, d⟩ _; rfl
  rw [h1, hcomm, sum_Icc_div_eq_sum_divisors N (fun d _ => ArithmeticFunction.vonMangoldt d)]
  have hlog : ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ m.divisors, ArithmeticFunction.vonMangoldt d =
      ∑ m ∈ Finset.Icc 1 N, Real.log (m : ℝ) := by
    refine Finset.sum_congr rfl fun m _ => ArithmeticFunction.vonMangoldt_sum
  rw [hlog, sum_Icc_log_eq_log_factorial]

/-- **Exact Chebyshev–Möbius Factorial Inversion**:
For every `N ≥ 1`, `ψ(N) = ∑_{d=1}^N μ(d) log(⌊N / d⌋!)`. -/
theorem chebyshev_psi_eq_moebius_log_factorial {N : ℕ} (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) * Real.log ((N / d).factorial : ℝ) =
      Chebyshev.psi (N : ℝ) := by
  have h := moebius_floor_inversion (G := ℝ)
    (f := fun n => Chebyshev.psi (n : ℝ))
    (F := fun n => Real.log (n.factorial : ℝ))
    (fun n hn => (chebyshev_psi_sum_floor_eq_log_factorial hn).symm)
    hN
  simpa [zsmul_eq_mul] using h

/-! ## Section 4: Exact Dirichlet Hyperbola Identity & Dirichlet's 1849 Divisor Theorem (UPINT-F1) -/

/-- `divisorSummatory N = ∑ d ∈ Icc 1 N, (N / d)`. -/
lemma divisorSummatory_eq_sum_div (N : ℕ) :
    divisorSummatory N = ∑ d ∈ Finset.Icc 1 N, (N / d) := by
  unfold divisorSummatory
  have h1 : ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.sigma 0 n =
      ∑ m ∈ Finset.Icc 1 N, ∑ _d ∈ m.divisors, (1 : ℕ) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [ArithmeticFunction.sigma_apply]
  rw [h1, ← sum_Icc_div_eq_sum_divisors N (fun _ _ => (1 : ℕ))]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one, Nat.add_sub_cancel]

/-- **Exact Dirichlet Hyperbola Identity (1849)**:
For every `N : ℕ`, with `s = Nat.sqrt N`,
$$\sum_{n=1}^N \sigma_0(n) + s^2 = 2 \sum_{d=1}^s \left\lfloor \frac{N}{d} \right\rfloor.$$ -/
theorem dirichlet_hyperbola_divisor_sum (N : ℕ) :
    divisorSummatory N + (Nat.sqrt N) ^ 2 =
      2 * ∑ d ∈ Finset.Icc 1 (Nat.sqrt N), (N / d) := by
  set s := Nat.sqrt N
  let S : Finset (ℕ × ℕ) := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 * p.2 ≤ N)
  let A : Finset (ℕ × ℕ) := S.filter (fun p => p.1 ≤ s)
  let B : Finset (ℕ × ℕ) := S.filter (fun p => p.2 ≤ s)
  have hScard : S.card = ∑ d ∈ Finset.Icc 1 N, (N / d) := by
    have hbij : S.card = ((Finset.Icc 1 N).sigma fun d => Finset.Icc 1 (N / d)).card := by
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · rintro ⟨a, b⟩ hp
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        simp only [Finset.mem_sigma, Finset.mem_Icc]
        exact ⟨hp.1.1, hp.1.2.1, (Nat.le_div_iff_mul_le hp.1.1.1).mpr (by rw [mul_comm]; exact hp.2)⟩
      · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        obtain ⟨rfl, rfl⟩ := heq; rfl
      · rintro ⟨a, b⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
        obtain ⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩⟩ := hp
        have hab : a * b ≤ N := (Nat.mul_le_mul_left a hbN).trans (Nat.mul_div_le N a)
        refine ⟨(a, b), ?_, rfl⟩
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨ha1, haN⟩, ⟨hb1, (Nat.le_mul_of_pos_left b ha1).trans hab⟩⟩, hab⟩
    rw [hbij, Finset.card_sigma]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hAcard : A.card = ∑ d ∈ Finset.Icc 1 s, (N / d) := by
    have hsN : s ≤ N := Nat.sqrt_le_self N
    have hbij : A.card = ((Finset.Icc 1 s).sigma fun d => Finset.Icc 1 (N / d)).card := by
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · rintro ⟨a, b⟩ hp
        simp only [A, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        simp only [Finset.mem_sigma, Finset.mem_Icc]
        exact ⟨⟨hp.1.1.1.1, hp.2⟩, hp.1.1.2.1,
          (Nat.le_div_iff_mul_le hp.1.1.1.1).mpr (by rw [mul_comm]; exact hp.1.2)⟩
      · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        obtain ⟨rfl, rfl⟩ := heq; rfl
      · rintro ⟨a, b⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
        obtain ⟨⟨ha1, has⟩, ⟨hb1, hbN⟩⟩ := hp
        have hab : a * b ≤ N := (Nat.mul_le_mul_left a hbN).trans (Nat.mul_div_le N a)
        refine ⟨(a, b), ?_, rfl⟩
        simp only [A, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨ha1, has.trans hsN⟩, ⟨hb1, (Nat.le_mul_of_pos_left b ha1).trans hab⟩⟩, hab⟩, has⟩
    rw [hbij, Finset.card_sigma]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hBcard : B.card = A.card := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      simp only [A, B, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.swap] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, by rw [mul_comm]; exact hp.1.2⟩, hp.2⟩
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
      simp only [Prod.swap, Prod.mk.injEq] at heq
      exact Prod.ext heq.2 heq.1
    · rintro ⟨a, b⟩ hp
      simp only [A, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      refine ⟨(b, a), ?_, rfl⟩
      simp only [B, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, by rw [mul_comm]; exact hp.1.2⟩, hp.2⟩
  have hunion : A ∪ B = S := by
    ext ⟨a, b⟩
    simp only [Finset.mem_union, A, B, Finset.mem_filter]
    constructor
    · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
    · intro hS
      by_cases ha : a ≤ s
      · exact Or.inl ⟨hS, ha⟩
      · refine Or.inr ⟨hS, ?_⟩
        by_contra hb
        have hlt : N < (s + 1) * (s + 1) := Nat.lt_succ_sqrt N
        have hmul : (s + 1) * (s + 1) ≤ a * b := Nat.mul_le_mul (by omega) (by omega)
        have hab : a * b ≤ N := (Finset.mem_filter.mp hS).2
        omega
  have hinter : A ∩ B = Finset.Icc 1 s ×ˢ Finset.Icc 1 s := by
    ext ⟨a, b⟩
    have hsN : s ≤ N := Nat.sqrt_le_self N
    simp only [Finset.mem_inter, A, B, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨hA, hB⟩
      exact ⟨⟨hA.1.1.1.1, hA.2⟩, ⟨hA.1.1.2.1, hB.2⟩⟩
    · rintro ⟨⟨ha1, has⟩, ⟨hb1, hbs⟩⟩
      have hab : a * b ≤ N := (Nat.mul_le_mul has hbs).trans (Nat.sqrt_le N)
      exact ⟨⟨⟨⟨⟨ha1, has.trans hsN⟩, ⟨hb1, hbs.trans hsN⟩⟩, hab⟩, has⟩,
        ⟨⟨⟨⟨ha1, has.trans hsN⟩, ⟨hb1, hbs.trans hsN⟩⟩, hab⟩, hbs⟩⟩
  have hinc := Finset.card_union_add_card_inter A B
  rw [hunion, hinter, hScard, hBcard, hAcard, Finset.card_product, Nat.card_Icc,
    Nat.add_sub_cancel, ← sq, ← two_mul] at hinc
  rw [divisorSummatory_eq_sum_div]
  exact hinc

/-- Harmonic number equals `∑ d ∈ Icc 1 s, (d : ℝ)⁻¹`. -/
lemma harmonic_eq_sum_Icc_real (s : ℕ) :
    (harmonic s : ℝ) = ∑ d ∈ Finset.Icc 1 s, (d : ℝ)⁻¹ := by
  induction s with
  | zero => simp [harmonic_zero]
  | succ s ih =>
    have hsplit : Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : s + 1 ∉ Finset.Icc 1 s := by simp
    rw [harmonic_succ, Rat.cast_add, ih, hsplit, Finset.sum_insert hnot, add_comm]
    simp

/-- **Dirichlet's 1849 Divisor Problem Theorem (Explicit Quantitative Bound, UPINT-F1)**:
For EVERY positive integer `N ≥ 1`,
$$\left|\sum_{n=1}^N \sigma_0(n) - N \log N - (2\gamma - 1) N\right| \le 5 \sqrt{N},$$
where `γ = Real.eulerMascheroniConstant`. -/
theorem dirichlet_divisor_problem_explicit_sqrt_bound {N : ℕ} (hN : 1 ≤ N) :
    |(divisorSummatory N : ℝ) - (N : ℝ) * Real.log (N : ℝ) -
      (2 * Real.eulerMascheroniConstant - 1) * (N : ℝ)| ≤ 5 * Real.sqrt (N : ℝ) := by
  set s : ℕ := Nat.sqrt N
  have hs1 : 1 ≤ s := Nat.sqrt_pos.mpr hN
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hs_le_sqrt : (s : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity), sq]
    exact_mod_cast Nat.sqrt_le N
  have hsqrt_lt_succ : Real.sqrt (N : ℝ) < (s : ℝ) + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    have hlt : N < (s + 1) * (s + 1) := Nat.lt_succ_sqrt N
    have hltR : (N : ℝ) < ((s + 1 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
    push_cast at hltR; nlinarith
  -- Floor sum bounds: N * H_s - s ≤ ∑_{d=1}^s ⌊N/d⌋ ≤ N * H_s
  have hsum_le : (∑ d ∈ Finset.Icc 1 s, ((N / d : ℕ) : ℝ)) ≤ (N : ℝ) * (harmonic s : ℝ) := by
    rw [harmonic_eq_sum_Icc_real, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      have := (Finset.mem_Icc.mp hd).1; positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hd_pos]
    exact_mod_cast Nat.div_mul_le_self N d
  have hsum_ge : (N : ℝ) * (harmonic s : ℝ) - (s : ℝ) ≤
      (∑ d ∈ Finset.Icc 1 s, ((N / d : ℕ) : ℝ)) := by
    rw [harmonic_eq_sum_Icc_real, Finset.mul_sum]
    have hs_eq : (s : ℝ) = ∑ _d ∈ Finset.Icc 1 s, (1 : ℝ) := by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    rw [hs_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    rw [← div_eq_mul_inv, sub_le_iff_le_add, div_le_iff₀ hd_pos]
    have hlt : N < (N / d + 1) * d := by
      have hmod := Nat.div_add_mod N d
      have hrem := Nat.mod_lt N hd1
      nlinarith
    have hltR : (N : ℝ) < ((N / d + 1 : ℕ) : ℝ) * (d : ℝ) := by exact_mod_cast hlt
    push_cast at hltR; linarith
  -- Hyperbola identity in ℝ
  have hhyp : (divisorSummatory N : ℝ) =
      2 * (∑ d ∈ Finset.Icc 1 s, ((N / d : ℕ) : ℝ)) - (s : ℝ) ^ 2 := by
    have h := dirichlet_hyperbola_divisor_sum N
    have hR : (divisorSummatory N : ℝ) + ((s ^ 2 : ℕ) : ℝ) =
        ((2 * ∑ d ∈ Finset.Icc 1 s, (N / d) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hR
    linarith
  -- Harmonic-Euler-Mascheroni sandwich: log s + γ < H_s < log (s + 1) + γ
  have hH_gt : Real.log (s : ℝ) + Real.eulerMascheroniConstant < (harmonic s : ℝ) := by
    have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' s
    rw [Real.eulerMascheroniSeq', if_neg (by omega)] at h
    linarith
  have hH_lt : (harmonic s : ℝ) < Real.log ((s : ℝ) + 1) + Real.eulerMascheroniConstant := by
    have h := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant s
    rw [Real.eulerMascheroniSeq] at h
    linarith
  set R : ℝ := Real.sqrt (N : ℝ)
  have hR_pos : (0 : ℝ) < R := Real.sqrt_pos.mpr hN_pos
  have hs_le_R : (s : ℝ) ≤ R := hs_le_sqrt
  -- Key identity: log N = 2 * log R and N = R ^ 2
  have hlogN : Real.log (N : ℝ) = 2 * Real.log R := by
    rw [Real.log_sqrt hN_pos.le]; ring
  have hNlogN : (N : ℝ) * Real.log (N : ℝ) = 2 * (N : ℝ) * Real.log R := by
    rw [hlogN]; ring
  set δ : ℝ := R - (s : ℝ)
  have hδ_nn : 0 ≤ δ := by linarith
  have hδ_lt : δ < 1 := by linarith
  have hN_eq_sq : (N : ℝ) = R ^ 2 := (Real.sq_sqrt hN_pos.le).symm
  rw [abs_le]
  constructor
  · -- Lower bound: D(N) - N log N - (2γ - 1) N ≥ -5 √N
    have hlog_s : Real.log R - δ / (s : ℝ) ≤ Real.log (s : ℝ) := by
      have hdiv_pos : 0 < R / (s : ℝ) := div_pos hR_pos hs_pos
      have hle := Real.log_le_sub_one_of_pos hdiv_pos
      rw [Real.log_div hR_pos.ne' hs_pos.ne'] at hle
      have hsub : R / (s : ℝ) - 1 = δ / (s : ℝ) := by
        field_simp [hs_pos.ne']; linarith
      linarith
    have hD_ge : 2 * (N : ℝ) * (Real.log R - δ / (s : ℝ) +
        Real.eulerMascheroniConstant) - 2 * (s : ℝ) - (s : ℝ) ^ 2 ≤ (divisorSummatory N : ℝ) := by
      have h1 : (N : ℝ) * (Real.log R - δ / (s : ℝ) +
          Real.eulerMascheroniConstant) ≤ (N : ℝ) * (harmonic s : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith) hN_pos.le
      linarith
    -- Algebraic cancellation: 2N(δ/s) + s^2 = N + δ^2 + 2 δ^2 R / s
    have hcancel : 2 * (N : ℝ) * (δ / (s : ℝ)) + (s : ℝ) ^ 2 =
        (N : ℝ) + δ ^ 2 + 2 * δ ^ 2 * R / (s : ℝ) := by
      have hs_eq : (s : ℝ) = R - δ := by linarith
      rw [hN_eq_sq]
      field_simp [hs_pos.ne']
      rw [hs_eq]
      ring
    have h1_le_R : (1 : ℝ) ≤ R := by
      have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt h1N
    have hδ2_le : δ ^ 2 ≤ R := by nlinarith
    have hterm_le : 2 * δ ^ 2 * R / (s : ℝ) ≤ 2 * R := by
      rw [div_le_iff₀ hs_pos]
      have hs1R : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
      have hδ2_le1 : δ ^ 2 ≤ 1 := by nlinarith
      nlinarith
    change -(5 * R) ≤ (divisorSummatory N : ℝ) - (N : ℝ) * Real.log (N : ℝ) -
      (2 * Real.eulerMascheroniConstant - 1) * (N : ℝ)
    linarith
  · -- Upper bound: D(N) - N log N - (2γ - 1) N ≤ 2 √N ≤ 5 √N
    have hlog_succ : Real.log ((s : ℝ) + 1) ≤ Real.log R + (1 - δ) / R := by
      have hdiv_pos : 0 < ((s : ℝ) + 1) / R := div_pos (by positivity) hR_pos
      have hle := Real.log_le_sub_one_of_pos hdiv_pos
      rw [Real.log_div (by positivity) hR_pos.ne'] at hle
      have hsub : ((s : ℝ) + 1) / R - 1 = (1 - δ) / R := by
        field_simp [hR_pos.ne']; linarith
      linarith
    have hD_le : (divisorSummatory N : ℝ) ≤
        2 * (N : ℝ) * (Real.log R + (1 - δ) / R +
          Real.eulerMascheroniConstant) - (s : ℝ) ^ 2 := by
      have h1 : (N : ℝ) * (harmonic s : ℝ) ≤
          (N : ℝ) * (Real.log R + (1 - δ) / R +
            Real.eulerMascheroniConstant) :=
        mul_le_mul_of_nonneg_left (by linarith) hN_pos.le
      linarith
    have hcancel_up : 2 * (N : ℝ) * ((1 - δ) / R) - (s : ℝ) ^ 2 =
        -(N : ℝ) + 2 * R - δ ^ 2 := by
      have hs_eq : (s : ℝ) = R - δ := by linarith
      rw [hN_eq_sq]
      field_simp [hR_pos.ne']
      rw [hs_eq]
      ring
    have hδ2_nn : 0 ≤ δ ^ 2 := sq_nonneg δ
    change (divisorSummatory N : ℝ) - (N : ℝ) * Real.log (N : ℝ) -
      (2 * Real.eulerMascheroniConstant - 1) * (N : ℝ) ≤ 5 * R
    linarith

#print axioms sum_Icc_div_eq_sum_divisors
#print axioms moebius_floor_inversion
#print axioms moebius_sum_floor_eq_one
#print axioms mertens_meissel_identity
#print axioms mertens_recurrence
#print axioms chebyshev_psi_sum_floor_eq_log_factorial
#print axioms chebyshev_psi_eq_moebius_log_factorial
#print axioms dirichlet_hyperbola_divisor_sum
#print axioms dirichlet_divisor_problem_explicit_sqrt_bound

end Wave10.MobiusMertensDirichletHyperbola
