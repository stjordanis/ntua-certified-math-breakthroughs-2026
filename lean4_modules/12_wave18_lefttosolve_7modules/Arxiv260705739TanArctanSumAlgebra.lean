import Mathlib

namespace Wave18LeftToSolve.Arxiv260705739

open Finset

/-- Verbatim `Arxiv.«2607.05739».gaussProd`: `Z_n = ∏_{k=1}^n (1 + k i)`. -/
def gaussProd (n : ℕ) : GaussianInt :=
  ∏ k ∈ Finset.Icc 1 n, (⟨1, (k : ℤ)⟩ : GaussianInt)

/-- Verbatim `Arxiv.«2607.05739».A`: real part of `Z_n`. -/
def A (n : ℕ) : ℤ := (gaussProd n).re

/-- Verbatim `Arxiv.«2607.05739».B`: imaginary part of `Z_n`. -/
def B (n : ℕ) : ℤ := (gaussProd n).im

/-- Verbatim `Arxiv.«2607.05739».IsIntegerValue`: `A_n ∣ B_n`. -/
def IsIntegerValue (n : ℕ) : Prop := A n ∣ B n

theorem gaussProd_zero : gaussProd 0 = 1 := by
  simp [gaussProd]

theorem gaussProd_succ (n : ℕ) :
    gaussProd (n + 1) = gaussProd n * (⟨1, ((n + 1 : ℕ) : ℤ)⟩ : GaussianInt) := by
  unfold gaussProd
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)]

theorem A_zero : A 0 = 1 := by simp [A, gaussProd_zero]
theorem B_zero : B 0 = 0 := by simp [B, gaussProd_zero]

/-- Exact coupled linear recurrence for `A_n` and `B_n`. -/
theorem A_succ (n : ℕ) : A (n + 1) = A n - ((n + 1 : ℕ) : ℤ) * B n := by
  unfold A B
  rw [gaussProd_succ]
  change (gaussProd n).re * 1 + (-1 : ℤ) * (gaussProd n).im * ((n + 1 : ℕ) : ℤ) =
    (gaussProd n).re - ((n + 1 : ℕ) : ℤ) * (gaussProd n).im
  ring

theorem B_succ (n : ℕ) : B (n + 1) = B n + ((n + 1 : ℕ) : ℤ) * A n := by
  unfold A B
  rw [gaussProd_succ]
  change (gaussProd n).re * ((n + 1 : ℕ) : ℤ) + (gaussProd n).im * 1 =
    (gaussProd n).im + ((n + 1 : ℕ) : ℤ) * (gaussProd n).re
  ring

/-- Exact Gaussian norm identity: `A_n^2 + B_n^2 = ∏_{k=1}^n (1 + k^2)`. -/
theorem norm_sq_eq_prod (n : ℕ) :
    (A n) ^ 2 + (B n) ^ 2 = ∏ k ∈ Finset.Icc 1 n, (1 + (k : ℤ) ^ 2) := by
  induction n with
  | zero => simp [A_zero, B_zero]
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), A_succ, B_succ, ← ih]
    ring

/-- For every prime `p ≡ 3 (mod 4)`, `p` never divides `1 + k^2`. -/
private lemma prime_three_mod_four_not_dvd_one_add_sq {p : ℕ} (hp : p.Prime)
    (hmod : p % 4 = 3) (k : ℤ) : ¬ ((p : ℤ) ∣ 1 + k ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  intro hdvd
  have h0 : ((1 + k ^ 2 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  push_cast at h0
  have hsq : (k : ZMod p) ^ 2 = -1 := by
    linear_combination h0
  have hnsq : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    exact not_not.mpr hmod
  exact hnsq ⟨(k : ZMod p), by rw [← pow_two, hsq]⟩

/-- For every prime `p ≡ 3 (mod 4)` and every `n : ℕ`, `p ∤ A_n^2 + B_n^2`. -/
theorem prime_three_mod_four_not_dvd_norm_sq {p : ℕ} (hp : p.Prime)
    (hmod : p % 4 = 3) (n : ℕ) : ¬ ((p : ℤ) ∣ (A n) ^ 2 + (B n) ^ 2) := by
  rw [norm_sq_eq_prod]
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  intro hdvd
  rcases (Prime.dvd_finsetProd_iff hpZ _).mp hdvd with ⟨k, _, hk⟩
  exact prime_three_mod_four_not_dvd_one_add_sq hp hmod (k : ℤ) hk

/-- Prime `p ≡ 3 (mod 4)` divisibility obstruction to `Arxiv.2607.05739.IsIntegerValue`:
    if `p ∣ A n` for any prime `p ≡ 3 (mod 4)`, then `¬ IsIntegerValue n`. -/
theorem not_isIntegerValue_of_prime_three_mod_four_dvd_A {p : ℕ} (hp : p.Prime)
    (hmod : p % 4 = 3) {n : ℕ} (hdvd : (p : ℤ) ∣ A n) : ¬ IsIntegerValue n := by
  intro hint
  have hB : (p : ℤ) ∣ B n := dvd_trans hdvd hint
  have hnorm : (p : ℤ) ∣ (A n) ^ 2 + (B n) ^ 2 :=
    dvd_add (dvd_pow hdvd (by norm_num)) (dvd_pow hB (by norm_num))
  exact prime_three_mod_four_not_dvd_norm_sq hp hmod n hnorm

/-- Modular product step in `ZMod p × ZMod p` representing `Z_n mod p`. -/
def stepMod (p : ℕ) (k : ℕ) (z : ZMod p × ZMod p) : ZMod p × ZMod p :=
  (z.1 - (k : ZMod p) * z.2, z.2 + (k : ZMod p) * z.1)

def runMod (p : ℕ) (z : ZMod p × ZMod p) : ℕ → ZMod p × ZMod p
  | 0 => z
  | m + 1 => stepMod p (m + 1) (runMod p z m)

def stateMod (p : ℕ) (n : ℕ) : ZMod p × ZMod p := runMod p (1, 0) n

lemma stateMod_eq (p n : ℕ) :
    stateMod p n = ((A n : ZMod p), (B n : ZMod p)) := by
  unfold stateMod
  induction n with
  | zero => simp [runMod, A_zero, B_zero]
  | succ n ih =>
    simp only [runMod, stepMod, ih, A_succ, B_succ]
    ext <;> push_cast <;> ring

private lemma stepMod_scale (p k : ℕ) (c : ZMod p) (z : ZMod p × ZMod p) :
    stepMod p k (c * z.1, c * z.2) = (c * (stepMod p k z).1, c * (stepMod p k z).2) := by
  simp only [stepMod]
  ext <;> ring

private lemma stepMod_add_p (p k : ℕ) (z : ZMod p × ZMod p) :
    stepMod p (k + p) z = stepMod p k z := by
  simp [stepMod]

private lemma stepMod_linear (p k : ℕ) (a b : ZMod p) (u v : ZMod p × ZMod p) :
    stepMod p k (a * u.1 + b * v.1, a * u.2 + b * v.2) =
    (a * (stepMod p k u).1 + b * (stepMod p k v).1,
     a * (stepMod p k u).2 + b * (stepMod p k v).2) := by
  simp only [stepMod]
  ext <;> ring

private lemma runMod_linear (p m : ℕ) (a b : ZMod p) (u v : ZMod p × ZMod p) :
    runMod p (a * u.1 + b * v.1, a * u.2 + b * v.2) m =
    (a * (runMod p u m).1 + b * (runMod p v m).1,
     a * (runMod p u m).2 + b * (runMod p v m).2) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [runMod, ih]
    exact stepMod_linear p (m + 1) a b _ _

private lemma period_of_basis (p : ℕ) (c : ZMod p)
    (he1 : runMod p (1, 0) p = (c, 0))
    (he2 : runMod p (0, 1) p = (0, c)) :
    ∀ z : ZMod p × ZMod p, runMod p z p = (c * z.1, c * z.2) := by
  rintro ⟨a, b⟩
  have hlin := runMod_linear p p a b (1, 0) (0, 1)
  have hz : (a * (1 : ZMod p) + b * 0, a * 0 + b * 1) = (a, b) := by
    ext <;> ring
  rw [hz, he1, he2] at hlin
  rw [hlin]
  ext <;> ring

/-- Periodicity of `stateMod p` modulo `p` when one full period multiplies by scalar `c`. -/
lemma stateMod_add_p_of_period (p : ℕ) (c : ZMod p)
    (hper : ∀ z : ZMod p × ZMod p, runMod p z p = (c * z.1, c * z.2)) :
    ∀ n : ℕ, stateMod p (n + p) = (c * (stateMod p n).1, c * (stateMod p n).2) := by
  intro n
  unfold stateMod
  induction n with
  | zero =>
    simpa [runMod] using hper (1, 0)
  | succ n ih =>
    have hidx : n + 1 + p = (n + p) + 1 := by omega
    rw [hidx, runMod, ih]
    have hstep : (n + p) + 1 = (n + 1) + p := by omega
    rw [hstep, stepMod_add_p, stepMod_scale]
    rfl

private lemma period_19 :
    ∀ z : ZMod 19 × ZMod 19, runMod 19 z 19 = (2 * z.1, 2 * z.2) :=
  period_of_basis 19 2 (by decide) (by decide)

private lemma period_43 :
    ∀ z : ZMod 43 × ZMod 43, runMod 43 z 43 = (2 * z.1, 2 * z.2) :=
  period_of_basis 43 2 (by decide) (by decide)

/-- Modulo 19, advancing by 19 multiplies `(A n, B n)` by `2`. -/
theorem stateMod_19_period (n : ℕ) :
    stateMod 19 (n + 19) = (2 * (stateMod 19 n).1, 2 * (stateMod 19 n).2) :=
  stateMod_add_p_of_period 19 2 period_19 n

/-- Modulo 43, advancing by 43 multiplies `(A n, B n)` by `2`. -/
theorem stateMod_43_period (n : ℕ) :
    stateMod 43 (n + 43) = (2 * (stateMod 43 n).1, 2 * (stateMod 43 n).2) :=
  stateMod_add_p_of_period 43 2 period_43 n

private lemma stateMod_mul_add (p : ℕ) (c : ZMod p)
    (hper : ∀ n, stateMod p (n + p) = (c * (stateMod p n).1, c * (stateMod p n).2))
    (q r : ℕ) :
    (stateMod p (p * q + r)).1 = c ^ q * (stateMod p r).1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hidx : p * (q + 1) + r = (p * q + r) + p := by ring
    rw [hidx, hper, ih, pow_succ']
    ring

/-- Infinite positive-density closure (`2/19 > 10.5%` of all `ℕ`) for
    Amdeberhan-Medina-Moll (2008) / `Arxiv.2607.05739.tan_arctan_sum_not_integer`:
    for EVERY `n : ℕ` with `n % 19 = 5` or `n % 19 = 13`, `¬ IsIntegerValue n`. -/
theorem not_isIntegerValue_of_mod_19 (n : ℕ) (h : n % 19 = 5 ∨ n % 19 = 13) :
    ¬ IsIntegerValue n := by
  have hp19 : Nat.Prime 19 := by decide
  have hmod19 : 19 % 4 = 3 := by decide
  apply not_isIntegerValue_of_prime_three_mod_four_dvd_A hp19 hmod19
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hst : (A n : ZMod 19) = (stateMod 19 n).1 := by rw [stateMod_eq]
  rw [hst]
  have hdecomp : n = 19 * (n / 19) + n % 19 := (Nat.div_add_mod n 19).symm
  rw [hdecomp, stateMod_mul_add 19 2 stateMod_19_period]
  rcases h with h5 | h13
  · rw [h5]
    have h5z : (stateMod 19 5).1 = 0 := by decide
    rw [h5z, mul_zero]
  · rw [h13]
    have h13z : (stateMod 19 13).1 = 0 := by decide
    rw [h13z, mul_zero]

/-- Second infinite positive-density closure (`2/43`, combined density `14.69%` of all `ℕ`):
    for EVERY `n : ℕ` with `n % 43 = 8` or `n % 43 = 34`, `¬ IsIntegerValue n`. -/
theorem not_isIntegerValue_of_mod_43 (n : ℕ) (h : n % 43 = 8 ∨ n % 43 = 34) :
    ¬ IsIntegerValue n := by
  have hp43 : Nat.Prime 43 := by decide
  have hmod43 : 43 % 4 = 3 := by decide
  apply not_isIntegerValue_of_prime_three_mod_four_dvd_A hp43 hmod43
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hst : (A n : ZMod 43) = (stateMod 43 n).1 := by rw [stateMod_eq]
  rw [hst]
  have hdecomp : n = 43 * (n / 43) + n % 43 := (Nat.div_add_mod n 43).symm
  rw [hdecomp, stateMod_mul_add 43 2 stateMod_43_period]
  rcases h with h8 | h34
  · rw [h8]
    have h8z : (stateMod 43 8).1 = 0 := by decide
    rw [h8z, mul_zero]
  · rw [h34]
    have h34z : (stateMod 43 34).1 = 0 := by decide
    rw [h34z, mul_zero]

#print axioms norm_sq_eq_prod
#print axioms not_isIntegerValue_of_prime_three_mod_four_dvd_A
#print axioms not_isIntegerValue_of_mod_19
#print axioms not_isIntegerValue_of_mod_43

end Wave18LeftToSolve.Arxiv260705739
