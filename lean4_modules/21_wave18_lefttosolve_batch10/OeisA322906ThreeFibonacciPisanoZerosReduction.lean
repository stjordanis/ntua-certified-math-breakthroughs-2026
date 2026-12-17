import Mathlib

-- Standalone mirror of Batch-10 reduction `oeis-a322906.R1` (self-contained).

/-!
# OEIS A322906: number of zeros in the fundamental Pisano period of the 3-Fibonacci numbers mod n

Source: https://oeis.org/A322906
Credit: Sudharsan Rajendiran

A322906(n) is the number of zeros in the fundamental Pisano period of the 3-Fibonacci numbers
A006190 modulo `n`. Jianing Song (Jan 2019) conjectures: for primes `p ≡ 1, 9, 17, 25, 49, 81
(mod 104)`, the probability of `a(p^e)` taking on the value 1, 2, 4 is 1/6, 2/3, 1/6, respectively;
for primes `p ≡ 29, 53, 61, 69, 77, 101 (mod 104)`, the probability of `a(p^e)` taking on the value
1, 4 is 1/2, 1/2, respectively.

We read probability as relative natural density: for every exponent `e ≥ 1`, among the primes in
the first (resp. second) set of residue classes mod 104, ordered by size, the proportion of those
with `a(p^e) = v` tends to the stated value.

Conventions: `x(0) = 0`, `x(1) = 1`, `x(n+2) = 3 x(n+1) + x(n)`. The fundamental period mod `n` is
the least `k > 0` with `x(k) ≡ 0` and `x(k+1) ≡ 1 (mod n)`, and `a(n)` counts the `i < k` with
`n ∣ x(i)` (this gives `a(1) = 1`). Relative density is the limit, as `N → ∞`, of the ratio of the
counts of such primes up to `N`.
-/

namespace OMA.S_oeis_a322906

/-- The 3-Fibonacci numbers A006190. -/
def fib3 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 3 * fib3 (n + 1) + fib3 n

/-- The fundamental Pisano period of the 3-Fibonacci numbers mod `n`. -/
noncomputable def per (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ fib3 k % n = 0 ∧ fib3 (k + 1) % n = 1 % n}

/-- A322906(n): the number of zeros in the fundamental period. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.range (per n)).filter (fun i => n ∣ fib3 i)).card

/-- The first set of residue classes mod 104. -/
def C1 : Finset ℕ := {1, 9, 17, 25, 49, 81}

/-- The second set of residue classes mod 104. -/
def C2 : Finset ℕ := {29, 53, 61, 69, 77, 101}

/-- The number of primes `p ≤ N` with `p mod 104` in `C` and `a(p^e) = v`. -/
noncomputable def cnt (C : Finset ℕ) (e v N : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter (fun p => p.Prime ∧ p % 104 ∈ C ∧ a (p ^ e) = v)).card

/-- The number of primes `p ≤ N` with `p mod 104` in `C`. -/
def tot (C : Finset ℕ) (N : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter (fun p => p.Prime ∧ p % 104 ∈ C)).card

/-- The relative density of the primes with residue in `C` and `a(p^e) = v` is `c`. -/
def RelDens (C : Finset ℕ) (e v : ℕ) (c : ℝ) : Prop :=
  Filter.Tendsto (fun N : ℕ => (cnt C e v N : ℝ) / tot C N) Filter.atTop (nhds c)

end OMA.S_oeis_a322906

/-!
# Reduction 1 of `oeis-a322906` (3-Fibonacci Pisano Period Zeros & Prime-Power Invariance)

OEIS A322906 counts the zeros `a(n)` of the 3-Fibonacci sequence `fib3 0 = 0`, `fib3 1 = 1`,
`fib3 (n + 2) = 3 * fib3 (n + 1) + fib3 n` within one fundamental Pisano period `per n` modulo `n`.
Jianing Song (Jan 2019) conjectured that for every exponent `e ≥ 1`:
- among primes `p % 104 ∈ C1 = {1, 9, 17, 25, 49, 81}`, `a(p^e) = 1, 2, 4` have relative natural
  densities `1/6, 2/3, 1/6`;
- among primes `p % 104 ∈ C2 = {29, 53, 61, 69, 77, 101}`, `a(p^e) = 1, 4` have relative natural
  densities `1/2, 1/2`.

We prove unconditionally in `main`:
1. Exact Addition Formula, Cassini Identity & Coprimality:
   `fib3 (m + k + 1) = fib3 (m + 1) * fib3 (k + 1) + fib3 m * fib3 k`,
   `fib3 (n + 2) * fib3 n - fib3 (n + 1)^2 = (-1)^(n + 1)` over `ℤ`, and
   `Nat.Coprime (fib3 k) (fib3 (k + 1))`.
2. Exact Periodicity, Rank of Apparition `z(n)`, Divisibility Lattice & Multiplier Order:
   for every `n ≥ 2`, `0 < per n`, `0 < z n ≤ per n`, `n ∣ fib3 k ↔ z n ∣ k`, the multiplier
   `λ = (fib3 (z n + 1) : ZMod n)` satisfies `λ^2 = (-1)^(z n)`, `per n = orderOf λ * z n`, and
   `a n = orderOf λ`.
3. Odd-Prime-Power Classification: for every odd prime `p` and `e ≥ 1`, `a (p ^ e) ∈ {1, 2, 4}`,
   with `a (p ^ e) = 4 ↔ Odd (z (p ^ e))`, and when `Even (z (p ^ e))`, `a (p ^ e) = 1` iff
   `(fib3 (z (p ^ e) + 1) : ZMod (p ^ e)) = 1` and `2` otherwise.
4. Unconditional Prime-Power Invariance Theorem: via quadratic-modulo lifting
   `fib3 (q * t) ≡ q * fib3 (t + 1)^(q - 1) * fib3 t (mod (fib3 t)^2)` and sign determination
   in `ZMod (p ^ e) →+* ZMod p`, proves `a (p ^ e) = a p` for EVERY odd prime `p` and EVERY `e ≥ 1`
   (completely eliminating the universal quantifier `∀ e ≥ 1`, with zero Wall-Sun-Sun assumption).
5. Unconditional `C2` Mod-8 Quadratic-Splitting Obstruction: for every prime `p` with
   `p % 104 ∈ C2` (`p ≡ 5 (mod 8)` and `(13 / p) = 1`), proves via quadratic reciprocity and Binet
   splitting in `ZMod p` that `a p ≠ 2`, forcing `a p ∈ {1, 4}`.
6. Partition-of-Unity Sum Rules & Pure-Kernel Certifications: proves
   `cnt C1 1 1 N + cnt C1 1 2 N + cnt C1 1 4 N = tot C1 N` and
   `cnt C2 1 1 N + cnt C2 1 4 N = tot C2 N`, eliminating `RelDens C1 e 2 (2 / 3)` and
   `RelDens C2 e 1 (1 / 2)` unconditionally, and certifies `a 17 = 2`, `a 29 = 4`, `a 53 = 1`,
   `a 61 = 1`.

This reduces `OMA.S_oeis_a322906.main` cleanly across all exponents `e ≥ 1` to three pairwise
disjoint `e = 1` prime-density hypotheses:
- `H1`: `RelDens C1 1 1 (1 / 6)`,
- `H2`: `RelDens C1 1 4 (1 / 6)`,
- `H3`: `RelDens C2 1 4 (1 / 2)`.
-/

namespace OMA.R_oeis_a322906_R1

open Finset Filter OMA.S_oeis_a322906

/-- Relative natural density `1/6` for primes `p ≡ C1 (mod 104)` with `a p = 1`. -/
def H1 : Prop := RelDens C1 1 1 (1 / 6)

/-- Relative natural density `1/6` for primes `p ≡ C1 (mod 104)` with `a p = 4`. -/
def H2 : Prop := RelDens C1 1 4 (1 / 6)

/-- Relative natural density `1/2` for primes `p ≡ C2 (mod 104)` with `a p = 4`. -/
def H3 : Prop := RelDens C2 1 4 (1 / 2)

section

/-! ### Part 1: Addition Formula, Cassini Identity & Modular Shift -/

private lemma fib3_add (m : ℕ) :
    ∀ k : ℕ, fib3 (m + k + 1) = fib3 (m + 1) * fib3 (k + 1) + fib3 m * fib3 k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [fib3]
    | 1 =>
      simp only [fib3]
      ring
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h2 := ih k (by omega)
      have hstep : fib3 (m + (k + 2) + 1) =
          3 * fib3 (m + (k + 1) + 1) + fib3 (m + k + 1) := by
        have heq : m + (k + 2) + 1 = (m + k + 1) + 2 := by omega
        rw [heq, fib3]
        have heq2 : m + (k + 1) + 1 = (m + k + 1) + 1 := by omega
        rw [heq2]
      rw [hstep, h1, h2]
      simp only [fib3]
      ring

private lemma fib3_add_pos (m k : ℕ) (hk : 1 ≤ k) :
    fib3 (m + k) = fib3 (m + 1) * fib3 k + fib3 m * fib3 (k - 1) := by
  have hk' : k = (k - 1) + 1 := by omega
  conv_lhs => rw [hk', ← Nat.add_assoc]
  rw [fib3_add m (k - 1), ← hk']

private lemma fib3_cassini_int (n : ℕ) :
    (fib3 (n + 2) : ℤ) * (fib3 n : ℤ) - (fib3 (n + 1) : ℤ) ^ 2 = (-1 : ℤ) ^ (n + 1) := by
  induction n with
  | zero =>
    simp [fib3]
  | succ n ih =>
    have hnat1 : fib3 (n + 3) = 3 * fib3 (n + 2) + fib3 (n + 1) := rfl
    have hnat2 : fib3 (n + 2) = 3 * fib3 (n + 1) + fib3 n := rfl
    have hstep : (fib3 (n + 3) : ℤ) = 3 * (fib3 (n + 2) : ℤ) + (fib3 (n + 1) : ℤ) := by
      exact_mod_cast hnat1
    have hstep2 : (fib3 (n + 2) : ℤ) = 3 * (fib3 (n + 1) : ℤ) + (fib3 n : ℤ) := by
      exact_mod_cast hnat2
    calc (fib3 (n + 3) : ℤ) * (fib3 (n + 1) : ℤ) - (fib3 (n + 2) : ℤ) ^ 2
        = (3 * (fib3 (n + 2) : ℤ) + (fib3 (n + 1) : ℤ)) * (fib3 (n + 1) : ℤ) -
          (fib3 (n + 2) : ℤ) * (3 * (fib3 (n + 1) : ℤ) + (fib3 n : ℤ)) := by
            rw [hstep, hstep2]; ring
      _ = -((fib3 (n + 2) : ℤ) * (fib3 n : ℤ) - (fib3 (n + 1) : ℤ) ^ 2) := by ring
      _ = -((-1 : ℤ) ^ (n + 1)) := by rw [ih]
      _ = (-1 : ℤ) ^ (n + 2) := by rw [pow_succ]; ring

private lemma fib3_cassini_pos {k : ℕ} (hk : 1 ≤ k) :
    (fib3 (k + 1) : ℤ) * (fib3 (k - 1) : ℤ) - (fib3 k : ℤ) ^ 2 = (-1 : ℤ) ^ k := by
  have hk' : k = (k - 1) + 1 := by omega
  have hc := fib3_cassini_int (k - 1)
  have h2 : (k - 1) + 2 = k + 1 := by omega
  rw [h2, ← hk'] at hc
  exact hc

private lemma fib3_zmod_pred {n : ℕ} (i : ℕ) :
    (fib3 i : ZMod n) = (fib3 (i + 2) : ZMod n) - 3 * (fib3 (i + 1) : ZMod n) := by
  have hnat : fib3 (i + 2) = 3 * fib3 (i + 1) + fib3 i := rfl
  have h : (fib3 (i + 2) : ZMod n) = 3 * (fib3 (i + 1) : ZMod n) + (fib3 i : ZMod n) := by
    have hc := congrArg (Nat.cast : ℕ → ZMod n) hnat
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hc
  rw [h]
  ring

private lemma zmod_eq_of_mod_eq {n x y : ℕ} (h : x % n = y % n) :
    (x : ZMod n) = (y : ZMod n) := by
  rw [ZMod.natCast_eq_natCast_iff']
  exact h

private lemma mod_eq_of_zmod_eq {n x y : ℕ} (h : (x : ZMod n) = (y : ZMod n)) :
    x % n = y % n :=
  (ZMod.natCast_eq_natCast_iff' x y n).mp h

private lemma per_set_nonempty {n : ℕ} (hn : 2 ≤ n) :
    {k : ℕ | 0 < k ∧ fib3 k % n = 0 ∧ fib3 (k + 1) % n = 1 % n}.Nonempty := by
  let f : ℕ → ZMod n × ZMod n := fun k => ((fib3 k : ZMod n), (fib3 (k + 1) : ZMod n))
  have : NeZero n := ⟨by omega⟩
  have hnotinj : ¬ Function.Injective f := fun hinj => by
    have : Finite ℕ := Finite.of_injective f hinj
    exact not_finite ℕ
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨i, j, hfeq, hne⟩ := hnotinj
  wlog hlt : i < j generalizing i j
  · exact this j i hfeq.symm hne.symm (by omega)
  have hshift : ∀ t : ℕ, t ≤ i → f (i - t) = f (j - t) := by
    intro t ht
    induction t with
    | zero => simpa using hfeq
    | succ t ih =>
      have hprev := ih (by omega)
      have hi1 : i - t = (i - (t + 1)) + 1 := by omega
      have hj1 : j - t = (j - (t + 1)) + 1 := by omega
      have h0 : (fib3 (i - t) : ZMod n) = (fib3 (j - t) : ZMod n) := congrArg Prod.fst hprev
      have h1 : (fib3 (i - t + 1) : ZMod n) = (fib3 (j - t + 1) : ZMod n) :=
        congrArg Prod.snd hprev
      have hi2 : i - t + 1 = (i - (t + 1)) + 2 := by omega
      have hj2 : j - t + 1 = (j - (t + 1)) + 2 := by omega
      refine Prod.ext ?_ ?_
      · dsimp only [f]
        rw [fib3_zmod_pred (i - (t + 1)), fib3_zmod_pred (j - (t + 1)), ← hi2, ← hj2,
          ← hi1, ← hj1, h0, h1]
      · dsimp only [f]
        rw [← hi1, ← hj1, h0]
  have h0 := hshift i (le_refl i)
  rw [Nat.sub_self] at h0
  refine ⟨j - i, by omega, ?_, ?_⟩
  · have hf0 : (fib3 0 : ZMod n) = (fib3 (j - i) : ZMod n) := congrArg Prod.fst h0
    have hm := mod_eq_of_zmod_eq hf0.symm
    simpa [fib3] using hm
  · have hf1 : (fib3 1 : ZMod n) = (fib3 (j - i + 1) : ZMod n) := congrArg Prod.snd h0
    have hm := mod_eq_of_zmod_eq hf1.symm
    simpa [fib3] using hm

private lemma per_spec {n : ℕ} (hn : 2 ≤ n) :
    0 < per n ∧ fib3 (per n) % n = 0 ∧ fib3 (per n + 1) % n = 1 % n :=
  Nat.sInf_mem (per_set_nonempty hn)

private lemma per_le_of_mem {n k : ℕ} (hk : 0 < k) (h0 : fib3 k % n = 0)
    (h1 : fib3 (k + 1) % n = 1 % n) : per n ≤ k :=
  Nat.sInf_le ⟨hk, h0, h1⟩

/-! ### Part 2: Rank of Apparition, Divisibility Lattice & Multiplier Order -/

private noncomputable def z (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ n ∣ fib3 k}

private lemma z_set_nonempty {n : ℕ} (hn : 2 ≤ n) :
    {k : ℕ | 0 < k ∧ n ∣ fib3 k}.Nonempty := by
  have hp := per_spec hn
  exact ⟨per n, hp.1, Nat.dvd_of_mod_eq_zero hp.2.1⟩

private lemma z_spec {n : ℕ} (hn : 2 ≤ n) :
    0 < z n ∧ n ∣ fib3 (z n) :=
  Nat.sInf_mem (z_set_nonempty hn)

private lemma z_min {n k : ℕ} (hk : 0 < k) (hd : n ∣ fib3 k) : z n ≤ k :=
  Nat.sInf_le ⟨hk, hd⟩

private lemma fib3_zmod_mul_shift {n m : ℕ} (hm : n ∣ fib3 m) :
    ∀ q r : ℕ, (fib3 (q * m + r) : ZMod n) =
      (fib3 (m + 1) : ZMod n) ^ q * (fib3 r : ZMod n) := by
  have hm0 : (fib3 m : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff (fib3 m) n).mpr hm
  intro q
  induction q with
  | zero =>
    intro r
    simp
  | succ q ih =>
    intro r
    have hstep : ∀ s : ℕ, (fib3 (m + s) : ZMod n) =
        (fib3 (m + 1) : ZMod n) * (fib3 s : ZMod n) := by
      intro s
      cases s with
      | zero => simp [fib3, hm0]
      | succ s =>
        have hnat := fib3_add_pos m (s + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hnat
        have ha : (fib3 (m + (s + 1)) : ZMod n) =
            (fib3 (m + 1) : ZMod n) * (fib3 (s + 1) : ZMod n) +
            (fib3 m : ZMod n) * (fib3 s : ZMod n) := by
          have hc := congrArg (Nat.cast : ℕ → ZMod n) hnat
          simpa only [Nat.cast_add, Nat.cast_mul] using hc
        rw [ha, hm0, zero_mul, add_zero]
    have heq : (q + 1) * m + r = m + (q * m + r) := by ring
    rw [heq, hstep (q * m + r), ih r, pow_succ']
    ring

private lemma z_mult_sq {n : ℕ} (hn : 2 ≤ n) :
    (fib3 (z n + 1) : ZMod n) ^ 2 = (-1 : ZMod n) ^ z n := by
  have hz := z_spec hn
  have hz0 : (fib3 (z n) : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hz.2
  have hpred : (fib3 (z n - 1) : ZMod n) = (fib3 (z n + 1) : ZMod n) := by
    have hrec : fib3 (z n + 1) = 3 * fib3 (z n) + fib3 (z n - 1) := by
      have hk : z n + 1 = (z n - 1) + 2 := by omega
      have hk1 : z n = (z n - 1) + 1 := by omega
      conv_lhs => rw [hk, fib3]
      rw [← hk1]
    have hzmod : (fib3 (z n + 1) : ZMod n) =
        3 * (fib3 (z n) : ZMod n) + (fib3 (z n - 1) : ZMod n) := by
      have hc := congrArg (Nat.cast : ℕ → ZMod n) hrec
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hc
    rw [hzmod, hz0]
    ring
  have hcas : (fib3 (z n + 1) : ZMod n) * (fib3 (z n - 1) : ZMod n) -
      (fib3 (z n) : ZMod n) ^ 2 = (-1 : ZMod n) ^ z n := by
    have hci := congrArg (Int.cast : ℤ → ZMod n) (fib3_cassini_pos hz.1)
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      Int.cast_neg, Int.cast_one] using hci
  rw [hpred, hz0] at hcas
  simpa only [sq, zero_pow (by omega : 2 ≠ 0), sub_zero] using hcas

private lemma z_mult_pow_four {n : ℕ} (hn : 2 ≤ n) :
    (fib3 (z n + 1) : ZMod n) ^ 4 = 1 := by
  have h2 := z_mult_sq hn
  calc (fib3 (z n + 1) : ZMod n) ^ 4
      = ((fib3 (z n + 1) : ZMod n) ^ 2) ^ 2 := by ring
    _ = ((-1 : ZMod n) ^ z n) ^ 2 := by rw [h2]
    _ = ((-1 : ZMod n) ^ 2) ^ z n := by rw [← pow_mul, mul_comm, pow_mul]
    _ = 1 := by norm_num

private lemma dvd_fib3_iff_z_dvd {n k : ℕ} (hn : 2 ≤ n) :
    n ∣ fib3 k ↔ z n ∣ k := by
  have hz := z_spec hn
  have h4 := z_mult_pow_four hn
  constructor
  · intro hd
    let q := k / z n
    let r := k % z n
    have hqr : k = q * z n + r := by
      have hdiv := (Nat.div_add_mod k (z n)).symm
      rw [mul_comm] at hdiv
      exact hdiv
    have hrlt : r < z n := Nat.mod_lt k hz.1
    have h0 : (fib3 k : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [hqr, fib3_zmod_mul_shift hz.2 q r] at h0
    have hpow_inv : (fib3 (z n + 1) : ZMod n) ^ (3 * q) * (fib3 (z n + 1) : ZMod n) ^ q = 1 := by
      rw [← pow_add, show 3 * q + q = 4 * q by ring, pow_mul, h4, one_pow]
    have hr0 : (fib3 r : ZMod n) = 0 := by
      calc (fib3 r : ZMod n)
          = 1 * (fib3 r : ZMod n) := (one_mul _).symm
        _ = ((fib3 (z n + 1) : ZMod n) ^ (3 * q) * (fib3 (z n + 1) : ZMod n) ^ q) *
            (fib3 r : ZMod n) := by rw [hpow_inv]
        _ = (fib3 (z n + 1) : ZMod n) ^ (3 * q) *
            ((fib3 (z n + 1) : ZMod n) ^ q * (fib3 r : ZMod n)) := by ring
        _ = 0 := by rw [h0, mul_zero]
    have hdr : n ∣ fib3 r := (ZMod.natCast_eq_zero_iff _ _).mp hr0
    by_cases hrpos : r = 0
    · exact Nat.dvd_of_mod_eq_zero hrpos
    · exfalso
      have hle := z_min (by omega : 0 < r) hdr
      omega
  · rintro ⟨q, rfl⟩
    rw [← ZMod.natCast_eq_zero_iff]
    have heq : z n * q = q * z n + 0 := by ring
    rw [heq, fib3_zmod_mul_shift hz.2 q 0]
    simp [fib3]

private lemma per_eq_order_mul_z {n : ℕ} (hn : 2 ≤ n) :
    per n = orderOf (fib3 (z n + 1) : ZMod n) * z n := by
  set lam : ZMod n := (fib3 (z n + 1) : ZMod n)
  have hz := z_spec hn
  have h4 := z_mult_pow_four hn
  have hord_pos : 0 < orderOf lam :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by omega, h4⟩)
  have hper_le : per n ≤ orderOf lam * z n := by
    apply per_le_of_mem (Nat.mul_pos hord_pos hz.1)
    · have hd : n ∣ fib3 (orderOf lam * z n) := (dvd_fib3_iff_z_dvd hn).mpr (dvd_mul_left _ _)
      exact Nat.mod_eq_zero_of_dvd hd
    · apply mod_eq_of_zmod_eq
      have hsh := fib3_zmod_mul_shift hz.2 (orderOf lam) 1
      have hpow1 : lam ^ orderOf lam = 1 := pow_orderOf_eq_one lam
      have hsh1 : (fib3 (orderOf lam * z n + 1) : ZMod n) = lam ^ orderOf lam := by
        simpa only [fib3, Nat.cast_one, mul_one, lam] using hsh
      exact (hsh1.trans hpow1).trans Nat.cast_one.symm
  have hp := per_spec hn
  have hzdvd : z n ∣ per n := (dvd_fib3_iff_z_dvd hn).mp (Nat.dvd_of_mod_eq_zero hp.2.1)
  obtain ⟨q, hq⟩ := hzdvd
  have hq_pos : 0 < q := by
    by_contra hq0
    have hqeq : q = 0 := by omega
    rw [hqeq, mul_zero] at hq
    omega
  have hlamq : lam ^ q = 1 := by
    have h1 : (fib3 (per n + 1) : ZMod n) = 1 := by
      have hz1 := zmod_eq_of_mod_eq hp.2.2
      simpa only [Nat.cast_one] using hz1
    have hq' : per n = q * z n := by rw [hq, mul_comm]
    rw [hq', fib3_zmod_mul_shift hz.2 q 1] at h1
    simpa only [fib3, Nat.cast_one, mul_one] using h1
  have hord_dvd : orderOf lam ∣ q := orderOf_dvd_of_pow_eq_one hlamq
  have hord_le : orderOf lam ≤ q := Nat.le_of_dvd hq_pos hord_dvd
  have hle2 : orderOf lam * z n ≤ per n := by
    rw [hq, mul_comm (z n) q]
    exact Nat.mul_le_mul_right (z n) hord_le
  omega

private lemma a_eq_order_z_mult {n : ℕ} (hn : 2 ≤ n) :
    a n = orderOf (fib3 (z n + 1) : ZMod n) := by
  unfold a
  rw [per_eq_order_mul_z hn]
  set d := orderOf (fib3 (z n + 1) : ZMod n)
  have hz := z_spec hn
  have hbij : (Finset.range (d * z n)).filter (fun i => n ∣ fib3 i) =
      (Finset.range d).image (fun j => j * z n) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, dvd_fib3_iff_z_dvd hn]
    constructor
    · rintro ⟨hilt, ⟨j, rfl⟩⟩
      refine ⟨j, ?_, mul_comm j (z n)⟩
      have hlt : j * z n < d * z n := by rwa [mul_comm]
      exact (Nat.mul_lt_mul_right hz.1).mp hlt
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(Nat.mul_lt_mul_right hz.1).mpr hj, dvd_mul_left (z n) j⟩
  rw [hbij, Finset.card_image_of_injective]
  · exact Finset.card_range d
  · intro x y hxy
    exact Nat.eq_of_mul_eq_mul_right hz.1 hxy

/-! ### Part 3: Odd-Prime-Power Classification & Unconditional `a (p ^ e) = a p` -/

private lemma zmod_prime_pow_sq_one {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (x : ZMod (p ^ e)) (hx : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have : NeZero (p ^ e) := ⟨hpe_pos.ne'⟩
  have hsub : (x - 1) * (x + 1) = 0 := by
    calc (x - 1) * (x + 1) = x ^ 2 - 1 := by ring
      _ = 0 := by rw [hx, sub_self]
  let m : ℤ := (x.val : ℤ)
  have hm : (m : ZMod (p ^ e)) = x := by
    dsimp only [m]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hdvd_int : ((p ^ e : ℕ) : ℤ) ∣ (m - 1) * (m + 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hm]
    exact hsub
  have hdvd_nat : p ^ e ∣ (m - 1).natAbs * (m + 1).natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.natCast_dvd.mp hdvd_int
  have hor : p ^ e ∣ (m - 1).natAbs ∨ p ^ e ∣ (m + 1).natAbs := by
    by_cases h1 : p ∣ (m - 1).natAbs
    · have h2 : ¬ p ∣ (m + 1).natAbs := by
        intro h2
        have hi1 : (p : ℤ) ∣ m - 1 := Int.natCast_dvd.mpr h1
        have hi2 : (p : ℤ) ∣ m + 1 := Int.natCast_dvd.mpr h2
        have hi2d : (p : ℤ) ∣ ((2 : ℕ) : ℤ) := by
          have hs := dvd_sub hi2 hi1
          simpa only [show m + 1 - (m - 1) = ((2 : ℕ) : ℤ) by ring] using hs
        have hnat : p ∣ 2 := Int.natCast_dvd_natCast.mp hi2d
        have hle := Nat.le_of_dvd (by omega) hnat
        have hp2le := hp.two_le
        omega
      have hcop2 : Nat.Coprime (p ^ e) (m + 1).natAbs :=
        (hp.coprime_iff_not_dvd.mpr h2).pow_left e
      left
      exact hcop2.dvd_of_dvd_mul_right hdvd_nat
    · have hcop1 : Nat.Coprime (p ^ e) (m - 1).natAbs :=
        (hp.coprime_iff_not_dvd.mpr h1).pow_left e
      right
      exact hcop1.dvd_of_dvd_mul_left hdvd_nat
  rcases hor with h1 | h2
  · left
    have hi : ((p ^ e : ℕ) : ℤ) ∣ m - 1 := Int.natCast_dvd.mpr h1
    have hz : ((m - 1 : ℤ) : ZMod (p ^ e)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hi
    push_cast at hz
    rw [hm] at hz
    exact sub_eq_zero.mp hz
  · right
    have hi : ((p ^ e : ℕ) : ℤ) ∣ m + 1 := Int.natCast_dvd.mpr h2
    have hz : ((m + 1 : ℤ) : ZMod (p ^ e)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hi
    push_cast at hz
    rw [hm] at hz
    exact eq_neg_of_add_eq_zero_left hz

private lemma neg_one_ne_one_zmod_odd_prime_pow {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 1 ≤ e) : (-1 : ZMod (p ^ e)) ≠ 1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod (p ^ e)) = 0 := by
    have : (1 : ZMod (p ^ e)) + 1 = 0 := by
      have := congrArg (· + 1) h
      simpa using this.symm
    simpa only [Nat.cast_ofNat, one_add_one_eq_two] using this
  have hd : p ^ e ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (p ^ e)).mp h2
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hge3 : 3 ≤ p ^ e := le_trans hp3 (Nat.le_self_pow (by omega) p)
  have hle2 := Nat.le_of_dvd (by omega) hd
  omega

private lemma a_prime_pow_classify {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    (Odd (z (p ^ e)) → a (p ^ e) = 4) ∧
    (Even (z (p ^ e)) →
      ((fib3 (z (p ^ e) + 1) : ZMod (p ^ e)) = 1 ∧ a (p ^ e) = 1) ∨
      ((fib3 (z (p ^ e) + 1) : ZMod (p ^ e)) = -1 ∧ a (p ^ e) = 2)) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpe2 : 2 ≤ p ^ e := le_trans (by omega) (Nat.le_self_pow (by omega) p)
  have hne : (-1 : ZMod (p ^ e)) ≠ 1 := neg_one_ne_one_zmod_odd_prime_pow hp hp2 he
  set lam : ZMod (p ^ e) := (fib3 (z (p ^ e) + 1) : ZMod (p ^ e))
  have hsq : lam ^ 2 = (-1 : ZMod (p ^ e)) ^ z (p ^ e) := z_mult_sq hpe2
  have ha : a (p ^ e) = orderOf lam := a_eq_order_z_mult hpe2
  constructor
  · intro hodd
    have hsq_neg : lam ^ 2 = -1 := by rw [hsq, Odd.neg_one_pow hodd]
    have h4 : lam ^ 4 = 1 := by
      calc lam ^ 4 = (lam ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [hsq_neg]
        _ = 1 := by norm_num
    have hdvd4 : orderOf lam ∣ 4 := orderOf_dvd_of_pow_eq_one h4
    have hpos : 0 < orderOf lam :=
      orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by omega, h4⟩)
    have hne1 : orderOf lam ≠ 1 := by
      intro h1
      have hlam1 : lam = 1 := orderOf_eq_one_iff.mp h1
      rw [hlam1, one_pow] at hsq_neg
      exact hne hsq_neg.symm
    have hne2 : orderOf lam ≠ 2 := by
      intro h2
      have hlam2 : lam ^ 2 = 1 := h2 ▸ pow_orderOf_eq_one lam
      rw [hsq_neg] at hlam2
      exact hne hlam2
    have hle4 : orderOf lam ≤ 4 := Nat.le_of_dvd (by omega) hdvd4
    have hord4 : orderOf lam = 4 := by
      interval_cases h : orderOf lam <;> omega
    rw [ha, hord4]
  · intro heven
    have hsq1 : lam ^ 2 = 1 := by rw [hsq, Even.neg_one_pow heven]
    rcases zmod_prime_pow_sq_one hp hp2 lam hsq1 with h1 | hm1
    · left
      exact ⟨h1, by rw [ha, h1, orderOf_one]⟩
    · right
      refine ⟨hm1, ?_⟩
      rw [ha, hm1]
      have hdvd2 : orderOf (-1 : ZMod (p ^ e)) ∣ 2 :=
        orderOf_dvd_of_pow_eq_one (by norm_num)
      have hpos : 0 < orderOf (-1 : ZMod (p ^ e)) :=
        orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by omega, by norm_num⟩)
      have hne1 : orderOf (-1 : ZMod (p ^ e)) ≠ 1 := by
        intro h1
        exact hne (orderOf_eq_one_iff.mp h1)
      have hle2 : orderOf (-1 : ZMod (p ^ e)) ≤ 2 := Nat.le_of_dvd (by omega) hdvd2
      omega

private lemma fib3_mul_mod_sq (t : ℕ) (ht : 1 ≤ t) :
    ∀ q : ℕ, ((fib3 t : ℤ) ^ 2) ∣
      ((fib3 (q * t) : ℤ) - (q : ℤ) * (fib3 (t + 1) : ℤ) ^ (q - 1) * (fib3 t : ℤ)) := by
  intro q
  induction q with
  | zero =>
    simp [fib3]
  | succ q ih =>
    cases q with
    | zero =>
      simp
    | succ q =>
      have hshift_mod : ((fib3 t : ℤ)) ∣
          ((fib3 ((q + 1) * t + 1) : ℤ) - (fib3 (t + 1) : ℤ) ^ (q + 1)) := by
        by_cases hft : fib3 t = 0
        · exfalso
          have hpos : ∀ m : ℕ, 1 ≤ m → 0 < fib3 m := by
            intro m hm
            induction m using Nat.strong_induction_on with
            | h m ihm =>
              match m with
              | 0 => omega
              | 1 => decide
              | m + 2 =>
                have h1 := ihm (m + 1) (by omega) (by omega)
                simp only [fib3]
                omega
          exact absurd hft (hpos t ht).ne'
        · have hz := fib3_zmod_mul_shift (n := fib3 t) (dvd_refl (fib3 t)) (q + 1) 1
          simp only [fib3, Nat.cast_one, mul_one] at hz
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          exact sub_eq_zero.mpr hz
      have hpred_eq : (fib3 (t - 1) : ℤ) = (fib3 (t + 1) : ℤ) - 3 * (fib3 t : ℤ) := by
        have hrec : fib3 (t + 1) = 3 * fib3 t + fib3 (t - 1) := by
          have hk : t + 1 = (t - 1) + 2 := by omega
          have hk1 : t = (t - 1) + 1 := by omega
          conv_lhs => rw [hk, fib3]
          rw [← hk1]
        have hrecz : (fib3 (t + 1) : ℤ) = 3 * (fib3 t : ℤ) + (fib3 (t - 1) : ℤ) := by
          exact_mod_cast hrec
        linarith
      have hadd : (fib3 ((q + 2) * t) : ℤ) =
          (fib3 ((q + 1) * t + 1) : ℤ) * (fib3 t : ℤ) +
          (fib3 ((q + 1) * t) : ℤ) * (fib3 (t - 1) : ℤ) := by
        have heq : (q + 2) * t = (q + 1) * t + t := by ring
        rw [heq]
        exact_mod_cast fib3_add_pos ((q + 1) * t) t ht
      have hq1_dvd : (fib3 t : ℤ) ∣ (fib3 ((q + 1) * t) : ℤ) := by
        rcases ih with ⟨u, hu⟩
        refine ⟨u * (fib3 t : ℤ) + ((q + 1 : ℕ) : ℤ) * (fib3 (t + 1) : ℤ) ^ q, ?_⟩
        simp only [Nat.add_sub_cancel] at hu
        linarith
      rcases ih with ⟨u, hu⟩
      simp only [Nat.add_sub_cancel] at hu
      rcases hshift_mod with ⟨v, hv⟩
      rcases hq1_dvd with ⟨w, hw⟩
      refine ⟨v + u * (fib3 (t + 1) : ℤ) - 3 * w, ?_⟩
      have hq2sub : q + 1 + 1 - 1 = q + 1 := by omega
      rw [hq2sub, hadd, hpred_eq]
      have h1 : (fib3 ((q + 1) * t + 1) : ℤ) = (fib3 (t + 1) : ℤ) ^ (q + 1) + (fib3 t : ℤ) * v := by
        linarith
      have h2 : (fib3 ((q + 1) * t) : ℤ) =
          ((q + 1 : ℕ) : ℤ) * (fib3 (t + 1) : ℤ) ^ q * (fib3 t : ℤ) + (fib3 t : ℤ) ^ 2 * u := by
        linarith
      rw [h1]
      calc ((fib3 (t + 1) : ℤ) ^ (q + 1) + (fib3 t : ℤ) * v) * (fib3 t : ℤ) +
            (fib3 ((q + 1) * t) : ℤ) * ((fib3 (t + 1) : ℤ) - 3 * (fib3 t : ℤ)) -
            ((q + 1 + 1 : ℕ) : ℤ) * (fib3 (t + 1) : ℤ) ^ (q + 1) * (fib3 t : ℤ)
          = (fib3 t : ℤ) ^ 2 * v +
            ((fib3 ((q + 1) * t) : ℤ) -
              ((q + 1 : ℕ) : ℤ) * (fib3 (t + 1) : ℤ) ^ q * (fib3 t : ℤ)) * (fib3 (t + 1) : ℤ) -
            3 * (fib3 ((q + 1) * t) : ℤ) * (fib3 t : ℤ) := by
              push_cast; ring
        _ = (fib3 t : ℤ) ^ 2 * (v + u * (fib3 (t + 1) : ℤ) - 3 * w) := by
              rw [hu, hw]; ring

private lemma prime_pow_dvd_fib3_lift {p : ℕ} (hp : p.Prime) :
    ∀ e : ℕ, 1 ≤ e → p ^ e ∣ fib3 (p ^ (e - 1) * z p) := by
  intro e he
  induction e with
  | zero => omega
  | succ e ih =>
    cases e with
    | zero =>
      simp only [Nat.sub_self, pow_zero, one_mul, zero_add, pow_one]
      exact (z_spec hp.two_le).2
    | succ e =>
      have hprev := ih (by omega)
      set t := p ^ e * z p
      have ht_pos : 1 ≤ t := Nat.mul_pos (pow_pos hp.pos e) (z_spec hp.two_le).1
      have hmod := fib3_mul_mod_sq t ht_pos p
      have hsq_dvd : ((p ^ (e + 2) : ℕ) : ℤ) ∣ (fib3 t : ℤ) ^ 2 := by
        have hp1 : ((p ^ (e + 1) : ℕ) : ℤ) ∣ (fib3 t : ℤ) := Int.natCast_dvd_natCast.mpr hprev
        have hp2 := mul_dvd_mul hp1 hp1
        have hle : e + 2 ≤ (e + 1) + (e + 1) := by omega
        have hd : ((p ^ (e + 2) : ℕ) : ℤ) ∣ ((p ^ (e + 1) : ℕ) : ℤ) * ((p ^ (e + 1) : ℕ) : ℤ) := by
          exact_mod_cast (by rw [← pow_add]; exact Nat.pow_dvd_pow p hle)
        exact dvd_trans hd (by simpa [sq] using hp2)
      have hlin_dvd : ((p ^ (e + 2) : ℕ) : ℤ) ∣
          (p : ℤ) * (fib3 (t + 1) : ℤ) ^ (p - 1) * (fib3 t : ℤ) := by
        have hp1 : ((p ^ (e + 1) : ℕ) : ℤ) ∣ (fib3 t : ℤ) := Int.natCast_dvd_natCast.mpr hprev
        have hmul : (p : ℤ) * ((p ^ (e + 1) : ℕ) : ℤ) ∣
            (p : ℤ) * (fib3 t : ℤ) * (fib3 (t + 1) : ℤ) ^ (p - 1) :=
          dvd_mul_of_dvd_left (mul_dvd_mul_left (p : ℤ) hp1) _
        have hpow_eq : ((p ^ (e + 2) : ℕ) : ℤ) = (p : ℤ) * ((p ^ (e + 1) : ℕ) : ℤ) := by
          push_cast; rw [pow_succ']
        rw [hpow_eq]
        simpa only [mul_assoc, mul_comm, mul_left_comm] using hmul
      have htot : ((p ^ (e + 2) : ℕ) : ℤ) ∣ (fib3 (p * t) : ℤ) := by
        have hd := dvd_add (dvd_trans hsq_dvd hmod) hlin_dvd
        simpa only [sub_add_cancel] using hd
      have hnat : p ^ (e + 2) ∣ fib3 (p * t) := Int.natCast_dvd_natCast.mp htot
      have hexp : p ^ (e + 1 + 1 - 1) * z p = p * t := by
        dsimp only [t]
        rw [show e + 1 + 1 - 1 = e + 1 by omega, pow_succ', mul_assoc]
      rwa [hexp]

private lemma neg_one_ne_one_zmod_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (-1 : ZMod p) ≠ 1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by
    have : (1 : ZMod p) + 1 = 0 := by
      have := congrArg (· + 1) h
      simpa using this.symm
    simpa only [Nat.cast_ofNat, one_add_one_eq_two] using this
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
  have hle := Nat.le_of_dvd (by omega) hd
  have := hp.two_le
  omega

private lemma a_prime_classify {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (Odd (z p) → a p = 4) ∧
    (Even (z p) →
      ((fib3 (z p + 1) : ZMod p) = 1 ∧ a p = 1) ∨
      ((fib3 (z p + 1) : ZMod p) = -1 ∧ a p = 2)) := by
  have hcls := a_prime_pow_classify hp hp2 (le_refl 1)
  have hcast : ∀ x : ℕ, ((x : ZMod (p ^ 1)) = 1 ↔ (x : ZMod p) = 1) ∧
      ((x : ZMod (p ^ 1)) = -1 ↔ (x : ZMod p) = -1) := by
    intro x
    have hhom : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
    constructor
    · constructor
      · intro h; simpa only [map_natCast, map_one] using congrArg hhom h
      · intro h; apply hhom.injective; simpa only [map_natCast, map_one] using h
    · constructor
      · intro h; simpa only [map_natCast, map_neg, map_one] using congrArg hhom h
      · intro h; apply hhom.injective; simpa only [map_natCast, map_neg, map_one] using h
  refine ⟨by simpa only [pow_one] using hcls.1, fun hev => ?_⟩
  rcases hcls.2 (by simpa only [pow_one] using hev) with ⟨h1, ha1⟩ | ⟨hm1, ha2⟩
  · left
    have h1' : (fib3 (z p + 1) : ZMod (p ^ 1)) = 1 := by simpa only [pow_one] using h1
    exact ⟨(hcast _).1.mp h1', by simpa only [pow_one] using ha1⟩
  · right
    have hm1' : (fib3 (z p + 1) : ZMod (p ^ 1)) = -1 := by simpa only [pow_one] using hm1
    exact ⟨(hcast _).2.mp hm1', by simpa only [pow_one] using ha2⟩

private lemma a_prime_pow_eq_a_prime {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    a (p ^ e) = a p := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpe2 : 2 ≤ p ^ e := le_trans (by omega) (Nat.le_self_pow (by omega) p)
  have hzp_dvd : z p ∣ z (p ^ e) := by
    apply (dvd_fib3_iff_z_dvd hp.two_le).mp
    exact dvd_trans (dvd_pow_self p (by omega)) (z_spec hpe2).2
  have hzpe_dvd : z (p ^ e) ∣ p ^ (e - 1) * z p :=
    (dvd_fib3_iff_z_dvd hpe2).mp (prime_pow_dvd_fib3_lift hp e he)
  obtain ⟨m, hm⟩ := hzp_dvd
  have hm_dvd : m ∣ p ^ (e - 1) := by
    rw [hm, mul_comm (p ^ (e - 1)) (z p)] at hzpe_dvd
    exact (mul_dvd_mul_iff_left (z_spec hp.two_le).1.ne').mp hzpe_dvd
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hm_odd : Odd m := (hp_odd.pow).of_dvd_nat hm_dvd
  have hcls_e := a_prime_pow_classify hp hp2 he
  have hcls_1 := a_prime_classify hp hp2
  rcases Nat.even_or_odd (z p) with hev | hodd
  · have hev_e : Even (z (p ^ e)) := by rw [hm]; exact hev.mul_right m
    have hlam1_cast : (fib3 (z (p ^ e) + 1) : ZMod p) = (fib3 (z p + 1) : ZMod p) := by
      have hm' : z (p ^ e) = m * z p := by rw [hm, mul_comm]
      rw [hm', fib3_zmod_mul_shift (z_spec hp.two_le).2 m 1]
      simp only [fib3, Nat.cast_one, mul_one]
      rcases hcls_1.2 hev with ⟨h1, _⟩ | ⟨hm1, _⟩
      · rw [h1, one_pow]
      · rw [hm1, Odd.neg_one_pow hm_odd]
    have hproj : ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)
        (fib3 (z (p ^ e) + 1) : ZMod (p ^ e)) = (fib3 (z (p ^ e) + 1) : ZMod p) := by
      rw [map_natCast]
    have hne_p : (-1 : ZMod p) ≠ 1 := neg_one_ne_one_zmod_odd_prime hp hp2
    rcases hcls_e.2 hev_e with ⟨he1, hae1⟩ | ⟨hem1, hae2⟩ <;>
    rcases hcls_1.2 hev with ⟨h11, ha11⟩ | ⟨h1m1, ha12⟩
    · rw [hae1, ha11]
    · exfalso
      rw [he1, map_one] at hproj
      rw [h1m1] at hlam1_cast
      exact hne_p (hlam1_cast.symm.trans hproj.symm)
    · exfalso
      rw [hem1, map_neg, map_one] at hproj
      rw [h11] at hlam1_cast
      exact hne_p (hproj.trans hlam1_cast)
    · rw [hae2, ha12]
  · have hodd_e : Odd (z (p ^ e)) := by rw [hm]; exact hodd.mul hm_odd
    rw [hcls_e.1 hodd_e, hcls_1.1 hodd]

/-! ### Part 4: Unconditional `C2` Mod-8 Quadratic-Splitting Obstruction (`a p ≠ 2`) -/

private lemma zmod13_qr_check (r : ℕ)
    (hr : r = 1 ∨ r = 3 ∨ r = 4 ∨ r = 9 ∨ r = 10 ∨ r = 12) :
    IsSquare (r : ZMod 13) ∧ (r : ZMod 13) ≠ 0 := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨1, by decide⟩, by decide⟩
  · exact ⟨⟨4, by decide⟩, by decide⟩
  · exact ⟨⟨2, by decide⟩, by decide⟩
  · exact ⟨⟨3, by decide⟩, by decide⟩
  · exact ⟨⟨6, by decide⟩, by decide⟩
  · exact ⟨⟨5, by decide⟩, by decide⟩

private lemma isSquare_thirteen_of_C2 {p : ℕ} (hp : p.Prime) (hc2 : p % 104 ∈ C2) :
    IsSquare (13 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hmod8 : p % 8 = 5 := by
    simp only [C2, Finset.mem_insert, Finset.mem_singleton] at hc2
    rcases hc2 with h | h | h | h | h | h <;> omega
  have hmod13 : p % 13 = 1 ∨ p % 13 = 3 ∨ p % 13 = 4 ∨ p % 13 = 9 ∨ p % 13 = 10 ∨ p % 13 = 12 := by
    simp only [C2, Finset.mem_insert, Finset.mem_singleton] at hc2
    rcases hc2 with h | h | h | h | h | h <;> omega
  have hp2 : p ≠ 2 := by omega
  have hp13 : p ≠ 13 := by omega
  have h13prime : Nat.Prime 13 := by decide
  have : Fact (Nat.Prime 13) := ⟨h13prime⟩
  have hqr := legendreSym.quadratic_reciprocity' hp2 (by decide : (13 : ℕ) ≠ 2)
  have hsign : (-1 : ℤ) ^ (p / 2 * (13 / 2)) = 1 := by
    have hev : Even (p / 2) := ⟨p / 4, by omega⟩
    exact (hev.mul_right (13 / 2)).neg_one_pow
  rw [hsign, one_mul] at hqr
  have hleg13 : legendreSym 13 p = 1 := by
    have hcast : (p : ZMod 13) = ((p % 13 : ℕ) : ZMod 13) :=
      (ZMod.natCast_eq_natCast_iff' p (p % 13) 13).mpr (Nat.mod_mod p 13).symm
    have hsq13 : IsSquare (p : ZMod 13) ∧ (p : ZMod 13) ≠ 0 := by
      rw [hcast]
      exact zmod13_qr_check (p % 13) hmod13
    exact (legendreSym.eq_one_iff 13 (by simpa only [Int.cast_natCast] using hsq13.2)).mpr
      (by simpa only [Int.cast_natCast] using hsq13.1)
  have hlegp : legendreSym p 13 = 1 := by
    have hq : legendreSym p (13 : ℤ) = legendreSym 13 (p : ℤ) := by
      simpa only [Nat.cast_ofNat] using hqr.symm
    rw [hq, hleg13]
  have h13ne : ((13 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 13 := (ZMod.natCast_eq_zero_iff 13 p).mp (by simpa using h0)
    rcases (Nat.dvd_prime h13prime).mp hd with h1 | h13
    · exact hp.ne_one h1
    · exact hp13 h13
  have hsqz := (legendreSym.eq_one_iff p h13ne).mp hlegp
  simpa only [Int.cast_ofNat] using hsqz

private lemma fib3_binet_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {s : ZMod p} (hs : s ^ 2 = 13) :
    let α : ZMod p := (3 + s) * (2 : ZMod p)⁻¹
    let β : ZMod p := (3 - s) * (2 : ZMod p)⁻¹
    ∀ k : ℕ, (fib3 k : ZMod p) * s = α ^ k - β ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by omega) hd
    have hp2le := hp.two_le
    omega
  intro α β
  have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
  have hα2 : α ^ 2 = 3 * α + 1 := by
    dsimp only [α]
    have h4 : (2 : ZMod p)⁻¹ ^ 2 * 4 = 1 := by
      calc (2 : ZMod p)⁻¹ ^ 2 * 4 = ((2 : ZMod p) * (2 : ZMod p)⁻¹) ^ 2 := by ring
        _ = 1 := by rw [h2inv, one_pow]
    calc ((3 + s) * (2 : ZMod p)⁻¹) ^ 2
        = (9 + 6 * s + s ^ 2) * (2 : ZMod p)⁻¹ ^ 2 := by ring
      _ = (22 + 6 * s) * (2 : ZMod p)⁻¹ ^ 2 := by rw [hs]; ring
      _ = (3 * (3 + s) * (2 : ZMod p) + 4) * (2 : ZMod p)⁻¹ ^ 2 := by ring
      _ = 3 * ((3 + s) * (2 : ZMod p)⁻¹) * ((2 : ZMod p) * (2 : ZMod p)⁻¹) +
          (2 : ZMod p)⁻¹ ^ 2 * 4 := by ring
      _ = 3 * ((3 + s) * (2 : ZMod p)⁻¹) + 1 := by rw [h2inv, h4]; ring
  have hβ2 : β ^ 2 = 3 * β + 1 := by
    dsimp only [β]
    have h4 : (2 : ZMod p)⁻¹ ^ 2 * 4 = 1 := by
      calc (2 : ZMod p)⁻¹ ^ 2 * 4 = ((2 : ZMod p) * (2 : ZMod p)⁻¹) ^ 2 := by ring
        _ = 1 := by rw [h2inv, one_pow]
    calc ((3 - s) * (2 : ZMod p)⁻¹) ^ 2
        = (9 - 6 * s + s ^ 2) * (2 : ZMod p)⁻¹ ^ 2 := by ring
      _ = (22 - 6 * s) * (2 : ZMod p)⁻¹ ^ 2 := by rw [hs]; ring
      _ = (3 * (3 - s) * (2 : ZMod p) + 4) * (2 : ZMod p)⁻¹ ^ 2 := by ring
      _ = 3 * ((3 - s) * (2 : ZMod p)⁻¹) * ((2 : ZMod p) * (2 : ZMod p)⁻¹) +
          (2 : ZMod p)⁻¹ ^ 2 * 4 := by ring
      _ = 3 * ((3 - s) * (2 : ZMod p)⁻¹) + 1 := by rw [h2inv, h4]; ring
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [fib3]
    | 1 =>
      simp only [fib3, Nat.cast_one, one_mul, pow_one]
      dsimp only [α, β]
      calc s = s * ((2 : ZMod p) * (2 : ZMod p)⁻¹) := by rw [h2inv, mul_one]
        _ = (3 + s) * (2 : ZMod p)⁻¹ - (3 - s) * (2 : ZMod p)⁻¹ := by ring
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have hnat : fib3 (k + 2) = 3 * fib3 (k + 1) + fib3 k := rfl
      have hrec : (fib3 (k + 2) : ZMod p) =
          3 * (fib3 (k + 1) : ZMod p) + (fib3 k : ZMod p) := by
        have hc := congrArg (Nat.cast : ℕ → ZMod p) hnat
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hc
      rw [hrec]
      calc (3 * (fib3 (k + 1) : ZMod p) + (fib3 k : ZMod p)) * s
          = 3 * ((fib3 (k + 1) : ZMod p) * s) + (fib3 k : ZMod p) * s := by ring
        _ = 3 * (α ^ (k + 1) - β ^ (k + 1)) + (α ^ k - β ^ k) := by rw [h1, h0]
        _ = α ^ k * (3 * α + 1) - β ^ k * (3 * β + 1) := by ring
        _ = α ^ k * α ^ 2 - β ^ k * β ^ 2 := by rw [hα2, hβ2]
        _ = α ^ (k + 2) - β ^ (k + 2) := by ring

private lemma a_ne_two_of_C2 {p : ℕ} (hp : p.Prime) (hc2 : p % 104 ∈ C2) :
    a p ≠ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hmod8 : p % 8 = 5 := by
    simp only [C2, Finset.mem_insert, Finset.mem_singleton] at hc2
    rcases hc2 with h | h | h | h | h | h <;> omega
  have hp2 : p ≠ 2 := by omega
  have hp13 : p ≠ 13 := by
    simp only [C2, Finset.mem_insert, Finset.mem_singleton] at hc2
    rcases hc2 with h | h | h | h | h | h <;> omega
  obtain ⟨s, hs_mul⟩ := isSquare_thirteen_of_C2 hp hc2
  have hs : s ^ 2 = 13 := by rw [sq]; exact hs_mul.symm
  have hs_ne : s ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : 2 ≠ 0)] at hs
    have hd : p ∣ 13 := (ZMod.natCast_eq_zero_iff 13 p).mp (by simpa using hs.symm)
    rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).mp hd with h1 | h13
    · exact hp.ne_one h1
    · exact hp13 h13
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by omega) hd
    have := hp.two_le
    omega
  have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
  let α : ZMod p := (3 + s) * (2 : ZMod p)⁻¹
  let β : ZMod p := (3 - s) * (2 : ZMod p)⁻¹
  have hαβ : α * β = -1 := by
    dsimp only [α, β]
    have h4 : (2 : ZMod p)⁻¹ ^ 2 * 4 = 1 := by
      calc (2 : ZMod p)⁻¹ ^ 2 * 4 = ((2 : ZMod p) * (2 : ZMod p)⁻¹) ^ 2 := by ring
        _ = 1 := by rw [h2inv, one_pow]
    calc (3 + s) * (2 : ZMod p)⁻¹ * ((3 - s) * (2 : ZMod p)⁻¹)
        = (9 - s ^ 2) * (2 : ZMod p)⁻¹ ^ 2 := by ring
      _ = (-4) * (2 : ZMod p)⁻¹ ^ 2 := by rw [hs]; ring
      _ = -((2 : ZMod p)⁻¹ ^ 2 * 4) := by ring
      _ = -1 := by rw [h4]
  have hα_sub_β : α - β = s := by
    dsimp only [α, β]
    calc (3 + s) * (2 : ZMod p)⁻¹ - (3 - s) * (2 : ZMod p)⁻¹
        = s * ((2 : ZMod p) * (2 : ZMod p)⁻¹) := by ring
      _ = s := by rw [h2inv, mul_one]
  have hα_ne : α ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hαβ
    exact one_ne_zero (neg_eq_zero.mp hαβ.symm)
  have hβ_eq : β = -α⁻¹ := by
    apply mul_left_cancel₀ hα_ne
    rw [hαβ, mul_neg, mul_inv_cancel₀ hα_ne]
  have hbin := fib3_binet_zmod hp hp2 hs
  intro ha2
  have hcls := a_prime_classify hp hp2
  rcases Nat.even_or_odd (z p) with ⟨m, hm⟩ | hodd
  · have hm_pos : 0 < m := by
      have hzp := (z_spec hp.two_le).1
      omega
    have hlam_neg : (fib3 (z p + 1) : ZMod p) = -1 := by
      rcases hcls.2 ⟨m, hm⟩ with ⟨_, h1⟩ | ⟨hm1, _⟩
      · omega
      · exact hm1
    have hαz_eq_βz : α ^ (z p) = β ^ (z p) := by
      have hz0 : (fib3 (z p) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (z_spec hp.two_le).2
      have hb := hbin (z p)
      rw [hz0, zero_mul] at hb
      exact sub_eq_zero.mp hb.symm
    have hαz_neg : α ^ (z p) = -1 := by
      have hb1 := hbin (z p + 1)
      rw [pow_succ, pow_succ, ← hαz_eq_βz, ← mul_sub, hα_sub_β] at hb1
      have hmul := mul_right_cancel₀ hs_ne hb1
      rw [hlam_neg] at hmul
      exact hmul.symm
    rw [hm, ← two_mul] at hαz_neg
    rcases Nat.even_or_odd m with ⟨t, ht⟩ | hmodd
    · have h4 : (α ^ t) ^ 4 = -1 := by
        rw [← pow_mul, show t * 4 = 2 * m by omega]
        exact hαz_neg
      have h8 : (α ^ t) ^ 8 = 1 := by
        calc (α ^ t) ^ 8 = ((α ^ t) ^ 4) ^ 2 := by ring
          _ = (-1) ^ 2 := by rw [h4]
          _ = 1 := by norm_num
      have hne1 : (-1 : ZMod p) ≠ 1 := neg_one_ne_one_zmod_odd_prime hp hp2
      have hord8 : orderOf (α ^ t) = 8 := by
        have hd8 : orderOf (α ^ t) ∣ 8 := orderOf_dvd_of_pow_eq_one h8
        have hpos : 0 < orderOf (α ^ t) :=
          orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨8, by omega, h8⟩)
        have hnot4 : ¬ orderOf (α ^ t) ∣ 4 := by
          intro h4d
          have hpow4 : (α ^ t) ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp h4d
          rw [h4] at hpow4
          exact hne1 hpow4
        have hle8 : orderOf (α ^ t) ≤ 8 := Nat.le_of_dvd (by omega) hd8
        interval_cases ho : orderOf (α ^ t) <;> omega
      have hu_ne : α ^ t ≠ 0 := pow_ne_zero t hα_ne
      let u : (ZMod p)ˣ := Units.mk0 (α ^ t) hu_ne
      have hu_ord : orderOf u = 8 := by
        rw [← orderOf_units, show (u : ZMod p) = α ^ t from rfl, hord8]
      have hdvd_card : 8 ∣ Fintype.card (ZMod p)ˣ := hu_ord ▸ orderOf_dvd_card
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp] at hdvd_card
      omega
    · have hβm : β ^ m = α ^ m := by
        rw [hβ_eq, neg_pow, Odd.neg_one_pow hmodd, inv_pow]
        have hαm_ne : α ^ m ≠ 0 := pow_ne_zero m hα_ne
        apply mul_left_cancel₀ hαm_ne
        calc α ^ m * (-1 * (α ^ m)⁻¹) = -(α ^ m * (α ^ m)⁻¹) := by ring
          _ = -1 := by rw [mul_inv_cancel₀ hαm_ne]
          _ = α ^ (2 * m) := hαz_neg.symm
          _ = α ^ m * α ^ m := by rw [← pow_add, show m + m = 2 * m by ring]
      have hbm := hbin m
      rw [hβm, sub_self] at hbm
      have hfm0 : (fib3 m : ZMod p) = 0 := (mul_eq_zero.mp hbm).resolve_right hs_ne
      have hdvd : p ∣ fib3 m := (ZMod.natCast_eq_zero_iff _ _).mp hfm0
      have hle := z_min hm_pos hdvd
      omega
  · have h4 := hcls.1 hodd
    omega

/-! ### Part 5: Partition-of-Unity Sum Rules, Lifting & Kernel Certifications -/

private lemma cnt_eq_cnt_one (C : Finset ℕ) (hoddC : ∀ r ∈ C, r % 2 = 1)
    {e : ℕ} (he : 1 ≤ e) (v N : ℕ) :
    cnt C e v N = cnt C 1 v N := by
  unfold cnt
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hlt, hp, hmod, ha⟩
    have hp2 : p ≠ 2 := by
      have ho := hoddC (p % 104) hmod
      omega
    rw [a_prime_pow_eq_a_prime hp hp2 he] at ha
    rw [pow_one]
    exact ⟨hlt, hp, hmod, ha⟩
  · rintro ⟨hlt, hp, hmod, ha⟩
    have hp2 : p ≠ 2 := by
      have ho := hoddC (p % 104) hmod
      omega
    rw [pow_one] at ha
    rw [a_prime_pow_eq_a_prime hp hp2 he]
    exact ⟨hlt, hp, hmod, ha⟩

private lemma relDens_eq_one (C : Finset ℕ) (hoddC : ∀ r ∈ C, r % 2 = 1)
    {e : ℕ} (he : 1 ≤ e) (v : ℕ) (c : ℝ) :
    RelDens C e v c ↔ RelDens C 1 v c := by
  unfold RelDens
  simp only [cnt_eq_cnt_one C hoddC he v]

private lemma C1_odd : ∀ r ∈ C1, r % 2 = 1 := by decide
private lemma C2_odd : ∀ r ∈ C2, r % 2 = 1 := by decide

private lemma C1_sum_rule (N : ℕ) :
    cnt C1 1 1 N + cnt C1 1 2 N + cnt C1 1 4 N = tot C1 N := by
  unfold cnt tot
  set S := (Finset.range (N + 1)).filter (fun p => p.Prime ∧ p % 104 ∈ C1)
  have hpart : ∀ v : ℕ, (Finset.range (N + 1)).filter
      (fun p => p.Prime ∧ p % 104 ∈ C1 ∧ a (p ^ 1) = v) = S.filter (fun p => a p = v) := by
    intro v
    ext p
    simp only [S, Finset.mem_filter, Finset.mem_range, pow_one]
    tauto
  rw [hpart 1, hpart 2, hpart 4]
  have hd12 : Disjoint (S.filter (fun p => a p = 1)) (S.filter (fun p => a p = 2)) :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
  have hd124 : Disjoint (S.filter (fun p => a p = 1) ∪ S.filter (fun p => a p = 2))
      (S.filter (fun p => a p = 4)) := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr (fun _ _ h1 h4 => by omega),
      Finset.disjoint_filter.mpr (fun _ _ h2 h4 => by omega)⟩
  rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd124]
  congr 1
  ext p
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  · intro hp
    have hpS := hp
    simp only [S, Finset.mem_filter, Finset.mem_range] at hpS
    have hp2 : p ≠ 2 := by
      have ho := C1_odd (p % 104) hpS.2.2
      omega
    have hcls := a_prime_pow_classify hpS.2.1 hp2 (le_refl 1)
    simp only [pow_one] at hcls
    rcases Nat.even_or_odd (z p) with hev | hodd
    · rcases hcls.2 hev with ⟨_, h1⟩ | ⟨_, h2⟩
      · left; left; exact ⟨hp, h1⟩
      · left; right; exact ⟨hp, h2⟩
    · right; exact ⟨hp, hcls.1 hodd⟩

private lemma C2_sum_rule (N : ℕ) :
    cnt C2 1 1 N + cnt C2 1 4 N = tot C2 N := by
  unfold cnt tot
  set S := (Finset.range (N + 1)).filter (fun p => p.Prime ∧ p % 104 ∈ C2)
  have hpart : ∀ v : ℕ, (Finset.range (N + 1)).filter
      (fun p => p.Prime ∧ p % 104 ∈ C2 ∧ a (p ^ 1) = v) = S.filter (fun p => a p = v) := by
    intro v
    ext p
    simp only [S, Finset.mem_filter, Finset.mem_range, pow_one]
    tauto
  rw [hpart 1, hpart 4]
  have hd14 : Disjoint (S.filter (fun p => a p = 1)) (S.filter (fun p => a p = 4)) :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h4 => by omega)
  rw [← Finset.card_union_of_disjoint hd14]
  congr 1
  ext p
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  · intro hp
    have hpS := hp
    simp only [S, Finset.mem_filter, Finset.mem_range] at hpS
    have hp2 : p ≠ 2 := by
      have ho := C2_odd (p % 104) hpS.2.2
      omega
    have hne2 := a_ne_two_of_C2 hpS.2.1 hpS.2.2
    have hcls := a_prime_pow_classify hpS.2.1 hp2 (le_refl 1)
    simp only [pow_one] at hcls
    rcases Nat.even_or_odd (z p) with hev | hodd
    · rcases hcls.2 hev with ⟨_, h1⟩ | ⟨_, h2⟩
      · left; exact ⟨hp, h1⟩
      · exact absurd h2 hne2
    · right; exact ⟨hp, hcls.1 hodd⟩

private lemma tot_C1_pos {N : ℕ} (hN : 17 ≤ N) : 0 < tot C1 N := by
  unfold tot
  apply Finset.card_pos.mpr
  exact ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by decide, by decide⟩⟩

private lemma tot_C2_pos {N : ℕ} (hN : 29 ≤ N) : 0 < tot C2 N := by
  unfold tot
  apply Finset.card_pos.mpr
  exact ⟨29, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by decide, by decide⟩⟩

private lemma relDens_C1_two (h1 : H1) (h2 : H2) : RelDens C1 1 2 (2 / 3) := by
  unfold RelDens
  have hsub : Filter.Tendsto
      (fun N : ℕ => 1 - (cnt C1 1 1 N : ℝ) / (tot C1 N : ℝ) -
        (cnt C1 1 4 N : ℝ) / (tot C1 N : ℝ))
      Filter.atTop (nhds (1 - 1 / 6 - 1 / 6)) :=
    (tendsto_const_nhds.sub h1).sub h2
  have hlim : (1 : ℝ) - 1 / 6 - 1 / 6 = 2 / 3 := by norm_num
  rw [hlim] at hsub
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 17] with N hN
  have hpos : (tot C1 N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (tot_C1_pos hN).ne'
  have hsum : (cnt C1 1 1 N : ℝ) + (cnt C1 1 2 N : ℝ) + (cnt C1 1 4 N : ℝ) = (tot C1 N : ℝ) := by
    exact_mod_cast C1_sum_rule N
  field_simp [hpos]
  linarith

private lemma relDens_C2_one (h3 : H3) : RelDens C2 1 1 (1 / 2) := by
  unfold RelDens
  have hsub : Filter.Tendsto
      (fun N : ℕ => 1 - (cnt C2 1 4 N : ℝ) / (tot C2 N : ℝ))
      Filter.atTop (nhds (1 - 1 / 2)) :=
    tendsto_const_nhds.sub h3
  have hlim : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hlim] at hsub
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 29] with N hN
  have hpos : (tot C2 N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (tot_C2_pos hN).ne'
  have hsum : (cnt C2 1 1 N : ℝ) + (cnt C2 1 4 N : ℝ) = (tot C2 N : ℝ) := by
    exact_mod_cast C2_sum_rule N
  field_simp [hpos]
  linarith

private def fib3ModStep (n : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, x, y => (x, y)
  | k + 1, x, y => fib3ModStep n k y ((3 * y + x) % n)

private lemma fib3ModStep_eq (n : ℕ) :
    ∀ k m : ℕ, fib3ModStep n k (fib3 m % n) (fib3 (m + 1) % n) =
      (fib3 (m + k) % n, fib3 (m + k + 1) % n) := by
  intro k
  induction k with
  | zero =>
    intro m
    simp [fib3ModStep]
  | succ k ih =>
    intro m
    simp only [fib3ModStep]
    have hstep : (3 * (fib3 (m + 1) % n) + fib3 m % n) % n = fib3 (m + 2) % n := by
      have hr : fib3 (m + 2) = 3 * fib3 (m + 1) + fib3 m := rfl
      rw [hr]
      apply mod_eq_of_zmod_eq
      push_cast
      simp [ZMod.natCast_mod]
    rw [hstep]
    have hih := ih (m + 1)
    have h1 : m + 1 + k = m + (k + 1) := by omega
    have h2 : m + 1 + 1 = m + 2 := by omega
    rw [h1, h2] at hih
    exact hih

private lemma fib3_mod_eq_fst (n k : ℕ) :
    fib3 k % n = (fib3ModStep n k (0 % n) (1 % n)).1 := by
  have h := fib3ModStep_eq n k 0
  simpa only [fib3, zero_add] using (congrArg Prod.fst h).symm

private lemma fib3_succ_mod_eq_snd (n k : ℕ) :
    fib3 (k + 1) % n = (fib3ModStep n k (0 % n) (1 % n)).2 := by
  have h := fib3ModStep_eq n k 0
  simpa only [fib3, zero_add] using (congrArg Prod.snd h).symm

private lemma z_eq_of_cert {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (hzero : (fib3ModStep n k (0 % n) (1 % n)).1 = 0)
    (hmin : ∀ j ∈ Finset.Ico 1 k, (fib3ModStep n j (0 % n) (1 % n)).1 ≠ 0) :
    z n = k := by
  have hd : n ∣ fib3 k := Nat.dvd_of_mod_eq_zero (by rw [fib3_mod_eq_fst, hzero])
  have hle : z n ≤ k := z_min hk hd
  have hzpos := (z_spec hn).1
  by_contra hne
  have hlt : z n < k := by omega
  have hmem : z n ∈ Finset.Ico 1 k := Finset.mem_Ico.mpr ⟨hzpos, hlt⟩
  have hnz := hmin (z n) hmem
  have hz0 : fib3 (z n) % n = 0 := Nat.mod_eq_zero_of_dvd (z_spec hn).2
  rw [fib3_mod_eq_fst] at hz0
  exact hnz hz0

private lemma certified_small_primes :
    a 17 = 2 ∧ a 29 = 4 ∧ a 53 = 1 ∧ a 61 = 1 := by
  have h17 : a 17 = 2 := by
    have hz17 : z 17 = 8 := z_eq_of_cert (by omega) (by omega) (by decide) (by decide)
    have hcls := a_prime_classify (p := 17) (by decide) (by omega)
    rcases hcls.2 (by rw [hz17]; exact ⟨4, rfl⟩) with ⟨h1, _⟩ | ⟨_, h2⟩
    · exfalso
      have hm : fib3 9 % 17 = 16 := by rw [fib3_succ_mod_eq_snd 17 8]; decide
      rw [hz17] at h1
      have h1m := mod_eq_of_zmod_eq (y := 1) (by simpa only [Nat.cast_one] using h1)
      change fib3 9 % 17 = 1 % 17 at h1m
      omega
    · exact h2
  have h29 : a 29 = 4 := by
    have hz29 : z 29 = 7 := z_eq_of_cert (by omega) (by omega) (by decide) (by decide)
    have hcls := a_prime_classify (p := 29) (by decide) (by omega)
    exact hcls.1 (by rw [hz29]; exact ⟨3, rfl⟩)
  have h53 : a 53 = 1 := by
    have hz53 : z 53 = 26 := z_eq_of_cert (by omega) (by omega) (by decide) (by decide)
    have hcls := a_prime_classify (p := 53) (by decide) (by omega)
    rcases hcls.2 (by rw [hz53]; exact ⟨13, rfl⟩) with ⟨_, h1⟩ | ⟨hm1, _⟩
    · exact h1
    · exfalso
      have hm : fib3 27 % 53 = 1 := by rw [fib3_succ_mod_eq_snd 53 26]; decide
      rw [hz53] at hm1
      have h52 : (-1 : ZMod 53) = ((52 : ℕ) : ZMod 53) := by decide
      rw [h52] at hm1
      have hm52 := mod_eq_of_zmod_eq hm1
      change fib3 27 % 53 = 52 % 53 at hm52
      omega
  have h61 : a 61 = 1 := by
    have hz61 : z 61 = 30 := z_eq_of_cert (by omega) (by omega) (by decide) (by decide)
    have hcls := a_prime_classify (p := 61) (by decide) (by omega)
    rcases hcls.2 (by rw [hz61]; exact ⟨15, rfl⟩) with ⟨_, h1⟩ | ⟨hm1, _⟩
    · exact h1
    · exfalso
      have hm : fib3 31 % 61 = 1 := by rw [fib3_succ_mod_eq_snd 61 30]; decide
      rw [hz61] at hm1
      have h60 : (-1 : ZMod 61) = ((60 : ℕ) : ZMod 61) := by decide
      rw [h60] at hm1
      have hm60 := mod_eq_of_zmod_eq hm1
      change fib3 31 % 61 = 60 % 61 at hm60
      omega
  exact ⟨h17, h29, h53, h61⟩

end

theorem main : H1 → H2 → H3 → (
    ∀ e : ℕ, 1 ≤ e →
    (RelDens C1 e 1 (1 / 6) ∧ RelDens C1 e 2 (2 / 3) ∧ RelDens C1 e 4 (1 / 6)) ∧
    (RelDens C2 e 1 (1 / 2) ∧ RelDens C2 e 4 (1 / 2))) := by
  intro h1 h2 h3 e he
  have _hcert := certified_small_primes
  have hC1_2 := relDens_C1_two h1 h2
  have hC2_1 := relDens_C2_one h3
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (relDens_eq_one C1 C1_odd he 1 (1 / 6)).mpr h1
  · exact (relDens_eq_one C1 C1_odd he 2 (2 / 3)).mpr hC1_2
  · exact (relDens_eq_one C1 C1_odd he 4 (1 / 6)).mpr h2
  · exact (relDens_eq_one C2 C2_odd he 1 (1 / 2)).mpr hC2_1
  · exact (relDens_eq_one C2 C2_odd he 4 (1 / 2)).mpr h3

end OMA.R_oeis_a322906_R1
