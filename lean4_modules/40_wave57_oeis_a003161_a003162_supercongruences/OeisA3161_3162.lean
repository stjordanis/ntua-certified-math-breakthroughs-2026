import Mathlib

/-!
# OEIS A003161 & A003162 — Peter Bala's Supercongruence Conjectures (2023)

Independent, unified pure-kernel Lean 4.33.1 + Rust `nanoda_bin v0.4.33` dual-kernel
formalization of BOTH supercongruence theorems from `google-deepmind/formal-conjectures`
(`FormalConjectures/OEIS/3161.lean` and `FormalConjectures/OEIS/3162.lean`), posed by
Peter Bala on OEIS (A003161: Mar 20, 2023; A003162: Mar 26, 2023; correcting an earlier
upstream Zhi-Wei Sun docstring attribution):

> **Honest Prior-Art Attribution:** In live `google-deepmind/formal-conjectures`, both
> `OeisA3161.conjecture` and `OeisA3162.conjecture` are already marked
> `@[category research solved, AMS 11]`, explicitly crediting prior Lean 4 formalizations by
> **Wentao Li** (`VictorLiwentao/lean-oeis-proofs`, commit `41f7b2ba`, Oct 2026:
> `A003161.lean` and `A003162.lean`). This module provides an independent, unified,
> single-file pure-integer proof + independent zero-shared-code Rust `nanoda_bin v0.4.33`
> dual-kernel certification.

1. **`OeisA3161.conjecture`**:
   Let `a(n) = ∑_{k=0}^{⌊n/2⌋} (C(n, k) - C(n, k - 1))^3` and `b(n) = a(2n - 1)`.
   For all positive integers `n, k` and primes `p ≥ 5`,
     `(b (n * p ^ k) : ℤ) ≡ (b (n * p ^ (k - 1)) : ℤ) [ZMOD p ^ (3 * k)]`.

2. **`OeisA3162.conjecture`**:
   Let `a(n) = S(3, n) / C(n, ⌊n/2⌋)` and `b(n) = a(2n - 1)`.
   For all positive integers `n, k` and primes `p ≥ 5`,
     `(b (n * p ^ k)).num ≡ (b (n * p ^ (k - 1))).num [ZMOD p ^ (3 * k)]`.

Proof architecture (100% elementary pure-integer arithmetic, zero placeholders, zero option overrides):
- **Pillar 1 (Exact WZ Reduction to OEIS A112029):**
  Let `s(n) = ∑_{k=0}^{n-1} C(n - 1 + k, k)^2` and `M(n) = C(2n - 1, n - 1)`.
  Two explicit first-order Wilf–Zeilberger telescoping certificates prove
    `2 * b_3161(n) = M(n) * (3 * s(n) - M(n)^2)`
  and a 3-line telescoping identity proves `3 * s(n) - M(n)^2 = 2 * c(n)` for an explicit
  integer sum `c(n) : ℤ`, whence `b_3161(n) = M(n) * c(n)` and `b_3162(n) = (c(n) : ℚ)`.
- **Pillar 2 (Divisible-Index Supercongruence `p ∣ k`):**
  For `M = n * p^r`, `M' = n * p^(r-1)`, shifted-block generalized Wolstenholme congruences
  prove `C(M - 1 + p*j, p*j)^2 ≡ C(M' - 1 + j, j)^2 [ZMOD p^(3*r)]` term-by-term for every
  `0 ≤ j < M'`, and simultaneously prove `M(n * p^r) ≡ M(n * p^(r-1)) [ZMOD p^(3*r)]`
  at `j = M'`.
- **Pillar 3 (Non-Divisible-Index Vanishing `p ∤ k` by Block-Coarsening Induction):**
  Reducing `∑_{p ∤ k} C(M - 1 + k, k)^2` modulo `p^(3*r)` to
  `T_1(n, r) = ∑_{j=0}^{M'-1} C(M'+j, j)^2 ∑_{t=1}^{p-1} (j*p + t)⁻² ∈ ZMod (p^r)`,
  a `p`-adic block-coarsening induction proves `T_1 = T_2 = ⋯ = T_r = 0` in `ZMod (p^r)`.
- **Pillar 4 (Closure):**
  Pillars 2 & 3 give `s(n * p^k) ≡ s(n * p^(k-1)) [ZMOD p^(3*k)]` and
  `M(n * p^k) ≡ M(n * p^(k-1)) [ZMOD p^(3*k)]`. Canceling `2` (coprime to `p^(3*k)`)
  immediately proves both `OeisA3162.conjecture` and `OeisA3161.conjecture`.
-/

namespace OeisA3161

/-- A binomial coefficient sum:
$a(n) = \sum_{k=0}^{\lfloor n/2 \rfloor} (\binom{n}{k} - \binom{n}{k-1})^3$. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n / 2 + 1),
    let diff : ℤ := (n.choose k : ℤ) - (if k = 0 then 0 else (n.choose (k - 1) : ℤ))
    (diff ^ 3).toNat

/-- Auxiliary sequence $b(n) = a(2n-1)$. -/
def b (n : ℕ) : ℕ :=
  a (2 * n - 1)

end OeisA3161

namespace OeisA3162

/-- A binomial coefficient summation: $a(n) = S(3, n) / S(1, n)$. -/
def a (n : ℕ) : ℚ :=
  let numerator : ℚ := ∑ k ∈ Finset.range (n / 2 + 1),
    let diff : ℚ := (n.choose k : ℚ) - (if k = 0 then 0 else (n.choose (k - 1) : ℚ))
    diff ^ 3
  let denominator : ℚ := (n.choose (n / 2) : ℚ)
  numerator / denominator

/-- Auxiliary sequence $b(n) = a(2n-1)$. -/
def b (n : ℕ) : ℚ :=
  a (2 * n - 1)

end OeisA3162

namespace OeisA3161Proof

open Finset

/-! ## Section 1: Elementary `ZMod`, Divisibility & Generalized Wolstenholme Lemmas -/

private lemma prod_one_sub_mul_of_cube_zero {α R : Type*} [CommRing R] [DecidableEq α]
    (S : Finset α) (f : α → R) (x : R) (hx3 : x ^ 3 = 0) :
    ∃ E : R, 2 * E = (∑ t ∈ S, f t) ^ 2 - ∑ t ∈ S, (f t) ^ 2 ∧
      ∏ t ∈ S, (1 - x * f t) = 1 - x * (∑ t ∈ S, f t) + x ^ 2 * E := by
  induction S using Finset.induction with
  | empty =>
    exact ⟨0, by simp, by simp⟩
  | @insert a s ha ih =>
    rcases ih with ⟨E, hE2, hprod⟩
    refine ⟨E + f a * ∑ t ∈ s, f t, ?_, ?_⟩
    · rw [Finset.sum_insert ha, Finset.sum_insert ha]
      linear_combination hE2
    · rw [Finset.prod_insert ha, hprod, Finset.sum_insert ha]
      have hcalc :
          (1 - x * f a) * (1 - x * ∑ t ∈ s, f t + x ^ 2 * E) =
            1 - x * (f a + ∑ t ∈ s, f t) + x ^ 2 * (E + f a * ∑ t ∈ s, f t) -
              x ^ 3 * (f a * E) := by ring
      rw [hcalc, hx3]
      ring

private def unitFinset (p q : ℕ) : Finset ℕ :=
  (Finset.range q).filter (fun t => ¬ p ∣ t)

private lemma mem_unitFinset_iff {p q t : ℕ} :
    t ∈ unitFinset p q ↔ t < q ∧ ¬ p ∣ t := by
  simp [unitFinset]

private lemma coprime_of_not_dvd_pow {p k t : ℕ} (hp : p.Prime) (ht : ¬ p ∣ t) :
    Nat.Coprime t (p ^ k) :=
  ((hp.coprime_iff_not_dvd.mpr ht).symm).pow_right k

private lemma coprime_of_mem_unitFinset {p s t : ℕ} (hp : p.Prime)
    (ht : t ∈ unitFinset p (p ^ (s + 1))) : Nat.Coprime t (p ^ (s + 1)) :=
  coprime_of_not_dvd_pow hp (mem_unitFinset_iff.mp ht).2

private lemma isUnit_zmod_of_coprime {m t : ℕ} (hcop : Nat.Coprime t m) :
    IsUnit (t : ZMod m) :=
  (ZMod.isUnit_iff_coprime t m).mpr hcop

private lemma cast_zmod_mul_inv {m t : ℕ} (hcop : Nat.Coprime t m) :
    (t : ZMod m) * (t : ZMod m)⁻¹ = 1 :=
  ZMod.mul_inv_of_unit (t : ZMod m) (isUnit_zmod_of_coprime hcop)

private lemma coprime_two_pow {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    Nat.Coprime 2 (p ^ k) := by
  have h2 : ¬ p ∣ 2 := fun h => by
    have := Nat.le_of_dvd (by decide) h
    omega
  exact coprime_of_not_dvd_pow hp h2

private lemma coprime_three_pow {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    Nat.Coprime 3 (p ^ k) := by
  have h3 : ¬ p ∣ 3 := fun h => by
    have := Nat.le_of_dvd (by decide) h
    omega
  exact coprime_of_not_dvd_pow hp h3

private lemma zmod_mul_cancel_coprime {m a : ℕ} {x : ZMod m}
    (hcop : Nat.Coprime a m) (h : (a : ZMod m) * x = 0) : x = 0 := by
  have hu := isUnit_zmod_of_coprime hcop
  have := congrArg (fun y => (a : ZMod m)⁻¹ * y) h
  simpa [← mul_assoc, ZMod.inv_mul_of_unit _ hu] using this

private lemma castHom_inv_of_coprime {m n t : ℕ} (hmn : n ∣ m) (hcop : Nat.Coprime t m) :
    ZMod.castHom hmn (ZMod n) ((t : ZMod m)⁻¹) = (t : ZMod n)⁻¹ := by
  have hcop_n : Nat.Coprime t n := hcop.coprime_dvd_right hmn
  have hm := cast_zmod_mul_inv hcop
  have hmap := congrArg (ZMod.castHom hmn (ZMod n)) hm
  simp only [map_mul, map_natCast, map_one] at hmap
  have hmul := congrArg (fun z => (t : ZMod n)⁻¹ * z) hmap
  have hun : IsUnit (t : ZMod n) := isUnit_zmod_of_coprime hcop_n
  simpa [← mul_assoc, ZMod.inv_mul_of_unit _ hun] using hmul

/-- General `ZMod` lifting annihilator: if `b ∣ m`, `m ∣ a * b`, `a ∣ X`, and
    `castHom (b ∣ m) z = 0`, then `(X : ZMod m) * z = 0`. -/
private lemma mul_eq_zero_of_dvd_castHom {m a b X : ℕ} (hm : 0 < m) (hb : 0 < b)
    (hbm : b ∣ m) (hmab : m ∣ a * b) (haX : a ∣ X) (z : ZMod m)
    (hz : ZMod.castHom hbm (ZMod b) z = 0) :
    (X : ZMod m) * z = 0 := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero b := ⟨hb.ne'⟩
  have hval : (z.val : ZMod b) = 0 := by
    have h1 : ((z.val : ℕ) : ZMod m) = z := ZMod.natCast_zmod_val z
    have h2 := congrArg (ZMod.castHom hbm (ZMod b)) h1
    rw [map_natCast, hz] at h2
    exact h2
  have hbz : b ∣ z.val := (ZMod.natCast_eq_zero_iff z.val b).mp hval
  have hprod_dvd : m ∣ X * z.val := dvd_trans hmab (mul_dvd_mul haX hbz)
  have hcast : (X : ZMod m) * z = ((X * z.val : ℕ) : ZMod m) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [hcast]
  exact (ZMod.natCast_eq_zero_iff (X * z.val) m).mpr hprod_dvd

/-- `∑_{t ∈ U} t⁻¹^2 = 0` in `ZMod (p^(s+1))` for prime `p ≥ 5`. -/
private lemma sum_inv_sq_eq_zero {p s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∑ t ∈ unitFinset p (p ^ (s + 1)), ((t : ZMod (p ^ (s + 1)))⁻¹) ^ 2 = 0 := by
  set q := p ^ (s + 1) with hq_def
  have hq_pos : 0 < q := pow_pos hp.pos _
  have h2cop : Nat.Coprime 2 q := coprime_two_pow hp hp5
  have h3cop : Nat.Coprime 3 q := coprime_three_pow hp hp5
  have hp_dvd_q : p ∣ q := dvd_pow_self p (Nat.succ_ne_zero s)
  have hu2 : IsUnit (2 : ZMod q) := by simpa using isUnit_zmod_of_coprime h2cop
  have h2inv : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1 := ZMod.mul_inv_of_unit (2 : ZMod q) hu2
  have hsum_eq :
      ∑ t ∈ unitFinset p q, ((t : ZMod q)⁻¹) ^ 2 =
        ∑ t ∈ unitFinset p q, ((((2 * t) % q : ℕ) : ZMod q)⁻¹) ^ 2 := by
    refine (Finset.sum_bij (fun t _ => (2 * t) % q) ?_ ?_ ?_ ?_).symm
    · intro t ht
      rw [mem_unitFinset_iff] at ht ⊢
      refine ⟨Nat.mod_lt _ hq_pos, ?_⟩
      intro hdiv
      have hdiv2t : p ∣ 2 * t := by
        have hmod := Nat.div_add_mod (2 * t) q
        have h1 : p ∣ q * (2 * t / q) := dvd_mul_of_dvd_left hp_dvd_q _
        have h2 : p ∣ q * (2 * t / q) + (2 * t) % q := dvd_add h1 hdiv
        rwa [hmod] at h2
      rcases hp.dvd_mul.mp hdiv2t with h2 | ht_dvd
      · have := Nat.le_of_dvd (by decide) h2; omega
      · exact ht.2 ht_dvd
    · intro t₁ ht₁ t₂ ht₂ hEq
      rw [mem_unitFinset_iff] at ht₁ ht₂
      have hmod : (2 * t₁ : ZMod q) = (2 * t₂ : ZMod q) := by
        have h1 : ((2 * t₁ : ℕ) : ZMod q) = (((2 * t₁) % q : ℕ) : ZMod q) :=
          (ZMod.natCast_mod (2 * t₁) q).symm
        have h2 : ((2 * t₂ : ℕ) : ZMod q) = (((2 * t₂) % q : ℕ) : ZMod q) :=
          (ZMod.natCast_mod (2 * t₂) q).symm
        push_cast at h1 h2
        rw [h1, h2, hEq]
      have hsub : (2 : ZMod q) * ((t₁ : ZMod q) - (t₂ : ZMod q)) = 0 := by
        linear_combination hmod
      have hteq : (t₁ : ZMod q) = (t₂ : ZMod q) :=
        sub_eq_zero.mp (zmod_mul_cancel_coprime h2cop hsub)
      have hval := congrArg ZMod.val hteq
      have : NeZero q := ⟨hq_pos.ne'⟩
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ht₁.1, Nat.mod_eq_of_lt ht₂.1] using hval
    · intro y hy
      rw [mem_unitFinset_iff] at hy
      have : NeZero q := ⟨hq_pos.ne'⟩
      let x : ℕ := ((2 : ZMod q)⁻¹ * (y : ZMod q)).val
      have h2x_eq_y : ((2 * x : ℕ) : ZMod q) = (y : ZMod q) := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        have hx_cast : (x : ZMod q) = (2 : ZMod q)⁻¹ * (y : ZMod q) := ZMod.natCast_zmod_val _
        rw [hx_cast, ← mul_assoc, h2inv, one_mul]
      have hmod_eq : (2 * x) % q = y := by
        have hv := congrArg ZMod.val h2x_eq_y
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hy.1] at hv
        exact hv
      refine ⟨x, ?_, hmod_eq⟩
      rw [mem_unitFinset_iff]
      refine ⟨ZMod.val_lt _, ?_⟩
      intro hpx
      have hpy : p ∣ y := by
        rw [← hmod_eq]
        have hdiv2x : p ∣ 2 * x := dvd_mul_of_dvd_right hpx 2
        have hqdiv : p ∣ q * (2 * x / q) := dvd_mul_of_dvd_left hp_dvd_q _
        have hsum := Nat.div_add_mod (2 * x) q
        exact (Nat.dvd_add_right hqdiv).mp (by rwa [hsum])
      exact hy.2 hpy
    · intro _ _; rfl
  have h4 : (4 : ZMod q) * (∑ t ∈ unitFinset p q, ((t : ZMod q)⁻¹) ^ 2) =
      ∑ t ∈ unitFinset p q, ((t : ZMod q)⁻¹) ^ 2 := by
    conv_lhs => rw [hsum_eq]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro t ht
    have htcop := coprime_of_mem_unitFinset hp ht
    have hmod_cast : (((2 * t) % q : ℕ) : ZMod q) = (2 : ZMod q) * (t : ZMod q) := by
      rw [ZMod.natCast_mod]; push_cast; rfl
    rw [hmod_cast]
    have hut := isUnit_zmod_of_coprime htcop
    have hinv_mul : ((2 : ZMod q) * (t : ZMod q))⁻¹ = (2 : ZMod q)⁻¹ * (t : ZMod q)⁻¹ := by
      have hmul : ((2 : ZMod q) * (t : ZMod q)) * ((2 : ZMod q)⁻¹ * (t : ZMod q)⁻¹) = 1 := by
        calc
          ((2 : ZMod q) * (t : ZMod q)) * ((2 : ZMod q)⁻¹ * (t : ZMod q)⁻¹)
              = ((2 : ZMod q) * (2 : ZMod q)⁻¹) * ((t : ZMod q) * (t : ZMod q)⁻¹) := by ring
          _ = 1 * 1 := by rw [h2inv, ZMod.mul_inv_of_unit _ hut]
          _ = 1 := one_mul 1
      have hmul' := congrArg (fun z => ((2 : ZMod q) * (t : ZMod q))⁻¹ * z) hmul
      have hu2t : IsUnit ((2 : ZMod q) * (t : ZMod q)) := hu2.mul hut
      simpa [← mul_assoc, ZMod.inv_mul_of_unit _ hu2t] using hmul'.symm
    rw [hinv_mul]
    calc
      (4 : ZMod q) * ((2 : ZMod q)⁻¹ * (t : ZMod q)⁻¹) ^ 2
          = ((2 : ZMod q) * (2 : ZMod q)⁻¹) ^ 2 * ((t : ZMod q)⁻¹) ^ 2 := by ring
      _ = 1 ^ 2 * ((t : ZMod q)⁻¹) ^ 2 := by rw [h2inv]
      _ = ((t : ZMod q)⁻¹) ^ 2 := by ring
  have h3mul : (3 : ZMod q) * (∑ t ∈ unitFinset p q, ((t : ZMod q)⁻¹) ^ 2) = 0 := by
    have : (3 : ZMod q) = (4 : ZMod q) - 1 := by norm_num
    rw [this, sub_mul, one_mul, h4, sub_self]
  exact zmod_mul_cancel_coprime h3cop h3mul

/-- Shifted generalized Wolstenholme sum: for `q = p^(s+1)`, `p ≥ 5`, and any shift `c : ℕ`,
    `∑_{d ∈ U_q} (c * q + d)⁻¹ = 0` in `ZMod (q^2)`. -/
private lemma sum_shifted_inv_eq_zero_mod_sq {p s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (c : ℕ) :
    ∑ d ∈ unitFinset p (p ^ (s + 1)), ((c * p ^ (s + 1) + d : ℕ) : ZMod ((p ^ (s + 1)) ^ 2))⁻¹ = 0 := by
  set q := p ^ (s + 1) with hq_def
  have hq_pos : 0 < q := pow_pos hp.pos _
  have hp_dvd_q : p ∣ q := dvd_pow_self p (Nat.succ_ne_zero s)
  have hq2_zero : ((q : ZMod (q ^ 2)) ^ 2) = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self (q ^ 2)
  have hpair :
      ∑ d ∈ unitFinset p q, ((c * q + d : ℕ) : ZMod (q ^ 2))⁻¹ =
        ∑ d ∈ unitFinset p q, ((c * q + (q - d) : ℕ) : ZMod (q ^ 2))⁻¹ := by
    refine Finset.sum_bij (fun d _ => q - d) ?_ ?_ ?_ ?_
    · intro d hd
      rw [mem_unitFinset_iff] at hd ⊢
      have hd_pos : 0 < d := Nat.pos_of_ne_zero (fun h0 => hd.2 (by rw [h0]; exact dvd_zero p))
      refine ⟨by omega, ?_⟩
      intro hdiv
      have hadd : q - d + d = q := Nat.sub_add_cancel (le_of_lt hd.1)
      exact hd.2 ((Nat.dvd_add_right hdiv).mp (by rwa [hadd]))
    · intro d₁ hd₁ d₂ hd₂ hEq
      rw [mem_unitFinset_iff] at hd₁ hd₂
      omega
    · intro y hy
      rw [mem_unitFinset_iff] at hy
      have hy_pos : 0 < y := Nat.pos_of_ne_zero (fun h0 => hy.2 (by rw [h0]; exact dvd_zero p))
      refine ⟨q - y, ?_, by omega⟩
      rw [mem_unitFinset_iff]
      refine ⟨by omega, ?_⟩
      intro hdiv
      have hadd : q - y + y = q := Nat.sub_add_cancel (le_of_lt hy.1)
      exact hy.2 ((Nat.dvd_add_right hdiv).mp (by rwa [hadd]))
    · intro d hd
      have hlt : d < q := (mem_unitFinset_iff.mp hd).1
      rw [Nat.sub_sub_self (le_of_lt hlt)]
  have h2sum :
      (2 : ZMod (q ^ 2)) * ∑ d ∈ unitFinset p q, ((c * q + d : ℕ) : ZMod (q ^ 2))⁻¹ =
        -(((2 * c + 1 : ℕ) : ZMod (q ^ 2)) * (q : ZMod (q ^ 2))) *
          ∑ d ∈ unitFinset p q, ((d : ZMod (q ^ 2))⁻¹) ^ 2 := by
    have hstep :
        (2 : ZMod (q ^ 2)) * ∑ d ∈ unitFinset p q, ((c * q + d : ℕ) : ZMod (q ^ 2))⁻¹ =
          ∑ d ∈ unitFinset p q,
            (((c * q + d : ℕ) : ZMod (q ^ 2))⁻¹ + ((c * q + (q - d) : ℕ) : ZMod (q ^ 2))⁻¹) := by
      rw [two_mul, Finset.sum_add_distrib]
      exact congrArg (fun z => (∑ d ∈ unitFinset p q, ((c * q + d : ℕ) : ZMod (q ^ 2))⁻¹) + z) hpair
    rw [hstep, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro d hd
    have hd_lt : d < q := (mem_unitFinset_iff.mp hd).1
    have hd_ndvd : ¬ p ∣ d := (mem_unitFinset_iff.mp hd).2
    have hcop_d : Nat.Coprime d (q ^ 2) := (coprime_of_mem_unitFinset hp hd).pow_right 2
    have hcop_a : Nat.Coprime (c * q + d) (q ^ 2) := by
      have hnd : ¬ p ∣ c * q + d := fun h =>
        hd_ndvd ((Nat.dvd_add_right (dvd_mul_of_dvd_right hp_dvd_q c)).mp h)
      have hpow : q ^ 2 = p ^ (2 * (s + 1)) := by rw [hq_def, ← pow_mul, mul_comm]
      rw [hpow]
      exact coprime_of_not_dvd_pow hp hnd
    have hcop_b : Nat.Coprime (c * q + (q - d)) (q ^ 2) := by
      have hnd : ¬ p ∣ c * q + (q - d) := by
        intro h
        have hqd : p ∣ q - d := (Nat.dvd_add_right (dvd_mul_of_dvd_right hp_dvd_q c)).mp h
        have hadd : q - d + d = q := Nat.sub_add_cancel (le_of_lt hd_lt)
        exact hd_ndvd ((Nat.dvd_add_right hqd).mp (by rwa [hadd]))
      have hpow : q ^ 2 = p ^ (2 * (s + 1)) := by rw [hq_def, ← pow_mul, mul_comm]
      rw [hpow]
      exact coprime_of_not_dvd_pow hp hnd
    set A : ZMod (q ^ 2) := ((c * q + d : ℕ) : ZMod (q ^ 2))
    set B : ZMod (q ^ 2) := ((c * q + (q - d) : ℕ) : ZMod (q ^ 2))
    set D : ZMod (q ^ 2) := (d : ZMod (q ^ 2))
    have hAinv : A * A⁻¹ = 1 := cast_zmod_mul_inv hcop_a
    have hBinv : B * B⁻¹ = 1 := cast_zmod_mul_inv hcop_b
    have hDinv : D * D⁻¹ = 1 := cast_zmod_mul_inv hcop_d
    have hA_val : A = (c : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) + D := by
      simp [A, D]
    have hB_val : B = (c : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) + (q : ZMod (q ^ 2)) - D := by
      dsimp only [B, D]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (le_of_lt hd_lt)]
      ring
    have hAB_sum : A + B = ((2 * c + 1 : ℕ) : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) := by
      rw [hA_val, hB_val]
      push_cast
      ring
    have hadd_inv : A⁻¹ + B⁻¹ = ((2 * c + 1 : ℕ) : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) * A⁻¹ * B⁻¹ := by
      calc
        A⁻¹ + B⁻¹ = (A * A⁻¹) * (B * B⁻¹) * (A⁻¹ + B⁻¹) := by rw [hAinv, hBinv]; ring
        _ = (A * A⁻¹) * B * A⁻¹ * B⁻¹ + A * (B * B⁻¹) * A⁻¹ * B⁻¹ := by ring
        _ = (A + B) * A⁻¹ * B⁻¹ := by rw [hAinv, hBinv]; ring
        _ = ((2 * c + 1 : ℕ) : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) * A⁻¹ * B⁻¹ := by rw [hAB_sum]
    have hqA : (q : ZMod (q ^ 2)) * A⁻¹ = (q : ZMod (q ^ 2)) * D⁻¹ := by
      have h0 : (q : ZMod (q ^ 2)) * (A - D) = 0 := by
        rw [hA_val]
        calc
          (q : ZMod (q ^ 2)) * ((c : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) + D - D)
              = (c : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) ^ 2 := by ring
          _ = 0 := by rw [hq2_zero, mul_zero]
      have h1 := congrArg (fun z => A⁻¹ * D⁻¹ * z) h0
      simp only [mul_zero] at h1
      have h2 : A⁻¹ * D⁻¹ * ((q : ZMod (q ^ 2)) * (A - D)) =
          (q : ZMod (q ^ 2)) * D⁻¹ - (q : ZMod (q ^ 2)) * A⁻¹ := by
        calc
          A⁻¹ * D⁻¹ * ((q : ZMod (q ^ 2)) * (A - D))
              = (q : ZMod (q ^ 2)) * D⁻¹ * (A * A⁻¹) - (q : ZMod (q ^ 2)) * A⁻¹ * (D * D⁻¹) := by ring
          _ = (q : ZMod (q ^ 2)) * D⁻¹ - (q : ZMod (q ^ 2)) * A⁻¹ := by rw [hAinv, hDinv]; ring
      rw [h2] at h1
      linear_combination -h1
    have hqB : (q : ZMod (q ^ 2)) * B⁻¹ = -(q : ZMod (q ^ 2)) * D⁻¹ := by
      have h0 : (q : ZMod (q ^ 2)) * (B + D) = 0 := by
        rw [hB_val]
        calc
          (q : ZMod (q ^ 2)) * ((c : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) + (q : ZMod (q ^ 2)) - D + D)
              = ((c : ZMod (q ^ 2)) + 1) * (q : ZMod (q ^ 2)) ^ 2 := by ring
          _ = 0 := by rw [hq2_zero, mul_zero]
      have h1 := congrArg (fun z => B⁻¹ * D⁻¹ * z) h0
      simp only [mul_zero] at h1
      have h2 : B⁻¹ * D⁻¹ * ((q : ZMod (q ^ 2)) * (B + D)) =
          (q : ZMod (q ^ 2)) * D⁻¹ + (q : ZMod (q ^ 2)) * B⁻¹ := by
        calc
          B⁻¹ * D⁻¹ * ((q : ZMod (q ^ 2)) * (B + D))
              = (q : ZMod (q ^ 2)) * D⁻¹ * (B * B⁻¹) + (q : ZMod (q ^ 2)) * B⁻¹ * (D * D⁻¹) := by ring
          _ = (q : ZMod (q ^ 2)) * D⁻¹ + (q : ZMod (q ^ 2)) * B⁻¹ := by rw [hBinv, hDinv]; ring
      rw [h2] at h1
      linear_combination h1
    calc
      A⁻¹ + B⁻¹
          = ((2 * c + 1 : ℕ) : ZMod (q ^ 2)) * ((q : ZMod (q ^ 2)) * A⁻¹) * B⁻¹ := by
            rw [hadd_inv]; ring
      _ = ((2 * c + 1 : ℕ) : ZMod (q ^ 2)) * ((q : ZMod (q ^ 2)) * D⁻¹) * B⁻¹ := by rw [hqA]
      _ = ((2 * c + 1 : ℕ) : ZMod (q ^ 2)) * D⁻¹ * ((q : ZMod (q ^ 2)) * B⁻¹) := by ring
      _ = ((2 * c + 1 : ℕ) : ZMod (q ^ 2)) * D⁻¹ * (-(q : ZMod (q ^ 2)) * D⁻¹) := by rw [hqB]
      _ = -(((2 * c + 1 : ℕ) : ZMod (q ^ 2)) * (q : ZMod (q ^ 2))) * (D⁻¹) ^ 2 := by ring
  have hcast_zero :
      ZMod.castHom (dvd_pow_self q (by decide : 2 ≠ 0)) (ZMod q)
        (∑ d ∈ unitFinset p q, ((d : ZMod (q ^ 2))⁻¹) ^ 2) = 0 := by
    rw [map_sum]
    have hcongr :
        ∑ d ∈ unitFinset p q,
            ZMod.castHom (dvd_pow_self q (by decide : 2 ≠ 0)) (ZMod q) (((d : ZMod (q ^ 2))⁻¹) ^ 2) =
          ∑ d ∈ unitFinset p q, ((d : ZMod q)⁻¹) ^ 2 := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [map_pow, castHom_inv_of_coprime _ ((coprime_of_mem_unitFinset hp hd).pow_right 2)]
    rw [hcongr]
    exact sum_inv_sq_eq_zero hp hp5
  have hqS2 : (q : ZMod (q ^ 2)) * ∑ d ∈ unitFinset p q, ((d : ZMod (q ^ 2))⁻¹) ^ 2 = 0 :=
    mul_eq_zero_of_dvd_castHom (pow_pos hq_pos 2) hq_pos (dvd_pow_self q (by decide))
      (by rw [sq]) dvd_rfl _ hcast_zero
  have h2zero : (2 : ZMod (q ^ 2)) * ∑ d ∈ unitFinset p q, ((c * q + d : ℕ) : ZMod (q ^ 2))⁻¹ = 0 := by
    rw [h2sum]
    calc
      -(((2 * c + 1 : ℕ) : ZMod (q ^ 2)) * (q : ZMod (q ^ 2))) *
          ∑ d ∈ unitFinset p q, ((d : ZMod (q ^ 2))⁻¹) ^ 2
          = -((2 * c + 1 : ℕ) : ZMod (q ^ 2)) *
              ((q : ZMod (q ^ 2)) * ∑ d ∈ unitFinset p q, ((d : ZMod (q ^ 2))⁻¹) ^ 2) := by ring
      _ = 0 := by rw [hqS2, mul_zero]
  exact zmod_mul_cancel_coprime ((coprime_two_pow hp hp5).pow_right 2) h2zero

/-- Shifted unit-block product congruence for Pillar 2:
    if `p ≥ 5` prime, `s ≤ t`, and `p ^ (t + 1) ∣ X`, then on any shifted block `c * q + d`
    (`q = p ^ (s + 1)`),
    `∏_{d ∈ U_q} (c * q + d + X) = ∏_{d ∈ U_q} (c * q + d)` in `ZMod (p ^ (t + 2 * s + 3))`. -/
private lemma prod_shifted_unit_block_eq {p s t c X : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hst : s ≤ t) (hX : p ^ (t + 1) ∣ X) :
    ∏ d ∈ unitFinset p (p ^ (s + 1)), ((c * p ^ (s + 1) + d + X : ℕ) : ZMod (p ^ (t + 2 * s + 3))) =
      ∏ d ∈ unitFinset p (p ^ (s + 1)), ((c * p ^ (s + 1) + d : ℕ) : ZMod (p ^ (t + 2 * s + 3))) := by
  set q := p ^ (s + 1) with hq_def
  set M := p ^ (t + 2 * s + 3) with hM_def
  set R := ZMod M
  have hp_dvd_q : p ∣ q := dvd_pow_self p (Nat.succ_ne_zero s)
  have hM_pos : 0 < M := pow_pos hp.pos _
  have hq_pos : 0 < q := pow_pos hp.pos _
  have hq2_eq : q ^ 2 = p ^ (2 * s + 2) := by
    rw [hq_def, ← pow_mul]; congr 1; omega
  have hq_dvd_M : q ∣ M := pow_dvd_pow p (by omega)
  have hq2_dvd_M : q ^ 2 ∣ M := by
    rw [hq2_eq]; exact pow_dvd_pow p (by omega)
  have hcop_block : ∀ d ∈ unitFinset p q, Nat.Coprime (c * q + d) M := by
    intro d hd
    have hnd : ¬ p ∣ c * q + d := fun h =>
      (mem_unitFinset_iff.mp hd).2 ((Nat.dvd_add_right (dvd_mul_of_dvd_right hp_dvd_q c)).mp h)
    exact coprime_of_not_dvd_pow hp hnd
  have hfactor :
      ∏ d ∈ unitFinset p q, ((c * q + d + X : ℕ) : R) =
        (∏ d ∈ unitFinset p q, ((c * q + d : ℕ) : R)) *
          ∏ d ∈ unitFinset p q, (1 - (-(X : R)) * ((c * q + d : ℕ) : R)⁻¹) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun d hd => ?_
    have hinv : ((c * q + d : ℕ) : R) * ((c * q + d : ℕ) : R)⁻¹ = 1 :=
      cast_zmod_mul_inv (hcop_block d hd)
    rw [Nat.cast_add]
    calc
      ((c * q + d : ℕ) : R) + (X : R)
          = ((c * q + d : ℕ) : R) + (X : R) * (((c * q + d : ℕ) : R) * ((c * q + d : ℕ) : R)⁻¹) := by
            rw [hinv, mul_one]
      _ = ((c * q + d : ℕ) : R) * (1 - (-(X : R)) * ((c * q + d : ℕ) : R)⁻¹) := by ring
  rw [hfactor]
  have hx3 : (-(X : R)) ^ 3 = 0 := by
    have hMdvd : M ∣ X ^ 3 := by
      have h1 : p ^ (3 * (t + 1)) ∣ X ^ 3 := by
        rw [pow_mul']; exact pow_dvd_pow_of_dvd hX 3
      exact dvd_trans (pow_dvd_pow p (by omega)) h1
    have hX3 : (X : R) ^ 3 = 0 := by
      rw [← Nat.cast_pow]
      exact (ZMod.natCast_eq_zero_iff (X ^ 3) M).mpr hMdvd
    calc
      (-(X : R)) ^ 3 = -((X : R) ^ 3) := by ring
      _ = 0 := by rw [hX3, neg_zero]
  obtain ⟨E, hE2, hprod⟩ :=
    prod_one_sub_mul_of_cube_zero (unitFinset p q) (fun d => ((c * q + d : ℕ) : R)⁻¹) (-(X : R)) hx3
  have hS1 : (X : R) * ∑ d ∈ unitFinset p q, ((c * q + d : ℕ) : R)⁻¹ = 0 := by
    apply mul_eq_zero_of_dvd_castHom hM_pos (pow_pos hq_pos 2) hq2_dvd_M
      (by rw [hq2_eq, ← pow_add, hM_def]; exact dvd_of_eq (congrArg (p ^ ·) (by omega))) hX
    rw [map_sum]
    have hcongr :
        ∑ d ∈ unitFinset p q,
            ZMod.castHom hq2_dvd_M (ZMod (q ^ 2)) (((c * q + d : ℕ) : R)⁻¹) =
          ∑ d ∈ unitFinset p q, ((c * q + d : ℕ) : ZMod (q ^ 2))⁻¹ := by
      refine Finset.sum_congr rfl fun d hd => ?_
      exact castHom_inv_of_coprime hq2_dvd_M (hcop_block d hd)
    rw [hcongr]
    exact sum_shifted_inv_eq_zero_mod_sq hp hp5 c
  have hS2 : (X : R) ^ 2 * ∑ d ∈ unitFinset p q, (((c * q + d : ℕ) : R)⁻¹) ^ 2 = 0 := by
    have hX2_cast : (X : R) ^ 2 = ((X ^ 2 : ℕ) : R) := (Nat.cast_pow X 2).symm
    rw [hX2_cast]
    have hX2_dvd : p ^ (2 * (t + 1)) ∣ X ^ 2 := by
      rw [pow_mul']; exact pow_dvd_pow_of_dvd hX 2
    apply mul_eq_zero_of_dvd_castHom hM_pos hq_pos hq_dvd_M
      (by rw [hq_def, ← pow_add, hM_def]; exact pow_dvd_pow p (by omega)) hX2_dvd
    rw [map_sum]
    have hcongr :
        ∑ d ∈ unitFinset p q,
            ZMod.castHom hq_dvd_M (ZMod q) ((((c * q + d : ℕ) : R)⁻¹) ^ 2) =
          ∑ d ∈ unitFinset p q, ((d : ZMod q)⁻¹) ^ 2 := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [map_pow, castHom_inv_of_coprime hq_dvd_M (hcop_block d hd)]
      have hcq_eq : ((c * q + d : ℕ) : ZMod q) = (d : ZMod q) := by
        rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
      rw [hcq_eq]
    rw [hcongr]
    exact sum_inv_sq_eq_zero hp hp5
  have hX2E : (X : R) ^ 2 * E = 0 := by
    have h2 : (2 : R) * ((X : R) ^ 2 * E) = 0 := by
      calc
        (2 : R) * ((X : R) ^ 2 * E) = (X : R) ^ 2 * (2 * E) := by ring
        _ = (X : R) ^ 2 * ((∑ d ∈ unitFinset p q, ((c * q + d : ℕ) : R)⁻¹) ^ 2 -
            ∑ d ∈ unitFinset p q, (((c * q + d : ℕ) : R)⁻¹) ^ 2) := by rw [hE2]
        _ = ((X : R) * ∑ d ∈ unitFinset p q, ((c * q + d : ℕ) : R)⁻¹) ^ 2 -
            (X : R) ^ 2 * ∑ d ∈ unitFinset p q, (((c * q + d : ℕ) : R)⁻¹) ^ 2 := by ring
        _ = 0 ^ 2 - 0 := by rw [hS1, hS2]
        _ = 0 := by ring
    exact zmod_mul_cancel_coprime (coprime_two_pow hp hp5) h2
  have hprod_one : ∏ d ∈ unitFinset p q, (1 - (-(X : R)) * ((c * q + d : ℕ) : R)⁻¹) = 1 := by
    rw [hprod]
    calc
      1 - (-(X : R)) * ∑ d ∈ unitFinset p q, ((c * q + d : ℕ) : R)⁻¹ + (-(X : R)) ^ 2 * E
          = 1 + (X : R) * ∑ d ∈ unitFinset p q, ((c * q + d : ℕ) : R)⁻¹ + (X : R) ^ 2 * E := by ring
      _ = 1 + 0 + 0 := by rw [hS1, hX2E]
      _ = 1 := by ring
  rw [hprod_one, mul_one]

/-- Pure-integer divisibility helper: if `p^k ∣ y`, `¬ p^(s+1) ∣ x`, `s ≤ k`, and `x * z = y`,
    then `p^(k - s) ∣ z`. -/
private lemma pow_dvd_of_mul_eq {p : ℕ} (hp : p.Prime) :
    ∀ {s k x y z : ℕ}, p ^ k ∣ y → ¬ p ^ (s + 1) ∣ x → s ≤ k → x * z = y → p ^ (k - s) ∣ z := by
  intro s
  induction s with
  | zero =>
    intro k x y z h1 h2 _ hmul
    rw [Nat.sub_zero]
    rw [pow_one] at h2
    have hcop : Nat.Coprime (p ^ k) x := (hp.coprime_iff_not_dvd.mpr h2).pow_left k
    rw [← hmul] at h1
    exact hcop.dvd_of_dvd_mul_left h1
  | succ s ih =>
    intro k x y z h1 h2 hsk hmul
    by_cases hpx : p ∣ x
    · rcases hpx with ⟨x', rfl⟩
      have hpow_k : p ^ k = p * p ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      rw [← hmul, hpow_k, mul_assoc] at h1
      have h1' : p ^ (k - 1) ∣ x' * z := (mul_dvd_mul_iff_left hp.ne_zero).mp h1
      have h2' : ¬ p ^ (s + 1) ∣ x' := fun h => h2 (by
        rw [pow_succ']
        exact mul_dvd_mul_left p h)
      have hres := ih h1' h2' (by omega) rfl
      have hsub : k - 1 - s = k - (s + 1) := by omega
      rwa [hsub] at hres
    · have hcop : Nat.Coprime (p ^ k) x := (hp.coprime_iff_not_dvd.mpr hpx).pow_left k
      rw [← hmul] at h1
      exact dvd_trans (pow_dvd_pow p (Nat.sub_le k (s + 1))) (hcop.dvd_of_dvd_mul_left h1)

/-- Find the capped `p`-adic valuation `s ≤ t` of `j` without `padicValNat`. -/
private lemma exists_val_bounded {p : ℕ} (t j : ℕ) :
    ∃ s ≤ t, p ^ s ∣ j ∧ (s = t ∨ ¬ p ^ (s + 1) ∣ j) := by
  induction t with
  | zero =>
    exact ⟨0, le_rfl, one_dvd j, Or.inl rfl⟩
  | succ m ih =>
    rcases ih with ⟨s, hsm, hsj, hcase⟩
    rcases hcase with rfl | hnj
    · by_cases h1 : p ^ (s + 1) ∣ j
      · exact ⟨s + 1, le_rfl, h1, Or.inl rfl⟩
      · exact ⟨s, Nat.le_succ s, hsj, Or.inr h1⟩
    · exact ⟨s, Nat.le_succ_of_le hsm, hsj, Or.inr hnj⟩

/-- If `¬ p^s ∣ x`, then `∃ e < s, ∃ u, ¬ p ∣ u ∧ x = p^e * u`. -/
private lemma exists_pow_mul_not_dvd {p s x : ℕ} (h : ¬ p ^ s ∣ x) :
    ∃ e < s, ∃ u, ¬ p ∣ u ∧ x = p ^ e * u := by
  induction s generalizing x with
  | zero =>
    exact absurd (one_dvd x) h
  | succ s ih =>
    by_cases hpx : p ∣ x
    · rcases hpx with ⟨x', rfl⟩
      have h' : ¬ p ^ s ∣ x' := fun hd => h (by rw [pow_succ']; exact mul_dvd_mul_left p hd)
      rcases ih h' with ⟨e, hes, u, hpu, hx'⟩
      refine ⟨e + 1, Nat.succ_lt_succ hes, u, hpu, ?_⟩
      rw [hx', pow_succ', mul_assoc]
    · exact ⟨0, Nat.succ_pos s, x, hpx, by simp⟩

/-! ## Section 2: Elementary Binomial Identities & Rising-Product Splitting -/

private lemma mul_choose_eq_mul_choose_pred {N r : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N) :
    r * N.choose r = N * (N - 1).choose (r - 1) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  simpa [Nat.succ_eq_add_one, mul_comm] using (Nat.add_one_mul_choose_eq N' r').symm

private lemma mul_choose_pred_eq_mul {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) :
    r * (N + r - 1).choose r = N * (N + r - 1).choose (r - 1) := by
  have hr_le : r ≤ N + r - 1 := by omega
  have hr1_le : r - 1 ≤ N + r - 1 := by omega
  have hpos_f : 0 < (r - 1).factorial * (N - 1).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos_f
  have hf1 := Nat.choose_mul_factorial_mul_factorial hr_le
  have hf2 := Nat.choose_mul_factorial_mul_factorial hr1_le
  have hsub1 : N + r - 1 - r = N - 1 := by omega
  have hsub2 : N + r - 1 - (r - 1) = N := by omega
  rw [hsub1] at hf1
  rw [hsub2] at hf2
  have hrf : r.factorial = r * (r - 1).factorial := by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    exact Nat.factorial_succ r'
  have hNf : N.factorial = N * (N - 1).factorial := by
    obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    exact Nat.factorial_succ N'
  rw [hrf] at hf1
  rw [hNf] at hf2
  calc
    r * (N + r - 1).choose r * ((r - 1).factorial * (N - 1).factorial)
        = (N + r - 1).choose r * (r * (r - 1).factorial) * (N - 1).factorial := by ring
    _ = (N + r - 1).factorial := hf1
    _ = (N + r - 1).choose (r - 1) * (r - 1).factorial * (N * (N - 1).factorial) := hf2.symm
    _ = N * (N + r - 1).choose (r - 1) * ((r - 1).factorial * (N - 1).factorial) := by ring

private lemma choose_succ_mul_eq {a k : ℕ} :
    (k + 1) * (a + k + 1).choose (k + 1) = (a + k + 1) * (a + k).choose k := by
  simpa [mul_comm] using (Nat.add_one_mul_choose_eq (a + k) k).symm

private lemma choose_add_mul_factorial (a k : ℕ) :
    (a + k).choose k * k.factorial = ∏ i ∈ Finset.Ico 1 (k + 1), (a + i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ k + 1), Nat.factorial_succ]
    have hstep : (a + (k + 1)).choose (k + 1) * (k + 1) = (a + k + 1) * (a + k).choose k := by
      have h := choose_succ_mul_eq (a := a) (k := k)
      have ha : a + (k + 1) = a + k + 1 := by omega
      rw [ha]; linarith
    calc
      (a + (k + 1)).choose (k + 1) * ((k + 1) * k.factorial)
          = ((a + (k + 1)).choose (k + 1) * (k + 1)) * k.factorial := by ring
      _ = (a + k + 1) * ((a + k).choose k * k.factorial) := by rw [hstep]; ring
      _ = (∏ i ∈ Finset.Ico 1 (k + 1), (a + i)) * (a + (k + 1)) := by rw [ih]; ring

private lemma choose_pred_add_mul_factorial {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) :
    (M - 1 + k).choose k * k.factorial = M * ∏ i ∈ Finset.Ico 1 k, (M + i) := by
  have h1 := choose_add_mul_factorial (M - 1) k
  rw [h1]
  have hset : Finset.Ico 1 (k + 1) = insert 1 (Finset.Ico 2 (k + 1)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnot : (1 : ℕ) ∉ Finset.Ico 2 (k + 1) := by simp
  rw [hset, Finset.prod_insert hnot]
  have hM1 : M - 1 + 1 = M := Nat.sub_add_cancel hM
  rw [hM1]
  congr 1
  refine Finset.prod_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_Ico] at hi ⊢; omega
  · intro i₁ hi₁ i₂ hi₂ hEq; simp only [Finset.mem_Ico] at hi₁ hi₂; omega
  · intro j hj; simp only [Finset.mem_Ico] at hj
    refine ⟨j + 1, ?_, by omega⟩
    simp only [Finset.mem_Ico]; omega
  · intro i hi; simp only [Finset.mem_Ico] at hi; omega

private lemma prod_Ico_eq_factorial (n : ℕ) :
    ∏ i ∈ Finset.Ico 1 (n + 1), i = n.factorial := by
  have h := choose_add_mul_factorial 0 n
  simp only [zero_add, Nat.choose_self, one_mul] at h
  exact h.symm

/-- Splitting `∏ i ∈ Ico 1 k, (p * A + i)` into multiples of `p` and non-multiples of `p`. -/
private lemma prod_Ico_split_mul_p {p A k : ℕ} (hp : 0 < p) (hk : 1 ≤ k) :
    ∏ i ∈ Finset.Ico 1 k, (p * A + i) =
      (p ^ ((k - 1) / p) * ∏ m ∈ Finset.Ico 1 ((k - 1) / p + 1), (A + m)) *
        ∏ i ∈ (Finset.Ico 1 k).filter (fun i => ¬ p ∣ i), (p * A + i) := by
  set q := (k - 1) / p with hq_def
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Ico 1 k) (fun i => p ∣ i)]
  congr 1
  have hcard : (Finset.Ico 1 (q + 1)).card = q := by
    rw [Nat.card_Ico]; exact Nat.add_sub_cancel q 1
  have hmul : p ^ q * ∏ m ∈ Finset.Ico 1 (q + 1), (A + m) =
      ∏ m ∈ Finset.Ico 1 (q + 1), (p * (A + m)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
  rw [hmul]
  refine (Finset.prod_bij (fun m _ => p * m) ?_ ?_ ?_ ?_).symm
  · intro m hm
    simp only [Finset.mem_Ico, Finset.mem_filter] at hm ⊢
    refine ⟨⟨?_, ?_⟩, dvd_mul_right p m⟩
    · exact Nat.mul_pos hp (by omega)
    · have hm_le : m ≤ (k - 1) / p := by omega
      have h1 : p * m ≤ p * ((k - 1) / p) := Nat.mul_le_mul_left p hm_le
      have h2 : p * ((k - 1) / p) ≤ k - 1 := Nat.mul_div_le (k - 1) p
      omega
  · intro m₁ _ m₂ _ hEq
    exact Nat.eq_of_mul_eq_mul_left hp hEq
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi
    rcases hi.2 with ⟨m, rfl⟩
    refine ⟨m, ?_, rfl⟩
    simp only [Finset.mem_Ico]
    have hm1 : 1 ≤ m := by
      by_contra! h0
      have : m = 0 := by omega
      subst this; simp at hi
    have hpm : p * m ≤ k - 1 := by omega
    have hm2 : m ≤ (k - 1) / p := (Nat.le_div_iff_mul_le hp).mpr (by simpa [mul_comm] using hpm)
    exact ⟨hm1, by omega⟩
  · intro m _; ring

/-- Master rising-binomial splitting identity for `M = p * M'`, `k ≥ 1`. -/
private lemma rising_choose_split {p M' k : ℕ} (hp : 0 < p) (hM' : 1 ≤ M') (hk : 1 ≤ k) :
    (p * M' - 1 + k).choose k * k * ((k - 1) / p).factorial *
        (∏ i ∈ (Finset.Ico 1 k).filter (fun i => ¬ p ∣ i), i) =
      p * M' * (∏ m ∈ Finset.Ico 1 ((k - 1) / p + 1), (M' + m)) *
        (∏ i ∈ (Finset.Ico 1 k).filter (fun i => ¬ p ∣ i), (p * M' + i)) := by
  set q := (k - 1) / p
  have hM : 1 ≤ p * M' := Nat.mul_pos hp hM'
  have h1 := choose_pred_add_mul_factorial hM hk
  have hk_fac : k.factorial = k * ∏ i ∈ Finset.Ico 1 k, i := by
    have hk1 : (k - 1) + 1 = k := Nat.sub_add_cancel hk
    conv_lhs => rw [← hk1, Nat.factorial_succ, ← prod_Ico_eq_factorial (k - 1), hk1]
  have hden := prod_Ico_split_mul_p (A := 0) hp hk
  simp only [mul_zero, zero_add] at hden
  rw [prod_Ico_eq_factorial q] at hden
  have hnum := prod_Ico_split_mul_p (A := M') hp hk
  have hpq_pos : 0 < p ^ q := pow_pos hp q
  apply Nat.eq_of_mul_eq_mul_left hpq_pos
  calc
    p ^ q * ((p * M' - 1 + k).choose k * k * q.factorial *
        ∏ i ∈ (Finset.Ico 1 k).filter (fun i => ¬ p ∣ i), i)
        = (p * M' - 1 + k).choose k *
            (k * ((p ^ q * q.factorial) *
              ∏ i ∈ (Finset.Ico 1 k).filter (fun i => ¬ p ∣ i), i)) := by ring
    _ = (p * M' - 1 + k).choose k * k.factorial := by rw [← hden, ← hk_fac]
    _ = p * M' * ∏ i ∈ Finset.Ico 1 k, (p * M' + i) := h1
    _ = p * M' * ((p ^ q * ∏ m ∈ Finset.Ico 1 (q + 1), (M' + m)) *
          ∏ i ∈ (Finset.Ico 1 k).filter (fun i => ¬ p ∣ i), (p * M' + i)) := by rw [hnum]
    _ = p ^ q * (p * M' * (∏ m ∈ Finset.Ico 1 (q + 1), (M' + m)) *
          ∏ i ∈ (Finset.Ico 1 k).filter (fun i => ¬ p ∣ i), (p * M' + i)) := by ring

/-- Pillar 2 rising-binomial identity at `k = p * j` (`j ≥ 1`). -/
private lemma rising_choose_mul_p {p M' j : ℕ} (hp : 0 < p) (hM' : 1 ≤ M') (hj : 1 ≤ j) :
    (p * M' - 1 + p * j).choose (p * j) *
        (∏ i ∈ (Finset.Ico 1 (p * j)).filter (fun i => ¬ p ∣ i), i) =
      (M' - 1 + j).choose j *
        (∏ i ∈ (Finset.Ico 1 (p * j)).filter (fun i => ¬ p ∣ i), (p * M' + i)) := by
  have hpj : 1 ≤ p * j := Nat.mul_pos hp hj
  have hdiv : (p * j - 1) / p = j - 1 := by
    have h1 : p * j - 1 = p * (j - 1) + (p - 1) := by
      have : p * (j - 1) + p = p * j := by
        calc p * (j - 1) + p = p * (j - 1 + 1) := by ring
        _ = p * j := by rw [Nat.sub_add_cancel hj]
      omega
    rw [h1, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega : p - 1 < p), add_zero]
  have hsplit := rising_choose_split (k := p * j) hp hM' hpj
  rw [hdiv] at hsplit
  have hj1 : j - 1 + 1 = j := Nat.sub_add_cancel hj
  rw [hj1] at hsplit
  have hfac : j * (j - 1).factorial = j.factorial := by
    conv_rhs => rw [← hj1, Nat.factorial_succ]
    rw [hj1]
  have hrhs := choose_pred_add_mul_factorial hM' hj
  have hpos : 0 < p * j.factorial := Nat.mul_pos hp (Nat.factorial_pos j)
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc
    (p * j.factorial) * ((p * M' - 1 + p * j).choose (p * j) *
        ∏ i ∈ (Finset.Ico 1 (p * j)).filter (fun i => ¬ p ∣ i), i)
        = (p * M' - 1 + p * j).choose (p * j) * (p * j) * (j - 1).factorial *
            ∏ i ∈ (Finset.Ico 1 (p * j)).filter (fun i => ¬ p ∣ i), i := by
          rw [← hfac]; ring
    _ = p * M' * (∏ m ∈ Finset.Ico 1 j, (M' + m)) *
          ∏ i ∈ (Finset.Ico 1 (p * j)).filter (fun i => ¬ p ∣ i), (p * M' + i) := hsplit
    _ = p * (M' * ∏ m ∈ Finset.Ico 1 j, (M' + m)) *
          ∏ i ∈ (Finset.Ico 1 (p * j)).filter (fun i => ¬ p ∣ i), (p * M' + i) := by ring
    _ = p * ((M' - 1 + j).choose j * j.factorial) *
          ∏ i ∈ (Finset.Ico 1 (p * j)).filter (fun i => ¬ p ∣ i), (p * M' + i) := by rw [← hrhs]
    _ = (p * j.factorial) * ((M' - 1 + j).choose j *
          ∏ i ∈ (Finset.Ico 1 (p * j)).filter (fun i => ¬ p ∣ i), (p * M' + i)) := by ring

/-- Pillar 3A rising-binomial identity at `k = j * p + t` (`1 ≤ t < p`). -/
private lemma rising_choose_not_dvd {p M' j t : ℕ} (hp : 0 < p) (hM' : 1 ≤ M')
    (ht1 : 1 ≤ t) (htp : t < p) :
    (p * M' - 1 + (j * p + t)).choose (j * p + t) * (j * p + t) *
        (∏ i ∈ (Finset.Ico 1 (j * p + t)).filter (fun i => ¬ p ∣ i), i) =
      p * M' * (M' + j).choose j *
        (∏ i ∈ (Finset.Ico 1 (j * p + t)).filter (fun i => ¬ p ∣ i), (p * M' + i)) := by
  have hk : 1 ≤ j * p + t := by omega
  have hdiv : (j * p + t - 1) / p = j := by
    have h1 : j * p + t - 1 = p * j + (t - 1) := by ring_nf; omega
    rw [h1, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega : t - 1 < p), add_zero]
  have hsplit := rising_choose_split (k := j * p + t) hp hM' hk
  rw [hdiv] at hsplit
  have hrhs := choose_add_mul_factorial M' j
  have hpos : 0 < j.factorial := Nat.factorial_pos j
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    (p * M' - 1 + (j * p + t)).choose (j * p + t) * (j * p + t) *
        (∏ i ∈ (Finset.Ico 1 (j * p + t)).filter (fun i => ¬ p ∣ i), i) * j.factorial
        = (p * M' - 1 + (j * p + t)).choose (j * p + t) * (j * p + t) * j.factorial *
            ∏ i ∈ (Finset.Ico 1 (j * p + t)).filter (fun i => ¬ p ∣ i), i := by ring
    _ = p * M' * (∏ m ∈ Finset.Ico 1 (j + 1), (M' + m)) *
          ∏ i ∈ (Finset.Ico 1 (j * p + t)).filter (fun i => ¬ p ∣ i), (p * M' + i) := hsplit
    _ = p * M' * ((M' + j).choose j * j.factorial) *
          ∏ i ∈ (Finset.Ico 1 (j * p + t)).filter (fun i => ¬ p ∣ i), (p * M' + i) := by rw [← hrhs]
    _ = p * M' * (M' + j).choose j *
          (∏ i ∈ (Finset.Ico 1 (j * p + t)).filter (fun i => ¬ p ∣ i), (p * M' + i)) * j.factorial := by ring

/-- Pillar 3B exact binomial shift identity (no factorials!). -/
private lemma choose_add_shift_prod (M' A L : ℕ) :
    (M' + (A + L)).choose (A + L) * ∏ i ∈ Finset.Ico 1 (L + 1), (A + i) =
      (M' + A).choose A * ∏ i ∈ Finset.Ico 1 (L + 1), (M' + A + i) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ L + 1),
      Finset.prod_Ico_succ_top (by omega : 1 ≤ L + 1)]
    have hstep : (A + L + 1) * (M' + (A + L + 1)).choose (A + L + 1) =
        (M' + A + L + 1) * (M' + (A + L)).choose (A + L) := by
      have h := choose_succ_mul_eq (a := M') (k := A + L)
      have ha1 : M' + (A + L + 1) = M' + (A + L) + 1 := by omega
      have ha2 : M' + A + L + 1 = M' + (A + L) + 1 := by omega
      rw [ha1, ha2]; exact h
    have hAL : A + (L + 1) = A + L + 1 := by omega
    rw [hAL]
    calc
      (M' + (A + L + 1)).choose (A + L + 1) *
          ((∏ i ∈ Finset.Ico 1 (L + 1), (A + i)) * (A + L + 1))
          = ((A + L + 1) * (M' + (A + L + 1)).choose (A + L + 1)) *
              ∏ i ∈ Finset.Ico 1 (L + 1), (A + i) := by ring
      _ = (M' + A + L + 1) *
            ((M' + (A + L)).choose (A + L) * ∏ i ∈ Finset.Ico 1 (L + 1), (A + i)) := by
          rw [hstep]; ring
      _ = (M' + A + L + 1) *
            ((M' + A).choose A * ∏ i ∈ Finset.Ico 1 (L + 1), (M' + A + i)) := by rw [ih]
      _ = (M' + A).choose A *
            ((∏ i ∈ Finset.Ico 1 (L + 1), (M' + A + i)) * (M' + A + (L + 1))) := by ring

/-! ## Section 3: Pillar 2 — Divisible-Index Supercongruence & Central Binomial Congruence -/

/-- Partition of `{1 ≤ i < u * q : ¬ p ∣ i}` into `u` shifted unit blocks `{c * q + d : d ∈ U_q}`. -/
private lemma prod_Ico_not_dvd_blocks {R : Type*} [CommMonoid R] {p q u : ℕ}
    (hp_q : p ∣ q) (f : ℕ → R) :
    ∏ i ∈ (Finset.Ico 1 (u * q)).filter (fun i => ¬ p ∣ i), f i =
      ∏ c ∈ Finset.range u, ∏ d ∈ unitFinset p q, f (c * q + d) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have hsplit :
        (Finset.Ico 1 ((u + 1) * q)).filter (fun i => ¬ p ∣ i) =
          (Finset.Ico 1 (u * q)).filter (fun i => ¬ p ∣ i) ∪
            (Finset.Ico (u * q) ((u + 1) * q)).filter (fun i => ¬ p ∣ i) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
      have h0 : i = 0 → p ∣ i := fun h0 => by rw [h0]; exact dvd_zero p
      have hle : u * q ≤ (u + 1) * q := Nat.mul_le_mul_right q (Nat.le_succ u)
      constructor
      · intro ⟨⟨hi1, hi2⟩, hnd⟩
        by_cases hlt : i < u * q
        · exact Or.inl ⟨⟨hi1, hlt⟩, hnd⟩
        · exact Or.inr ⟨⟨by omega, hi2⟩, hnd⟩
      · rintro (⟨⟨hi1, hi2⟩, hnd⟩ | ⟨⟨hi1, hi2⟩, hnd⟩)
        · exact ⟨⟨hi1, by omega⟩, hnd⟩
        · have hi_pos : 1 ≤ i := by
            by_contra! hle0
            exact hnd (h0 (by omega))
          exact ⟨⟨hi_pos, hi2⟩, hnd⟩
    have hdisj : Disjoint ((Finset.Ico 1 (u * q)).filter (fun i => ¬ p ∣ i))
        ((Finset.Ico (u * q) ((u + 1) * q)).filter (fun i => ¬ p ∣ i)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_filter, Finset.mem_Ico] at hi1 hi2
      omega
    rw [hsplit, Finset.prod_union hdisj, ih, Finset.prod_range_succ]
    congr 1
    refine (Finset.prod_bij (fun d _ => u * q + d) ?_ ?_ ?_ ?_).symm
    · intro d hd
      rw [mem_unitFinset_iff] at hd
      simp only [Finset.mem_filter, Finset.mem_Ico]
      have h1 : (u + 1) * q = u * q + q := by ring
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      intro hdiv
      exact hd.2 ((Nat.dvd_add_right (dvd_mul_of_dvd_right hp_q u)).mp hdiv)
    · intro d₁ _ d₂ _ hEq; omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_Ico] at hi
      have h1 : (u + 1) * q = u * q + q := by ring
      refine ⟨i - u * q, ?_, by omega⟩
      rw [mem_unitFinset_iff]
      refine ⟨by omega, ?_⟩
      intro hdiv
      have hadd : u * q + (i - u * q) = i := Nat.add_sub_of_le hi.1.1
      exact hi.2 (by rw [← hadd]; exact dvd_add (dvd_mul_of_dvd_right hp_q u) hdiv)
    · intro _ _; rfl

/-- Core Pillar 2 congruence: for `p ≥ 5` prime, `M' ≥ 1` with `p^t ∣ M'`, and any `j ≥ 1`,
    let `s ≤ t` with `p^s ∣ j`. Then `D = ∏_{1 ≤ i < p*j, p ∤ i} i` and
    `N = ∏_{1 ≤ i < p*j, p ∤ i} (p*M' + i)` satisfy `N = D` in `ZMod (p^(t + 2*s + 3))`
    and `Nat.Coprime D p`. -/
private lemma shifted_prod_congr_mod {p t s M' j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hst : s ≤ t) (hM't : p ^ t ∣ M') (hjs : p ^ s ∣ j) :
    Nat.Coprime (∏ i ∈ (Finset.Ico 1 (p * j)).filter (fun i => ¬ p ∣ i), i) p ∧
    ((∏ i ∈ (Finset.Ico 1 (p * j)).filter (fun i => ¬ p ∣ i), (p * M' + i) : ℕ) :
        ZMod (p ^ (t + 2 * s + 3))) =
      ((∏ i ∈ (Finset.Ico 1 (p * j)).filter (fun i => ¬ p ∣ i), i : ℕ) :
        ZMod (p ^ (t + 2 * s + 3))) := by
  set q := p ^ (s + 1) with hq_def
  have hp_dvd_q : p ∣ q := dvd_pow_self p (Nat.succ_ne_zero s)
  have hX : p ^ (t + 1) ∣ p * M' := by
    rw [pow_succ']; exact mul_dvd_mul_left p hM't
  rcases hjs with ⟨u, rfl⟩
  have hpj_eq : p * (p ^ s * u) = u * q := by
    rw [hq_def, pow_succ']; ring
  constructor
  · refine Nat.Coprime.prod_left fun i hi => ?_
    simp only [Finset.mem_filter] at hi
    exact (hp.coprime_iff_not_dvd.mpr hi.2).symm
  · rw [hpj_eq, Nat.cast_prod, Nat.cast_prod]
    rw [prod_Ico_not_dvd_blocks hp_dvd_q, prod_Ico_not_dvd_blocks hp_dvd_q]
    refine Finset.prod_congr rfl fun c _ => ?_
    have hblk := prod_shifted_unit_block_eq (c := c) (X := p * M') hp hp5 hst hX
    convert hblk using 2 with d
    congr 1; rw [hq_def]; ring

/-- Central binomial supercongruence (`j = M'` case of Pillar 2!):
    for `n, k ≥ 1` and prime `p ≥ 5`,
    `((2 * (n * p^k) - 1).choose (n * p^k - 1) : ℤ) ≡ ((2 * (n * p^(k-1)) - 1).choose (n * p^(k-1) - 1) : ℤ) [ZMOD p^(3*k)]`. -/
private lemma central_choose_supercongruence {n k p : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hp : p.Prime) (hp5 : 5 ≤ p) :
    (((2 * (n * p ^ k) - 1).choose (n * p ^ k - 1) : ℕ) : ℤ) ≡
      (((2 * (n * p ^ (k - 1)) - 1).choose (n * p ^ (k - 1) - 1) : ℕ) : ℤ)
        [ZMOD (p : ℤ) ^ (3 * k)] := by
  set t := k - 1 with ht_def
  set M' := n * p ^ t with hM'_def
  have hM'_pos : 1 ≤ M' := Nat.mul_pos hn (pow_pos hp.pos t)
  have hM_eq : n * p ^ k = p * M' := by
    have hk1 : k = t + 1 := (Nat.sub_add_cancel hk).symm
    rw [hM'_def]
    conv_lhs => rw [hk1, pow_succ]
    ring
  have hM't : p ^ t ∣ M' := dvd_mul_left (p ^ t) n
  have hsymm : ∀ m : ℕ, 1 ≤ m → (2 * m - 1).choose (m - 1) = (m - 1 + m).choose m := by
    intro m hm
    have h1 : 2 * m - 1 = m - 1 + m := by omega
    rw [h1, ← Nat.choose_symm (by omega : m ≤ m - 1 + m)]
    congr 1; omega
  rw [hM_eq, hsymm (p * M') (Nat.mul_pos hp.pos hM'_pos), hsymm M' hM'_pos]
  obtain ⟨hcopD, hND⟩ := shifted_prod_congr_mod (s := t) hp hp5 le_rfl hM't hM't
  have hrel := rising_choose_mul_p (j := M') hp.pos hM'_pos hM'_pos
  set D := ∏ i ∈ (Finset.Ico 1 (p * M')).filter (fun i => ¬ p ∣ i), i
  set N := ∏ i ∈ (Finset.Ico 1 (p * M')).filter (fun i => ¬ p ∣ i), (p * M' + i)
  have hexp : t + 2 * t + 3 = 3 * k := by omega
  rw [hexp] at hND
  have hND_dvd : ((p : ℤ) ^ (3 * k)) ∣ (N : ℤ) - (D : ℤ) := by
    have h0 : (((N : ℤ) - (D : ℤ) : ℤ) : ZMod (p ^ (3 * k))) = 0 := by
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      exact sub_eq_zero.mpr hND
    simpa [Nat.cast_pow] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd ((N : ℤ) - (D : ℤ)) (p ^ (3 * k))).mp h0
  have hmul_int :
      ((((p * M' - 1 + p * M').choose (p * M') : ℕ) : ℤ) -
          (((M' - 1 + M').choose M' : ℕ) : ℤ)) * (D : ℤ) =
        (((M' - 1 + M').choose M' : ℕ) : ℤ) * ((N : ℤ) - (D : ℤ)) := by
    have hrel' : (((p * M' - 1 + p * M').choose (p * M') : ℕ) : ℤ) * (D : ℤ) =
        (((M' - 1 + M').choose M' : ℕ) : ℤ) * (N : ℤ) := by exact_mod_cast hrel
    linear_combination hrel'
  have hdvd_prod :
      ((p : ℤ) ^ (3 * k)) ∣
        ((((p * M' - 1 + p * M').choose (p * M') : ℕ) : ℤ) -
          (((M' - 1 + M').choose M' : ℕ) : ℤ)) * (D : ℤ) := by
    rw [hmul_int]
    exact dvd_mul_of_dvd_right hND_dvd _
  have hcop_z : IsCoprime ((p : ℤ) ^ (3 * k)) (D : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (hcopD.symm.pow_left (3 * k))
  have hdvd := hcop_z.dvd_of_dvd_mul_right hdvd_prod
  exact (Int.modEq_iff_dvd.mpr hdvd).symm

/-- Pillar 2 term-by-term congruence for `s_div`: for `p ≥ 5` prime, `M' ≥ 1` with `p^t ∣ M'`,
    and any `j : ℕ`,
    `C(p*M' - 1 + p*j, p*j)^2 ≡ C(M' - 1 + j, j)^2 [ZMOD p^(3*(t+1))]`. -/
private lemma s_div_term_congr {p t M' j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hM' : 1 ≤ M') (hM't : p ^ t ∣ M') :
    (((p * M' - 1 + p * j).choose (p * j) : ℕ) : ℤ) ^ 2 ≡
      (((M' - 1 + j).choose j : ℕ) : ℤ) ^ 2 [ZMOD (p : ℤ) ^ (3 * (t + 1))] := by
  by_cases hj0 : j = 0
  · subst hj0; simp
  have hj : 1 ≤ j := Nat.pos_of_ne_zero hj0
  obtain ⟨s, hst, hjs, hcase⟩ := exists_val_bounded (p := p) t j
  -- Show p^(t - s) ∣ (M' - 1 + j).choose j
  have hY_dvd : p ^ (t - s) ∣ (M' - 1 + j).choose j := by
    rcases hcase with rfl | hnj
    · simp
    · have hmul := mul_choose_pred_eq_mul hM' hj
      have hM'j : M' + j - 1 = M' - 1 + j := by omega
      rw [hM'j] at hmul
      exact pow_dvd_of_mul_eq hp (dvd_mul_of_dvd_left hM't _) hnj hst hmul
  obtain ⟨hcopD, hND⟩ := shifted_prod_congr_mod hp hp5 hst hM't hjs
  have hrel := rising_choose_mul_p (j := j) hp.pos hM' hj
  set X := (p * M' - 1 + p * j).choose (p * j)
  set Y := (M' - 1 + j).choose j
  set D := ∏ i ∈ (Finset.Ico 1 (p * j)).filter (fun i => ¬ p ∣ i), i
  set N := ∏ i ∈ (Finset.Ico 1 (p * j)).filter (fun i => ¬ p ∣ i), (p * M' + i)
  have hND_dvd : ((p : ℤ) ^ (t + 2 * s + 3)) ∣ (N : ℤ) - (D : ℤ) := by
    have h0 : (((N : ℤ) - (D : ℤ) : ℤ) : ZMod (p ^ (t + 2 * s + 3))) = 0 := by
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      exact sub_eq_zero.mpr hND
    simpa [Nat.cast_pow] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd ((N : ℤ) - (D : ℤ)) (p ^ (t + 2 * s + 3))).mp h0
  have hY2_dvd : ((p : ℤ) ^ (2 * (t - s))) ∣ (Y : ℤ) ^ 2 := by
    have h1 : p ^ (2 * (t - s)) ∣ Y ^ 2 := by
      rw [pow_mul']; exact pow_dvd_pow_of_dvd hY_dvd 2
    exact_mod_cast h1
  have hmul_sq : ((X : ℤ) ^ 2 - (Y : ℤ) ^ 2) * (D : ℤ) ^ 2 =
      (Y : ℤ) ^ 2 * ((N : ℤ) - (D : ℤ)) * ((N : ℤ) + (D : ℤ)) := by
    have hrel' : (X : ℤ) * (D : ℤ) = (Y : ℤ) * (N : ℤ) := by exact_mod_cast hrel
    linear_combination ((X : ℤ) * (D : ℤ) + (Y : ℤ) * (N : ℤ)) * hrel'
  have hexp : 3 * (t + 1) = 2 * (t - s) + (t + 2 * s + 3) := by omega
  have hdvd_prod : ((p : ℤ) ^ (3 * (t + 1))) ∣ ((X : ℤ) ^ 2 - (Y : ℤ) ^ 2) * (D : ℤ) ^ 2 := by
    rw [hmul_sq, hexp, pow_add]
    exact dvd_mul_of_dvd_left (mul_dvd_mul hY2_dvd hND_dvd) _
  have hcop_z : IsCoprime ((p : ℤ) ^ (3 * (t + 1))) ((D : ℤ) ^ 2) := by
    have hc : Nat.Coprime (p ^ (3 * (t + 1))) (D ^ 2) := (hcopD.symm.pow_left _).pow_right 2
    simpa [Nat.cast_pow] using (Nat.isCoprime_iff_coprime.mpr hc)
  have hdvd := hcop_z.dvd_of_dvd_mul_right hdvd_prod
  exact (Int.modEq_iff_dvd.mpr hdvd).symm

/-! ## Section 4: Pillar 3 — Non-Divisible-Index Vanishing (`p ∤ k`) by Block-Coarsening Induction -/

/-- Pillar 3B binomial invariance: for `M' = n * p^(r - 1)`, `1 ≤ s < r`, `0 ≤ w < p`,
    `C(M' + m' * p^s + w * p^(s-1), m' * p^s + w * p^(s-1)) ≡ C(M' + m' * p^s, m' * p^s) [ZMOD p^(r - s)]`. -/
private lemma choose_block_invariance {n r s p m' w : ℕ} (hp : p.Prime)
    (hs1 : 1 ≤ s) (hsr : s < r) (hw : w < p) :
    (((n * p ^ (r - 1) + (m' * p ^ s + w * p ^ (s - 1))).choose (m' * p ^ s + w * p ^ (s - 1)) : ℕ) :
        ZMod (p ^ (r - s))) =
      (((n * p ^ (r - 1) + m' * p ^ s).choose (m' * p ^ s) : ℕ) : ZMod (p ^ (r - s))) := by
  set M' := n * p ^ (r - 1)
  set A := m' * p ^ s
  set L := w * p ^ (s - 1)
  have hL_lt : L < p ^ s := by
    have h1 : p ^ s = p * p ^ (s - 1) := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
    rw [h1]
    exact Nat.mul_lt_mul_of_pos_right hw (pow_pos hp.pos _)
  -- For each i ∈ Ico 1 (L + 1), factor A + i = p^e * u with e < s and ¬ p ∣ u.
  -- Prove by induction on l ≤ L that ∃ U, Coprime U p ∧ C(M'+A+l, A+l)*U ≡ C(M'+A, A)*U (mod p^(r-s))!
  -- Actually even simpler: directly prove ∏ i ∈ Ico 1 (L+1), (A + i) and ∏ (M' + A + i)
  -- share the exact same power of p, and their coprime parts are equal in ZMod (p^(r-s))!
  have hfactor_step : ∀ l ≤ L,
      ∃ (P U V : ℕ),
        Nat.Coprime U p ∧
        (U : ZMod (p ^ (r - s))) = (V : ZMod (p ^ (r - s))) ∧
        (∏ i ∈ Finset.Ico 1 (l + 1), (A + i)) = P * U ∧
        (∏ i ∈ Finset.Ico 1 (l + 1), (M' + A + i)) = P * V ∧
        0 < P := by
    intro l hl
    induction l with
    | zero =>
      exact ⟨1, 1, 1, Nat.coprime_one_left p, rfl, by simp, by simp, Nat.one_pos⟩
    | succ l ih =>
      rcases ih (by omega) with ⟨P, U, V, hUcop, hUV, hPU, hPV, hPpos⟩
      have hi_lt : l + 1 < p ^ s := by omega
      have hndvd : ¬ p ^ s ∣ A + (l + 1) := by
        intro hd
        have hps_A : p ^ s ∣ A := dvd_mul_left (p ^ s) m'
        have hps_i : p ^ s ∣ l + 1 := (Nat.dvd_add_right hps_A).mp hd
        have := Nat.le_of_dvd (Nat.succ_pos l) hps_i
        omega
      rcases exists_pow_mul_not_dvd hndvd with ⟨e, hes, u, hpu, hAi⟩
      have he_le : e ≤ r - 1 := by omega
      have hM'e : M' = p ^ e * (n * p ^ (r - 1 - e)) := by
        dsimp only [M']
        calc
          n * p ^ (r - 1) = n * (p ^ e * p ^ (r - 1 - e)) := by
            rw [← pow_add, Nat.add_sub_cancel' he_le]
          _ = p ^ e * (n * p ^ (r - 1 - e)) := by ring
      set v := n * p ^ (r - 1 - e) + u
      have hMAi : M' + A + (l + 1) = p ^ e * v := by
        have : M' + A + (l + 1) = M' + (A + (l + 1)) := by omega
        rw [this, hM'e, hAi, ← mul_add]
      have huv : (u : ZMod (p ^ (r - s))) = (v : ZMod (p ^ (r - s))) := by
        dsimp only [v]
        rw [Nat.cast_add]
        have hdvd_rs : p ^ (r - s) ∣ n * p ^ (r - 1 - e) :=
          dvd_mul_of_dvd_right (pow_dvd_pow p (by omega)) n
        have h0 : ((n * p ^ (r - 1 - e) : ℕ) : ZMod (p ^ (r - s))) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_rs
        rw [h0, zero_add]
      refine ⟨P * p ^ e, U * u, V * v, ?_, ?_, ?_, ?_, ?_⟩
      · exact hUcop.mul_left (hp.coprime_iff_not_dvd.mpr hpu).symm
      · push_cast; rw [hUV, huv]
      · rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ l + 1), hPU, hAi]; ring
      · rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ l + 1), hPV, hMAi]; ring
      · exact Nat.mul_pos hPpos (pow_pos hp.pos e)
  rcases hfactor_step L le_rfl with ⟨P, U, V, hUcop, hUV, hPU, hPV, hPpos⟩
  have hshift := choose_add_shift_prod M' A L
  rw [hPU, hPV] at hshift
  have hcancel : (M' + (A + L)).choose (A + L) * U = (M' + A).choose A * V := by
    apply Nat.eq_of_mul_eq_mul_left hPpos
    linarith
  have hz : (((M' + (A + L)).choose (A + L) : ℕ) : ZMod (p ^ (r - s))) * (U : ZMod (p ^ (r - s))) =
      (((M' + A).choose A : ℕ) : ZMod (p ^ (r - s))) * (U : ZMod (p ^ (r - s))) := by
    have h1 : (((M' + (A + L)).choose (A + L) * U : ℕ) : ZMod (p ^ (r - s))) =
        (((M' + A).choose A * V : ℕ) : ZMod (p ^ (r - s))) := congrArg Nat.cast hcancel
    push_cast at h1
    rw [← hUV] at h1
    exact h1
  have hsub : (U : ZMod (p ^ (r - s))) *
      ((((M' + (A + L)).choose (A + L) : ℕ) : ZMod (p ^ (r - s))) -
        (((M' + A).choose A : ℕ) : ZMod (p ^ (r - s)))) = 0 := by
    linear_combination hz
  exact sub_eq_zero.mp (zmod_mul_cancel_coprime (hUcop.pow_right (r - s)) hsub)

/-- Coarsened sum `T_s(n, r)` in `ZMod (p ^ r)`. -/
private def Tsum (n r p s : ℕ) : ZMod (p ^ r) :=
  ∑ m ∈ Finset.range (n * p ^ (r - s)),
    ((((n * p ^ (r - 1) + m * p ^ (s - 1)).choose (m * p ^ (s - 1)) : ℕ) : ZMod (p ^ r)) ^ 2) *
      ∑ d ∈ unitFinset p (p ^ s), (((m * p ^ s + d : ℕ) : ZMod (p ^ r))⁻¹) ^ 2

/-- Base case `s = r`: `Tsum n r p r = 0` in `ZMod (p^r)` by `sum_inv_sq_eq_zero`. -/
private lemma Tsum_end_eq_zero {n r p : ℕ} (hr : 1 ≤ r) (hp : p.Prime) (hp5 : 5 ≤ p) :
    Tsum n r p r = 0 := by
  dsimp only [Tsum]
  refine Finset.sum_eq_zero fun m _ => ?_
  have hinner : ∑ d ∈ unitFinset p (p ^ r), (((m * p ^ r + d : ℕ) : ZMod (p ^ r))⁻¹) ^ 2 = 0 := by
    have hcongr :
        ∑ d ∈ unitFinset p (p ^ r), (((m * p ^ r + d : ℕ) : ZMod (p ^ r))⁻¹) ^ 2 =
          ∑ d ∈ unitFinset p (p ^ r), ((d : ZMod (p ^ r))⁻¹) ^ 2 := by
      refine Finset.sum_congr rfl fun d _ => ?_
      have h1 : ((m * p ^ r + d : ℕ) : ZMod (p ^ r)) = (d : ZMod (p ^ r)) := by
        rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
      rw [h1]
    rw [hcongr]
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    exact sum_inv_sq_eq_zero hp hp5
  rw [hinner, mul_zero]

/-- Coarsening step: for `1 ≤ s < r`, `Tsum n r p s = Tsum n r p (s + 1)` in `ZMod (p^r)`. -/
private lemma Tsum_step {n r p s : ℕ} (hs1 : 1 ≤ s) (hsr : s < r)
    (hp : p.Prime) (hp5 : 5 ≤ p) :
    Tsum n r p s = Tsum n r p (s + 1) := by
  dsimp only [Tsum]
  have hsplit_range : n * p ^ (r - s) = (n * p ^ (r - (s + 1))) * p := by
    have h1 : r - s = (r - (s + 1)) + 1 := by omega
    rw [h1, pow_succ]; ring
  rw [hsplit_range]
  -- Split m ∈ range (K * p) as m = m' * p + w with m' ∈ range K, w ∈ range p
  have hdouble :
      ∀ (K : ℕ) (f : ℕ → ZMod (p ^ r)),
        ∑ m ∈ Finset.range (K * p), f m =
          ∑ m' ∈ Finset.range K, ∑ w ∈ Finset.range p, f (m' * p + w) := by
    intro K f
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
  rw [hdouble]
  refine Finset.sum_congr rfl fun m' _ => ?_
  -- Replace the binomial factor at m = m' * p + w with the factor at m' * p!
  have hreplace :
      ∑ w ∈ Finset.range p,
        ((((n * p ^ (r - 1) + (m' * p + w) * p ^ (s - 1)).choose ((m' * p + w) * p ^ (s - 1)) : ℕ) :
            ZMod (p ^ r)) ^ 2) *
          (∑ d ∈ unitFinset p (p ^ s), ((((m' * p + w) * p ^ s + d : ℕ) : ZMod (p ^ r))⁻¹) ^ 2) =
      ∑ w ∈ Finset.range p,
        ((((n * p ^ (r - 1) + m' * p ^ s).choose (m' * p ^ s) : ℕ) : ZMod (p ^ r)) ^ 2) *
          (∑ d ∈ unitFinset p (p ^ s), ((((m' * p + w) * p ^ s + d : ℕ) : ZMod (p ^ r))⁻¹) ^ 2) := by
    refine Finset.sum_congr rfl fun w hw => ?_
    have hw_lt : w < p := Finset.mem_range.mp hw
    have hidx : (m' * p + w) * p ^ (s - 1) = m' * p ^ s + w * p ^ (s - 1) := by
      have hps : p * p ^ (s - 1) = p ^ s := by
        conv_rhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
      calc
        (m' * p + w) * p ^ (s - 1) = m' * (p * p ^ (s - 1)) + w * p ^ (s - 1) := by ring
        _ = m' * p ^ s + w * p ^ (s - 1) := by rw [hps]
    rw [hidx]
    -- Show (A^2 - B^2) * Inner = 0 in ZMod (p^r) because p^(r-s) ∣ (A^2 - B^2) and p^s ∣ Inner!
    set A := (n * p ^ (r - 1) + (m' * p ^ s + w * p ^ (s - 1))).choose (m' * p ^ s + w * p ^ (s - 1))
    set B := (n * p ^ (r - 1) + m' * p ^ s).choose (m' * p ^ s)
    set Inner : ZMod (p ^ r) :=
      ∑ d ∈ unitFinset p (p ^ s), ((((m' * p + w) * p ^ s + d : ℕ) : ZMod (p ^ r))⁻¹) ^ 2
    have hAB_rs : ((A : ZMod (p ^ (r - s))) = (B : ZMod (p ^ (r - s)))) :=
      choose_block_invariance hp hs1 hsr hw_lt
    have hAB_dvd : ((p : ℤ) ^ (r - s)) ∣ (A : ℤ) ^ 2 - (B : ℤ) ^ 2 := by
      have h0 : (((A : ℤ) - (B : ℤ) : ℤ) : ZMod (p ^ (r - s))) = 0 := by
        rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
        exact sub_eq_zero.mpr hAB_rs
      have hd1 : ((p : ℤ) ^ (r - s)) ∣ (A : ℤ) - (B : ℤ) := by
        simpa [Nat.cast_pow] using
          (ZMod.intCast_zmod_eq_zero_iff_dvd ((A : ℤ) - (B : ℤ)) (p ^ (r - s))).mp h0
      have hfact : (A : ℤ) ^ 2 - (B : ℤ) ^ 2 = ((A : ℤ) - (B : ℤ)) * ((A : ℤ) + (B : ℤ)) := by ring
      rw [hfact]
      exact dvd_mul_of_dvd_left hd1 _
    have hInner_s : ZMod.castHom (pow_dvd_pow p (le_of_lt hsr)) (ZMod (p ^ s)) Inner = 0 := by
      dsimp only [Inner]
      rw [map_sum]
      have hcongr :
          ∑ d ∈ unitFinset p (p ^ s),
              ZMod.castHom (pow_dvd_pow p (le_of_lt hsr)) (ZMod (p ^ s))
                (((((m' * p + w) * p ^ s + d : ℕ) : ZMod (p ^ r))⁻¹) ^ 2) =
            ∑ d ∈ unitFinset p (p ^ s), ((d : ZMod (p ^ s))⁻¹) ^ 2 := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hnd : ¬ p ∣ (m' * p + w) * p ^ s + d := fun h =>
          (mem_unitFinset_iff.mp hd).2
            ((Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _)).mp h)
        rw [map_pow, castHom_inv_of_coprime _ (coprime_of_not_dvd_pow hp hnd)]
        have hcast : (((m' * p + w) * p ^ s + d : ℕ) : ZMod (p ^ s)) = (d : ZMod (p ^ s)) := by
          rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
        rw [hcast]
      rw [hcongr]
      obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
      exact sum_inv_sq_eq_zero hp hp5
    -- Use hAB_dvd and hInner_s to show ((A : ZMod (p^r))^2 - (B : ZMod (p^r))^2) * Inner = 0
    rcases hAB_dvd with ⟨c, hc⟩
    have hdiff_cast : ((A : ZMod (p ^ r)) ^ 2 - (B : ZMod (p ^ r)) ^ 2) =
        (c : ZMod (p ^ r)) * ((p ^ (r - s) : ℕ) : ZMod (p ^ r)) := by
      have h1 := congrArg (Int.cast (R := ZMod (p ^ r))) hc
      push_cast at h1 ⊢
      linear_combination h1
    have hps_Inner : ((p ^ (r - s) : ℕ) : ZMod (p ^ r)) * Inner = 0 :=
      mul_eq_zero_of_dvd_castHom (pow_pos hp.pos r) (pow_pos hp.pos s)
        (pow_dvd_pow p (le_of_lt hsr))
        (by rw [← pow_add, Nat.sub_add_cancel (le_of_lt hsr)]) dvd_rfl Inner hInner_s
    have hzero : ((A : ZMod (p ^ r)) ^ 2 - (B : ZMod (p ^ r)) ^ 2) * Inner = 0 := by
      rw [hdiff_cast, mul_assoc, hps_Inner, mul_zero]
    linear_combination hzero
  rw [hreplace, ← Finset.mul_sum]
  have hs1_eq : s + 1 - 1 = s := by omega
  rw [hs1_eq]
  congr 1
  -- Merge ∑_{w < p} ∑_{d ∈ U_{p^s}} f ((m'*p + w)*p^s + d) = ∑_{D ∈ U_{p^(s+1)}} f (m'*p^(s+1) + D)
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun x _ => x.1 * p ^ s + x.2) ?_ ?_ ?_ ?_
  · intro ⟨w, d⟩ hwd
    simp only [Finset.mem_product, Finset.mem_range, mem_unitFinset_iff] at hwd ⊢
    have h1 : w * p ^ s + d < p ^ (s + 1) := by
      rw [pow_succ']
      have hle : (w + 1) * p ^ s ≤ p * p ^ s := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    refine ⟨h1, ?_⟩
    intro hdiv
    exact hwd.2.2 ((Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) w)).mp hdiv)
  · intro ⟨w₁, d₁⟩ h₁ ⟨w₂, d₂⟩ h₂ hEq
    simp only [Finset.mem_product, Finset.mem_range, mem_unitFinset_iff] at h₁ h₂
    have hps_pos : 0 < p ^ s := pow_pos hp.pos s
    have hw_eq : w₁ = w₂ := by
      have hq1 : (w₁ * p ^ s + d₁) / p ^ s = w₁ := by
        rw [mul_comm, Nat.mul_add_div hps_pos, Nat.div_eq_of_lt h₁.2.1, add_zero]
      have hq2 : (w₂ * p ^ s + d₂) / p ^ s = w₂ := by
        rw [mul_comm, Nat.mul_add_div hps_pos, Nat.div_eq_of_lt h₂.2.1, add_zero]
      rw [← hq1, ← hq2, hEq]
    subst hw_eq
    dsimp only at hEq
    have hd_eq : d₁ = d₂ := by omega
    subst hd_eq
    rfl
  · intro D hD
    rw [mem_unitFinset_iff] at hD
    have hps_pos : 0 < p ^ s := pow_pos hp.pos s
    refine ⟨(D / p ^ s, D % p ^ s), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range, mem_unitFinset_iff]
      refine ⟨?_, Nat.mod_lt D hps_pos, ?_⟩
      · have : D < p * p ^ s := by rw [← pow_succ']; exact hD.1
        exact (Nat.div_lt_iff_lt_mul hps_pos).mpr this
      · intro hdiv
        have hadd := Nat.div_add_mod D (p ^ s)
        have h1 : p ∣ p ^ s * (D / p ^ s) := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
        exact hD.2 (by rw [← hadd]; exact dvd_add h1 hdiv)
    · have hadd := Nat.div_add_mod D (p ^ s)
      linarith
  · intro ⟨w, d⟩ _
    have hidx : (m' * p + w) * p ^ s + d = m' * p ^ (s + 1) + (w * p ^ s + d) := by
      rw [pow_succ]; ring
    rw [hidx]

/-- Induction: `Tsum n r p 1 = 0` in `ZMod (p^r)` for all `r ≥ 1`. -/
private lemma Tsum_one_eq_zero {n r p : ℕ} (hr : 1 ≤ r) (hp : p.Prime) (hp5 : 5 ≤ p) :
    Tsum n r p 1 = 0 := by
  have hchain : ∀ d : ℕ, d ≤ r - 1 → Tsum n r p (r - d) = 0 := by
    intro d
    induction d with
    | zero =>
      intro _; simpa using Tsum_end_eq_zero hr hp hp5
    | succ d ih =>
      intro hd
      have h1 : 1 ≤ r - (d + 1) := by omega
      have h2 : r - (d + 1) < r := by omega
      have h3 : r - (d + 1) + 1 = r - d := by omega
      rw [Tsum_step h1 h2 hp hp5, h3]
      exact ih (by omega)
  have h := hchain (r - 1) le_rfl
  have h1 : r - (r - 1) = 1 := by omega
  rwa [h1] at h

/-- Pillar 3 main theorem: `∑_{k < n*p^r, ¬ p ∣ k} C(n*p^r - 1 + k, k)^2 ≡ 0 [ZMOD p^(3*r)]`. -/
private lemma s_ndiv_eq_zero {n r p : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hp : p.Prime) (hp5 : 5 ≤ p) :
    ((p : ℤ) ^ (3 * r)) ∣
      ∑ k ∈ (Finset.range (n * p ^ r)).filter (fun k => ¬ p ∣ k),
        (((n * p ^ r - 1 + k).choose k : ℕ) : ℤ) ^ 2 := by
  set M := n * p ^ r with hM_def
  set M' := n * p ^ (r - 1) with hM'_def
  have hM'_pos : 1 ≤ M' := Nat.mul_pos hn (pow_pos hp.pos _)
  have hM_eq : M = p * M' := by
    have hr1 : r = (r - 1) + 1 := (Nat.sub_add_cancel hr).symm
    rw [hM_def, hM'_def]
    conv_lhs => rw [hr1, pow_succ]
    ring
  have hM_dvd : p ^ r ∣ M := dvd_mul_left (p ^ r) n
  have hM2_dvd : p ^ (2 * r) ∣ M ^ 2 := by
    rw [pow_mul']; exact pow_dvd_pow_of_dvd hM_dvd 2
  -- Show the sum is 0 in ZMod (p ^ (3 * r))
  suffices hzero :
      (∑ k ∈ (Finset.range M).filter (fun k => ¬ p ∣ k),
        (((M - 1 + k).choose k : ℕ) : ZMod (p ^ (3 * r))) ^ 2) = 0 by
    have hcast :
        (((∑ k ∈ (Finset.range M).filter (fun k => ¬ p ∣ k),
            (((M - 1 + k).choose k : ℕ) : ℤ) ^ 2) : ℤ) : ZMod (p ^ (3 * r))) = 0 := by
      push_cast; exact hzero
    simpa [Nat.cast_pow] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ (3 * r))).mp hcast
  -- Reindex {k < p * M' : ¬ p ∣ k} by (j ∈ range M', t ∈ unitFinset p p) with k = j * p + t
  have hreindex :
      ∑ k ∈ (Finset.range M).filter (fun k => ¬ p ∣ k),
          (((M - 1 + k).choose k : ℕ) : ZMod (p ^ (3 * r))) ^ 2 =
        ∑ j ∈ Finset.range M', ∑ t ∈ unitFinset p p,
          (((M - 1 + (j * p + t)).choose (j * p + t) : ℕ) : ZMod (p ^ (3 * r))) ^ 2 := by
    rw [← Finset.sum_product']
    refine (Finset.sum_bij (fun x _ => x.1 * p + x.2) ?_ ?_ ?_ ?_).symm
    · intro ⟨j, t⟩ hjt
      simp only [Finset.mem_product, Finset.mem_range, mem_unitFinset_iff, Finset.mem_filter] at hjt ⊢
      refine ⟨?_, ?_⟩
      · rw [hM_eq]
        have hle : (j + 1) * p ≤ M' * p := Nat.mul_le_mul_right p (by omega)
        nlinarith
      · intro hdiv
        exact hjt.2.2 ((Nat.dvd_add_right (dvd_mul_left p j)).mp hdiv)
    · intro ⟨j₁, t₁⟩ h₁ ⟨j₂, t₂⟩ h₂ hEq
      simp only [Finset.mem_product, Finset.mem_range, mem_unitFinset_iff] at h₁ h₂
      have hj_eq : j₁ = j₂ := by
        have hq1 : (j₁ * p + t₁) / p = j₁ := by
          rw [mul_comm, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt h₁.2.1, add_zero]
        have hq2 : (j₂ * p + t₂) / p = j₂ := by
          rw [mul_comm, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt h₂.2.1, add_zero]
        rw [← hq1, ← hq2, hEq]
      subst hj_eq
      dsimp only at hEq
      have ht_eq : t₁ = t₂ := by omega
      subst ht_eq
      rfl
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨(k / p, k % p), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range, mem_unitFinset_iff]
        refine ⟨?_, Nat.mod_lt k hp.pos, ?_⟩
        · rw [hM_eq] at hk
          exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (by linarith)
        · intro hdiv
          have hadd := Nat.div_add_mod k p
          exact hk.2 (by rw [← hadd]; exact dvd_add (dvd_mul_right p _) hdiv)
      · have hadd := Nat.div_add_mod k p; linarith
    · intro _ _; rfl
  rw [hreindex]
  -- Term-by-term rewrite in ZMod (p^(3*r)):
  -- C(M - 1 + k, k)^2 = M^2 * C(M' + j, j)^2 * (k⁻¹)^2
  have hterm :
      ∑ j ∈ Finset.range M', ∑ t ∈ unitFinset p p,
          (((M - 1 + (j * p + t)).choose (j * p + t) : ℕ) : ZMod (p ^ (3 * r))) ^ 2 =
        ((M ^ 2 : ℕ) : ZMod (p ^ (3 * r))) *
          ∑ j ∈ Finset.range M',
            ((((M' + j).choose j : ℕ) : ZMod (p ^ (3 * r))) ^ 2) *
              ∑ t ∈ unitFinset p p, (((j * p + t : ℕ) : ZMod (p ^ (3 * r)))⁻¹) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [mem_unitFinset_iff] at ht
    have ht1 : 1 ≤ t := Nat.pos_of_ne_zero (fun h0 => ht.2 (by rw [h0]; exact dvd_zero p))
    have hrel := rising_choose_not_dvd (j := j) hp.pos hM'_pos ht1 ht.1
    rw [← hM_eq] at hrel
    set k := j * p + t
    set Dk := ∏ i ∈ (Finset.Ico 1 k).filter (fun i => ¬ p ∣ i), i
    set Nk := ∏ i ∈ (Finset.Ico 1 k).filter (fun i => ¬ p ∣ i), (M + i)
    have hcop_Dk : Nat.Coprime Dk (p ^ (3 * r)) := by
      refine Nat.Coprime.prod_left fun i hi => ?_
      exact coprime_of_not_dvd_pow hp (Finset.mem_filter.mp hi).2
    have hcop_k : Nat.Coprime k (p ^ (3 * r)) := by
      have hnd : ¬ p ∣ k := fun h => ht.2 ((Nat.dvd_add_right (dvd_mul_left p j)).mp h)
      exact coprime_of_not_dvd_pow hp hnd
    -- Show M^2 * Nk^2 = M^2 * Dk^2 in ZMod (p^(3*r)) since p^r ∣ M and p^r ∣ (Nk - Dk)!
    have hNk_Dk_r : (Nk : ZMod (p ^ r)) = (Dk : ZMod (p ^ r)) := by
      dsimp only [Nk, Dk]
      rw [Nat.cast_prod, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Nat.cast_add]
      have hM0 : (M : ZMod (p ^ r)) = 0 := (ZMod.natCast_eq_zero_iff M (p ^ r)).mpr hM_dvd
      rw [hM0, zero_add]
    have hM2_ND :
        ((M ^ 2 : ℕ) : ZMod (p ^ (3 * r))) * ((Nk : ZMod (p ^ (3 * r))) ^ 2 - (Dk : ZMod (p ^ (3 * r))) ^ 2) = 0 := by
      apply mul_eq_zero_of_dvd_castHom (pow_pos hp.pos _) (pow_pos hp.pos _)
        (pow_dvd_pow p (by omega : r ≤ 3 * r))
        (by rw [← pow_add]; exact dvd_of_eq (congrArg (p ^ ·) (by omega))) hM2_dvd
      rw [map_sub, map_pow, map_pow, map_natCast, map_natCast, hNk_Dk_r, sub_self]
    have hrel_z :
        (((M - 1 + k).choose k : ℕ) : ZMod (p ^ (3 * r))) ^ 2 *
          ((k : ZMod (p ^ (3 * r))) ^ 2 * (Dk : ZMod (p ^ (3 * r))) ^ 2) =
        ((M ^ 2 : ℕ) : ZMod (p ^ (3 * r))) *
          ((((M' + j).choose j : ℕ) : ZMod (p ^ (3 * r))) ^ 2 * (Nk : ZMod (p ^ (3 * r))) ^ 2) := by
      have h1 : (((M - 1 + k).choose k * k * Dk : ℕ) : ZMod (p ^ (3 * r))) =
          ((M * (M' + j).choose j * Nk : ℕ) : ZMod (p ^ (3 * r))) := congrArg Nat.cast hrel
      push_cast at h1 ⊢
      linear_combination
        ((((M - 1 + k).choose k : ZMod (p ^ (3 * r))) * (k : ZMod (p ^ (3 * r))) *
            (Dk : ZMod (p ^ (3 * r)))) +
          ((M : ZMod (p ^ (3 * r))) * ((M' + j).choose j : ZMod (p ^ (3 * r))) *
            (Nk : ZMod (p ^ (3 * r))))) * h1
    have hrel_D :
        ((Dk ^ 2 : ℕ) : ZMod (p ^ (3 * r))) *
          ((((M - 1 + k).choose k : ℕ) : ZMod (p ^ (3 * r))) ^ 2 * (k : ZMod (p ^ (3 * r))) ^ 2 -
            ((M ^ 2 : ℕ) : ZMod (p ^ (3 * r))) * (((M' + j).choose j : ℕ) : ZMod (p ^ (3 * r))) ^ 2) = 0 := by
      rw [Nat.cast_pow Dk 2]
      linear_combination hrel_z + (((M' + j).choose j : ℕ) : ZMod (p ^ (3 * r))) ^ 2 * hM2_ND
    have hcancel_D :
        (((M - 1 + k).choose k : ℕ) : ZMod (p ^ (3 * r))) ^ 2 * (k : ZMod (p ^ (3 * r))) ^ 2 =
          ((M ^ 2 : ℕ) : ZMod (p ^ (3 * r))) * (((M' + j).choose j : ℕ) : ZMod (p ^ (3 * r))) ^ 2 :=
      sub_eq_zero.mp (zmod_mul_cancel_coprime (hcop_Dk.pow_left 2) hrel_D)
    have hkinv : (k : ZMod (p ^ (3 * r))) * (k : ZMod (p ^ (3 * r)))⁻¹ = 1 :=
      cast_zmod_mul_inv hcop_k
    calc
      (((M - 1 + k).choose k : ℕ) : ZMod (p ^ (3 * r))) ^ 2
          = (((M - 1 + k).choose k : ℕ) : ZMod (p ^ (3 * r))) ^ 2 *
              ((k : ZMod (p ^ (3 * r))) * (k : ZMod (p ^ (3 * r)))⁻¹) ^ 2 := by rw [hkinv]; ring
      _ = ((((M - 1 + k).choose k : ℕ) : ZMod (p ^ (3 * r))) ^ 2 * (k : ZMod (p ^ (3 * r))) ^ 2) *
            ((k : ZMod (p ^ (3 * r)))⁻¹) ^ 2 := by ring
      _ = ((M ^ 2 : ℕ) : ZMod (p ^ (3 * r))) * (((M' + j).choose j : ℕ) : ZMod (p ^ (3 * r))) ^ 2 *
            ((k : ZMod (p ^ (3 * r)))⁻¹) ^ 2 := by rw [hcancel_D]
  rw [hterm]
  -- Apply mul_eq_zero_of_dvd_castHom: M^2 is divisible by p^(2*r), and castHom to ZMod (p^r) is Tsum n r p 1 = 0!
  apply mul_eq_zero_of_dvd_castHom (pow_pos hp.pos _) (pow_pos hp.pos _)
    (pow_dvd_pow p (by omega : r ≤ 3 * r))
    (by rw [← pow_add]; exact dvd_of_eq (congrArg (p ^ ·) (by omega))) hM2_dvd
  rw [map_sum]
  have hmap_eq :
      ∑ j ∈ Finset.range M',
          ZMod.castHom (pow_dvd_pow p (by omega : r ≤ 3 * r)) (ZMod (p ^ r))
            ((((M' + j).choose j : ℕ) : ZMod (p ^ (3 * r))) ^ 2 *
              ∑ t ∈ unitFinset p p, (((j * p + t : ℕ) : ZMod (p ^ (3 * r)))⁻¹) ^ 2) =
        Tsum n r p 1 := by
    dsimp only [Tsum]
    simp only [Nat.sub_self, pow_zero, mul_one, pow_one]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, map_natCast, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    have hnd : ¬ p ∣ j * p + t := fun h =>
      (mem_unitFinset_iff.mp ht).2 ((Nat.dvd_add_right (dvd_mul_left p j)).mp h)
    rw [map_pow, castHom_inv_of_coprime _ (coprime_of_not_dvd_pow hp hnd)]
  rw [hmap_eq]
  exact Tsum_one_eq_zero hr hp hp5

/-! ## Section 5: Supercongruence for OEIS A112029 `s(n) = ∑_{k=0}^{n-1} C(n - 1 + k, k)^2` -/

private def sSeq (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, (((n - 1 + k).choose k : ℕ) : ℤ) ^ 2

private lemma sSeq_supercongruence {n k p : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hp : p.Prime) (hp5 : 5 ≤ p) :
    sSeq (n * p ^ k) ≡ sSeq (n * p ^ (k - 1)) [ZMOD (p : ℤ) ^ (3 * k)] := by
  set t := k - 1 with ht_def
  set M' := n * p ^ t with hM'_def
  have hM'_pos : 1 ≤ M' := Nat.mul_pos hn (pow_pos hp.pos t)
  have hM_eq : n * p ^ k = p * M' := by
    have hk1 : k = t + 1 := (Nat.sub_add_cancel hk).symm
    rw [hM'_def]
    conv_lhs => rw [hk1, pow_succ]
    ring
  have hM't : p ^ t ∣ M' := dvd_mul_left (p ^ t) n
  have hsplit :
      sSeq (n * p ^ k) =
        (∑ j ∈ Finset.range M', (((p * M' - 1 + p * j).choose (p * j) : ℕ) : ℤ) ^ 2) +
          ∑ r ∈ (Finset.range (n * p ^ k)).filter (fun r => ¬ p ∣ r),
            (((n * p ^ k - 1 + r).choose r : ℕ) : ℤ) ^ 2 := by
    dsimp only [sSeq]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n * p ^ k)) (fun r => p ∣ r)]
    congr 1
    rw [hM_eq]
    refine (Finset.sum_bij (fun j _ => p * j) ?_ ?_ ?_ ?_).symm
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      exact ⟨Nat.mul_lt_mul_of_pos_left hj hp.pos, dvd_mul_right p j⟩
    · intro j₁ _ j₂ _ hEq; exact Nat.eq_of_mul_eq_mul_left hp.pos hEq
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      rcases hr.2 with ⟨j, rfl⟩
      refine ⟨j, ?_, rfl⟩
      simp only [Finset.mem_range]
      exact (Nat.mul_lt_mul_left hp.pos).mp hr.1
    · intro _ _; rfl
  rw [Int.modEq_iff_dvd]
  have hrearr :
      sSeq (n * p ^ (k - 1)) - sSeq (n * p ^ k) =
        -(∑ j ∈ Finset.range M',
            ((((p * M' - 1 + p * j).choose (p * j) : ℕ) : ℤ) ^ 2 -
              (((M' - 1 + j).choose j : ℕ) : ℤ) ^ 2)) -
        (∑ r ∈ (Finset.range (n * p ^ k)).filter (fun r => ¬ p ∣ r),
          (((n * p ^ k - 1 + r).choose r : ℕ) : ℤ) ^ 2) := by
    rw [hsplit]
    dsimp only [sSeq]
    rw [Finset.sum_sub_distrib]
    ring
  rw [hrearr]
  refine dvd_sub (dvd_neg.mpr ?_) (s_ndiv_eq_zero hn hk hp hp5)
  refine Finset.dvd_sum fun j _ => ?_
  have hterm := s_div_term_congr (j := j) hp hp5 hM'_pos hM't
  have hk_eq : t + 1 = k := Nat.sub_add_cancel hk
  rw [hk_eq] at hterm
  exact Int.modEq_iff_dvd.mp hterm.symm

/-! ## Section 6: Pillar 1 — Exact First-Order WZ Reduction of `b_3161` and `b_3162` to `sSeq` -/

/-- Exact integer sequence `c(n)` satisfying `2 * c(n) = 3 * sSeq n - M(n)^2` and
    `OeisA3161.b n = M(n) * c(n)`. -/
private def cSeq (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n,
    ((((n - 1 + k).choose k : ℕ) : ℤ) -
      (if k = 0 then 0 else (((n - 1 + k).choose (k - 1) : ℕ) : ℤ))) *
      (((n - 1 + k).choose k : ℕ) : ℤ)

/-- 3-line telescoping identity: `2 * cSeq n = 3 * sSeq n - C(2*n - 1, n - 1)^2` for all `n ≥ 1`. -/
private lemma two_mul_cSeq (n : ℕ) (hn : 1 ≤ n) :
    2 * cSeq n = 3 * sSeq n - (((2 * n - 1).choose (n - 1) : ℕ) : ℤ) ^ 2 := by
  -- Step 1: telescoping ∑_{k=0}^{n-1} (n + 2*k) * C(n-1+k, k)^2 = n * C(2*n - 1, n - 1)^2
  let t : ℕ → ℤ := fun k => (k : ℤ) ^ 2 * (((n - 1 + k).choose k : ℕ) : ℤ) ^ 2
  have ht_step : ∀ k : ℕ,
      t (k + 1) - t k = (n : ℤ) * ((n : ℤ) + 2 * (k : ℤ)) * (((n - 1 + k).choose k : ℕ) : ℤ) ^ 2 := by
    intro k
    dsimp only [t]
    have hch : (k + 1) * (n - 1 + (k + 1)).choose (k + 1) = (n + k) * (n - 1 + k).choose k := by
      have h := choose_succ_mul_eq (a := n - 1) (k := k)
      have ha1 : n - 1 + (k + 1) = n - 1 + k + 1 := by omega
      have ha2 : n - 1 + k + 1 = n + k := by omega
      rw [ha1, ← ha2]; exact h
    have hch_z : ((k : ℤ) + 1) * (((n - 1 + (k + 1)).choose (k + 1) : ℕ) : ℤ) =
        ((n : ℤ) + (k : ℤ)) * (((n - 1 + k).choose k : ℕ) : ℤ) := by exact_mod_cast hch
    push_cast
    calc
      ((k : ℤ) + 1) ^ 2 * (((n - 1 + (k + 1)).choose (k + 1) : ℕ) : ℤ) ^ 2 -
          (k : ℤ) ^ 2 * (((n - 1 + k).choose k : ℕ) : ℤ) ^ 2
          = (((k : ℤ) + 1) * (((n - 1 + (k + 1)).choose (k + 1) : ℕ) : ℤ)) ^ 2 -
              (k : ℤ) ^ 2 * (((n - 1 + k).choose k : ℕ) : ℤ) ^ 2 := by ring
      _ = (((n : ℤ) + (k : ℤ)) * (((n - 1 + k).choose k : ℕ) : ℤ)) ^ 2 -
            (k : ℤ) ^ 2 * (((n - 1 + k).choose k : ℕ) : ℤ) ^ 2 := by rw [hch_z]
      _ = (n : ℤ) * ((n : ℤ) + 2 * (k : ℤ)) * (((n - 1 + k).choose k : ℕ) : ℤ) ^ 2 := by ring
  have htel :
      (n : ℤ) * ∑ k ∈ Finset.range n, ((n : ℤ) + 2 * (k : ℤ)) * (((n - 1 + k).choose k : ℕ) : ℤ) ^ 2 =
        (n : ℤ) ^ 2 * (((2 * n - 1).choose (n - 1) : ℕ) : ℤ) ^ 2 := by
    rw [Finset.mul_sum]
    have hsum :
        ∑ k ∈ Finset.range n,
            (n : ℤ) * (((n : ℤ) + 2 * (k : ℤ)) * (((n - 1 + k).choose k : ℕ) : ℤ) ^ 2) =
          ∑ k ∈ Finset.range n, (t (k + 1) - t k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ht_step k]; ring
    rw [hsum, Finset.sum_range_sub t n]
    dsimp only [t]
    have hsym : (n - 1 + n).choose n = (2 * n - 1).choose (n - 1) := by
      have h1 : n - 1 + n = 2 * n - 1 := by omega
      rw [h1, ← Nat.choose_symm (by omega : n ≤ 2 * n - 1)]
      congr 1; omega
    rw [hsym]
    simp
  -- Step 2: n * cSeq n = ∑_{k=0}^{n-1} (n - k) * C(n-1+k, k)^2
  have hnc :
      (n : ℤ) * cSeq n =
        ∑ k ∈ Finset.range n, ((n : ℤ) - (k : ℤ)) * (((n - 1 + k).choose k : ℕ) : ℤ) ^ 2 := by
    dsimp only [cSeq]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk0 : k = 0
    · subst hk0; simp
    · simp only [hk0, ↓reduceIte]
      have hmul := mul_choose_pred_eq_mul hn (Nat.pos_of_ne_zero hk0)
      have hsub : n + k - 1 = n - 1 + k := by omega
      rw [hsub] at hmul
      have hmul_z : (k : ℤ) * (((n - 1 + k).choose k : ℕ) : ℤ) =
          (n : ℤ) * (((n - 1 + k).choose (k - 1) : ℕ) : ℤ) := by exact_mod_cast hmul
      linear_combination (((n - 1 + k).choose k : ℕ) : ℤ) * hmul_z
  -- Combine and cancel n ≠ 0 over ℤ!
  have hn0 : (n : ℤ) ≠ 0 := by omega
  have hcomb :
      (n : ℤ) ^ 2 * (2 * cSeq n - (3 * sSeq n - (((2 * n - 1).choose (n - 1) : ℕ) : ℤ) ^ 2)) = 0 := by
    have hlin :
        2 * ((n : ℤ) * cSeq n) +
            ∑ k ∈ Finset.range n, ((n : ℤ) + 2 * (k : ℤ)) * (((n - 1 + k).choose k : ℕ) : ℤ) ^ 2 =
          3 * (n : ℤ) * sSeq n := by
      rw [hnc, Finset.mul_sum, ← Finset.sum_add_distrib]
      dsimp only [sSeq]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    linear_combination (n : ℤ) * hlin - htel
  have hn2 : (n : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hn0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left hn2)

/-- First-order WZ recurrence for `sSeq`:
    `2 * (2*n + 1) * sSeq (n + 1) - n * sSeq n = (21*n + 8) * C(2*n - 1, n - 1)^2` for `n ≥ 1`. -/
private lemma sSeq_recurrence (n : ℕ) (hn : 1 ≤ n) :
    2 * (2 * (n : ℤ) + 1) * sSeq (n + 1) - (n : ℤ) * sSeq n =
      (21 * (n : ℤ) + 8) * (((2 * n - 1).choose (n - 1) : ℕ) : ℤ) ^ 2 := by
  let H : ℕ → ℤ := fun k =>
    (k : ℤ) ^ 2 * (3 * (n : ℤ) + 2 * (k : ℤ)) * (((n - 1 + k).choose k : ℕ) : ℤ) ^ 2
  have hH_step : ∀ k : ℕ,
      H (k + 1) - H k =
        (n : ℤ) ^ 2 * (2 * (2 * (n : ℤ) + 1) * (((n + k).choose k : ℕ) : ℤ) ^ 2 -
          (n : ℤ) * (((n - 1 + k).choose k : ℕ) : ℤ) ^ 2) := by
    intro k
    dsimp only [H]
    have hch1 : (k + 1) * (n - 1 + (k + 1)).choose (k + 1) = (n + k) * (n - 1 + k).choose k := by
      have h := choose_succ_mul_eq (a := n - 1) (k := k)
      have ha1 : n - 1 + (k + 1) = n - 1 + k + 1 := by omega
      have ha2 : n - 1 + k + 1 = n + k := by omega
      rw [ha1, ← ha2]; exact h
    have hch2 : n * (n + k).choose k = (n + k) * (n - 1 + k).choose k := by
      have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ n + k by omega)
      have h' := Nat.choose_mul_factorial_mul_factorial (show k ≤ n - 1 + k by omega)
      have hsub1 : n + k - k = n := by omega
      have hsub2 : n - 1 + k - k = n - 1 := by omega
      rw [hsub1] at h
      rw [hsub2] at h'
      have hfac1 : (n + k).factorial = (n + k) * (n - 1 + k).factorial := by
        have : n - 1 + k + 1 = n + k := by omega
        conv_lhs => rw [← this, Nat.factorial_succ]
        rw [this]
      have hfac2 : n.factorial = n * (n - 1).factorial := by
        have : n - 1 + 1 = n := by omega
        conv_lhs => rw [← this, Nat.factorial_succ]
        rw [this]
      have hpos : 0 < k.factorial * (n - 1).factorial :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      apply Nat.eq_of_mul_eq_mul_right hpos
      calc
        n * (n + k).choose k * (k.factorial * (n - 1).factorial)
            = (n + k).choose k * k.factorial * (n * (n - 1).factorial) := by ring
        _ = (n + k).factorial := by rw [← hfac2, h]
        _ = (n + k) * (n - 1 + k).factorial := hfac1
        _ = (n + k) * ((n - 1 + k).choose k * k.factorial * (n - 1).factorial) := by rw [h']
        _ = (n + k) * (n - 1 + k).choose k * (k.factorial * (n - 1).factorial) := by ring
    have hz1 : ((k : ℤ) + 1) * (((n - 1 + (k + 1)).choose (k + 1) : ℕ) : ℤ) =
        ((n : ℤ) + (k : ℤ)) * (((n - 1 + k).choose k : ℕ) : ℤ) := by exact_mod_cast hch1
    have hz2 : (n : ℤ) * (((n + k).choose k : ℕ) : ℤ) =
        ((n : ℤ) + (k : ℤ)) * (((n - 1 + k).choose k : ℕ) : ℤ) := by exact_mod_cast hch2
    push_cast
    calc
      ((k : ℤ) + 1) ^ 2 * (3 * (n : ℤ) + 2 * ((k : ℤ) + 1)) *
          (((n - 1 + (k + 1)).choose (k + 1) : ℕ) : ℤ) ^ 2 -
        (k : ℤ) ^ 2 * (3 * (n : ℤ) + 2 * (k : ℤ)) * (((n - 1 + k).choose k : ℕ) : ℤ) ^ 2
          = (3 * (n : ℤ) + 2 * ((k : ℤ) + 1)) *
              (((k : ℤ) + 1) * (((n - 1 + (k + 1)).choose (k + 1) : ℕ) : ℤ)) ^ 2 -
            (k : ℤ) ^ 2 * (3 * (n : ℤ) + 2 * (k : ℤ)) * (((n - 1 + k).choose k : ℕ) : ℤ) ^ 2 := by ring
      _ = (3 * (n : ℤ) + 2 * ((k : ℤ) + 1)) *
            (((n : ℤ) + (k : ℤ)) * (((n - 1 + k).choose k : ℕ) : ℤ)) ^ 2 -
          (k : ℤ) ^ 2 * (3 * (n : ℤ) + 2 * (k : ℤ)) * (((n - 1 + k).choose k : ℕ) : ℤ) ^ 2 := by rw [hz1]
      _ = 2 * (2 * (n : ℤ) + 1) * (((n : ℤ) + (k : ℤ)) * (((n - 1 + k).choose k : ℕ) : ℤ)) ^ 2 -
            (n : ℤ) ^ 3 * (((n - 1 + k).choose k : ℕ) : ℤ) ^ 2 := by ring
      _ = 2 * (2 * (n : ℤ) + 1) * ((n : ℤ) * (((n + k).choose k : ℕ) : ℤ)) ^ 2 -
            (n : ℤ) ^ 3 * (((n - 1 + k).choose k : ℕ) : ℤ) ^ 2 := by rw [← hz2]
      _ = (n : ℤ) ^ 2 * (2 * (2 * (n : ℤ) + 1) * (((n + k).choose k : ℕ) : ℤ) ^ 2 -
            (n : ℤ) * (((n - 1 + k).choose k : ℕ) : ℤ) ^ 2) := by ring
  have htel := Finset.sum_range_sub H n
  have hsum_eq :
      ∑ k ∈ Finset.range n, (H (k + 1) - H k) =
        (n : ℤ) ^ 2 * (2 * (2 * (n : ℤ) + 1) * (∑ k ∈ Finset.range n, (((n + k).choose k : ℕ) : ℤ) ^ 2) -
          (n : ℤ) * sSeq n) := by
    calc
      ∑ k ∈ Finset.range n, (H (k + 1) - H k)
          = ∑ k ∈ Finset.range n,
              (n : ℤ) ^ 2 * (2 * (2 * (n : ℤ) + 1) * (((n + k).choose k : ℕ) : ℤ) ^ 2 -
                (n : ℤ) * (((n - 1 + k).choose k : ℕ) : ℤ) ^ 2) :=
        Finset.sum_congr rfl fun k _ => hH_step k
      _ = (n : ℤ) ^ 2 * ∑ k ∈ Finset.range n,
            (2 * (2 * (n : ℤ) + 1) * (((n + k).choose k : ℕ) : ℤ) ^ 2 -
              (n : ℤ) * (((n - 1 + k).choose k : ℕ) : ℤ) ^ 2) := (Finset.mul_sum _ _ _).symm
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rfl
  have hs_succ :
      sSeq (n + 1) = (∑ k ∈ Finset.range n, (((n + k).choose k : ℕ) : ℤ) ^ 2) +
        (((2 * n).choose n : ℕ) : ℤ) ^ 2 := by
    dsimp only [sSeq]
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, two_mul]
  have h2n_ch : (2 * n).choose n = 2 * (2 * n - 1).choose (n - 1) := by
    have h1 := Nat.choose_succ_succ (2 * n - 1) (n - 1)
    simp only [Nat.succ_eq_add_one] at h1
    have ha : 2 * n - 1 + 1 = 2 * n := by omega
    have hb : n - 1 + 1 = n := by omega
    rw [ha, hb] at h1
    have hsym : (2 * n - 1).choose n = (2 * n - 1).choose (n - 1) := by
      rw [← Nat.choose_symm (by omega : n ≤ 2 * n - 1)]
      congr 1; omega
    rw [h1, hsym]; ring
  have hHn : H n = 5 * (n : ℤ) ^ 3 * (((2 * n - 1).choose (n - 1) : ℕ) : ℤ) ^ 2 := by
    dsimp only [H]
    have hsym : (n - 1 + n).choose n = (2 * n - 1).choose (n - 1) := by
      have h1 : n - 1 + n = 2 * n - 1 := by omega
      rw [h1, ← Nat.choose_symm (by omega : n ≤ 2 * n - 1)]
      congr 1; omega
    rw [hsym]; ring
  have hH0 : H 0 = 0 := by simp [H]
  have h2n_z : (((2 * n).choose n : ℕ) : ℤ) = 2 * (((2 * n - 1).choose (n - 1) : ℕ) : ℤ) := by
    exact_mod_cast h2n_ch
  have hfull :
      (n : ℤ) ^ 2 * (2 * (2 * (n : ℤ) + 1) * sSeq (n + 1) - (n : ℤ) * sSeq n -
        (21 * (n : ℤ) + 8) * (((2 * n - 1).choose (n - 1) : ℕ) : ℤ) ^ 2) = 0 := by
    rw [hs_succ, h2n_z]
    linear_combination -hsum_eq + htel + hHn - hH0
  have hn2 : (n : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfull).resolve_left hn2)

/-- Rewriting `OeisA3161.b n` as a clean integer sum `n^3 * b(n) = ∑_{j=1}^n j^3 * C(2n, n-j)^3`. -/
private lemma b3161_eq_int_sum (n : ℕ) (hn : 1 ≤ n) :
    (OeisA3161.b n : ℤ) =
      ∑ k ∈ Finset.range n,
        ((((2 * n - 1).choose k : ℕ) : ℤ) -
          (if k = 0 then 0 else (((2 * n - 1).choose (k - 1) : ℕ) : ℤ))) ^ 3 := by
  dsimp only [OeisA3161.b, OeisA3161.a]
  have hrange : (2 * n - 1) / 2 + 1 = n := by omega
  rw [hrange, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_lt : k < n := Finset.mem_range.mp hk
  have hnonneg :
      0 ≤ (((2 * n - 1).choose k : ℕ) : ℤ) -
        (if k = 0 then 0 else (((2 * n - 1).choose (k - 1) : ℕ) : ℤ)) := by
    by_cases hk0 : k = 0
    · subst hk0; simp
    · simp only [hk0, ↓reduceIte]
      have h1 : (2 * n).choose k = (2 * n - 1).choose k + (2 * n - 1).choose (k - 1) := by
        have h := Nat.choose_succ_succ (2 * n - 1) (k - 1)
        simp only [Nat.succ_eq_add_one] at h
        have ha : 2 * n - 1 + 1 = 2 * n := by omega
        have hb : k - 1 + 1 = k := by omega
        rw [ha, hb, add_comm] at h; exact h
      have h2 := mul_choose_eq_mul_choose_pred (N := 2 * n) (r := k) (by omega) (by omega)
      have h1z : (((2 * n).choose k : ℕ) : ℤ) =
          (((2 * n - 1).choose k : ℕ) : ℤ) + (((2 * n - 1).choose (k - 1) : ℕ) : ℤ) := by
        exact_mod_cast h1
      have h2z : (k : ℤ) * (((2 * n).choose k : ℕ) : ℤ) =
          2 * (n : ℤ) * (((2 * n - 1).choose (k - 1) : ℕ) : ℤ) := by
        exact_mod_cast h2
      have hprod :
          (n : ℤ) * ((((2 * n - 1).choose k : ℕ) : ℤ) - (((2 * n - 1).choose (k - 1) : ℕ) : ℤ)) =
            ((n : ℤ) - (k : ℤ)) * (((2 * n).choose k : ℕ) : ℤ) := by
        linear_combination -(n : ℤ) * h1z + h2z
      have hrhs : 0 ≤ ((n : ℤ) - (k : ℤ)) * (((2 * n).choose k : ℕ) : ℤ) :=
        mul_nonneg (by omega) (Nat.cast_nonneg _)
      nlinarith
  exact Int.toNat_of_nonneg (pow_nonneg hnonneg 3)

private lemma n_cube_mul_b3161 (n : ℕ) (hn : 1 ≤ n) :
    (n : ℤ) ^ 3 * (OeisA3161.b n : ℤ) =
      ∑ j ∈ Finset.Icc 1 n, (j : ℤ) ^ 3 * (((2 * n).choose (n - j) : ℕ) : ℤ) ^ 3 := by
  rw [b3161_eq_int_sum n hn, Finset.mul_sum]
  have hpoint :
      ∀ k ∈ Finset.range n,
        (n : ℤ) ^ 3 * ((((2 * n - 1).choose k : ℕ) : ℤ) -
            (if k = 0 then 0 else (((2 * n - 1).choose (k - 1) : ℕ) : ℤ))) ^ 3 =
          (((n - k : ℕ) : ℤ) ^ 3) * (((2 * n).choose k : ℕ) : ℤ) ^ 3 := by
    intro k hk
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hdiff :
        (n : ℤ) * ((((2 * n - 1).choose k : ℕ) : ℤ) -
            (if k = 0 then 0 else (((2 * n - 1).choose (k - 1) : ℕ) : ℤ))) =
          ((n - k : ℕ) : ℤ) * (((2 * n).choose k : ℕ) : ℤ) := by
      by_cases hk0 : k = 0
      · subst hk0; simp
      · simp only [hk0, ↓reduceIte]
        have h1 : (2 * n).choose k = (2 * n - 1).choose k + (2 * n - 1).choose (k - 1) := by
          have h := Nat.choose_succ_succ (2 * n - 1) (k - 1)
          simp only [Nat.succ_eq_add_one] at h
          have ha : 2 * n - 1 + 1 = 2 * n := by omega
          have hb : k - 1 + 1 = k := by omega
          rw [ha, hb, add_comm] at h; exact h
        have h2 := mul_choose_eq_mul_choose_pred (N := 2 * n) (r := k) (by omega) (by omega)
        have h1z : (((2 * n).choose k : ℕ) : ℤ) =
            (((2 * n - 1).choose k : ℕ) : ℤ) + (((2 * n - 1).choose (k - 1) : ℕ) : ℤ) := by
          exact_mod_cast h1
        have h2z : (k : ℤ) * (((2 * n).choose k : ℕ) : ℤ) =
            2 * (n : ℤ) * (((2 * n - 1).choose (k - 1) : ℕ) : ℤ) := by
          exact_mod_cast h2
        have hsub : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := Nat.cast_sub (le_of_lt hk_lt)
        rw [hsub]
        linear_combination -(n : ℤ) * h1z + h2z
    calc
      (n : ℤ) ^ 3 * ((((2 * n - 1).choose k : ℕ) : ℤ) -
          (if k = 0 then 0 else (((2 * n - 1).choose (k - 1) : ℕ) : ℤ))) ^ 3
          = ((n : ℤ) * ((((2 * n - 1).choose k : ℕ) : ℤ) -
              (if k = 0 then 0 else (((2 * n - 1).choose (k - 1) : ℕ) : ℤ)))) ^ 3 := by ring
      _ = (((n - k : ℕ) : ℤ) * (((2 * n).choose k : ℕ) : ℤ)) ^ 3 := by rw [hdiff]
      _ = ((n - k : ℕ) : ℤ) ^ 3 * (((2 * n).choose k : ℕ) : ℤ) ^ 3 := by ring
  rw [Finset.sum_congr rfl hpoint]
  refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
  · intro k₁ hk₁ k₂ hk₂ hEq; simp only [Finset.mem_range] at hk₁ hk₂; omega
  · intro j hj; simp only [Finset.mem_Icc] at hj
    refine ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k hk; simp only [Finset.mem_range] at hk
    have : n - (n - k) = k := by omega
    rw [this]

/-- Two-step central binomial ratio: for `m ≥ 1` and `1 ≤ j ≤ m + 1`,
    `(2*m + 1) * (2*m + 2) * (if j ≤ m then C(2*m, m - j) else 0) =
      (m + 1 - j) * (m + 1 + j) * C(2*m + 2, m + 1 - j)`. -/
private lemma choose_two_step (m j : ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ m + 1) :
    (2 * m + 1) * (2 * m + 2) * (if j ≤ m then (2 * m).choose (m - j) else 0) =
      (m + 1 - j) * (m + 1 + j) * (2 * m + 2).choose (m + 1 - j) := by
  by_cases hle : j ≤ m
  · simp only [hle, ↓reduceIte]
    set r := m + 1 - j
    have hr1 : 1 ≤ r := by omega
    have hr_le : r ≤ 2 * m + 1 := by omega
    have hr_sub : r - 1 = m - j := by omega
    have h1 := mul_choose_eq_mul_choose_pred (N := 2 * m + 1) (r := r) hr1 hr_le
    have h1' : r * (2 * m + 1).choose r = (2 * m + 1) * (2 * m).choose (m - j) := by
      simpa [hr_sub] using h1
    have h2 : (2 * m + 2) * (2 * m + 1).choose r = (m + 1 + j) * (2 * m + 2).choose r := by
      have hsym1 : (2 * m + 1).choose r = (2 * m + 1).choose (m + j) := by
        rw [← Nat.choose_symm hr_le]; congr 1; omega
      have hsym2 : (2 * m + 2).choose r = (2 * m + 2).choose (m + 1 + j) := by
        rw [← Nat.choose_symm (by omega : r ≤ 2 * m + 2)]; congr 1; omega
      have h := mul_choose_eq_mul_choose_pred (N := 2 * m + 2) (r := m + 1 + j) (by omega) (by omega)
      have hsub : m + 1 + j - 1 = m + j := by omega
      rw [hsub] at h
      rw [hsym1, hsym2]; exact h.symm
    calc
      (2 * m + 1) * (2 * m + 2) * (2 * m).choose (m - j)
          = (2 * m + 2) * ((2 * m + 1) * (2 * m).choose (m - j)) := by ring
      _ = (2 * m + 2) * (r * (2 * m + 1).choose r) := by rw [← h1']
      _ = r * ((2 * m + 2) * (2 * m + 1).choose r) := by ring
      _ = r * ((m + 1 + j) * (2 * m + 2).choose r) := by rw [h2]
      _ = (m + 1 - j) * (m + 1 + j) * (2 * m + 2).choose (m + 1 - j) := by ring
  · have hjeq : j = m + 1 := by omega
    subst hjeq
    simp

/-- Degree-6 WZ polynomial `Q1(n, j)` for the first-order recurrence of `OeisA3161.b`. -/
private def Q1Poly (n j : ℤ) : ℤ :=
  -(j ^ 6 - 3 * j ^ 5 - 6 * j ^ 4 * n ^ 2 - 3 * j ^ 4 * n + 3 * j ^ 4 +
    12 * j ^ 3 * n ^ 2 + 6 * j ^ 3 * n - j ^ 3 +
    21 * j ^ 2 * n ^ 4 + 24 * j ^ 2 * n ^ 3 - 3 * j ^ 2 * n -
    21 * j * n ^ 4 - 24 * j * n ^ 3 - 6 * j * n ^ 2 +
    7 * n ^ 5 + 15 * n ^ 4 + 10 * n ^ 3 + 2 * n ^ 2)

private lemma Q1Poly_wz_identity (n j : ℤ) :
    Q1Poly n (j + 1) * (n + 1 - j) ^ 3 - Q1Poly n j * (n + 1 + j) ^ 3 =
      2 * j ^ 3 * (8 * n ^ 2 * (n + 1) * (2 * n + 1) ^ 3 - ((n + 1 - j) * (n + 1 + j)) ^ 3) := by
  dsimp only [Q1Poly]
  ring

/-- First-order WZ recurrence for `OeisA3161.b`:
    `(n + 1)^3 * b(n + 1) - n * (n + 1)^2 * b(n) = 4 * (7*n^2 + 8*n + 2) * C(2*n - 1, n - 1)^3`. -/
private lemma b3161_recurrence (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℤ) + 1) ^ 3 * (OeisA3161.b (n + 1) : ℤ) -
        (n : ℤ) * ((n : ℤ) + 1) ^ 2 * (OeisA3161.b n : ℤ) =
      4 * (7 * (n : ℤ) ^ 2 + 8 * (n : ℤ) + 2) * (((2 * n - 1).choose (n - 1) : ℕ) : ℤ) ^ 3 := by
  let F0 : ℕ → ℤ := fun j => if j ≤ n then (((2 * n).choose (n - j) : ℕ) : ℤ) else 0
  let F1 : ℕ → ℤ := fun j => if j ≤ n + 1 then (((2 * n + 2).choose (n + 1 - j) : ℕ) : ℤ) else 0
  let G1 : ℕ → ℤ := fun j => Q1Poly (n : ℤ) (j : ℤ) * ((n : ℤ) + 1 + (j : ℤ)) ^ 3 * (F1 j) ^ 3
  -- Pointwise telescoping identity for all 1 ≤ j ≤ n + 1
  have hstep : ∀ j ∈ Finset.Icc 1 (n + 1),
      G1 (j + 1) - G1 j =
        16 * (n : ℤ) ^ 2 * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) ^ 3 * (j : ℤ) ^ 3 * (F1 j) ^ 3 -
          16 * ((n : ℤ) + 1) ^ 3 * (2 * (n : ℤ) + 1) ^ 3 * (j : ℤ) ^ 3 * (F0 j) ^ 3 := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    have hF1_j : F1 j = (((2 * n + 2).choose (n + 1 - j) : ℕ) : ℤ) := by
      simp [F1, hj.2]
    -- Relation 1: (n + 2 + j) * F1 (j + 1) = (n + 1 - j) * F1 j
    have hshift : ((n : ℤ) + 2 + (j : ℤ)) * F1 (j + 1) = ((n : ℤ) + 1 - (j : ℤ)) * F1 j := by
      by_cases hlast : j = n + 1
      · subst hlast
        have hnot : ¬ n + 1 + 1 ≤ n + 1 := by omega
        simp [F1, hnot]
      · have hj1_le : j + 1 ≤ n + 1 := by omega
        have hF1_jp1 : F1 (j + 1) = (((2 * n + 2).choose (n - j) : ℕ) : ℤ) := by
          simp only [F1, hj1_le, ↓reduceIte]
          congr 2; omega
        rw [hF1_jp1, hF1_j]
        have hnat : (n + 2 + j) * (2 * n + 2).choose (n - j) =
            (n + 1 - j) * (2 * n + 2).choose (n + 1 - j) := by
          have h := Nat.choose_succ_right_eq (2 * n + 2) (n - j)
          have ha : n - j + 1 = n + 1 - j := by omega
          have hb : 2 * n + 2 - (n - j) = n + 2 + j := by omega
          rw [ha, hb] at h
          linarith
        have hsub : ((n + 1 - j : ℕ) : ℤ) = (n : ℤ) + 1 - (j : ℤ) := by
          rw [Nat.cast_sub hj.2]; push_cast; ring
        have hz : ((n : ℤ) + 2 + (j : ℤ)) * (((2 * n + 2).choose (n - j) : ℕ) : ℤ) =
            ((n + 1 - j : ℕ) : ℤ) * (((2 * n + 2).choose (n + 1 - j) : ℕ) : ℤ) := by
          exact_mod_cast hnat
        rwa [hsub] at hz
    -- Relation 2: 2*(n+1)*(2*n+1) * F0 j = (n+1-j)*(n+1+j) * F1 j
    have htwo : 2 * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) * F0 j =
        ((n : ℤ) + 1 - (j : ℤ)) * ((n : ℤ) + 1 + (j : ℤ)) * F1 j := by
      have h := choose_two_step n j hj.1 hj.2
      rw [hF1_j]
      have hsub : ((n + 1 - j : ℕ) : ℤ) = (n : ℤ) + 1 - (j : ℤ) := by
        rw [Nat.cast_sub hj.2]; push_cast; ring
      have hz : ((2 * n + 1 : ℕ) : ℤ) * ((2 * n + 2 : ℕ) : ℤ) *
            (((if j ≤ n then (2 * n).choose (n - j) else 0) : ℕ) : ℤ) =
          ((n + 1 - j : ℕ) : ℤ) * ((n + 1 + j : ℕ) : ℤ) *
            (((2 * n + 2).choose (n + 1 - j) : ℕ) : ℤ) := by exact_mod_cast h
      rw [hsub] at hz
      push_cast at hz
      dsimp only [F0]
      linear_combination hz
    -- Combine with Q1Poly_wz_identity!
    have hG_jp1 : G1 (j + 1) = Q1Poly (n : ℤ) ((j : ℤ) + 1) * ((n : ℤ) + 1 - (j : ℤ)) ^ 3 * (F1 j) ^ 3 := by
      dsimp only [G1]
      push_cast
      have h1 : ((n : ℤ) + 1 + ((j : ℤ) + 1)) * F1 (j + 1) = ((n : ℤ) + 1 - (j : ℤ)) * F1 j := by
        linear_combination hshift
      calc
        Q1Poly (n : ℤ) ((j : ℤ) + 1) * ((n : ℤ) + 1 + ((j : ℤ) + 1)) ^ 3 * F1 (j + 1) ^ 3
            = Q1Poly (n : ℤ) ((j : ℤ) + 1) * (((n : ℤ) + 1 + ((j : ℤ) + 1)) * F1 (j + 1)) ^ 3 := by ring
        _ = Q1Poly (n : ℤ) ((j : ℤ) + 1) * (((n : ℤ) + 1 - (j : ℤ)) * F1 j) ^ 3 := by rw [h1]
        _ = Q1Poly (n : ℤ) ((j : ℤ) + 1) * ((n : ℤ) + 1 - (j : ℤ)) ^ 3 * F1 j ^ 3 := by ring
    have hF0_cube :
        8 * ((n : ℤ) + 1) ^ 3 * (2 * (n : ℤ) + 1) ^ 3 * F0 j ^ 3 =
          (((n : ℤ) + 1 - (j : ℤ)) * ((n : ℤ) + 1 + (j : ℤ))) ^ 3 * F1 j ^ 3 := by
      calc
        8 * ((n : ℤ) + 1) ^ 3 * (2 * (n : ℤ) + 1) ^ 3 * F0 j ^ 3
            = (2 * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) * F0 j) ^ 3 := by ring
        _ = (((n : ℤ) + 1 - (j : ℤ)) * ((n : ℤ) + 1 + (j : ℤ)) * F1 j) ^ 3 := by rw [htwo]
        _ = (((n : ℤ) + 1 - (j : ℤ)) * ((n : ℤ) + 1 + (j : ℤ))) ^ 3 * F1 j ^ 3 := by ring
    rw [hG_jp1]
    dsimp only [G1]
    have hwz := Q1Poly_wz_identity (n : ℤ) (j : ℤ)
    calc
      Q1Poly (n : ℤ) ((j : ℤ) + 1) * ((n : ℤ) + 1 - (j : ℤ)) ^ 3 * F1 j ^ 3 -
          Q1Poly (n : ℤ) (j : ℤ) * ((n : ℤ) + 1 + (j : ℤ)) ^ 3 * F1 j ^ 3
          = (Q1Poly (n : ℤ) ((j : ℤ) + 1) * ((n : ℤ) + 1 - (j : ℤ)) ^ 3 -
              Q1Poly (n : ℤ) (j : ℤ) * ((n : ℤ) + 1 + (j : ℤ)) ^ 3) * F1 j ^ 3 := by ring
      _ = 2 * (j : ℤ) ^ 3 * (8 * (n : ℤ) ^ 2 * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) ^ 3 -
            (((n : ℤ) + 1 - (j : ℤ)) * ((n : ℤ) + 1 + (j : ℤ))) ^ 3) * F1 j ^ 3 := by rw [hwz]
      _ = 16 * (n : ℤ) ^ 2 * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) ^ 3 * (j : ℤ) ^ 3 * F1 j ^ 3 -
            2 * (j : ℤ) ^ 3 *
              ((((n : ℤ) + 1 - (j : ℤ)) * ((n : ℤ) + 1 + (j : ℤ))) ^ 3 * F1 j ^ 3) := by ring
      _ = 16 * (n : ℤ) ^ 2 * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) ^ 3 * (j : ℤ) ^ 3 * F1 j ^ 3 -
            2 * (j : ℤ) ^ 3 * (8 * ((n : ℤ) + 1) ^ 3 * (2 * (n : ℤ) + 1) ^ 3 * F0 j ^ 3) := by
          rw [← hF0_cube]
      _ = 16 * (n : ℤ) ^ 2 * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) ^ 3 * (j : ℤ) ^ 3 * F1 j ^ 3 -
            16 * ((n : ℤ) + 1) ^ 3 * (2 * (n : ℤ) + 1) ^ 3 * (j : ℤ) ^ 3 * F0 j ^ 3 := by ring
  -- Sum over j ∈ Icc 1 (n + 1): LHS telescopes to G1 (n + 2) - G1 1 = -G1 1!
  have htel : ∑ j ∈ Finset.Icc 1 (n + 1), (G1 (j + 1) - G1 j) = G1 (n + 2) - G1 1 := by
    have hbij :
        ∑ j ∈ Finset.Icc 1 (n + 1), (G1 (j + 1) - G1 j) =
          ∑ k ∈ Finset.range (n + 1), (G1 (k + 1 + 1) - G1 (k + 1)) := by
      refine (Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_).symm
      · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ _ k₂ _ hEq; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hbij, Finset.sum_range_sub (fun k => G1 (k + 1)) (n + 1)]
  have hG_top : G1 (n + 2) = 0 := by
    have hnot : ¬ n + 2 ≤ n + 1 := by omega
    simp [G1, F1, hnot]
  have hQ1_one : Q1Poly (n : ℤ) 1 = -(n : ℤ) ^ 2 * ((n : ℤ) + 1) * (7 * (n : ℤ) ^ 2 + 8 * (n : ℤ) + 2) := by
    dsimp only [Q1Poly]; ring
  -- Relate (n + 2) * C(2*n + 2, n) = 4 * (2*n + 1) * C(2*n - 1, n - 1)!
  have hch_one : (n + 2) * (2 * n + 2).choose n = 4 * (2 * n + 1) * (2 * n - 1).choose (n - 1) := by
    have h1 := choose_two_step n 1 le_rfl (by omega)
    simp only [hn, ↓reduceIte] at h1
    have h2' : (n + 1) * (2 * n).choose (n - 1) = 2 * n * (2 * n - 1).choose (n - 1) := by
      have hsym : (2 * n).choose (n - 1) = (2 * n).choose (n + 1) := by
        rw [← Nat.choose_symm (by omega : n - 1 ≤ 2 * n)]; congr 1; omega
      have h3 := mul_choose_eq_mul_choose_pred (N := 2 * n) (r := n + 1) (by omega) (by omega)
      have h4 : (2 * n - 1).choose n = (2 * n - 1).choose (n - 1) := by
        rw [← Nat.choose_symm (by omega : n ≤ 2 * n - 1)]; congr 1; omega
      have hsub : n + 1 - 1 = n := by omega
      rw [hsub, h4] at h3
      rw [hsym]; exact h3
    apply Nat.eq_of_mul_eq_mul_left (show 0 < n by omega)
    calc
      n * ((n + 2) * (2 * n + 2).choose n)
          = n * (n + 2) * (2 * n + 2).choose n := by ring
      _ = (2 * n + 1) * (2 * n + 2) * (2 * n).choose (n - 1) := by simpa using h1.symm
      _ = 2 * (2 * n + 1) * ((n + 1) * (2 * n).choose (n - 1)) := by ring
      _ = 2 * (2 * n + 1) * (2 * n * (2 * n - 1).choose (n - 1)) := by rw [h2']
      _ = n * (4 * (2 * n + 1) * (2 * n - 1).choose (n - 1)) := by ring
  have hG_one :
      -G1 1 = 64 * (n : ℤ) ^ 2 * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) ^ 3 *
        (7 * (n : ℤ) ^ 2 + 8 * (n : ℤ) + 2) * (((2 * n - 1).choose (n - 1) : ℕ) : ℤ) ^ 3 := by
    dsimp only [G1]
    have hF1_1 : F1 1 = (((2 * n + 2).choose n : ℕ) : ℤ) := by
      simp [F1]
    rw [hF1_1]
    have hch_z : ((n : ℤ) + 2) * (((2 * n + 2).choose n : ℕ) : ℤ) =
        4 * (2 * (n : ℤ) + 1) * (((2 * n - 1).choose (n - 1) : ℕ) : ℤ) := by exact_mod_cast hch_one
    push_cast
    rw [hQ1_one]
    calc
      -(-(n : ℤ) ^ 2 * ((n : ℤ) + 1) * (7 * (n : ℤ) ^ 2 + 8 * (n : ℤ) + 2) *
          ((n : ℤ) + 1 + 1) ^ 3 * (((2 * n + 2).choose n : ℕ) : ℤ) ^ 3)
          = (n : ℤ) ^ 2 * ((n : ℤ) + 1) * (7 * (n : ℤ) ^ 2 + 8 * (n : ℤ) + 2) *
              (((n : ℤ) + 2) * (((2 * n + 2).choose n : ℕ) : ℤ)) ^ 3 := by ring
      _ = (n : ℤ) ^ 2 * ((n : ℤ) + 1) * (7 * (n : ℤ) ^ 2 + 8 * (n : ℤ) + 2) *
            (4 * (2 * (n : ℤ) + 1) * (((2 * n - 1).choose (n - 1) : ℕ) : ℤ)) ^ 3 := by rw [hch_z]
      _ = _ := by ring
  -- Evaluate the two RHS sums in terms of b(n+1) and b(n)!
  have hsum1 :
      ∑ j ∈ Finset.Icc 1 (n + 1), (j : ℤ) ^ 3 * F1 j ^ 3 =
        ((n : ℤ) + 1) ^ 3 * (OeisA3161.b (n + 1) : ℤ) := by
    have h := n_cube_mul_b3161 (n + 1) (by omega)
    push_cast at h
    rw [h]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ n + 1 := (Finset.mem_Icc.mp hj).2
    simp only [F1, hj_le, ↓reduceIte]
    have h2n : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [h2n]
  have hsum0 :
      ∑ j ∈ Finset.Icc 1 (n + 1), (j : ℤ) ^ 3 * F0 j ^ 3 =
        (n : ℤ) ^ 3 * (OeisA3161.b n : ℤ) := by
    have hset : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hset, Finset.sum_insert hnot]
    have hlast : F0 (n + 1) = 0 := by simp [F0]
    rw [hlast]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
    rw [n_cube_mul_b3161 n hn]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ n := (Finset.mem_Icc.mp hj).2
    simp [F0, hj_le]
  have htot :
      -G1 1 =
        16 * (n : ℤ) ^ 2 * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) ^ 3 *
          (((n : ℤ) + 1) ^ 3 * (OeisA3161.b (n + 1) : ℤ) -
            (n : ℤ) * ((n : ℤ) + 1) ^ 2 * (OeisA3161.b n : ℤ)) := by
    have h1 : G1 (n + 2) - G1 1 = -G1 1 := by rw [hG_top, zero_sub]
    rw [← h1, ← htel, Finset.sum_congr rfl hstep, Finset.sum_sub_distrib]
    have ha :
        ∑ j ∈ Finset.Icc 1 (n + 1),
            16 * (n : ℤ) ^ 2 * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) ^ 3 * (j : ℤ) ^ 3 * F1 j ^ 3 =
          16 * (n : ℤ) ^ 2 * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) ^ 3 *
            ∑ j ∈ Finset.Icc 1 (n + 1), (j : ℤ) ^ 3 * F1 j ^ 3 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    have hb :
        ∑ j ∈ Finset.Icc 1 (n + 1),
            16 * ((n : ℤ) + 1) ^ 3 * (2 * (n : ℤ) + 1) ^ 3 * (j : ℤ) ^ 3 * F0 j ^ 3 =
          16 * ((n : ℤ) + 1) ^ 3 * (2 * (n : ℤ) + 1) ^ 3 *
            ∑ j ∈ Finset.Icc 1 (n + 1), (j : ℤ) ^ 3 * F0 j ^ 3 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [ha, hb, hsum1, hsum0]
    ring
  have hfac :
      (16 * (n : ℤ) ^ 2 * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) ^ 3) *
        ((((n : ℤ) + 1) ^ 3 * (OeisA3161.b (n + 1) : ℤ) -
            (n : ℤ) * ((n : ℤ) + 1) ^ 2 * (OeisA3161.b n : ℤ)) -
          4 * (7 * (n : ℤ) ^ 2 + 8 * (n : ℤ) + 2) * (((2 * n - 1).choose (n - 1) : ℕ) : ℤ) ^ 3) = 0 := by
    linear_combination -htot + hG_one
  have hpos : 0 < 16 * (n : ℤ) ^ 2 * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) ^ 3 := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (ne_of_gt hpos))

/-- Master Identity (Pillar 1): for all `n ≥ 1`,
    `2 * (OeisA3161.b n : ℤ) = C(2*n - 1, n - 1) * (3 * sSeq n - C(2*n - 1, n - 1)^2)`. -/
private lemma two_mul_b3161_eq_sSeq (n : ℕ) (hn : 1 ≤ n) :
    2 * (OeisA3161.b n : ℤ) =
      (((2 * n - 1).choose (n - 1) : ℕ) : ℤ) *
        (3 * sSeq n - (((2 * n - 1).choose (n - 1) : ℕ) : ℤ) ^ 2) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [OeisA3161.b, OeisA3161.a, sSeq]
  | succ n hn ih =>
    -- Central binomial ratio: (n + 1) * M(n + 1) = 2 * (2*n + 1) * M(n)
    have hM_ratio : (n + 1) * (2 * (n + 1) - 1).choose n = 2 * (2 * n + 1) * (2 * n - 1).choose (n - 1) := by
      have h1 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
      rw [h1]
      have h2 := mul_choose_eq_mul_choose_pred (N := 2 * n + 1) (r := n + 1) (by omega) (by omega)
      have hsym : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := by
        rw [← Nat.choose_symm (by omega : n + 1 ≤ 2 * n + 1)]; congr 1; omega
      have h2n : (2 * n).choose n = 2 * (2 * n - 1).choose (n - 1) := by
        have h := Nat.choose_succ_succ (2 * n - 1) (n - 1)
        simp only [Nat.succ_eq_add_one] at h
        have ha : 2 * n - 1 + 1 = 2 * n := by omega
        have hb : n - 1 + 1 = n := by omega
        rw [ha, hb] at h
        have hs : (2 * n - 1).choose n = (2 * n - 1).choose (n - 1) := by
          rw [← Nat.choose_symm (by omega : n ≤ 2 * n - 1)]; congr 1; omega
        rw [h, hs]; ring
      have hsub1 : 2 * n + 1 - 1 = 2 * n := by omega
      have hsub2 : n + 1 - 1 = n := by omega
      rw [hsym, hsub1, hsub2, h2n] at h2
      linarith
    set M0 : ℤ := (((2 * n - 1).choose (n - 1) : ℕ) : ℤ)
    set M1 : ℤ := (((2 * (n + 1) - 1).choose n : ℕ) : ℤ)
    have hM_z : ((n : ℤ) + 1) * M1 = 2 * (2 * (n : ℤ) + 1) * M0 := by
      dsimp only [M0, M1]
      exact_mod_cast hM_ratio
    have hs_rec := sSeq_recurrence n hn
    have hb_rec := b3161_recurrence n hn
    have hR_rec :
        ((n : ℤ) + 1) ^ 3 * (M1 * (3 * sSeq (n + 1) - M1 ^ 2)) -
          (n : ℤ) * ((n : ℤ) + 1) ^ 2 * (M0 * (3 * sSeq n - M0 ^ 2)) =
        8 * (7 * (n : ℤ) ^ 2 + 8 * (n : ℤ) + 2) * M0 ^ 3 := by
      have hM1_cube : ((n : ℤ) + 1) ^ 3 * M1 ^ 3 = 8 * (2 * (n : ℤ) + 1) ^ 3 * M0 ^ 3 := by
        calc
          ((n : ℤ) + 1) ^ 3 * M1 ^ 3 = (((n : ℤ) + 1) * M1) ^ 3 := by ring
          _ = (2 * (2 * (n : ℤ) + 1) * M0) ^ 3 := by rw [hM_z]
          _ = 8 * (2 * (n : ℤ) + 1) ^ 3 * M0 ^ 3 := by ring
      calc
        ((n : ℤ) + 1) ^ 3 * (M1 * (3 * sSeq (n + 1) - M1 ^ 2)) -
            (n : ℤ) * ((n : ℤ) + 1) ^ 2 * (M0 * (3 * sSeq n - M0 ^ 2))
            = 3 * ((n : ℤ) + 1) ^ 2 * ((((n : ℤ) + 1) * M1) * sSeq (n + 1) - (n : ℤ) * M0 * sSeq n) -
                (((n : ℤ) + 1) ^ 3 * M1 ^ 3) + (n : ℤ) * ((n : ℤ) + 1) ^ 2 * M0 ^ 3 := by ring
        _ = 3 * ((n : ℤ) + 1) ^ 2 * ((2 * (2 * (n : ℤ) + 1) * M0) * sSeq (n + 1) - (n : ℤ) * M0 * sSeq n) -
              (8 * (2 * (n : ℤ) + 1) ^ 3 * M0 ^ 3) + (n : ℤ) * ((n : ℤ) + 1) ^ 2 * M0 ^ 3 := by
            rw [hM_z, hM1_cube]
        _ = 3 * ((n : ℤ) + 1) ^ 2 * M0 * (2 * (2 * (n : ℤ) + 1) * sSeq (n + 1) - (n : ℤ) * sSeq n) -
              8 * (2 * (n : ℤ) + 1) ^ 3 * M0 ^ 3 + (n : ℤ) * ((n : ℤ) + 1) ^ 2 * M0 ^ 3 := by ring
        _ = 3 * ((n : ℤ) + 1) ^ 2 * M0 * ((21 * (n : ℤ) + 8) * M0 ^ 2) -
              8 * (2 * (n : ℤ) + 1) ^ 3 * M0 ^ 3 + (n : ℤ) * ((n : ℤ) + 1) ^ 2 * M0 ^ 3 := by
            rw [hs_rec]
        _ = 8 * (7 * (n : ℤ) ^ 2 + 8 * (n : ℤ) + 2) * M0 ^ 3 := by ring
    have hdiff :
        ((n : ℤ) + 1) ^ 3 * (2 * (OeisA3161.b (n + 1) : ℤ) - M1 * (3 * sSeq (n + 1) - M1 ^ 2)) = 0 := by
      linear_combination 2 * hb_rec - hR_rec + (n : ℤ) * ((n : ℤ) + 1) ^ 2 * ih
    have hpos : (0 : ℤ) < ((n : ℤ) + 1) ^ 3 := by positivity
    have hsub := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (ne_of_gt hpos))
    simpa [M1] using hsub

/-- Exact integer factorization of `OeisA3161.b n` and rational-integer identity for `OeisA3162.b n`. -/
private lemma b3161_eq_central_mul_cSeq (n : ℕ) (hn : 1 ≤ n) :
    (OeisA3161.b n : ℤ) = (((2 * n - 1).choose (n - 1) : ℕ) : ℤ) * cSeq n := by
  have h1 := two_mul_b3161_eq_sSeq n hn
  have h2 := two_mul_cSeq n hn
  rw [← h2] at h1
  linarith

private lemma b3162_eq_intCast_cSeq (n : ℕ) (hn : 1 ≤ n) :
    OeisA3162.b n = (cSeq n : ℚ) := by
  dsimp only [OeisA3162.b, OeisA3162.a]
  have hrange : (2 * n - 1) / 2 + 1 = n := by omega
  have hhalf : (2 * n - 1) / 2 = n - 1 := by omega
  rw [hrange, hhalf]
  have hnum :
      (∑ k ∈ Finset.range n,
          (((2 * n - 1).choose k : ℚ) -
            (if k = 0 then 0 else ((2 * n - 1).choose (k - 1) : ℚ))) ^ 3) =
        ((OeisA3161.b n : ℤ) : ℚ) := by
    rw [b3161_eq_int_sum n hn]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk0 : k = 0 <;> simp [hk0]
  rw [hnum, b3161_eq_central_mul_cSeq n hn]
  push_cast
  have hM_pos : 0 < (2 * n - 1).choose (n - 1) := Nat.choose_pos (by omega)
  have hM_ne : (((2 * n - 1).choose (n - 1) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hM_pos)
  exact mul_div_cancel_left₀ (cSeq n : ℚ) hM_ne

/-! ## Section 7: Pillar 4 — Closure of Both Supercongruence Conjectures -/

private lemma cSeq_supercongruence {n k p : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hp : p.Prime) (hp5 : 5 ≤ p) :
    cSeq (n * p ^ k) ≡ cSeq (n * p ^ (k - 1)) [ZMOD (p : ℤ) ^ (3 * k)] := by
  have h1 : 1 ≤ n * p ^ k := Nat.mul_pos hn (pow_pos hp.pos k)
  have h2 : 1 ≤ n * p ^ (k - 1) := Nat.mul_pos hn (pow_pos hp.pos (k - 1))
  have hc1 := two_mul_cSeq (n * p ^ k) h1
  have hc2 := two_mul_cSeq (n * p ^ (k - 1)) h2
  have hs := sSeq_supercongruence hn hk hp hp5
  have hM := central_choose_supercongruence hn hk hp hp5
  have h2c : 2 * cSeq (n * p ^ k) ≡ 2 * cSeq (n * p ^ (k - 1)) [ZMOD (p : ℤ) ^ (3 * k)] := by
    rw [hc1, hc2]
    exact (hs.mul_left 3).sub (hM.pow 2)
  have hdvd : ((p : ℤ) ^ (3 * k)) ∣ 2 * (cSeq (n * p ^ (k - 1)) - cSeq (n * p ^ k)) := by
    have h := Int.modEq_iff_dvd.mp h2c
    simpa [mul_sub] using h
  have hcop : IsCoprime ((p : ℤ) ^ (3 * k)) (2 : ℤ) := by
    have hc : Nat.Coprime (p ^ (3 * k)) 2 := (coprime_two_pow hp hp5).symm
    simpa [Nat.cast_pow] using (Nat.isCoprime_iff_coprime.mpr hc)
  exact Int.modEq_iff_dvd.mpr (hcop.dvd_of_dvd_mul_left hdvd)

end OeisA3161Proof

/-! ## Public Verbatim Theorems Matching `google-deepmind/formal-conjectures` -/

namespace OeisA3161

/--
"Conjecture: Let $b(n) = a(2n-1)$. Then the supercongruence
$b(np^k) \equiv b(np^{k-1}) \pmod{p^{3k}}$ holds for positive integers $n$ and $k$
and all primes $p \ge 5$."
- Peter Bala, Mar 20 2023.

Prior Lean 4 formalization by Wentao Li (`VictorLiwentao/lean-oeis-proofs`, 2026);
independent unified pure-integer dual-kernel formalization below. -/
theorem conjecture (n k p : ℕ) (hn : 0 < n) (hk : 0 < k) (hp : p.Prime) (hp_ge : 5 ≤ p) :
    (b (n * p ^ k) : ℤ) ≡ (b (n * p ^ (k - 1)) : ℤ) [ZMOD (p : ℤ) ^ (3 * k)] := by
  have h1 : 1 ≤ n * p ^ k := Nat.mul_pos hn (pow_pos hp.pos k)
  have h2 : 1 ≤ n * p ^ (k - 1) := Nat.mul_pos hn (pow_pos hp.pos (k - 1))
  rw [OeisA3161Proof.b3161_eq_central_mul_cSeq (n * p ^ k) h1,
    OeisA3161Proof.b3161_eq_central_mul_cSeq (n * p ^ (k - 1)) h2]
  exact (OeisA3161Proof.central_choose_supercongruence hn hk hp hp_ge).mul
    (OeisA3161Proof.cSeq_supercongruence hn hk hp hp_ge)

end OeisA3161

namespace OeisA3162

/--
"Conjecture: Let $b(n) = a(2n-1)$. Then the supercongruence
$b(np^k) \equiv b(np^{k-1}) \pmod{p^{3k}}$ holds for positive integers $n$ and $k$
and all primes $p \ge 5$."
- Peter Bala, Mar 26 2023.

Prior Lean 4 formalization by Wentao Li (`VictorLiwentao/lean-oeis-proofs`, 2026);
independent unified pure-integer dual-kernel formalization below.
-/
theorem conjecture (n k p : ℕ) (hn : 0 < n) (hk : 0 < k) (hp : p.Prime) (hp_ge : 5 ≤ p) :
    (b (n * p ^ k)).num ≡ (b (n * p ^ (k - 1))).num [ZMOD (p : ℤ) ^ (3 * k)] := by
  have h1 : 1 ≤ n * p ^ k := Nat.mul_pos hn (pow_pos hp.pos k)
  have h2 : 1 ≤ n * p ^ (k - 1) := Nat.mul_pos hn (pow_pos hp.pos (k - 1))
  rw [OeisA3161Proof.b3162_eq_intCast_cSeq (n * p ^ k) h1,
    OeisA3161Proof.b3162_eq_intCast_cSeq (n * p ^ (k - 1)) h2,
    Rat.num_intCast, Rat.num_intCast]
  exact OeisA3161Proof.cSeq_supercongruence hn hk hp hp_ge

end OeisA3162
