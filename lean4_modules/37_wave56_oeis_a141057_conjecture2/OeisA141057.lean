import Mathlib

/-!
# OEIS A141057 — Conjecture 2 (Peter Bala, 2022)

Complete pure-kernel Lean 4.33.1 proof of Peter Bala's signed-integer supercongruence
conjecture for OEIS A141057 (`FormalConjectures/OEIS/141057.lean`, `conjecture2`):

For every prime `p ≥ 5`, every `k ≥ 1`, and every nonzero integer `n : ℤ`,
  `aInt (n * p ^ k) ≡ aInt (n * p ^ (k - 1)) [ZMOD p ^ (3 * k)]`.

Honest prior-art attribution (`MATH-INV-01`):
- The positive-integer restriction (`conjecture1`, `n ≥ 1`) was proved and formalized by
  Tom Adamczewski / Epoch Research (`arXiv:2608.11941`; `formal-conjectures` PR #5594).
- Prior Lean 4 formalizations of the signed-integer extension (`conjecture2`, all `n ∈ ℤ \ {0}`)
  were publicly posted by Jack Burrus (`jackburrus/breakthroughs`, Sept 2026) and by
  Jensen Kohlmeyer and Liam Kruer (verified and submitted by Wentao Li,
  `JENW1N/complete-math-solutions`, merged in `formal-conjectures` PR #7240 on 2026-10-12,
  marking `conjecture2` `@[category research solved]` upstream).
- Our verified contribution here is an independent, unified, self-contained pure-integer
  term-by-term proof (zero compiler-option overrides, zero warnings) via the Jacobsthal–Kazandzidis
  supercongruence on unit-residue products `Q_s(q M)` in `ZMod (q^3)` settling both `n > 0`
  and `n < 0` simultaneously, certified by dual independent kernels (Lean `4.33.1` C++ kernel
  and zero-shared-code Rust `nanoda_bin v0.4.33`).
-/

namespace OeisA141057

open Finset

/-- Number of Abelian cubes of length `3n` over an alphabet of size 3 (verbatim upstream). -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k ^ 3) * ∑ j ∈ Finset.range (k + 1), (k.choose j ^ 3)

/-- Extension of `a` to all integers `n : ℤ` (verbatim upstream `OEIS/141057.lean`). -/
def aInt (n : ℤ) : ℤ :=
  if 0 ≤ n then
    let nNat := n.toNat
    (∑ k ∈ Finset.range (nNat + 1), (nNat.choose k ^ 3) * ∑ j ∈ Finset.range (k + 1), (k.choose j ^ 3) : ℕ)
  else
    let nNat := (-n).toNat
    ∑ k ∈ Finset.range (nNat + 1), ((-1 : ℤ) ^ k * (nNat + k - 1).choose k : ℤ) ^ 3 *
      ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℤ) ^ 3)

section ElementarySupercongruence

/-! ### Part 1: Elementary symmetric expansion modulo `x^3 = 0` -/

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

/-! ### Part 2: Unit-residue power sums modulo `q = p^(s+1)` and `q^2` -/

private def unitFinset (p q : ℕ) : Finset ℕ :=
  (Finset.range q).filter (fun t => ¬ p ∣ t)

private lemma mem_unitFinset_iff {p q t : ℕ} :
    t ∈ unitFinset p q ↔ t < q ∧ ¬ p ∣ t := by
  simp [unitFinset]

private lemma coprime_of_mem_unitFinset {p s t : ℕ} (hp : p.Prime)
    (ht : t ∈ unitFinset p (p ^ (s + 1))) : Nat.Coprime t (p ^ (s + 1)) := by
  rw [mem_unitFinset_iff] at ht
  exact ((hp.coprime_iff_not_dvd.mpr ht.2).symm).pow_right (s + 1)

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
  exact ((hp.coprime_iff_not_dvd.mpr h2).symm).pow_right k

private lemma coprime_three_pow {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    Nat.Coprime 3 (p ^ k) := by
  have h3 : ¬ p ∣ 3 := fun h => by
    have := Nat.le_of_dvd (by decide) h
    omega
  exact ((hp.coprime_iff_not_dvd.mpr h3).symm).pow_right k

private lemma zmod_mul_cancel_coprime {m a : ℕ} {x : ZMod m}
    (hcop : Nat.Coprime a m) (h : (a : ZMod m) * x = 0) : x = 0 := by
  have hu := isUnit_zmod_of_coprime hcop
  have := congrArg (fun y => (a : ZMod m)⁻¹ * y) h
  simpa [← mul_assoc, ZMod.inv_mul_of_unit _ hu] using this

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
  -- Bijection t ↦ (2 * t) % q on unitFinset p q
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
      have hteq : (t₁ : ZMod q) = (t₂ : ZMod q) := sub_eq_zero.mp (zmod_mul_cancel_coprime h2cop hsub)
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
    · intro t _
      rfl
  -- Now relate each term in RHS to (2⁻¹)^2 * (t⁻¹)^2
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

/-- `q ∣` lifting helper: if `z : ZMod (q^2)` maps to `0` in `ZMod q`, then `(q : ZMod (q^2)) * z = 0`. -/
private lemma q_mul_eq_zero_of_castHom_eq_zero {q : ℕ} (hq : 0 < q) (z : ZMod (q ^ 2))
    (hz : ZMod.castHom (dvd_pow_self q (by decide : 2 ≠ 0)) (ZMod q) z = 0) :
    (q : ZMod (q ^ 2)) * z = 0 := by
  have : NeZero (q ^ 2) := ⟨(pow_pos hq 2).ne'⟩
  have : NeZero q := ⟨hq.ne'⟩
  have hval : (z.val : ZMod q) = 0 := by
    have h1 : ((z.val : ℕ) : ZMod (q ^ 2)) = z := ZMod.natCast_zmod_val z
    have h2 := congrArg (ZMod.castHom (dvd_pow_self q (by decide : 2 ≠ 0)) (ZMod q)) h1
    rw [map_natCast, hz] at h2
    exact h2
  have hdvd : q ∣ z.val := (ZMod.natCast_eq_zero_iff z.val q).mp hval
  rcases hdvd with ⟨c, hc⟩
  have hcast : z = ((q * c : ℕ) : ZMod (q ^ 2)) := by
    rw [← hc, ZMod.natCast_zmod_val]
  rw [hcast]
  have hq2 : ((q ^ 2 : ℕ) : ZMod (q ^ 2)) = 0 := ZMod.natCast_self (q ^ 2)
  push_cast
  calc
    (q : ZMod (q ^ 2)) * ((q : ZMod (q ^ 2)) * (c : ZMod (q ^ 2)))
        = ((q ^ 2 : ℕ) : ZMod (q ^ 2)) * (c : ZMod (q ^ 2)) := by push_cast; ring
    _ = 0 * (c : ZMod (q ^ 2)) := by rw [hq2]
    _ = 0 := zero_mul _

/-- `q^2 ∣` lifting helper: if `z : ZMod (q^3)` maps to `0` in `ZMod q`, then `(q : ZMod (q^3))^2 * z = 0`. -/
private lemma q_sq_mul_eq_zero_of_castHom_eq_zero {q : ℕ} (hq : 0 < q) (z : ZMod (q ^ 3))
    (hz : ZMod.castHom (dvd_pow_self q (by decide : 3 ≠ 0)) (ZMod q) z = 0) :
    (q : ZMod (q ^ 3)) ^ 2 * z = 0 := by
  have : NeZero (q ^ 3) := ⟨(pow_pos hq 3).ne'⟩
  have : NeZero q := ⟨hq.ne'⟩
  have hval : (z.val : ZMod q) = 0 := by
    have h1 : ((z.val : ℕ) : ZMod (q ^ 3)) = z := ZMod.natCast_zmod_val z
    have h2 := congrArg (ZMod.castHom (dvd_pow_self q (by decide : 3 ≠ 0)) (ZMod q)) h1
    rw [map_natCast, hz] at h2
    exact h2
  have hdvd : q ∣ z.val := (ZMod.natCast_eq_zero_iff z.val q).mp hval
  rcases hdvd with ⟨c, hc⟩
  have hcast : z = ((q * c : ℕ) : ZMod (q ^ 3)) := by
    rw [← hc, ZMod.natCast_zmod_val]
  rw [hcast]
  have hq3 : ((q ^ 3 : ℕ) : ZMod (q ^ 3)) = 0 := ZMod.natCast_self (q ^ 3)
  push_cast
  calc
    (q : ZMod (q ^ 3)) ^ 2 * ((q : ZMod (q ^ 3)) * (c : ZMod (q ^ 3)))
        = ((q ^ 3 : ℕ) : ZMod (q ^ 3)) * (c : ZMod (q ^ 3)) := by push_cast; ring
    _ = 0 * (c : ZMod (q ^ 3)) := by rw [hq3]
    _ = 0 := zero_mul _

/-- `q ∣` lifting helper to `ZMod (q^3)`: if `z : ZMod (q^3)` maps to `0` in `ZMod (q^2)`, then `(q : ZMod (q^3)) * z = 0`. -/
private lemma q_mul_eq_zero_of_castHom_sq_eq_zero {q : ℕ} (hq : 0 < q) (z : ZMod (q ^ 3))
    (hz : ZMod.castHom (pow_dvd_pow q (by decide : 2 ≤ 3)) (ZMod (q ^ 2)) z = 0) :
    (q : ZMod (q ^ 3)) * z = 0 := by
  have : NeZero (q ^ 3) := ⟨(pow_pos hq 3).ne'⟩
  have : NeZero (q ^ 2) := ⟨(pow_pos hq 2).ne'⟩
  have hval : (z.val : ZMod (q ^ 2)) = 0 := by
    have h1 : ((z.val : ℕ) : ZMod (q ^ 3)) = z := ZMod.natCast_zmod_val z
    have h2 := congrArg (ZMod.castHom (pow_dvd_pow q (by decide : 2 ≤ 3)) (ZMod (q ^ 2))) h1
    rw [map_natCast, hz] at h2
    exact h2
  have hdvd : q ^ 2 ∣ z.val := (ZMod.natCast_eq_zero_iff z.val (q ^ 2)).mp hval
  rcases hdvd with ⟨c, hc⟩
  have hcast : z = ((q ^ 2 * c : ℕ) : ZMod (q ^ 3)) := by
    rw [← hc, ZMod.natCast_zmod_val]
  rw [hcast]
  have hq3 : ((q ^ 3 : ℕ) : ZMod (q ^ 3)) = 0 := ZMod.natCast_self (q ^ 3)
  push_cast
  calc
    (q : ZMod (q ^ 3)) * ((q : ZMod (q ^ 3)) ^ 2 * (c : ZMod (q ^ 3)))
        = ((q ^ 3 : ℕ) : ZMod (q ^ 3)) * (c : ZMod (q ^ 3)) := by push_cast; ring
    _ = 0 * (c : ZMod (q ^ 3)) := by rw [hq3]
    _ = 0 := zero_mul _

/-- Helper: `castHom` commutes with inverse of units in `ZMod`. -/
private lemma castHom_inv_of_coprime {m n t : ℕ} (hmn : n ∣ m) (hcop : Nat.Coprime t m) :
    ZMod.castHom hmn (ZMod n) ((t : ZMod m)⁻¹) = (t : ZMod n)⁻¹ := by
  have hcop_n : Nat.Coprime t n := hcop.coprime_dvd_right hmn
  have hm := cast_zmod_mul_inv hcop
  have hmap := congrArg (ZMod.castHom hmn (ZMod n)) hm
  simp only [map_mul, map_natCast, map_one] at hmap
  have hmul := congrArg (fun z => (t : ZMod n)⁻¹ * z) hmap
  have hun : IsUnit (t : ZMod n) := isUnit_zmod_of_coprime hcop_n
  simpa [← mul_assoc, ZMod.inv_mul_of_unit _ hun] using hmul

/-- Generalized Wolstenholme sum: `∑_{t ∈ U} t⁻¹ = 0` in `ZMod (q^2)` for `q = p^(s+1)`, `p ≥ 5`. -/
private lemma sum_inv_eq_zero_mod_sq {p s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∑ t ∈ unitFinset p (p ^ (s + 1)), (t : ZMod ((p ^ (s + 1)) ^ 2))⁻¹ = 0 := by
  set q := p ^ (s + 1) with hq_def
  have hq_pos : 0 < q := pow_pos hp.pos _
  have hp_dvd_q : p ∣ q := dvd_pow_self p (Nat.succ_ne_zero s)
  have hq2_zero : ((q : ZMod (q ^ 2)) ^ 2) = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self (q ^ 2)
  -- Pairing involution t ↦ q - t on unitFinset p q
  have hpair :
      ∑ t ∈ unitFinset p q, (t : ZMod (q ^ 2))⁻¹ =
        ∑ t ∈ unitFinset p q, ((q - t : ℕ) : ZMod (q ^ 2))⁻¹ := by
    refine Finset.sum_bij (fun t _ => q - t) ?_ ?_ ?_ ?_
    · intro t ht
      rw [mem_unitFinset_iff] at ht ⊢
      have ht_pos : 0 < t := Nat.pos_of_ne_zero (fun h0 => ht.2 (by rw [h0]; exact dvd_zero p))
      refine ⟨by omega, ?_⟩
      intro hdiv
      have hadd : q - t + t = q := Nat.sub_add_cancel (le_of_lt ht.1)
      have hpt : p ∣ t := (Nat.dvd_add_right hdiv).mp (by rwa [hadd])
      exact ht.2 hpt
    · intro t₁ ht₁ t₂ ht₂ hEq
      rw [mem_unitFinset_iff] at ht₁ ht₂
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
    · intro t ht
      have hlt : t < q := (mem_unitFinset_iff.mp ht).1
      rw [Nat.sub_sub_self (le_of_lt hlt)]
  -- Compute 2 * ∑ t⁻¹ = - q * ∑ t⁻² in ZMod (q^2)
  have h2sum :
      (2 : ZMod (q ^ 2)) * ∑ t ∈ unitFinset p q, (t : ZMod (q ^ 2))⁻¹ =
        -(q : ZMod (q ^ 2)) * ∑ t ∈ unitFinset p q, ((t : ZMod (q ^ 2))⁻¹) ^ 2 := by
    have hstep :
        (2 : ZMod (q ^ 2)) * ∑ t ∈ unitFinset p q, (t : ZMod (q ^ 2))⁻¹ =
          ∑ t ∈ unitFinset p q, ((t : ZMod (q ^ 2))⁻¹ + ((q - t : ℕ) : ZMod (q ^ 2))⁻¹) := by
      rw [two_mul, Finset.sum_add_distrib]
      exact congrArg (fun z => (∑ t ∈ unitFinset p q, (t : ZMod (q ^ 2))⁻¹) + z) hpair
    rw [hstep, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro t ht
    have ht_lt : t < q := (mem_unitFinset_iff.mp ht).1
    have ht_cop_q : Nat.Coprime t q := coprime_of_mem_unitFinset hp ht
    have ht_cop : Nat.Coprime t (q ^ 2) := ht_cop_q.pow_right 2
    have hqt_mem : q - t ∈ unitFinset p q := by
      rw [mem_unitFinset_iff] at ht ⊢
      have ht_pos : 0 < t := Nat.pos_of_ne_zero (fun h0 => ht.2 (by rw [h0]; exact dvd_zero p))
      refine ⟨by omega, fun hdiv => ht.2 ((Nat.dvd_add_right hdiv).mp (by rw [Nat.sub_add_cancel (le_of_lt ht.1)]; exact hp_dvd_q))⟩
    have hqt_cop : Nat.Coprime (q - t) (q ^ 2) := (coprime_of_mem_unitFinset hp hqt_mem).pow_right 2
    have hqt_cast : ((q - t : ℕ) : ZMod (q ^ 2)) = (q : ZMod (q ^ 2)) - (t : ZMod (q ^ 2)) :=
      Nat.cast_sub (le_of_lt ht_lt)
    have h1 : (t : ZMod (q ^ 2)) * (t : ZMod (q ^ 2))⁻¹ = 1 := cast_zmod_mul_inv ht_cop
    have h2 : ((q - t : ℕ) : ZMod (q ^ 2)) * ((q - t : ℕ) : ZMod (q ^ 2))⁻¹ = 1 :=
      cast_zmod_mul_inv hqt_cop
    -- First show t⁻¹ + (q-t)⁻¹ = q * t⁻¹ * (q-t)⁻¹
    have hadd_inv :
        (t : ZMod (q ^ 2))⁻¹ + ((q - t : ℕ) : ZMod (q ^ 2))⁻¹ =
          (q : ZMod (q ^ 2)) * (t : ZMod (q ^ 2))⁻¹ * ((q - t : ℕ) : ZMod (q ^ 2))⁻¹ := by
      have hmul :
          (t : ZMod (q ^ 2)) * ((q - t : ℕ) : ZMod (q ^ 2)) *
              ((t : ZMod (q ^ 2))⁻¹ + ((q - t : ℕ) : ZMod (q ^ 2))⁻¹) =
            (q : ZMod (q ^ 2)) := by
        calc
          (t : ZMod (q ^ 2)) * ((q - t : ℕ) : ZMod (q ^ 2)) *
              ((t : ZMod (q ^ 2))⁻¹ + ((q - t : ℕ) : ZMod (q ^ 2))⁻¹)
              = ((t : ZMod (q ^ 2)) * (t : ZMod (q ^ 2))⁻¹) * ((q - t : ℕ) : ZMod (q ^ 2)) +
                (t : ZMod (q ^ 2)) * (((q - t : ℕ) : ZMod (q ^ 2)) * ((q - t : ℕ) : ZMod (q ^ 2))⁻¹) := by ring
          _ = 1 * ((q - t : ℕ) : ZMod (q ^ 2)) + (t : ZMod (q ^ 2)) * 1 := by rw [h1, h2]
          _ = (q : ZMod (q ^ 2)) := by rw [hqt_cast]; ring
      calc
        (t : ZMod (q ^ 2))⁻¹ + ((q - t : ℕ) : ZMod (q ^ 2))⁻¹
            = ((t : ZMod (q ^ 2)) * (t : ZMod (q ^ 2))⁻¹) *
                (((q - t : ℕ) : ZMod (q ^ 2)) * ((q - t : ℕ) : ZMod (q ^ 2))⁻¹) *
                ((t : ZMod (q ^ 2))⁻¹ + ((q - t : ℕ) : ZMod (q ^ 2))⁻¹) := by rw [h1, h2]; ring
        _ = (t : ZMod (q ^ 2))⁻¹ * ((q - t : ℕ) : ZMod (q ^ 2))⁻¹ *
              ((t : ZMod (q ^ 2)) * ((q - t : ℕ) : ZMod (q ^ 2)) *
                ((t : ZMod (q ^ 2))⁻¹ + ((q - t : ℕ) : ZMod (q ^ 2))⁻¹)) := by ring
        _ = (q : ZMod (q ^ 2)) * (t : ZMod (q ^ 2))⁻¹ * ((q - t : ℕ) : ZMod (q ^ 2))⁻¹ := by
          rw [hmul]; ring
    -- Next show q * (q-t)⁻¹ = -q * t⁻¹ in ZMod (q^2)
    have hq_inv :
        (q : ZMod (q ^ 2)) * ((q - t : ℕ) : ZMod (q ^ 2))⁻¹ =
          -(q : ZMod (q ^ 2)) * (t : ZMod (q ^ 2))⁻¹ := by
      have hsub_zero :
          (q : ZMod (q ^ 2)) * (((q - t : ℕ) : ZMod (q ^ 2)) + (t : ZMod (q ^ 2))) = 0 := by
        rw [hqt_cast]
        calc
          (q : ZMod (q ^ 2)) * ((q : ZMod (q ^ 2)) - (t : ZMod (q ^ 2)) + (t : ZMod (q ^ 2)))
              = (q : ZMod (q ^ 2)) ^ 2 := by ring
          _ = 0 := hq2_zero
      have hmul := congrArg (fun z => (t : ZMod (q ^ 2))⁻¹ * ((q - t : ℕ) : ZMod (q ^ 2))⁻¹ * z) hsub_zero
      simp only [mul_zero] at hmul
      have hsimp :
          (t : ZMod (q ^ 2))⁻¹ * ((q - t : ℕ) : ZMod (q ^ 2))⁻¹ *
              ((q : ZMod (q ^ 2)) * (((q - t : ℕ) : ZMod (q ^ 2)) + (t : ZMod (q ^ 2)))) =
            (q : ZMod (q ^ 2)) * (t : ZMod (q ^ 2))⁻¹ +
              (q : ZMod (q ^ 2)) * ((q - t : ℕ) : ZMod (q ^ 2))⁻¹ := by
        calc
          _ = (q : ZMod (q ^ 2)) * (t : ZMod (q ^ 2))⁻¹ *
                (((q - t : ℕ) : ZMod (q ^ 2)) * ((q - t : ℕ) : ZMod (q ^ 2))⁻¹) +
              (q : ZMod (q ^ 2)) * ((q - t : ℕ) : ZMod (q ^ 2))⁻¹ *
                ((t : ZMod (q ^ 2)) * (t : ZMod (q ^ 2))⁻¹) := by ring
          _ = (q : ZMod (q ^ 2)) * (t : ZMod (q ^ 2))⁻¹ * 1 +
              (q : ZMod (q ^ 2)) * ((q - t : ℕ) : ZMod (q ^ 2))⁻¹ * 1 := by rw [h1, h2]
          _ = _ := by ring
      rw [hsimp] at hmul
      linear_combination hmul
    calc
      (t : ZMod (q ^ 2))⁻¹ + ((q - t : ℕ) : ZMod (q ^ 2))⁻¹
          = ((q : ZMod (q ^ 2)) * ((q - t : ℕ) : ZMod (q ^ 2))⁻¹) * (t : ZMod (q ^ 2))⁻¹ := by
            rw [hadd_inv]; ring
      _ = (-(q : ZMod (q ^ 2)) * (t : ZMod (q ^ 2))⁻¹) * (t : ZMod (q ^ 2))⁻¹ := by rw [hq_inv]
      _ = -(q : ZMod (q ^ 2)) * ((t : ZMod (q ^ 2))⁻¹) ^ 2 := by ring
  -- Now show q * ∑ t⁻² = 0 in ZMod (q^2) using sum_inv_sq_eq_zero
  have hcast_zero :
      ZMod.castHom (dvd_pow_self q (by decide : 2 ≠ 0)) (ZMod q)
        (∑ t ∈ unitFinset p q, ((t : ZMod (q ^ 2))⁻¹) ^ 2) = 0 := by
    rw [map_sum]
    have hcongr :
        ∑ t ∈ unitFinset p q,
            ZMod.castHom (dvd_pow_self q (by decide : 2 ≠ 0)) (ZMod q) (((t : ZMod (q ^ 2))⁻¹) ^ 2) =
          ∑ t ∈ unitFinset p q, ((t : ZMod q)⁻¹) ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro t ht
      rw [map_pow, castHom_inv_of_coprime _ ((coprime_of_mem_unitFinset hp ht).pow_right 2)]
    rw [hcongr]
    exact sum_inv_sq_eq_zero hp hp5
  have hrhs_zero : (q : ZMod (q ^ 2)) * ∑ t ∈ unitFinset p q, ((t : ZMod (q ^ 2))⁻¹) ^ 2 = 0 :=
    q_mul_eq_zero_of_castHom_eq_zero hq_pos _ hcast_zero
  have h2zero : (2 : ZMod (q ^ 2)) * ∑ t ∈ unitFinset p q, (t : ZMod (q ^ 2))⁻¹ = 0 := by
    rw [h2sum, neg_mul, hrhs_zero, neg_zero]
  have h2cop : Nat.Coprime 2 (q ^ 2) := (coprime_two_pow hp hp5).pow_right 2
  exact zmod_mul_cancel_coprime h2cop h2zero

/-! ### Part 3: The unit-block polynomial congruence `Q_s(q M) ≡ Q_s(0) [MOD q^3]` -/

/-- Key block congruence: for prime `p ≥ 5`, `q = p^(s+1)`, and any `M : ℕ`,
    `∏_{t ∈ U} (q * M - t) = ∏_{t ∈ U} (-t)` in `ZMod (q^3)`. -/
private lemma prod_unit_shift_eq_mod_cube {p s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (M : ℕ) :
    ∏ t ∈ unitFinset p (p ^ (s + 1)), ((p ^ (s + 1) * M : ZMod ((p ^ (s + 1)) ^ 3)) - (t : ZMod ((p ^ (s + 1)) ^ 3))) =
      ∏ t ∈ unitFinset p (p ^ (s + 1)), (-(t : ZMod ((p ^ (s + 1)) ^ 3))) := by
  set q := p ^ (s + 1) with hq_def
  set R := ZMod (q ^ 3)
  have hq_pos : 0 < q := pow_pos hp.pos _
  -- Factor out (-t) from each term: q*M - t = (-t) * (1 - (q*M) * t⁻¹)
  have hfactor :
      ∏ t ∈ unitFinset p q, ((q : R) * (M : R) - (t : R)) =
        (∏ t ∈ unitFinset p q, (-(t : R))) *
          ∏ t ∈ unitFinset p q, (1 - ((q : R) * (M : R)) * (t : R)⁻¹) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro t ht
    have hcop : Nat.Coprime t (q ^ 3) := (coprime_of_mem_unitFinset hp ht).pow_right 3
    have hinv : (t : R) * (t : R)⁻¹ = 1 := cast_zmod_mul_inv hcop
    calc
      (q : R) * (M : R) - (t : R)
          = (q : R) * (M : R) * ((t : R) * (t : R)⁻¹) - (t : R) := by rw [hinv, mul_one]
      _ = (-(t : R)) * (1 - (q : R) * (M : R) * (t : R)⁻¹) := by ring
  have hq_cast : (p : R) ^ (s + 1) = (q : R) := (Nat.cast_pow p (s + 1)).symm
  simp only [hq_cast]
  rw [hfactor]
  -- Show the second product equals 1 using prod_one_sub_mul_of_cube_zero
  have hx3 : ((q : R) * (M : R)) ^ 3 = 0 := by
    have hq3 : ((q ^ 3 : ℕ) : R) = 0 := ZMod.natCast_self (q ^ 3)
    calc
      ((q : R) * (M : R)) ^ 3 = ((q ^ 3 : ℕ) : R) * (M : R) ^ 3 := by push_cast; ring
      _ = 0 * (M : R) ^ 3 := by rw [hq3]
      _ = 0 := zero_mul _
  obtain ⟨E, hE2, hprod⟩ :=
    prod_one_sub_mul_of_cube_zero (unitFinset p q) (fun t => (t : R)⁻¹) ((q : R) * (M : R)) hx3
  -- Show q * ∑ t⁻¹ = 0 in R = ZMod (q^3)
  have hS1_zero : (q : R) * ∑ t ∈ unitFinset p q, (t : R)⁻¹ = 0 := by
    apply q_mul_eq_zero_of_castHom_sq_eq_zero hq_pos
    rw [map_sum]
    have hcongr :
        ∑ t ∈ unitFinset p q,
            ZMod.castHom (pow_dvd_pow q (by decide : 2 ≤ 3)) (ZMod (q ^ 2)) ((t : R)⁻¹) =
          ∑ t ∈ unitFinset p q, (t : ZMod (q ^ 2))⁻¹ := by
      refine Finset.sum_congr rfl ?_
      intro t ht
      exact castHom_inv_of_coprime _ ((coprime_of_mem_unitFinset hp ht).pow_right 3)
    rw [hcongr]
    exact sum_inv_eq_zero_mod_sq hp hp5
  -- Show q^2 * ∑ t⁻² = 0 in R = ZMod (q^3)
  have hS2_zero : (q : R) ^ 2 * ∑ t ∈ unitFinset p q, ((t : R)⁻¹) ^ 2 = 0 := by
    apply q_sq_mul_eq_zero_of_castHom_eq_zero hq_pos
    rw [map_sum]
    have hcongr :
        ∑ t ∈ unitFinset p q,
            ZMod.castHom (dvd_pow_self q (by decide : 3 ≠ 0)) (ZMod q) (((t : R)⁻¹) ^ 2) =
          ∑ t ∈ unitFinset p q, ((t : ZMod q)⁻¹) ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro t ht
      rw [map_pow, castHom_inv_of_coprime _ ((coprime_of_mem_unitFinset hp ht).pow_right 3)]
    rw [hcongr]
    exact sum_inv_sq_eq_zero hp hp5
  -- Show q^2 * E = 0 in R = ZMod (q^3)
  have hq2E_zero : (q : R) ^ 2 * E = 0 := by
    have h2q2E : (2 : R) * ((q : R) ^ 2 * E) = 0 := by
      calc
        (2 : R) * ((q : R) ^ 2 * E) = (q : R) ^ 2 * (2 * E) := by ring
        _ = (q : R) ^ 2 * ((∑ t ∈ unitFinset p q, (t : R)⁻¹) ^ 2 -
            ∑ t ∈ unitFinset p q, ((t : R)⁻¹) ^ 2) := by rw [hE2]
        _ = ((q : R) * ∑ t ∈ unitFinset p q, (t : R)⁻¹) ^ 2 -
            (q : R) ^ 2 * ∑ t ∈ unitFinset p q, ((t : R)⁻¹) ^ 2 := by ring
        _ = 0 ^ 2 - 0 := by rw [hS1_zero, hS2_zero]
        _ = 0 := by ring
    exact zmod_mul_cancel_coprime ((coprime_two_pow hp hp5).pow_right 3) h2q2E
  have hprod_one : ∏ t ∈ unitFinset p q, (1 - (q : R) * (M : R) * (t : R)⁻¹) = 1 := by
    rw [hprod]
    calc
      1 - (q : R) * (M : R) * ∑ t ∈ unitFinset p q, (t : R)⁻¹ + ((q : R) * (M : R)) ^ 2 * E
          = 1 - (M : R) * ((q : R) * ∑ t ∈ unitFinset p q, (t : R)⁻¹) +
              (M : R) ^ 2 * ((q : R) ^ 2 * E) := by ring
      _ = 1 - (M : R) * 0 + (M : R) ^ 2 * 0 := by rw [hS1_zero, hq2E_zero]
      _ = 1 := by ring
  rw [hprod_one, mul_one]

/-! ### Part 4: Exact factorial splitting & Jacobsthal–Kazandzidis binomial congruence -/

/-- Exact splitting of a falling block of length `p * q` (wait: length `q = p^(s+1)`) into
    multiples of `p` and unit residues `t ∈ unitFinset p q`. -/
private lemma prod_Ico_split_p {p s : ℕ} (hp : p.Prime) (M : ℕ) (hM : 1 ≤ M) :
    ∏ x ∈ Finset.Icc (p ^ (s + 1) * (M - 1) + 1) (p ^ (s + 1) * M), x =
      (p ^ (p ^ s) * ∏ y ∈ Finset.Icc (p ^ s * (M - 1) + 1) (p ^ s * M), y) *
        ∏ t ∈ unitFinset p (p ^ (s + 1)), (p ^ (s + 1) * M - t) := by
  set q := p ^ (s + 1) with hq_def
  set r := p ^ s with hr_def
  have hq_eq : q = p * r := by rw [hq_def, hr_def, pow_succ']
  have hr_pos : 0 < r := pow_pos hp.pos s
  have hq_pos : 0 < q := pow_pos hp.pos (s + 1)
  set I := Finset.Icc (q * (M - 1) + 1) (q * M)
  rw [← Finset.prod_filter_mul_prod_filter_not I (fun x => p ∣ x)]
  congr 1
  · -- Multiples of p in I correspond to p * y for y ∈ Icc (r*(M-1)+1) (r*M)
    have hcard : (Finset.Icc (r * (M - 1) + 1) (r * M)).card = r := by
      rw [Nat.card_Icc]
      have : r * (M - 1) + r = r * M := by
        calc r * (M - 1) + r = r * (M - 1 + 1) := by ring
        _ = r * M := by rw [Nat.sub_add_cancel hM]
      omega
    have hmul_prod :
        p ^ r * ∏ y ∈ Finset.Icc (r * (M - 1) + 1) (r * M), y =
          ∏ y ∈ Finset.Icc (r * (M - 1) + 1) (r * M), (p * y) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
    rw [hmul_prod]
    refine (Finset.prod_bij (fun y _ => p * y) ?_ ?_ ?_ ?_).symm
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_Icc, I] at hy ⊢
      refine ⟨⟨?_, ?_⟩, dvd_mul_right p y⟩
      · have h1 : q * (M - 1) + p ≤ p * y := by
          calc q * (M - 1) + p = p * (r * (M - 1) + 1) := by rw [hq_eq]; ring
          _ ≤ p * y := Nat.mul_le_mul_left p hy.1
        have hp1 : 1 ≤ p := hp.one_le
        omega
      · calc p * y ≤ p * (r * M) := Nat.mul_le_mul_left p hy.2
        _ = q * M := by rw [hq_eq]; ring
    · intro y₁ _ y₂ _ hEq
      exact Nat.eq_of_mul_eq_mul_left hp.pos hEq
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_Icc, I] at hx
      rcases hx.2 with ⟨y, rfl⟩
      refine ⟨y, ?_, rfl⟩
      simp only [Finset.mem_Icc]
      have h1 : r * (M - 1) < y := by
        by_contra! hle
        have : p * y ≤ q * (M - 1) := by
          calc p * y ≤ p * (r * (M - 1)) := Nat.mul_le_mul_left p hle
          _ = q * (M - 1) := by rw [hq_eq]; ring
        omega
      have h2 : y ≤ r * M := by
        by_contra! hgt
        have : q * M < p * y := by
          calc q * M = p * (r * M) := by rw [hq_eq]; ring
          _ < p * y := Nat.mul_lt_mul_of_pos_left hgt hp.pos
        omega
      exact ⟨by omega, h2⟩
    · intro _ _; rfl
  · -- Non-multiples of p in I correspond to q * M - t for t ∈ unitFinset p q
    refine (Finset.prod_bij (fun t _ => q * M - t) ?_ ?_ ?_ ?_).symm
    · intro t ht
      rw [mem_unitFinset_iff] at ht
      simp only [Finset.mem_filter, Finset.mem_Icc, I]
      have ht_pos : 0 < t := Nat.pos_of_ne_zero (fun h0 => ht.2 (by rw [h0]; exact dvd_zero p))
      have hqM : q * (M - 1) + q = q * M := by
        calc q * (M - 1) + q = q * (M - 1 + 1) := by ring
        _ = q * M := by rw [Nat.sub_add_cancel hM]
      have hle : t ≤ q * M := by omega
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      intro hdiv
      have hp_qM : p ∣ q * M := dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero s)) M
      have hadd : q * M - t + t = q * M := Nat.sub_add_cancel hle
      exact ht.2 ((Nat.dvd_add_right hdiv).mp (by rwa [hadd]))
    · intro t₁ ht₁ t₂ ht₂ hEq
      rw [mem_unitFinset_iff] at ht₁ ht₂
      have hqM : q ≤ q * M := Nat.le_mul_of_pos_right q (by omega)
      omega
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_Icc, I] at hx
      have hqM : q * (M - 1) + q = q * M := by
        calc q * (M - 1) + q = q * (M - 1 + 1) := by ring
        _ = q * M := by rw [Nat.sub_add_cancel hM]
      refine ⟨q * M - x, ?_, by omega⟩
      rw [mem_unitFinset_iff]
      refine ⟨by omega, ?_⟩
      intro hdiv
      have hp_qM : p ∣ q * M := dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero s)) M
      have hadd : q * M - x + x = q * M := Nat.sub_add_cancel hx.1.2
      exact hx.2 ((Nat.dvd_add_right hdiv).mp (by rwa [hadd]))
    · intro _ _; rfl

/-- Product of `∏_{m=1}^b ∏_{x ∈ Icc (c*(m-1)+1) (c*m)} x = (c * b)!` (and shifted version). -/
private lemma prod_Icc_blocks (c a b : ℕ) (hba : b ≤ a) :
    ∏ m ∈ Finset.range b, ∏ x ∈ Finset.Icc (c * (a - b + m) + 1) (c * (a - b + m + 1)), x =
      ∏ x ∈ Finset.Icc (c * (a - b) + 1) (c * a), x := by
  induction b with
  | zero =>
    simp
  | succ b ih =>
    have hba' : b ≤ a := Nat.le_of_succ_le hba
    -- Peel off the FIRST term m = 0? Easier: generalize a0 = a - b!
    -- Instead prove directly for any start u and count b!
    clear ih
    have hgen : ∀ u n : ℕ,
        ∏ m ∈ Finset.range n, ∏ x ∈ Finset.Icc (c * (u + m) + 1) (c * (u + m + 1)), x =
          ∏ x ∈ Finset.Icc (c * u + 1) (c * (u + n)), x := by
      intro u n
      induction n with
      | zero => simp
      | succ n ih2 =>
        rw [Finset.prod_range_succ, ih2]
        have hdisj : Disjoint (Finset.Icc (c * u + 1) (c * (u + n)))
            (Finset.Icc (c * (u + n) + 1) (c * (u + n + 1))) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_Icc] at hx1 hx2
          omega
        rw [← Finset.prod_union hdisj]
        congr 1
        ext x
        simp only [Finset.mem_union, Finset.mem_Icc]
        have hle1 : c * u ≤ c * (u + n) := Nat.mul_le_mul_left c (Nat.le_add_right u n)
        have hle2 : c * (u + n) ≤ c * (u + (n + 1)) :=
          Nat.mul_le_mul_left c (Nat.add_le_add_left (Nat.le_succ n) u)
        have hadd : u + n + 1 = u + (n + 1) := by omega
        rw [hadd]
        omega
    have h1 := hgen (a - (b + 1)) (b + 1)
    rwa [Nat.sub_add_cancel hba] at h1

private lemma prod_Icc_eq_factorial (n : ℕ) :
    ∏ x ∈ Finset.Icc 1 n, x = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.Icc_eq_cons_Ico (Nat.succ_le_succ (Nat.zero_le n))]
    -- Easier: split Icc 1 (n+1) = insert (n+1) (Icc 1 n)
    have hset : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by
      simp only [Finset.mem_Icc]
      omega
    rw [← Finset.Icc_eq_cons_Ico (Nat.succ_le_succ (Nat.zero_le n)), hset,
      Finset.prod_insert hnotmem, ih, Nat.factorial_succ]

private lemma prod_Icc_mul_factorial (k n : ℕ) (hkn : k ≤ n) :
    k.factorial * ∏ x ∈ Finset.Icc (k + 1) n, x = n.factorial := by
  rw [← prod_Icc_eq_factorial k, ← prod_Icc_eq_factorial n]
  have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) n) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  rw [← Finset.prod_union hdisj]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_Icc]
  omega

/-- Exact integer identity behind Jacobsthal–Kazandzidis:
    For any `p` prime, `s : ℕ`, `b ≤ a`, letting `q = p^(s+1)` and `r = p^s`,
    there exist natural numbers `D, N` such that:
    1. `Nat.Coprime D p`
    2. `(D : ZMod (q^3)) = (N : ZMod (q^3))` (when `p ≥ 5`)
    3. `Nat.choose (q * a) (q * b) * D = Nat.choose (r * a) (r * b) * N`. -/
private lemma choose_jacobsthal_witness {p s a b : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hba : b ≤ a) :
    ∃ D N : ℕ,
      Nat.Coprime D p ∧
      (D : ZMod ((p ^ (s + 1)) ^ 3)) = (N : ZMod ((p ^ (s + 1)) ^ 3)) ∧
      (p ^ (s + 1) * a).choose (p ^ (s + 1) * b) * D = (p ^ s * a).choose (p ^ s * b) * N := by
  set q := p ^ (s + 1) with hq_def
  set r := p ^ s with hr_def
  let blockProd (M : ℕ) : ℕ := ∏ t ∈ unitFinset p q, (q * M - t)
  let D : ℕ := ∏ m ∈ Finset.range b, blockProd (m + 1)
  let N : ℕ := ∏ m ∈ Finset.range b, blockProd (a - b + m + 1)
  refine ⟨D, N, ?_, ?_, ?_⟩
  · -- 1. Nat.Coprime D p
    have hcop_block : ∀ M : ℕ, 1 ≤ M → Nat.Coprime (blockProd M) p := by
      intro M hM
      refine Nat.Coprime.prod_left fun t ht => ?_
      rw [mem_unitFinset_iff] at ht
      refine (hp.coprime_iff_not_dvd.mpr ?_).symm
      intro hdiv
      have hle : t ≤ q * M := le_trans (le_of_lt ht.1) (Nat.le_mul_of_pos_right q (by omega))
      have hp_qM : p ∣ q * M := dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero s)) M
      exact ht.2 ((Nat.dvd_add_right hdiv).mp (by rwa [Nat.sub_add_cancel hle]))
    exact Nat.Coprime.prod_left fun m _ => hcop_block (m + 1) (Nat.succ_pos m)
  · -- 2. (D : ZMod (q^3)) = (N : ZMod (q^3))
    have hblock_zmod : ∀ M : ℕ, 1 ≤ M →
        (blockProd M : ZMod (q ^ 3)) = ∏ t ∈ unitFinset p q, (-(t : ZMod (q ^ 3))) := by
      intro M hM
      dsimp only [blockProd]
      rw [Nat.cast_prod]
      have hcongr :
          ∏ t ∈ unitFinset p q, ((q * M - t : ℕ) : ZMod (q ^ 3)) =
            ∏ t ∈ unitFinset p q, (((q * M : ℕ) : ZMod (q ^ 3)) - (t : ZMod (q ^ 3))) := by
        refine Finset.prod_congr rfl ?_
        intro t ht
        have hle : t ≤ q * M :=
          le_trans (le_of_lt (mem_unitFinset_iff.mp ht).1) (Nat.le_mul_of_pos_right q (by omega))
        exact Nat.cast_sub hle
      rw [hcongr]
      have hshift := prod_unit_shift_eq_mod_cube (s := s) hp hp5 M
      have hq_cast : ((q * M : ℕ) : ZMod (q ^ 3)) = (p : ZMod (q ^ 3)) ^ (s + 1) * (M : ZMod (q ^ 3)) := by
        rw [Nat.cast_mul]
        exact congrArg (· * (M : ZMod (q ^ 3))) (Nat.cast_pow p (s + 1))
      simpa only [hq_cast] using hshift
    dsimp only [D, N]
    rw [Nat.cast_prod, Nat.cast_prod]
    refine Finset.prod_congr rfl ?_
    intro m _
    rw [hblock_zmod (m + 1) (Nat.succ_pos m), hblock_zmod (a - b + m + 1) (Nat.succ_pos _)]
  · -- 3. choose (q * a) (q * b) * D = choose (r * a) (r * b) * N
    -- Prove via the exact falling-product identity!
    have hnum_split :
        ∏ x ∈ Finset.Icc (q * (a - b) + 1) (q * a), x =
          (p ^ (r * b) * ∏ y ∈ Finset.Icc (r * (a - b) + 1) (r * a), y) * N := by
      rw [← prod_Icc_blocks q a b hba]
      have hstep :
          ∏ m ∈ Finset.range b, ∏ x ∈ Finset.Icc (q * (a - b + m) + 1) (q * (a - b + m + 1)), x =
            ∏ m ∈ Finset.range b,
              ((p ^ r * ∏ y ∈ Finset.Icc (r * (a - b + m) + 1) (r * (a - b + m + 1)), y) *
                blockProd (a - b + m + 1)) := by
        refine Finset.prod_congr rfl ?_
        intro m _
        have h := prod_Ico_split_p (s := s) hp (a - b + m + 1) (Nat.succ_pos _)
        simpa [Nat.add_sub_cancel, blockProd] using h
      rw [hstep, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range, ← pow_mul, prod_Icc_blocks r a b hba]
    have hden_split :
        (q * b).factorial = (p ^ (r * b) * (r * b).factorial) * D := by
      have h0 := prod_Icc_blocks q b b le_rfl
      simp only [Nat.sub_self, mul_zero, zero_add] at h0
      rw [← prod_Icc_eq_factorial (q * b), ← h0]
      have hstep :
          ∏ m ∈ Finset.range b, ∏ x ∈ Finset.Icc (q * m + 1) (q * (m + 1)), x =
            ∏ m ∈ Finset.range b,
              ((p ^ r * ∏ y ∈ Finset.Icc (r * m + 1) (r * (m + 1)), y) * blockProd (m + 1)) := by
        refine Finset.prod_congr rfl ?_
        intro m _
        have h := prod_Ico_split_p (s := s) hp (m + 1) (Nat.succ_pos m)
        simpa [Nat.add_sub_cancel, blockProd] using h
      rw [hstep, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range, ← pow_mul]
      have h0r := prod_Icc_blocks r b b le_rfl
      simp only [Nat.sub_self, mul_zero, zero_add] at h0r
      rw [h0r, prod_Icc_eq_factorial (r * b)]
    -- Relate choose to falling product: choose (c*a) (c*b) * (c*b)! = ∏_{Icc (c*(a-b)+1) (c*a)} x
    have hchoose_prod : ∀ c : ℕ,
        (c * a).choose (c * b) * (c * b).factorial =
          ∏ x ∈ Finset.Icc (c * (a - b) + 1) (c * a), x := by
      intro c
      have hcba : c * b ≤ c * a := Nat.mul_le_mul_left c hba
      have hsub : c * a - c * b = c * (a - b) := (Nat.mul_sub_left_distrib c a b).symm
      have h1 := Nat.choose_mul_factorial_mul_factorial hcba
      rw [hsub] at h1
      have h2 := prod_Icc_mul_factorial (c * (a - b)) (c * a) (Nat.mul_le_mul_left c (Nat.sub_le a b))
      have hpos : 0 < (c * (a - b)).factorial := Nat.factorial_pos _
      apply Nat.eq_of_mul_eq_mul_left hpos
      calc
        (c * (a - b)).factorial * ((c * a).choose (c * b) * (c * b).factorial)
            = (c * a).choose (c * b) * (c * b).factorial * (c * (a - b)).factorial := by ring
        _ = (c * a).factorial := h1
        _ = (c * (a - b)).factorial * ∏ x ∈ Finset.Icc (c * (a - b) + 1) (c * a), x := h2.symm
    -- Cancel p^(r*b) * (r*b)! > 0!
    have hpos : 0 < p ^ (r * b) * (r * b).factorial :=
      Nat.mul_pos (pow_pos hp.pos _) (Nat.factorial_pos _)
    apply Nat.eq_of_mul_eq_mul_left hpos
    calc
      (p ^ (r * b) * (r * b).factorial) * ((q * a).choose (q * b) * D)
          = (q * a).choose (q * b) * ((p ^ (r * b) * (r * b).factorial) * D) := by ring
      _ = (q * a).choose (q * b) * (q * b).factorial := by rw [hden_split]
      _ = ∏ x ∈ Finset.Icc (q * (a - b) + 1) (q * a), x := hchoose_prod q
      _ = (p ^ (r * b) * ∏ y ∈ Finset.Icc (r * (a - b) + 1) (r * a), y) * N := hnum_split
      _ = (p ^ (r * b) * ((r * a).choose (r * b) * (r * b).factorial)) * N := by
            rw [← hchoose_prod r]
      _ = (p ^ (r * b) * (r * b).factorial) * ((r * a).choose (r * b) * N) := by ring

/-- Exact witness identity for the rising-binomial `(N + r - 1).choose r` as well!
    Notice `(N' + r') * choose (p*(N'+r') - 1) (p*r') = N' * choose (p*(N'+r')) (p*r')`,
    so the EXACT SAME `D, N` satisfy `choose (p*(N'+r') - 1) (p*r') * D = choose (N'+r'-1) r' * N`! -/
private lemma choose_pred_jacobsthal_witness {p s a b : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ha : 1 ≤ a) :
    ∃ D N : ℕ,
      Nat.Coprime D p ∧
      (D : ZMod ((p ^ (s + 1)) ^ 3)) = (N : ZMod ((p ^ (s + 1)) ^ 3)) ∧
      (p ^ (s + 1) * a + p ^ (s + 1) * b - 1).choose (p ^ (s + 1) * b) * D =
        (p ^ s * a + p ^ s * b - 1).choose (p ^ s * b) * N := by
  set q := p ^ (s + 1) with hq_def
  set r := p ^ s with hr_def
  have hba : b ≤ a + b := Nat.le_add_left b a
  obtain ⟨D, N, hcop, hmod, hchoose⟩ := choose_jacobsthal_witness (a := a + b) (b := b) hp hp5 hba
  refine ⟨D, N, hcop, hmod, ?_⟩
  -- For any c ≥ 1 and a ≥ 1: (a + b) * choose (c*(a+b) - 1) (c*b) = a * choose (c*(a+b)) (c*b)
  have hrel : ∀ c : ℕ, 1 ≤ c →
      (a + b) * (c * a + c * b - 1).choose (c * b) = a * (c * (a + b)).choose (c * b) := by
    intro c hc
    have hcab : c * a + c * b = c * (a + b) := (Nat.mul_add c a b).symm
    have hpos_ab : 1 ≤ c * (a + b) := Nat.mul_pos hc (by omega)
    -- Use (n - k) * choose n k = n * choose (n - 1) k
    have hstd : (c * (a + b) - c * b) * (c * (a + b)).choose (c * b) =
        c * (a + b) * (c * (a + b) - 1).choose (c * b) := by
      have hm : c * (a + b) - 1 + 1 = c * (a + b) := Nat.sub_add_cancel hpos_ab
      set m := c * (a + b) - 1
      have hkm : c * b ≤ m + 1 := by omega
      by_cases hlt : c * b ≤ m
      · have hpos_f : 0 < (c * b).factorial * (m - c * b).factorial :=
          Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
        apply Nat.eq_of_mul_eq_mul_right hpos_f
        have hm1 : (m + 1) - c * b = (m - c * b) + 1 := by omega
        have hf1 := Nat.choose_mul_factorial_mul_factorial hkm
        have hf2 := Nat.choose_mul_factorial_mul_factorial hlt
        rw [hm1, Nat.factorial_succ] at hf1
        rw [← hm]
        calc
          (m + 1 - c * b) * (m + 1).choose (c * b) * ((c * b).factorial * (m - c * b).factorial)
              = (m + 1).choose (c * b) * (c * b).factorial *
                  ((m - c * b + 1) * (m - c * b).factorial) := by rw [hm1]; ring
          _ = (m + 1).factorial := by linear_combination hf1
          _ = (m + 1) * m.factorial := Nat.factorial_succ m
          _ = (m + 1) * (m.choose (c * b) * (c * b).factorial * (m - c * b).factorial) := by rw [hf2]
          _ = (m + 1) * m.choose (c * b) * ((c * b).factorial * (m - c * b).factorial) := by ring
      · -- c * b = m + 1 = c * (a + b), impossible since a ≥ 1 and c ≥ 1!
        have : c * a = 0 := by omega
        have : 0 < c * a := Nat.mul_pos hc ha
        omega
    have hdiff : c * (a + b) - c * b = c * a := by
      rw [Nat.mul_add]; omega
    rw [hdiff] at hstd
    rw [hcab]
    apply Nat.eq_of_mul_eq_mul_left (show 0 < c by omega)
    calc
      c * ((a + b) * (c * (a + b) - 1).choose (c * b))
          = c * (a + b) * (c * (a + b) - 1).choose (c * b) := by ring
      _ = c * a * (c * (a + b)).choose (c * b) := hstd.symm
      _ = c * (a * (c * (a + b)).choose (c * b)) := by ring
  have hq_ge : 1 ≤ q := pow_pos hp.pos _
  have hr_ge : 1 ≤ r := pow_pos hp.pos _
  have hab_pos : 0 < a + b := by omega
  apply Nat.eq_of_mul_eq_mul_left hab_pos
  calc
    (a + b) * ((q * a + q * b - 1).choose (q * b) * D)
        = ((a + b) * (q * a + q * b - 1).choose (q * b)) * D := by ring
    _ = (a * (q * (a + b)).choose (q * b)) * D := by rw [hrel q hq_ge]
    _ = a * ((q * (a + b)).choose (q * b) * D) := by ring
    _ = a * ((r * (a + b)).choose (r * b) * N) := by rw [hchoose]
    _ = (a * (r * (a + b)).choose (r * b)) * N := by ring
    _ = ((a + b) * (r * a + r * b - 1).choose (r * b)) * N := by rw [← hrel r hr_ge]
    _ = (a + b) * ((r * a + r * b - 1).choose (r * b) * N) := by ring

/-! ### Part 5: Divisibility helpers for binomial products and cubes -/

/-- If `p^k ∣ y`, `¬ p^(s+1) ∣ x`, `s ≤ k`, and `x * z = y`, then `p^(k - s) ∣ z`.
    Proved by elementary induction on `s` without `padicValNat`. -/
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
      have hk1 : 1 ≤ k := by omega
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

/-- For `1 ≤ r ≤ N`: `r * N.choose r = N * (N - 1).choose (r - 1)`. -/
private lemma mul_choose_eq_mul_choose_pred {N r : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N) :
    r * N.choose r = N * (N - 1).choose (r - 1) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  simpa [Nat.succ_eq_add_one, mul_comm] using (Nat.add_one_mul_choose_eq N' r').symm

/-- For `1 ≤ r` and `1 ≤ N`: `r * (N + r - 1).choose r = N * (N + r - 1).choose (r - 1)`. -/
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

/-- Cube-lift congruence: if `p^u ∣ Y`, `Nat.Coprime D p`, `(D : ZMod (p^(3*(s+1)))) = (N : ZMod (p^(3*(s+1))))`,
    and `X * D = Y * N`, then `p^(3*u + 3*(s+1)) ∣ (X : ℤ)^3 - (Y : ℤ)^3`. -/
private lemma cube_sub_dvd_of_witness {p s u X Y D N : ℕ}
    (hY : p ^ u ∣ Y) (hcop : Nat.Coprime D p)
    (hDN : (D : ZMod ((p ^ (s + 1)) ^ 3)) = (N : ZMod ((p ^ (s + 1)) ^ 3)))
    (hXY : X * D = Y * N) :
    ((p : ℤ) ^ (3 * u + 3 * (s + 1))) ∣ (X : ℤ) ^ 3 - (Y : ℤ) ^ 3 := by
  have hpow_eq : (p ^ (s + 1)) ^ 3 = p ^ (3 * (s + 1)) := by
    rw [← pow_mul, mul_comm]
  have hDN_int : ((p : ℤ) ^ (3 * (s + 1))) ∣ (N : ℤ) - (D : ℤ) := by
    have h2 : (((N : ℤ) - (D : ℤ) : ℤ) : ZMod (p ^ (3 * (s + 1)))) = 0 := by
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ← hpow_eq]
      exact sub_eq_zero.mpr hDN.symm
    have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((N : ℤ) - (D : ℤ)) (p ^ (3 * (s + 1)))).mp h2
    simpa [Nat.cast_pow] using h3
  have hY_int : ((p : ℤ) ^ u) ∣ (Y : ℤ) := by exact_mod_cast hY
  have hmul_int : ((X : ℤ) - (Y : ℤ)) * (D : ℤ) = (Y : ℤ) * ((N : ℤ) - (D : ℤ)) := by
    have hXY' : (X : ℤ) * (D : ℤ) = (Y : ℤ) * (N : ℤ) := by exact_mod_cast hXY
    linear_combination hXY'
  have hdvd_prod : ((p : ℤ) ^ (u + 3 * (s + 1))) ∣ ((X : ℤ) - (Y : ℤ)) * (D : ℤ) := by
    rw [hmul_int, pow_add]
    exact mul_dvd_mul hY_int hDN_int
  have hcop_pow : IsCoprime ((p : ℤ) ^ (u + 3 * (s + 1))) (D : ℤ) := by
    have hc : Nat.Coprime (p ^ (u + 3 * (s + 1))) D := (hcop.symm).pow_left _
    exact (Nat.isCoprime_iff_coprime.mpr hc)
  have hdiff_dvd : ((p : ℤ) ^ (u + 3 * (s + 1))) ∣ (X : ℤ) - (Y : ℤ) :=
    hcop_pow.dvd_of_dvd_mul_right hdvd_prod
  have hdiff_u : ((p : ℤ) ^ u) ∣ (X : ℤ) - (Y : ℤ) :=
    dvd_trans (pow_dvd_pow (p : ℤ) (Nat.le_add_right u _)) hdiff_dvd
  have hX_int : ((p : ℤ) ^ u) ∣ (X : ℤ) := by
    have := dvd_add hdiff_u hY_int
    simpa using this
  have hquad_dvd : ((p : ℤ) ^ (2 * u)) ∣ (X : ℤ) ^ 2 + (X : ℤ) * (Y : ℤ) + (Y : ℤ) ^ 2 := by
    have h2u : (p : ℤ) ^ (2 * u) = (p : ℤ) ^ u * (p : ℤ) ^ u := by rw [← pow_add, two_mul]
    rw [h2u]
    refine dvd_add (dvd_add ?_ ?_) ?_
    · rw [sq]; exact mul_dvd_mul hX_int hX_int
    · exact mul_dvd_mul hX_int hY_int
    · rw [sq]; exact mul_dvd_mul hY_int hY_int
  have hfact : (X : ℤ) ^ 3 - (Y : ℤ) ^ 3 = ((X : ℤ) - (Y : ℤ)) * ((X : ℤ) ^ 2 + (X : ℤ) * (Y : ℤ) + (Y : ℤ) ^ 2) := by
    ring
  rw [hfact]
  have hexp : 3 * u + 3 * (s + 1) = (u + 3 * (s + 1)) + 2 * u := by omega
  rw [hexp, pow_add]
  exact mul_dvd_mul hdiff_dvd hquad_dvd

/-- Helper: given `k1, r', j'`, find `s ≤ k1` such that `p^s ∣ r'`, `p^s ∣ j'`,
    and either `s = k1` or (`¬ p^(s+1) ∣ r'` ∨ `¬ p^(s+1) ∣ j'`). -/
private lemma exists_min_val_bounded {p : ℕ} (k1 r' j' : ℕ) :
    ∃ s ≤ k1, p ^ s ∣ r' ∧ p ^ s ∣ j' ∧
      (s = k1 ∨ ¬ p ^ (s + 1) ∣ r' ∨ ¬ p ^ (s + 1) ∣ j') := by
  induction k1 with
  | zero =>
    exact ⟨0, le_rfl, one_dvd r', one_dvd j', Or.inl rfl⟩
  | succ m ih =>
    rcases ih with ⟨s, hsm, hsr, hsj, hcase⟩
    rcases hcase with rfl | hnr | hnj
    · by_cases hboth : p ^ (s + 1) ∣ r' ∧ p ^ (s + 1) ∣ j'
      · exact ⟨s + 1, le_rfl, hboth.1, hboth.2, Or.inl rfl⟩
      · refine ⟨s, Nat.le_succ s, hsr, hsj, ?_⟩
        by_cases hr : p ^ (s + 1) ∣ r'
        · exact Or.inr (Or.inr fun hj => hboth ⟨hr, hj⟩)
        · exact Or.inr (Or.inl hr)
    · exact ⟨s, Nat.le_succ_of_le hsm, hsr, hsj, Or.inr (Or.inl hnr)⟩
    · exact ⟨s, Nat.le_succ_of_le hsm, hsr, hsj, Or.inr (Or.inr hnj)⟩

/-! ### Part 6: Term-by-term congruence for positive `n` and negative `n` -/

/-- Double-sum rewrite for `∑ r ∈ range (N + 1)` splitting `p ∣ r` vs `¬ p ∣ r`. -/
private lemma sum_range_succ_mul_split {R : Type*} [AddCommMonoid R] (p M : ℕ) (hp : 0 < p)
    (f : ℕ → R) :
    ∑ r ∈ Finset.range (p * M + 1), f r =
      (∑ r' ∈ Finset.range (M + 1), f (p * r')) +
        ∑ r ∈ (Finset.range (p * M + 1)).filter (fun r => ¬ p ∣ r), f r := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (p * M + 1)) (fun r => p ∣ r)]
  congr 1
  refine (Finset.sum_bij (fun r' _ => p * r') ?_ ?_ ?_ ?_).symm
  · intro r' hr'
    simp only [Finset.mem_filter, Finset.mem_range] at hr' ⊢
    refine ⟨?_, dvd_mul_right p r'⟩
    have : r' ≤ M := Nat.lt_succ_iff.mp hr'
    have : p * r' ≤ p * M := Nat.mul_le_mul_left p this
    omega
  · intro a _ b _ hEq
    exact Nat.eq_of_mul_eq_mul_left hp hEq
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    rcases hr.2 with ⟨r', rfl⟩
    refine ⟨r', ?_, rfl⟩
    simp only [Finset.mem_range]
    have hle : p * r' ≤ p * M := Nat.lt_succ_iff.mp hr.1
    have : r' ≤ M := Nat.le_of_mul_le_mul_left hle hp
    omega
  · intro _ _; rfl

/-- Positive case: for `m, k ≥ 1`, `p ≥ 5` prime,
    `a (m * p^k) ≡ a (m * p^(k-1)) [ZMOD p^(3*k)]`. -/
private lemma a_pos_supercongruence {p k m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hk : 1 ≤ k) :
    ((a (m * p ^ k) : ℤ)) ≡ (a (m * p ^ (k - 1)) : ℤ) [ZMOD (p ^ (3 * k) : ℤ)] := by
  set N' := m * p ^ (k - 1) with hN'_def
  have hN_eq : m * p ^ k = p * N' := by
    have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    rw [hN'_def]
    conv_lhs => rw [hk1, pow_succ]
    ring
  have hN'_dvd : p ^ (k - 1) ∣ N' := dvd_mul_left (p ^ (k - 1)) m
  have hN_dvd : p ^ k ∣ p * N' := by
    rw [← hN_eq]; exact dvd_mul_left (p ^ k) m
  have hmod_dvd : ((p : ℤ) ^ (3 * k)) ∣ (a (p * N') : ℤ) - (a N' : ℤ) := by
    -- Cast both sums to ℤ and distribute inner sum
    have hcast_a : ∀ M : ℕ, (a M : ℤ) =
        ∑ r ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (r + 1),
          ((M.choose r * r.choose j : ℕ) : ℤ) ^ 3 := by
      intro M
      dsimp only [a]
      push_cast
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hcast_a (p * N'), hcast_a N']
    rw [sum_range_succ_mul_split p N' hp.pos]
    have hsplit_inner :
        ∑ r' ∈ Finset.range (N' + 1), ∑ j ∈ Finset.range (p * r' + 1),
            (((p * N').choose (p * r') * (p * r').choose j : ℕ) : ℤ) ^ 3 =
          (∑ r' ∈ Finset.range (N' + 1), ∑ j' ∈ Finset.range (r' + 1),
              (((p * N').choose (p * r') * (p * r').choose (p * j') : ℕ) : ℤ) ^ 3) +
            ∑ r' ∈ Finset.range (N' + 1),
              ∑ j ∈ (Finset.range (p * r' + 1)).filter (fun j => ¬ p ∣ j),
                (((p * N').choose (p * r') * (p * r').choose j : ℕ) : ℤ) ^ 3 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r' _ => ?_
      exact sum_range_succ_mul_split p r' hp.pos _
    rw [hsplit_inner]
    have hrearr :
        ((∑ r' ∈ Finset.range (N' + 1), ∑ j' ∈ Finset.range (r' + 1),
            (((p * N').choose (p * r') * (p * r').choose (p * j') : ℕ) : ℤ) ^ 3) +
          ∑ r' ∈ Finset.range (N' + 1),
            ∑ j ∈ (Finset.range (p * r' + 1)).filter (fun j => ¬ p ∣ j),
              (((p * N').choose (p * r') * (p * r').choose j : ℕ) : ℤ) ^ 3) +
          (∑ r ∈ (Finset.range (p * N' + 1)).filter (fun r => ¬ p ∣ r),
            ∑ j ∈ Finset.range (r + 1),
              (((p * N').choose r * r.choose j : ℕ) : ℤ) ^ 3) -
          (∑ r' ∈ Finset.range (N' + 1), ∑ j' ∈ Finset.range (r' + 1),
            ((N'.choose r' * r'.choose j' : ℕ) : ℤ) ^ 3) =
        (∑ r' ∈ Finset.range (N' + 1), ∑ j' ∈ Finset.range (r' + 1),
          ((((p * N').choose (p * r') * (p * r').choose (p * j') : ℕ) : ℤ) ^ 3 -
            ((N'.choose r' * r'.choose j' : ℕ) : ℤ) ^ 3)) +
        (∑ r' ∈ Finset.range (N' + 1),
          ∑ j ∈ (Finset.range (p * r' + 1)).filter (fun j => ¬ p ∣ j),
            (((p * N').choose (p * r') * (p * r').choose j : ℕ) : ℤ) ^ 3) +
        (∑ r ∈ (Finset.range (p * N' + 1)).filter (fun r => ¬ p ∣ r),
          ∑ j ∈ Finset.range (r + 1),
            (((p * N').choose r * r.choose j : ℕ) : ℤ) ^ 3) := by
      simp only [Finset.sum_sub_distrib]
      ring
    rw [hrearr]
    refine dvd_add (dvd_add ?_ ?_) ?_
    · -- Part 1: term-by-term congruence for (r', j')
      refine Finset.dvd_sum fun r' hr' => Finset.dvd_sum fun j' hj' => ?_
      have hr'_le : r' ≤ N' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr')
      have hj'_le : j' ≤ r' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj')
      obtain ⟨s, hs_le, hsr, hsj, hmin⟩ := exists_min_val_bounded (p := p) (k - 1) r' j'
      have hsN' : p ^ s ∣ N' := dvd_trans (pow_dvd_pow p hs_le) hN'_dvd
      rcases hsN' with ⟨a1, ha1⟩
      rcases hsr with ⟨b1, hb1⟩
      rcases hsj with ⟨b2, hb2⟩
      have hb1_le : b1 ≤ a1 := Nat.le_of_mul_le_mul_left (by rw [← ha1, ← hb1]; exact hr'_le) (pow_pos hp.pos s)
      have hb2_le : b2 ≤ b1 := Nat.le_of_mul_le_mul_left (by rw [← hb1, ← hb2]; exact hj'_le) (pow_pos hp.pos s)
      obtain ⟨D1, N1, hcop1, hmod1, hch1⟩ := choose_jacobsthal_witness (s := s) hp hp5 hb1_le
      obtain ⟨D2, N2, hcop2, hmod2, hch2⟩ := choose_jacobsthal_witness (s := s) hp hp5 hb2_le
      have hpr1 : p * N' = p ^ (s + 1) * a1 := by rw [ha1, pow_succ']; ring
      have hpr2 : p * r' = p ^ (s + 1) * b1 := by rw [hb1, pow_succ']; ring
      have hpr3 : p * j' = p ^ (s + 1) * b2 := by rw [hb2, pow_succ']; ring
      rw [← hpr1, ← hpr2, ← ha1, ← hb1] at hch1
      rw [← hpr2, ← hpr3, ← hb1, ← hb2] at hch2
      have hprod_eq :
          ((p * N').choose (p * r') * (p * r').choose (p * j')) * (D1 * D2) =
            (N'.choose r' * r'.choose j') * (N1 * N2) := by
        calc
          ((p * N').choose (p * r') * (p * r').choose (p * j')) * (D1 * D2)
              = ((p * N').choose (p * r') * D1) * ((p * r').choose (p * j') * D2) := by ring
          _ = (N'.choose r' * N1) * (r'.choose j' * N2) := by rw [hch1, hch2]
          _ = (N'.choose r' * r'.choose j') * (N1 * N2) := by ring
      have hcop12 : Nat.Coprime (D1 * D2) p := hcop1.mul_left hcop2
      have hmod12 : ((D1 * D2 : ℕ) : ZMod ((p ^ (s + 1)) ^ 3)) =
          ((N1 * N2 : ℕ) : ZMod ((p ^ (s + 1)) ^ 3)) := by
        push_cast; rw [hmod1, hmod2]
      -- Show p^(k - 1 - s) ∣ N'.choose r' * r'.choose j'
      have hY_dvd : p ^ (k - 1 - s) ∣ N'.choose r' * r'.choose j' := by
        rcases hmin with rfl | hnr | hnj
        · simp
        · have hr'_pos : 1 ≤ r' := Nat.pos_of_ne_zero (fun h0 => hnr (by rw [h0]; exact dvd_zero _))
          have h1 : r' * N'.choose r' = N' * (N' - 1).choose (r' - 1) :=
            mul_choose_eq_mul_choose_pred hr'_pos hr'_le
          have hdvd1 : p ^ (k - 1 - s) ∣ N'.choose r' :=
            pow_dvd_of_mul_eq hp (dvd_mul_of_dvd_left hN'_dvd _) hnr hs_le h1
          exact dvd_mul_of_dvd_left hdvd1 _
        · have hj'_pos : 1 ≤ j' := Nat.pos_of_ne_zero (fun h0 => hnj (by rw [h0]; exact dvd_zero _))
          have hr'_pos : 1 ≤ r' := le_trans hj'_pos hj'_le
          have h1 : r' * N'.choose r' = N' * (N' - 1).choose (r' - 1) :=
            mul_choose_eq_mul_choose_pred hr'_pos hr'_le
          have h2 : j' * r'.choose j' = r' * (r' - 1).choose (j' - 1) :=
            mul_choose_eq_mul_choose_pred hj'_pos hj'_le
          have hmul : j' * (N'.choose r' * r'.choose j') =
              N' * ((N' - 1).choose (r' - 1) * (r' - 1).choose (j' - 1)) := by
            calc
              j' * (N'.choose r' * r'.choose j') = N'.choose r' * (j' * r'.choose j') := by ring
              _ = N'.choose r' * (r' * (r' - 1).choose (j' - 1)) := by rw [h2]
              _ = (r' * N'.choose r') * (r' - 1).choose (j' - 1) := by ring
              _ = (N' * (N' - 1).choose (r' - 1)) * (r' - 1).choose (j' - 1) := by rw [h1]
              _ = _ := by ring
          exact pow_dvd_of_mul_eq hp (dvd_mul_of_dvd_left hN'_dvd _) hnj hs_le hmul
      have hcube := cube_sub_dvd_of_witness hY_dvd hcop12 hmod12 hprod_eq
      have hexp : 3 * (k - 1 - s) + 3 * (s + 1) = 3 * k := by omega
      rwa [hexp] at hcube
    · -- Part 2a: p ∣ r (= p * r') and ¬ p ∣ j
      refine Finset.dvd_sum fun r' hr' => Finset.dvd_sum fun j hj => ?_
      have hr'_le : r' ≤ N' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr')
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      have hj_le : j ≤ p * r' := Nat.lt_succ_iff.mp hj.1
      have hj_pos : 1 ≤ j := Nat.pos_of_ne_zero (fun h0 => hj.2 (by rw [h0]; exact dvd_zero _))
      have hpr_pos : 1 ≤ p * r' := le_trans hj_pos hj_le
      have hpr_le : p * r' ≤ p * N' := Nat.mul_le_mul_left p hr'_le
      have h1 : (p * r') * (p * N').choose (p * r') = (p * N') * (p * N' - 1).choose (p * r' - 1) :=
        mul_choose_eq_mul_choose_pred hpr_pos hpr_le
      have h2 : j * (p * r').choose j = (p * r') * (p * r' - 1).choose (j - 1) :=
        mul_choose_eq_mul_choose_pred hj_pos hj_le
      have hmul : j * ((p * N').choose (p * r') * (p * r').choose j) =
          (p * N') * ((p * N' - 1).choose (p * r' - 1) * (p * r' - 1).choose (j - 1)) := by
        calc
          j * ((p * N').choose (p * r') * (p * r').choose j)
              = (p * N').choose (p * r') * (j * (p * r').choose j) := by ring
          _ = (p * N').choose (p * r') * ((p * r') * (p * r' - 1).choose (j - 1)) := by rw [h2]
          _ = ((p * r') * (p * N').choose (p * r')) * (p * r' - 1).choose (j - 1) := by ring
          _ = ((p * N') * (p * N' - 1).choose (p * r' - 1)) * (p * r' - 1).choose (j - 1) := by rw [h1]
          _ = _ := by ring
      have hdvd : p ^ k ∣ (p * N').choose (p * r') * (p * r').choose j := by
        have h := pow_dvd_of_mul_eq (s := 0) hp (dvd_mul_of_dvd_left hN_dvd _) (by simpa using hj.2) (Nat.zero_le k) hmul
        simpa using h
      have hcube : (p ^ k) ^ 3 ∣ ((p * N').choose (p * r') * (p * r').choose j) ^ 3 :=
        pow_dvd_pow_of_dvd hdvd 3
      rw [← pow_mul, mul_comm k 3] at hcube
      exact_mod_cast hcube
    · -- Part 2b: ¬ p ∣ r
      refine Finset.dvd_sum fun r hr => Finset.dvd_sum fun j _ => ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      have hr_le : r ≤ p * N' := Nat.lt_succ_iff.mp hr.1
      have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero (fun h0 => hr.2 (by rw [h0]; exact dvd_zero _))
      have h1 : r * (p * N').choose r = (p * N') * (p * N' - 1).choose (r - 1) :=
        mul_choose_eq_mul_choose_pred hr_pos hr_le
      have hdvd1 : p ^ k ∣ (p * N').choose r := by
        have h := pow_dvd_of_mul_eq (s := 0) hp (dvd_mul_of_dvd_left hN_dvd _) (by simpa using hr.2) (Nat.zero_le k) h1
        simpa using h
      have hdvd : p ^ k ∣ (p * N').choose r * r.choose j := dvd_mul_of_dvd_left hdvd1 _
      have hcube : (p ^ k) ^ 3 ∣ ((p * N').choose r * r.choose j) ^ 3 :=
        pow_dvd_pow_of_dvd hdvd 3
      rw [← pow_mul, mul_comm k 3] at hcube
      exact_mod_cast hcube
  rw [hN_eq]
  exact Int.modEq_iff_dvd.mpr (by simpa using hmod_dvd.neg_right)

/-- Negative case: for `m ≥ 1, k ≥ 1`, `p ≥ 5` prime,
    `aInt (-(m * p^k)) ≡ aInt (-(m * p^(k-1))) [ZMOD p^(3*k)]`. -/
private lemma aInt_neg_supercongruence {p k m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hk : 1 ≤ k) (hm : 1 ≤ m) :
    aInt (-(m * p ^ k : ℤ)) ≡ aInt (-(m * p ^ (k - 1) : ℤ)) [ZMOD (p ^ (3 * k) : ℤ)] := by
  set N' := m * p ^ (k - 1) with hN'_def
  have hN'_pos : 1 ≤ N' := Nat.mul_pos hm (pow_pos hp.pos _)
  have hN_eq : m * p ^ k = p * N' := by
    have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    rw [hN'_def]
    conv_lhs => rw [hk1, pow_succ]
    ring
  have hN_pos : 1 ≤ p * N' := Nat.mul_pos hp.pos hN'_pos
  have hN'_dvd : p ^ (k - 1) ∣ N' := dvd_mul_left (p ^ (k - 1)) m
  have hN_dvd : p ^ k ∣ p * N' := by
    rw [← hN_eq]; exact dvd_mul_left (p ^ k) m
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hcast_neg : ∀ M : ℕ, 1 ≤ M → aInt (-(M : ℤ)) =
      ∑ r ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ r * (((M + r - 1).choose r * r.choose j : ℕ) : ℤ) ^ 3 := by
    intro M hM
    dsimp only [aInt]
    have hnot : ¬ (0 : ℤ) ≤ -(M : ℤ) := by omega
    rw [if_neg hnot]
    have htoNat : (- -(M : ℤ)).toNat = M := by simp
    rw [htoNat]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsign : ((-1 : ℤ) ^ r) ^ 3 = (-1 : ℤ) ^ r := by
      rw [← pow_mul, show r * 3 = r + 2 * r by ring, pow_add, pow_mul]
      norm_num
    push_cast
    calc
      ((-1 : ℤ) ^ r * ((M + r - 1).choose r : ℤ)) ^ 3 * (r.choose j : ℤ) ^ 3
          = ((-1 : ℤ) ^ r) ^ 3 * (((M + r - 1).choose r : ℤ) * (r.choose j : ℤ)) ^ 3 := by ring
      _ = (-1 : ℤ) ^ r * (((M + r - 1).choose r : ℤ) * (r.choose j : ℤ)) ^ 3 := by rw [hsign]
  have hlhs_eq : (-(m * p ^ k : ℤ)) = -((p * N' : ℕ) : ℤ) := by
    rw [← hN_eq]; push_cast; rfl
  have hrhs_eq : (-(m * p ^ (k - 1) : ℤ)) = -((N' : ℕ) : ℤ) := by
    rw [hN'_def]; push_cast; rfl
  rw [hlhs_eq, hrhs_eq, hcast_neg (p * N') hN_pos, hcast_neg N' hN'_pos]
  have hmod_dvd :
      ((p : ℤ) ^ (3 * k)) ∣
        (∑ r ∈ Finset.range (p * N' + 1), ∑ j ∈ Finset.range (r + 1),
          (-1 : ℤ) ^ r * (((p * N' + r - 1).choose r * r.choose j : ℕ) : ℤ) ^ 3) -
        (∑ r' ∈ Finset.range (N' + 1), ∑ j' ∈ Finset.range (r' + 1),
          (-1 : ℤ) ^ r' * (((N' + r' - 1).choose r' * r'.choose j' : ℕ) : ℤ) ^ 3) := by
    rw [sum_range_succ_mul_split p N' hp.pos]
    have hsplit_inner :
        ∑ r' ∈ Finset.range (N' + 1), ∑ j ∈ Finset.range (p * r' + 1),
            (-1 : ℤ) ^ (p * r') * (((p * N' + p * r' - 1).choose (p * r') * (p * r').choose j : ℕ) : ℤ) ^ 3 =
          (∑ r' ∈ Finset.range (N' + 1), ∑ j' ∈ Finset.range (r' + 1),
              (-1 : ℤ) ^ (p * r') * (((p * N' + p * r' - 1).choose (p * r') * (p * r').choose (p * j') : ℕ) : ℤ) ^ 3) +
            ∑ r' ∈ Finset.range (N' + 1),
              ∑ j ∈ (Finset.range (p * r' + 1)).filter (fun j => ¬ p ∣ j),
                (-1 : ℤ) ^ (p * r') * (((p * N' + p * r' - 1).choose (p * r') * (p * r').choose j : ℕ) : ℤ) ^ 3 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r' _ => ?_
      exact sum_range_succ_mul_split p r' hp.pos _
    rw [hsplit_inner]
    have hrearr :
        ((∑ r' ∈ Finset.range (N' + 1), ∑ j' ∈ Finset.range (r' + 1),
            (-1 : ℤ) ^ (p * r') * (((p * N' + p * r' - 1).choose (p * r') * (p * r').choose (p * j') : ℕ) : ℤ) ^ 3) +
          ∑ r' ∈ Finset.range (N' + 1),
            ∑ j ∈ (Finset.range (p * r' + 1)).filter (fun j => ¬ p ∣ j),
              (-1 : ℤ) ^ (p * r') * (((p * N' + p * r' - 1).choose (p * r') * (p * r').choose j : ℕ) : ℤ) ^ 3) +
          (∑ r ∈ (Finset.range (p * N' + 1)).filter (fun r => ¬ p ∣ r),
            ∑ j ∈ Finset.range (r + 1),
              (-1 : ℤ) ^ r * (((p * N' + r - 1).choose r * r.choose j : ℕ) : ℤ) ^ 3) -
          (∑ r' ∈ Finset.range (N' + 1), ∑ j' ∈ Finset.range (r' + 1),
            (-1 : ℤ) ^ r' * (((N' + r' - 1).choose r' * r'.choose j' : ℕ) : ℤ) ^ 3) =
        (∑ r' ∈ Finset.range (N' + 1), ∑ j' ∈ Finset.range (r' + 1),
          (-1 : ℤ) ^ r' *
            ((((p * N' + p * r' - 1).choose (p * r') * (p * r').choose (p * j') : ℕ) : ℤ) ^ 3 -
              (((N' + r' - 1).choose r' * r'.choose j' : ℕ) : ℤ) ^ 3)) +
        (∑ r' ∈ Finset.range (N' + 1),
          ∑ j ∈ (Finset.range (p * r' + 1)).filter (fun j => ¬ p ∣ j),
            (-1 : ℤ) ^ (p * r') * (((p * N' + p * r' - 1).choose (p * r') * (p * r').choose j : ℕ) : ℤ) ^ 3) +
        (∑ r ∈ (Finset.range (p * N' + 1)).filter (fun r => ¬ p ∣ r),
          ∑ j ∈ Finset.range (r + 1),
            (-1 : ℤ) ^ r * (((p * N' + r - 1).choose r * r.choose j : ℕ) : ℤ) ^ 3) := by
      have hsign_pr : ∀ r' : ℕ, (-1 : ℤ) ^ (p * r') = (-1 : ℤ) ^ r' := by
        intro r'
        rw [pow_mul, hp_odd.neg_one_pow]
      have h1 :
          (∑ r' ∈ Finset.range (N' + 1), ∑ j' ∈ Finset.range (r' + 1),
              (-1 : ℤ) ^ (p * r') * (((p * N' + p * r' - 1).choose (p * r') * (p * r').choose (p * j') : ℕ) : ℤ) ^ 3) -
          (∑ r' ∈ Finset.range (N' + 1), ∑ j' ∈ Finset.range (r' + 1),
              (-1 : ℤ) ^ r' * (((N' + r' - 1).choose r' * r'.choose j' : ℕ) : ℤ) ^ 3) =
          ∑ r' ∈ Finset.range (N' + 1), ∑ j' ∈ Finset.range (r' + 1),
            (-1 : ℤ) ^ r' *
              ((((p * N' + p * r' - 1).choose (p * r') * (p * r').choose (p * j') : ℕ) : ℤ) ^ 3 -
                (((N' + r' - 1).choose r' * r'.choose j' : ℕ) : ℤ) ^ 3) := by
        simp only [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun j' _ => ?_
        rw [hsign_pr r']; ring
      linarith
    rw [hrearr]
    refine dvd_add (dvd_add ?_ ?_) ?_
    · -- Part 1: term-by-term congruence for (r', j')
      refine Finset.dvd_sum fun r' _ => Finset.dvd_sum fun j' hj' => ?_
      refine dvd_mul_of_dvd_right ?_ _
      have hj'_le : j' ≤ r' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj')
      obtain ⟨s, hs_le, hsr, hsj, hmin⟩ := exists_min_val_bounded (p := p) (k - 1) r' j'
      have hsN' : p ^ s ∣ N' := dvd_trans (pow_dvd_pow p hs_le) hN'_dvd
      rcases hsN' with ⟨a1, ha1⟩
      rcases hsr with ⟨b1, hb1⟩
      rcases hsj with ⟨b2, hb2⟩
      have ha1_pos : 1 ≤ a1 := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at ha1; omega)
      have hb2_le : b2 ≤ b1 := Nat.le_of_mul_le_mul_left (by rw [← hb1, ← hb2]; exact hj'_le) (pow_pos hp.pos s)
      obtain ⟨D1, N1, hcop1, hmod1, hch1⟩ := choose_pred_jacobsthal_witness (s := s) (b := b1) hp hp5 ha1_pos
      obtain ⟨D2, N2, hcop2, hmod2, hch2⟩ := choose_jacobsthal_witness (s := s) hp hp5 hb2_le
      have hpr1 : p * N' = p ^ (s + 1) * a1 := by rw [ha1, pow_succ']; ring
      have hpr2 : p * r' = p ^ (s + 1) * b1 := by rw [hb1, pow_succ']; ring
      have hpr3 : p * j' = p ^ (s + 1) * b2 := by rw [hb2, pow_succ']; ring
      rw [← hpr1, ← hpr2, ← ha1, ← hb1] at hch1
      rw [← hpr2, ← hpr3, ← hb1, ← hb2] at hch2
      have hprod_eq :
          ((p * N' + p * r' - 1).choose (p * r') * (p * r').choose (p * j')) * (D1 * D2) =
            ((N' + r' - 1).choose r' * r'.choose j') * (N1 * N2) := by
        calc
          ((p * N' + p * r' - 1).choose (p * r') * (p * r').choose (p * j')) * (D1 * D2)
              = ((p * N' + p * r' - 1).choose (p * r') * D1) * ((p * r').choose (p * j') * D2) := by ring
          _ = ((N' + r' - 1).choose r' * N1) * (r'.choose j' * N2) := by rw [hch1, hch2]
          _ = ((N' + r' - 1).choose r' * r'.choose j') * (N1 * N2) := by ring
      have hcop12 : Nat.Coprime (D1 * D2) p := hcop1.mul_left hcop2
      have hmod12 : ((D1 * D2 : ℕ) : ZMod ((p ^ (s + 1)) ^ 3)) =
          ((N1 * N2 : ℕ) : ZMod ((p ^ (s + 1)) ^ 3)) := by
        push_cast; rw [hmod1, hmod2]
      have hY_dvd : p ^ (k - 1 - s) ∣ (N' + r' - 1).choose r' * r'.choose j' := by
        rcases hmin with rfl | hnr | hnj
        · simp
        · have hr'_pos : 1 ≤ r' := Nat.pos_of_ne_zero (fun h0 => hnr (by rw [h0]; exact dvd_zero _))
          have h1 : r' * (N' + r' - 1).choose r' = N' * (N' + r' - 1).choose (r' - 1) :=
            mul_choose_pred_eq_mul hN'_pos hr'_pos
          have hdvd1 : p ^ (k - 1 - s) ∣ (N' + r' - 1).choose r' :=
            pow_dvd_of_mul_eq hp (dvd_mul_of_dvd_left hN'_dvd _) hnr hs_le h1
          exact dvd_mul_of_dvd_left hdvd1 _
        · have hj'_pos : 1 ≤ j' := Nat.pos_of_ne_zero (fun h0 => hnj (by rw [h0]; exact dvd_zero _))
          have hr'_pos : 1 ≤ r' := le_trans hj'_pos hj'_le
          have h1 : r' * (N' + r' - 1).choose r' = N' * (N' + r' - 1).choose (r' - 1) :=
            mul_choose_pred_eq_mul hN'_pos hr'_pos
          have h2 : j' * r'.choose j' = r' * (r' - 1).choose (j' - 1) :=
            mul_choose_eq_mul_choose_pred hj'_pos hj'_le
          have hmul : j' * ((N' + r' - 1).choose r' * r'.choose j') =
              N' * ((N' + r' - 1).choose (r' - 1) * (r' - 1).choose (j' - 1)) := by
            calc
              j' * ((N' + r' - 1).choose r' * r'.choose j')
                  = (N' + r' - 1).choose r' * (j' * r'.choose j') := by ring
              _ = (N' + r' - 1).choose r' * (r' * (r' - 1).choose (j' - 1)) := by rw [h2]
              _ = (r' * (N' + r' - 1).choose r') * (r' - 1).choose (j' - 1) := by ring
              _ = (N' * (N' + r' - 1).choose (r' - 1)) * (r' - 1).choose (j' - 1) := by rw [h1]
              _ = _ := by ring
          exact pow_dvd_of_mul_eq hp (dvd_mul_of_dvd_left hN'_dvd _) hnj hs_le hmul
      have hcube := cube_sub_dvd_of_witness hY_dvd hcop12 hmod12 hprod_eq
      have hexp : 3 * (k - 1 - s) + 3 * (s + 1) = 3 * k := by omega
      rwa [hexp] at hcube
    · -- Part 2a: p ∣ r (= p * r') and ¬ p ∣ j
      refine Finset.dvd_sum fun r' _ => Finset.dvd_sum fun j hj => ?_
      refine dvd_mul_of_dvd_right ?_ _
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      have hj_le : j ≤ p * r' := Nat.lt_succ_iff.mp hj.1
      have hj_pos : 1 ≤ j := Nat.pos_of_ne_zero (fun h0 => hj.2 (by rw [h0]; exact dvd_zero _))
      have hpr_pos : 1 ≤ p * r' := le_trans hj_pos hj_le
      have h1 : (p * r') * (p * N' + p * r' - 1).choose (p * r') =
          (p * N') * (p * N' + p * r' - 1).choose (p * r' - 1) :=
        mul_choose_pred_eq_mul hN_pos hpr_pos
      have h2 : j * (p * r').choose j = (p * r') * (p * r' - 1).choose (j - 1) :=
        mul_choose_eq_mul_choose_pred hj_pos hj_le
      have hmul : j * ((p * N' + p * r' - 1).choose (p * r') * (p * r').choose j) =
          (p * N') * ((p * N' + p * r' - 1).choose (p * r' - 1) * (p * r' - 1).choose (j - 1)) := by
        calc
          j * ((p * N' + p * r' - 1).choose (p * r') * (p * r').choose j)
              = (p * N' + p * r' - 1).choose (p * r') * (j * (p * r').choose j) := by ring
          _ = (p * N' + p * r' - 1).choose (p * r') * ((p * r') * (p * r' - 1).choose (j - 1)) := by rw [h2]
          _ = ((p * r') * (p * N' + p * r' - 1).choose (p * r')) * (p * r' - 1).choose (j - 1) := by ring
          _ = ((p * N') * (p * N' + p * r' - 1).choose (p * r' - 1)) * (p * r' - 1).choose (j - 1) := by rw [h1]
          _ = _ := by ring
      have hdvd : p ^ k ∣ (p * N' + p * r' - 1).choose (p * r') * (p * r').choose j := by
        have h := pow_dvd_of_mul_eq (s := 0) hp (dvd_mul_of_dvd_left hN_dvd _) (by simpa using hj.2) (Nat.zero_le k) hmul
        simpa using h
      have hcube : (p ^ k) ^ 3 ∣ ((p * N' + p * r' - 1).choose (p * r') * (p * r').choose j) ^ 3 :=
        pow_dvd_pow_of_dvd hdvd 3
      rw [← pow_mul, mul_comm k 3] at hcube
      exact_mod_cast hcube
    · -- Part 2b: ¬ p ∣ r
      refine Finset.dvd_sum fun r hr => Finset.dvd_sum fun j _ => ?_
      refine dvd_mul_of_dvd_right ?_ _
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero (fun h0 => hr.2 (by rw [h0]; exact dvd_zero _))
      have h1 : r * (p * N' + r - 1).choose r = (p * N') * (p * N' + r - 1).choose (r - 1) :=
        mul_choose_pred_eq_mul hN_pos hr_pos
      have hdvd1 : p ^ k ∣ (p * N' + r - 1).choose r := by
        have h := pow_dvd_of_mul_eq (s := 0) hp (dvd_mul_of_dvd_left hN_dvd _) (by simpa using hr.2) (Nat.zero_le k) h1
        simpa using h
      have hdvd : p ^ k ∣ (p * N' + r - 1).choose r * r.choose j := dvd_mul_of_dvd_left hdvd1 _
      have hcube : (p ^ k) ^ 3 ∣ ((p * N' + r - 1).choose r * r.choose j) ^ 3 :=
        pow_dvd_pow_of_dvd hdvd 3
      rw [← pow_mul, mul_comm k 3] at hcube
      exact_mod_cast hcube
  exact Int.modEq_iff_dvd.mpr (by simpa using hmod_dvd.neg_right)

end ElementarySupercongruence

/--
Conjecture (Peter Bala, 2022):
The supercongruences `a(n * p^k) ≡ a(n * p^(k-1)) [ZMOD p^(3*k)]` hold
for the integer-indexed extension `aInt` for all `n ∈ ℤ \ {0}`, primes `p ≥ 5`,
and `k ≥ 1`.
(Verbatim signature from `FormalConjectures/OEIS/141057.lean`.)
-/
theorem conjecture2 (p k : ℕ) (n : ℤ) (hp : p.Prime) (h_p_ge_5 : 5 ≤ p) (h_k_pos : 1 ≤ k)
    (hn : n ≠ 0) :
    aInt (n * (p ^ k : ℤ)) ≡ aInt (n * (p ^ (k - 1) : ℤ)) [ZMOD (p ^ (3 * k) : ℤ)] := by
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · set m : ℕ := (-n).toNat with hm_def
    have hm_pos : 1 ≤ m := by omega
    have hn_eq : n = -(m : ℤ) := by omega
    rw [hn_eq]
    have h1 : -(m : ℤ) * (p ^ k : ℤ) = -(m * p ^ k : ℤ) := by ring
    have h2 : -(m : ℤ) * (p ^ (k - 1) : ℤ) = -(m * p ^ (k - 1) : ℤ) := by ring
    rw [h1, h2]
    exact aInt_neg_supercongruence hp h_p_ge_5 h_k_pos hm_pos
  · set m : ℕ := n.toNat with hm_def
    have hm_pos : 1 ≤ m := by omega
    have hn_eq : n = (m : ℤ) := by omega
    rw [hn_eq]
    have haInt_nat : ∀ M : ℕ, aInt (M : ℤ) = (a M : ℤ) := by
      intro M
      dsimp only [aInt, a]
      rw [if_pos (Int.natCast_nonneg M)]
      simp
    have h1 : (m : ℤ) * (p ^ k : ℤ) = ((m * p ^ k : ℕ) : ℤ) := by push_cast; rfl
    have h2 : (m : ℤ) * (p ^ (k - 1) : ℤ) = ((m * p ^ (k - 1) : ℕ) : ℤ) := by push_cast; rfl
    rw [h1, h2, haInt_nat, haInt_nat]
    exact a_pos_supercongruence hp h_p_ge_5 h_k_pos

end OeisA141057
