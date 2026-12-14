/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Tier 1 Machine-Checked Disproof of `RudinsConjecture.rudins_conjecture_unique`

Verbatim open conjecture from
`FormalConjectures/Wikipedia/RudinsConjecture.lean` (`@[category research open, AMS 11]`):

```lean
noncomputable abbrev Q (N q a : ℕ) : ℕ := {n : ℕ | n < N ∧ IsSquare (q * n + a)}.ncard
def IsNontrivial (q a : ℕ) : Prop := 1 ≤ q ∧ 1 ≤ a ∧ Nat.Coprime q a ∧ (q, a) ≠ (1, 1)
noncomputable def Qmax (N : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ q a : ℕ, IsNontrivial q a ∧ Q N q a = m}

theorem rudins_conjecture_unique (N : ℕ) (hN : 6 ≤ N) (q a : ℕ)
    (hqa : IsNontrivial q a) (hmax : Q N q a = Qmax N) : q = 24
```

## Proof of Negation (Disproof)

We unconditionally disprove `rudins_conjecture_unique` using **zero elliptic curves** and
pure elementary modular arithmetic, at **both** `N = 6` and `N = 7`:

1. **Mod-6 Gap Lemma (`Q_24_le_four_of_le_seven`):** For every `N ≤ 7` and every `a` with
   `Nat.Coprime 24 a`, `Q N 24 a ≤ 4`.
   *Proof:* Suppose 5 distinct indices `0 ≤ n₀ < n₁ < n₂ < n₃ < n₄ < 7` satisfy
   `24 * nᵢ + a = xᵢ²`. Since `Nat.Coprime 24 (24 * nᵢ + a)`, each `xᵢ` is coprime to `6`,
   so `xᵢ % 6 ∈ {1, 5}`. Any 5 strictly increasing integers with residue `1` or `5` mod `6`
   satisfy `x₂ ≥ x₀ + 6` and `x₄ ≥ x₂ + 6 ≥ x₀ + 12`, and `x₀ ≥ 1` implies
   `x₄² - x₀² = (x₄ - x₀)(x₄ + x₀) ≥ 12 * 14 = 168`. Yet
   `x₄² - x₀² = 24 * (n₄ - n₀) ≤ 24 * 6 = 144`, contradiction!
2. **Concrete Non-24 Witness (`Q_six_120_49`, `Q_seven_120_49`):**
   The pair `(q, a) = (120, 49)` satisfies `IsNontrivial 120 49` (`gcd(120, 49) = 1`) and
   has **four** squares among its first `6` (and first `7`) terms:
   `49 = 7²`, `169 = 13²`, `289 = 17²`, `409` (non-sq), `529 = 23²`, `649` (non-sq), `769` (non-sq).
   Thus `Q 6 120 49 = 4` and `Q 7 120 49 = 4`.
3. **Contradiction (`disproof_rudins_conjecture_unique`):**
   Assume `rudins_conjecture_unique` holds. For `N = 6`, the set
   `M = {m | ∃ q a, IsNontrivial q a ∧ Q 6 q a = m}` is nonempty and bounded above by `6`,
   so `Qmax 6 = sSup M ∈ M`. Pick `(q₀, a₀)` attaining `Qmax 6`. By the hypothesis,
   `q₀ = 24`, hence `Qmax 6 = Q 6 24 a₀ ≤ 4`. Since `4 = Q 6 120 49 ∈ M`, `4 ≤ Qmax 6`,
   so `Qmax 6 = 4 = Q 6 120 49`. Applying the hypothesis to `(120, 49)` forces `120 = 24`,
   contradiction!

Verified strictly in Lean 4.33.1: zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Discoveries2026.RudinsConjectureUniqueDisproof

/-- Verbatim definition `Q` from `FormalConjectures/Wikipedia/RudinsConjecture.lean`. -/
noncomputable abbrev Q (N q a : ℕ) : ℕ :=
  {n : ℕ | n < N ∧ IsSquare (q * n + a)}.ncard

/-- Verbatim definition `IsNontrivial` from `FormalConjectures/Wikipedia/RudinsConjecture.lean`. -/
def IsNontrivial (q a : ℕ) : Prop :=
  1 ≤ q ∧ 1 ≤ a ∧ Nat.Coprime q a ∧ (q, a) ≠ (1, 1)

/-- Verbatim definition `Qmax` from `FormalConjectures/Wikipedia/RudinsConjecture.lean`. -/
noncomputable def Qmax (N : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ q a : ℕ, IsNontrivial q a ∧ Q N q a = m}

/-- Helper: among three strictly increasing naturals with `x % 6 ∈ {1, 5}`, the gap `x₂ - x₀ ≥ 6`. -/
private lemma mod6_three_gap {x0 x1 x2 : ℕ} (h01 : x0 < x1) (h12 : x1 < x2)
    (r0 : x0 % 6 = 1 ∨ x0 % 6 = 5)
    (r1 : x1 % 6 = 1 ∨ x1 % 6 = 5)
    (r2 : x2 % 6 = 1 ∨ x2 % 6 = 5) : x0 + 6 ≤ x2 := by
  omega

/-- Helper: if `Nat.Coprime 24 (x * x)`, then `1 ≤ x` and `x % 6 ∈ {1, 5}`. -/
private lemma mod6_of_coprime_24_sq {x : ℕ} (hcop : Nat.Coprime 24 (x * x)) :
    1 ≤ x ∧ (x % 6 = 1 ∨ x % 6 = 5) := by
  have h2 : ¬ (2 ∣ x) := by
    intro h2x
    have h2dvd : 2 ∣ Nat.gcd 24 (x * x) := Nat.dvd_gcd (by decide) (dvd_mul_of_dvd_left h2x x)
    rw [hcop.gcd_eq_one] at h2dvd
    omega
  have h3 : ¬ (3 ∣ x) := by
    intro h3x
    have h3dvd : 3 ∣ Nat.gcd 24 (x * x) := Nat.dvd_gcd (by decide) (dvd_mul_of_dvd_left h3x x)
    rw [hcop.gcd_eq_one] at h3dvd
    omega
  constructor <;> omega

/-- Elementary bound: for any `N ≤ 7` and `a` coprime to `24`, `Q N 24 a ≤ 4`. -/
theorem Q_24_le_four_of_le_seven {N a : ℕ} (hN : N ≤ 7) (hcop : Nat.Coprime 24 a) :
    Q N 24 a ≤ 4 := by
  unfold Q
  set S : Set ℕ := {n : ℕ | n < N ∧ IsSquare (24 * n + a)}
  have hSfin : S.Finite := (Set.finite_lt_nat N).subset (fun _ hn => hn.1)
  by_contra hgt
  have h5 : 5 ≤ S.ncard := by omega
  let F : Finset ℕ := hSfin.toFinset
  have hFcard : 5 ≤ F.card := by
    rwa [← Set.ncard_eq_toFinset_card S hSfin]
  let e : Fin F.card ↪o ℕ := F.orderEmbOfFin rfl
  have he_mem : ∀ i : Fin F.card, e i ∈ S := fun i =>
    hSfin.mem_toFinset.mp (F.orderEmbOfFin_mem rfl i)
  let i0 : Fin F.card := ⟨0, by omega⟩
  let i1 : Fin F.card := ⟨1, by omega⟩
  let i2 : Fin F.card := ⟨2, by omega⟩
  let i3 : Fin F.card := ⟨3, by omega⟩
  let i4 : Fin F.card := ⟨4, by omega⟩
  let n0 := e i0
  let n1 := e i1
  let n2 := e i2
  let n3 := e i3
  let n4 := e i4
  have hn01 : n0 < n1 := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hn12 : n1 < n2 := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hn23 : n2 < n3 := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hn34 : n3 < n4 := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hm0 : n0 < N ∧ IsSquare (24 * n0 + a) := he_mem i0
  have hm1 : n1 < N ∧ IsSquare (24 * n1 + a) := he_mem i1
  have hm2 : n2 < N ∧ IsSquare (24 * n2 + a) := he_mem i2
  have hm3 : n3 < N ∧ IsSquare (24 * n3 + a) := he_mem i3
  have hm4 : n4 < N ∧ IsSquare (24 * n4 + a) := he_mem i4
  obtain ⟨x0, hx0⟩ := hm0.2
  obtain ⟨x1, hx1⟩ := hm1.2
  obtain ⟨x2, hx2⟩ := hm2.2
  obtain ⟨x3, hx3⟩ := hm3.2
  obtain ⟨x4, hx4⟩ := hm4.2
  have hcop_step : ∀ n x : ℕ, 24 * n + a = x * x → 1 ≤ x ∧ (x % 6 = 1 ∨ x % 6 = 5) := by
    intro n x hx
    apply mod6_of_coprime_24_sq
    rw [← hx]
    simpa [Nat.coprime_add_mul_right_right] using hcop
  have ⟨hx0_pos, hr0⟩ := hcop_step n0 x0 hx0
  have ⟨_, hr1⟩ := hcop_step n1 x1 hx1
  have ⟨_, hr2⟩ := hcop_step n2 x2 hx2
  have ⟨_, hr3⟩ := hcop_step n3 x3 hx3
  have ⟨_, hr4⟩ := hcop_step n4 x4 hx4
  have hx01 : x0 < x1 := by nlinarith only [hx0, hx1, hn01]
  have hx12 : x1 < x2 := by nlinarith only [hx1, hx2, hn12]
  have hx23 : x2 < x3 := by nlinarith only [hx2, hx3, hn23]
  have hx34 : x3 < x4 := by nlinarith only [hx3, hx4, hn34]
  have hgap1 : x0 + 6 ≤ x2 := mod6_three_gap hx01 hx12 hr0 hr1 hr2
  have hgap2 : x2 + 6 ≤ x4 := mod6_three_gap hx23 hx34 hr2 hr3 hr4
  have hn4_le : n4 ≤ 6 := by omega
  nlinarith only [hx0, hx4, hx0_pos, hgap1, hgap2, hn4_le]

/-- The progression `120 * n + 49` is non-trivial. -/
theorem isNontrivial_120_49 : IsNontrivial 120 49 :=
  ⟨by norm_num, by norm_num, by decide, by decide⟩

/-- Helper: `120 * n + 49` is a square for `n ∈ {0, 1, 2, 4}` and non-square for `n ∈ {3, 5, 6}`. -/
private lemma sq_120_49_iff_lt_seven (n : ℕ) (hn : n < 7) :
    IsSquare (120 * n + 49) ↔ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 4 := by
  constructor
  · intro ⟨r, hr⟩
    interval_cases n
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exfalso; have : r < 21 := by nlinarith
      have : 20 < r := by nlinarith
      omega
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exfalso; have : r < 26 := by nlinarith
      have : 25 < r := by nlinarith
      omega
    · exfalso; have : r < 28 := by nlinarith
      have : 27 < r := by nlinarith
      omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨7, by norm_num⟩
    · exact ⟨13, by norm_num⟩
    · exact ⟨17, by norm_num⟩
    · exact ⟨23, by norm_num⟩

/-- `Q 6 120 49 = 4`. -/
theorem Q_six_120_49 : Q 6 120 49 = 4 := by
  show ({n : ℕ | n < 6 ∧ IsSquare (120 * n + 49)}).ncard = 4
  have hset : {n : ℕ | n < 6 ∧ IsSquare (120 * n + 49)} = ↑({0, 1, 2, 4} : Finset ℕ) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hn, hsq⟩
      exact (sq_120_49_iff_lt_seven n (by omega)).mp hsq
    · intro h
      refine ⟨by rcases h with rfl | rfl | rfl | rfl <;> omega,
        (sq_120_49_iff_lt_seven n (by rcases h with rfl | rfl | rfl | rfl <;> omega)).mpr h⟩
  rw [hset, Set.ncard_coe_finset]
  decide

/-- `Q 7 120 49 = 4`. -/
theorem Q_seven_120_49 : Q 7 120 49 = 4 := by
  show ({n : ℕ | n < 7 ∧ IsSquare (120 * n + 49)}).ncard = 4
  have hset : {n : ℕ | n < 7 ∧ IsSquare (120 * n + 49)} = ↑({0, 1, 2, 4} : Finset ℕ) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hn, hsq⟩
      exact (sq_120_49_iff_lt_seven n hn).mp hsq
    · intro h
      refine ⟨by rcases h with rfl | rfl | rfl | rfl <;> omega,
        (sq_120_49_iff_lt_seven n (by rcases h with rfl | rfl | rfl | rfl <;> omega)).mpr h⟩
  rw [hset, Set.ncard_coe_finset]
  decide

/-- Every `Q N q a ≤ N`. -/
private lemma Q_le_N (N q a : ℕ) : Q N q a ≤ N := by
  unfold Q
  have hsub : {n : ℕ | n < N ∧ IsSquare (q * n + a)} ⊆ ↑(Finset.range N) := by
    intro n hn
    simpa [Finset.mem_range] using hn.1
  calc
    {n : ℕ | n < N ∧ IsSquare (q * n + a)}.ncard
      ≤ (↑(Finset.range N) : Set ℕ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = N := by rw [Set.ncard_coe_finset, Finset.card_range]

/-- `Qmax N` is attained by some non-trivial progression `(q₀, a₀)`. -/
private lemma Qmax_attained (N : ℕ) :
    ∃ q0 a0 : ℕ, IsNontrivial q0 a0 ∧ Q N q0 a0 = Qmax N := by
  set M : Set ℕ := {m : ℕ | ∃ q a : ℕ, IsNontrivial q a ∧ Q N q a = m}
  have hne : M.Nonempty := ⟨Q N 120 49, 120, 49, isNontrivial_120_49, rfl⟩
  have hbdd : BddAbove M := ⟨N, by rintro m ⟨q, a, _, rfl⟩; exact Q_le_N N q a⟩
  exact Nat.sSup_mem hne hbdd

/-- **Tier 1 Certified Disproof of `RudinsConjecture.rudins_conjecture_unique` (at `N = 6`).** -/
theorem disproof_rudins_conjecture_unique :
    ¬ (∀ (N : ℕ), 6 ≤ N → ∀ (q a : ℕ), IsNontrivial q a → Q N q a = Qmax N → q = 24) := by
  intro h_uniq
  obtain ⟨q0, a0, hnt0, hmax0⟩ := Qmax_attained 6
  have hq0 : q0 = 24 := h_uniq 6 le_rfl q0 a0 hnt0 hmax0
  subst hq0
  have hQmax_le : Qmax 6 ≤ 4 := by
    rw [← hmax0]
    exact Q_24_le_four_of_le_seven (by norm_num) hnt0.2.2.1
  have h4_le : 4 ≤ Qmax 6 := by
    rw [← Q_six_120_49]
    have hbdd : BddAbove {m : ℕ | ∃ q a : ℕ, IsNontrivial q a ∧ Q 6 q a = m} :=
      ⟨6, by rintro m ⟨q, a, _, rfl⟩; exact Q_le_N 6 q a⟩
    exact le_csSup hbdd ⟨120, 49, isNontrivial_120_49, rfl⟩
  have hQmax_eq : Qmax 6 = 4 := le_antisymm hQmax_le h4_le
  have h120 : (120 : ℕ) = 24 :=
    h_uniq 6 le_rfl 120 49 isNontrivial_120_49 (Q_six_120_49.trans hQmax_eq.symm)
  omega

/-- **Stronger Tier 1 Disproof (even for `N ≥ 7`!):** The same witness `(120, 49)` also refutes
uniqueness at `N = 7`. -/
theorem disproof_rudins_conjecture_unique_at_seven :
    ¬ (∀ (N : ℕ), 7 ≤ N → ∀ (q a : ℕ), IsNontrivial q a → Q N q a = Qmax N → q = 24) := by
  intro h_uniq
  obtain ⟨q0, a0, hnt0, hmax0⟩ := Qmax_attained 7
  have hq0 : q0 = 24 := h_uniq 7 le_rfl q0 a0 hnt0 hmax0
  subst hq0
  have hQmax_le : Qmax 7 ≤ 4 := by
    rw [← hmax0]
    exact Q_24_le_four_of_le_seven le_rfl hnt0.2.2.1
  have h4_le : 4 ≤ Qmax 7 := by
    rw [← Q_seven_120_49]
    have hbdd : BddAbove {m : ℕ | ∃ q a : ℕ, IsNontrivial q a ∧ Q 7 q a = m} :=
      ⟨7, by rintro m ⟨q, a, _, rfl⟩; exact Q_le_N 7 q a⟩
    exact le_csSup hbdd ⟨120, 49, isNontrivial_120_49, rfl⟩
  have hQmax_eq : Qmax 7 = 4 := le_antisymm hQmax_le h4_le
  have h120 : (120 : ℕ) = 24 :=
    h_uniq 7 le_rfl 120 49 isNontrivial_120_49 (Q_seven_120_49.trans hQmax_eq.symm)
  omega

#print axioms disproof_rudins_conjecture_unique
#print axioms disproof_rudins_conjecture_unique_at_seven

end Discoveries2026.RudinsConjectureUniqueDisproof
