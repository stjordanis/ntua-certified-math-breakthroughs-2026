/-
Wave-15 Pure-Lean 4.33.1 Miner H — Corpus Module #107
Target: Kourovka Notebook 21st Edition (2026), Problem 21.43 (M. Deaconescu)
Status: Tier-1 Verbatim Counterexample Disproof + Arbitrary-Density Strengthening (1 - ε)

References:
- Kourovka Notebook, 21st Edition (2026), Problem 21.43 (M. Deaconescu):
  "Conjecture: Suppose that for a fixed positive integer k at least half of the elements of a
   finite group G have order k. Then G is solvable."
- Counterexample family: L. Tae Young (Letter of 9 January 2026); R. McCulloch & L. Tae Young,
  arXiv:2602.19340 (2026): G_N = (A_5)^N has order 60^N, is non-solvable for every N ≥ 1, and
  contains exactly 60^N - 45^N - 40^N - 36^N + 25^N + 21^N + 16^N - 1 elements of order 30,
  exceeding 1/2 of the group already at N = 5 (445,104,000 / 777,600,000 ≈ 0.5724) and tending
  to 1 as N → ∞.

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, zero warnings.
-/

import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace Wave15.Kourovka21_43DeaconescuDisproof

open Finset Equiv

abbrev A5 := alternatingGroup (Fin 5)

/-! ## Section 1: Non-Solvability of `A5` and `Fin N → A5` for all `N ≥ 1` -/

/-- `A₅` is not solvable: since `A₅ = ker(sign : S₅ →* ℤˣ)` and `ℤˣ` is abelian (hence solvable),
    solvability of `A₅` would force `S₅` to be solvable, contradicting
    `Equiv.Perm.not_isSolvable_fin_5`. -/
theorem not_isSolvable_A5 : ¬ Group.IsSolvable A5 := by
  intro hsolv
  have hker : Equiv.Perm.sign.ker ≤ (A5.subtype).range := by
    intro x hx
    exact ⟨⟨x, hx⟩, rfl⟩
  have hS5 : Group.IsSolvable (Perm (Fin 5)) :=
    @Group.isSolvable_of_ker_le_range _ _ _ _ _ _ A5.subtype Equiv.Perm.sign hker hsolv inferInstance
  exact Equiv.Perm.not_isSolvable_fin_5 hS5

/-- For every `N ≥ 1`, the direct power `Fin N → A₅` is non-solvable. -/
theorem not_isSolvable_pow_A5 {N : ℕ} (hN : 0 < N) : ¬ Group.IsSolvable (Fin N → A5) := by
  intro hsolv
  let proj : (Fin N → A5) →* A5 := Pi.evalMonoidHom (fun _ : Fin N => A5) ⟨0, hN⟩
  have hsurj : Function.Surjective proj := fun g => ⟨fun _ => g, rfl⟩
  exact not_isSolvable_A5 (@Group.isSolvable_of_surjective _ _ _ _ proj hsurj hsolv)

/-- Exact order of `A₅`: `|A₅| = 60`. -/
theorem card_A5 : Fintype.card A5 = 60 := by
  rw [card_alternatingGroup]
  decide

/-! ## Section 2: Exact Element-Order Partition of `A₅` (1, 15, 20, 24) -/

/-- Index set for the 15 double transpositions `(a b)(c d)` in `A₅`. -/
def T2 : Finset (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  Finset.univ.filter (fun p =>
    p.1 < p.2.1 ∧ p.2.2.1 < p.2.2.2 ∧ p.1 < p.2.2.1 ∧ p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2)

/-- Index set for the 20 3-cycles `(a b c)` in `A₅`. -/
def T3 : Finset (Fin 5 × Fin 5 × Fin 5) :=
  Finset.univ.filter (fun p => p.1 < p.2.1 ∧ p.1 < p.2.2 ∧ p.2.1 ≠ p.2.2)

/-- Index set for the 24 5-cycles `(0 b c d e)` in `A₅`. -/
def T5 : Finset (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  Finset.univ.filter (fun p =>
    0 ≠ p.1 ∧ 0 ≠ p.2.1 ∧ 0 ≠ p.2.2.1 ∧ 0 ≠ p.2.2.2 ∧
    p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2 ∧
    p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2 ∧ p.2.2.1 ≠ p.2.2.2)

lemma card_T2 : T2.card = 15 := by decide
lemma card_T3 : T3.card = 20 := by decide
lemma card_T5 : T5.card = 24 := by decide

def mk2 (p : Fin 5 × Fin 5 × Fin 5 × Fin 5) : Perm (Fin 5) :=
  Equiv.swap p.1 p.2.1 * Equiv.swap p.2.2.1 p.2.2.2

def mk3 (p : Fin 5 × Fin 5 × Fin 5) : Perm (Fin 5) :=
  Equiv.swap p.1 p.2.1 * Equiv.swap p.2.1 p.2.2

def mk5 (p : Fin 5 × Fin 5 × Fin 5 × Fin 5) : Perm (Fin 5) :=
  Equiv.swap 0 p.1 * Equiv.swap p.1 p.2.1 * Equiv.swap p.2.1 p.2.2.1 * Equiv.swap p.2.2.1 p.2.2.2

lemma mk2_mem_A5 {p} (hp : p ∈ T2) : mk2 p ∈ A5 := by
  simp only [T2, mem_filter, mem_univ, true_and] at hp
  rcases p with ⟨a, b, c, d⟩
  obtain ⟨hab, hcd, _, _, _⟩ := hp
  rw [Equiv.Perm.mem_alternatingGroup, mk2, map_mul,
    Equiv.Perm.sign_swap (ne_of_lt hab), Equiv.Perm.sign_swap (ne_of_lt hcd)]
  decide

lemma mk3_mem_A5 {p} (hp : p ∈ T3) : mk3 p ∈ A5 := by
  simp only [T3, mem_filter, mem_univ, true_and] at hp
  rcases p with ⟨a, b, c⟩
  obtain ⟨hab, _, hbc⟩ := hp
  rw [Equiv.Perm.mem_alternatingGroup, mk3, map_mul,
    Equiv.Perm.sign_swap (ne_of_lt hab), Equiv.Perm.sign_swap hbc]
  decide

lemma mk5_mem_A5 {p} (hp : p ∈ T5) : mk5 p ∈ A5 := by
  simp only [T5, mem_filter, mem_univ, true_and] at hp
  rcases p with ⟨b, c, d, e⟩
  obtain ⟨h0b, _, _, _, hbc, _, _, hcd, _, hde⟩ := hp
  rw [Equiv.Perm.mem_alternatingGroup, mk5, map_mul, map_mul, map_mul,
    Equiv.Perm.sign_swap h0b, Equiv.Perm.sign_swap hbc,
    Equiv.Perm.sign_swap hcd, Equiv.Perm.sign_swap hde]
  decide

lemma mk2_eval {a b c d : Fin 5}
    (_hab : a ≠ b) (_hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    mk2 (a, b, c, d) a = b ∧ mk2 (a, b, c, d) b = a ∧
    mk2 (a, b, c, d) c = d ∧ mk2 (a, b, c, d) d = c ∧
    ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → mk2 (a, b, c, d) x = x := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [mk2, Equiv.swap_apply_of_ne_of_ne hac had]
  · simp [mk2, Equiv.swap_apply_of_ne_of_ne hbc hbd]
  · simp [mk2, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
  · simp [mk2, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  · intro x hxa hxb hxc hxd
    simp [mk2, Equiv.swap_apply_of_ne_of_ne hxc hxd, Equiv.swap_apply_of_ne_of_ne hxa hxb]

lemma mk2_order {p} (hp : p ∈ T2) : orderOf (mk2 p) = 2 := by
  simp only [T2, mem_filter, mem_univ, true_and] at hp
  rcases p with ⟨a, b, c, d⟩
  obtain ⟨hab, hcd, hac, hbc, hbd⟩ := hp
  have had : a ≠ d := ne_of_lt (lt_trans hac hcd)
  obtain ⟨ha, hb, hc, hd, hfix⟩ := mk2_eval (ne_of_lt hab) (ne_of_lt hcd) (ne_of_lt hac) had hbc hbd
  have hsq : mk2 (a, b, c, d) ^ 2 = 1 := by
    ext x
    rw [sq, Perm.mul_apply, Perm.one_apply]
    by_cases hxa : x = a
    · subst hxa; rw [ha, hb]
    · by_cases hxb : x = b
      · subst hxb; rw [hb, ha]
      · by_cases hxc : x = c
        · subst hxc; rw [hc, hd]
        · by_cases hxd : x = d
          · subst hxd; rw [hd, hc]
          · rw [hfix x hxa hxb hxc hxd, hfix x hxa hxb hxc hxd]
  have hne1 : mk2 (a, b, c, d) ≠ 1 := by
    intro h
    have h1 : mk2 (a, b, c, d) a = a := by rw [h]; rfl
    rw [ha] at h1
    exact (ne_of_lt hab).symm h1
  have hdvd : orderOf (mk2 (a, b, c, d)) ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
  have hpos : 0 < orderOf (mk2 (a, b, c, d)) := orderOf_pos _
  have hne : orderOf (mk2 (a, b, c, d)) ≠ 1 := fun h => hne1 (orderOf_eq_one_iff.mp h)
  have hle : orderOf (mk2 (a, b, c, d)) ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

lemma mk3_eval {a b c : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    mk3 (a, b, c) a = b ∧ mk3 (a, b, c) b = c ∧ mk3 (a, b, c) c = a ∧
    ∀ x, x ≠ a → x ≠ b → x ≠ c → mk3 (a, b, c) x = x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [mk3, Equiv.swap_apply_of_ne_of_ne hab hac]
  · simp [mk3, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  · simp [mk3]
  · intro x hxa hxb hxc
    simp [mk3, Equiv.swap_apply_of_ne_of_ne hxb hxc, Equiv.swap_apply_of_ne_of_ne hxa hxb]

lemma mk3_order {p} (hp : p ∈ T3) : orderOf (mk3 p) = 3 := by
  simp only [T3, mem_filter, mem_univ, true_and] at hp
  rcases p with ⟨a, b, c⟩
  obtain ⟨hab, hac, hbc⟩ := hp
  obtain ⟨ha, hb, hc, hfix⟩ := mk3_eval (ne_of_lt hab) (ne_of_lt hac) hbc
  have hcube : mk3 (a, b, c) ^ 3 = 1 := by
    ext x
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq, Perm.mul_apply, Perm.mul_apply, Perm.one_apply]
    by_cases hxa : x = a
    · subst hxa; rw [ha, hb, hc]
    · by_cases hxb : x = b
      · subst hxb; rw [hb, hc, ha]
      · by_cases hxc : x = c
        · subst hxc; rw [hc, ha, hb]
        · rw [hfix x hxa hxb hxc, hfix x hxa hxb hxc, hfix x hxa hxb hxc]
  have hne1 : mk3 (a, b, c) ≠ 1 := by
    intro h
    have h1 : mk3 (a, b, c) a = a := by rw [h]; rfl
    rw [ha] at h1
    exact (ne_of_lt hab).symm h1
  have hdvd : orderOf (mk3 (a, b, c)) ∣ 3 := orderOf_dvd_of_pow_eq_one hcube
  rcases (Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 3)
    (fun h => hne1 (orderOf_eq_one_iff.mp h))).mp hdvd with h
  exact h.symm

lemma mk5_eval {b c d e : Fin 5}
    (h0b : 0 ≠ b) (h0c : 0 ≠ c) (h0d : 0 ≠ d) (h0e : 0 ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    mk5 (b, c, d, e) 0 = b ∧ mk5 (b, c, d, e) b = c ∧ mk5 (b, c, d, e) c = d ∧
    mk5 (b, c, d, e) d = e ∧ mk5 (b, c, d, e) e = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [mk5, Equiv.swap_apply_of_ne_of_ne h0d h0e, Equiv.swap_apply_of_ne_of_ne h0c h0d,
      Equiv.swap_apply_of_ne_of_ne h0b h0c]
  · simp [mk5, Equiv.swap_apply_of_ne_of_ne hbd hbe, Equiv.swap_apply_of_ne_of_ne hbc hbd,
      Equiv.swap_apply_of_ne_of_ne h0c.symm hbc.symm]
  · simp [mk5, Equiv.swap_apply_of_ne_of_ne hcd hce,
      Equiv.swap_apply_of_ne_of_ne hbd.symm hcd.symm, Equiv.swap_apply_of_ne_of_ne h0d.symm hbd.symm]
  · simp [mk5, Equiv.swap_apply_of_ne_of_ne hce.symm hde.symm,
      Equiv.swap_apply_of_ne_of_ne hbe.symm hce.symm, Equiv.swap_apply_of_ne_of_ne h0e.symm hbe.symm]
  · simp [mk5]

lemma mk5_order {p} (hp : p ∈ T5) : orderOf (mk5 p) = 5 := by
  simp only [T5, mem_filter, mem_univ, true_and] at hp
  rcases p with ⟨b, c, d, e⟩
  obtain ⟨h0b, h0c, h0d, h0e, hbc, hbd, hbe, hcd, hce, hde⟩ := hp
  obtain ⟨h0, hb, hc, hd, he⟩ := mk5_eval h0b h0c h0d h0e hbc hbd hbe hcd hce hde
  have h5 : mk5 (b, c, d, e) ^ 5 = 1 := by
    have hpow : ∀ (f : Perm (Fin 5)) (x : Fin 5), (f ^ 5) x = f (f (f (f (f x)))) := by
      intro f x
      rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_one]
      simp [Perm.mul_apply]
    ext x
    rw [hpow (mk5 (b, c, d, e)) x, Perm.one_apply]
    have hall : x = 0 ∨ x = b ∨ x = c ∨ x = d ∨ x = e := by
      have hcard : ({0, b, c, d, e} : Finset (Fin 5)).card = 5 := by
        rw [card_insert_of_notMem (by simp [h0b, h0c, h0d, h0e]),
            card_insert_of_notMem (by simp [hbc, hbd, hbe]),
            card_insert_of_notMem (by simp [hcd, hce]),
            card_insert_of_notMem (by simp [hde]), card_singleton]
      have huniv : ({0, b, c, d, e} : Finset (Fin 5)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using hcard)
      have hx : x ∈ ({0, b, c, d, e} : Finset (Fin 5)) := huniv ▸ Finset.mem_univ x
      simpa [Finset.mem_insert, Finset.mem_singleton] using hx
    rcases hall with rfl | rfl | rfl | rfl | rfl
    · rw [h0, hb, hc, hd, he]
    · rw [hb, hc, hd, he, h0]
    · rw [hc, hd, he, h0, hb]
    · rw [hd, he, h0, hb, hc]
    · rw [he, h0, hb, hc, hd]
  have hne1 : mk5 (b, c, d, e) ≠ 1 := by
    intro h
    have h1 : mk5 (b, c, d, e) 0 = 0 := by rw [h]; rfl
    rw [h0] at h1
    exact h0b.symm h1
  have hdvd : orderOf (mk5 (b, c, d, e)) ∣ 5 := orderOf_dvd_of_pow_eq_one h5
  rcases (Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 5)
    (fun h => hne1 (orderOf_eq_one_iff.mp h))).mp hdvd with h
  exact h.symm

lemma mk2_injOn : Set.InjOn mk2 (T2 : Set (Fin 5 × Fin 5 × Fin 5 × Fin 5)) := by
  intro p hp q hq heq
  simp only [Finset.mem_coe, T2, mem_filter, mem_univ, true_and] at hp hq
  rcases p with ⟨a1, b1, c1, d1⟩
  rcases q with ⟨a2, b2, c2, d2⟩
  obtain ⟨hab1, hcd1, hac1, hbc1, hbd1⟩ := hp
  obtain ⟨hab2, hcd2, hac2, hbc2, hbd2⟩ := hq
  have had1 : a1 ≠ d1 := ne_of_lt (lt_trans hac1 hcd1)
  have had2 : a2 ≠ d2 := ne_of_lt (lt_trans hac2 hcd2)
  obtain ⟨ha1, hb1, hc1, hd1, hfix1⟩ := mk2_eval (ne_of_lt hab1) (ne_of_lt hcd1) (ne_of_lt hac1) had1 hbc1 hbd1
  obtain ⟨ha2, hb2, hc2, hd2, hfix2⟩ := mk2_eval (ne_of_lt hab2) (ne_of_lt hcd2) (ne_of_lt hac2) had2 hbc2 hbd2
  have hmove : ∀ x, mk2 (a1, b1, c1, d1) x ≠ x ↔ x = a1 ∨ x = b1 ∨ x = c1 ∨ x = d1 := by
    intro x
    constructor
    · intro hne
      by_contra hnot
      push Not at hnot
      exact hne (hfix1 x hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2)
    · rintro (rfl | rfl | rfl | rfl)
      · rw [ha1]; exact (ne_of_lt hab1).symm
      · rw [hb1]; exact ne_of_lt hab1
      · rw [hc1]; exact (ne_of_lt hcd1).symm
      · rw [hd1]; exact ne_of_lt hcd1
  have hmove2 : ∀ x, mk2 (a2, b2, c2, d2) x ≠ x ↔ x = a2 ∨ x = b2 ∨ x = c2 ∨ x = d2 := by
    intro x
    constructor
    · intro hne
      by_contra hnot
      push Not at hnot
      exact hne (hfix2 x hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2)
    · rintro (rfl | rfl | rfl | rfl)
      · rw [ha2]; exact (ne_of_lt hab2).symm
      · rw [hb2]; exact ne_of_lt hab2
      · rw [hc2]; exact (ne_of_lt hcd2).symm
      · rw [hd2]; exact ne_of_lt hcd2
  have ha_eq : a1 = a2 := by
    have h1 : a1 = a2 ∨ a1 = b2 ∨ a1 = c2 ∨ a1 = d2 := (hmove2 a1).mp (by rw [← heq, ha1]; exact (ne_of_lt hab1).symm)
    have h2 : a2 = a1 ∨ a2 = b1 ∨ a2 = c1 ∨ a2 = d1 := (hmove a2).mp (by rw [heq, ha2]; exact (ne_of_lt hab2).symm)
    have hle1 : a2 ≤ a1 := by
      rcases h1 with rfl | rfl | rfl | rfl
      · exact le_rfl
      · exact le_of_lt hab2
      · exact le_of_lt hac2
      · exact le_of_lt (lt_trans hac2 hcd2)
    have hle2 : a1 ≤ a2 := by
      rcases h2 with rfl | rfl | rfl | rfl
      · exact le_rfl
      · exact le_of_lt hab1
      · exact le_of_lt hac1
      · exact le_of_lt (lt_trans hac1 hcd1)
    exact le_antisymm hle2 hle1
  subst ha_eq
  have hb_eq : b1 = b2 := by
    have h := congrArg (fun f : Perm (Fin 5) => f a1) heq
    rw [ha1, ha2] at h; exact h
  subst hb_eq
  have hc_eq : c1 = c2 := by
    have h1 : c1 = a1 ∨ c1 = b1 ∨ c1 = c2 ∨ c1 = d2 := (hmove2 c1).mp (by rw [← heq, hc1]; exact (ne_of_lt hcd1).symm)
    have h2 : c2 = a1 ∨ c2 = b1 ∨ c2 = c1 ∨ c2 = d1 := (hmove c2).mp (by rw [heq, hc2]; exact (ne_of_lt hcd2).symm)
    have hle1 : c2 ≤ c1 := by
      rcases h1 with h | h | rfl | rfl
      · exact absurd h (ne_of_lt hac1).symm
      · exact absurd h hbc1.symm
      · exact le_rfl
      · exact le_of_lt hcd2
    have hle2 : c1 ≤ c2 := by
      rcases h2 with h | h | rfl | rfl
      · exact absurd h (ne_of_lt hac2).symm
      · exact absurd h hbc2.symm
      · exact le_rfl
      · exact le_of_lt hcd1
    exact le_antisymm hle2 hle1
  subst hc_eq
  have hd_eq : d1 = d2 := by
    have h := congrArg (fun f : Perm (Fin 5) => f c1) heq
    rw [hc1, hc2] at h; exact h
  subst hd_eq
  rfl

lemma mk3_injOn : Set.InjOn mk3 (T3 : Set (Fin 5 × Fin 5 × Fin 5)) := by
  intro p hp q hq heq
  simp only [Finset.mem_coe, T3, mem_filter, mem_univ, true_and] at hp hq
  rcases p with ⟨a1, b1, c1⟩
  rcases q with ⟨a2, b2, c2⟩
  obtain ⟨hab1, hac1, hbc1⟩ := hp
  obtain ⟨hab2, hac2, hbc2⟩ := hq
  obtain ⟨ha1, hb1, hc1, hfix1⟩ := mk3_eval (ne_of_lt hab1) (ne_of_lt hac1) hbc1
  obtain ⟨ha2, hb2, hc2, hfix2⟩ := mk3_eval (ne_of_lt hab2) (ne_of_lt hac2) hbc2
  have hmove1 : ∀ x, mk3 (a1, b1, c1) x ≠ x → x = a1 ∨ x = b1 ∨ x = c1 := by
    intro x hne
    by_contra hnot; push Not at hnot
    exact hne (hfix1 x hnot.1 hnot.2.1 hnot.2.2)
  have hmove2 : ∀ x, mk3 (a2, b2, c2) x ≠ x → x = a2 ∨ x = b2 ∨ x = c2 := by
    intro x hne
    by_contra hnot; push Not at hnot
    exact hne (hfix2 x hnot.1 hnot.2.1 hnot.2.2)
  have ha_eq : a1 = a2 := by
    have h1 := hmove2 a1 (by rw [← heq, ha1]; exact (ne_of_lt hab1).symm)
    have h2 := hmove1 a2 (by rw [heq, ha2]; exact (ne_of_lt hab2).symm)
    have hle1 : a2 ≤ a1 := by
      rcases h1 with rfl | rfl | rfl
      · exact le_rfl
      · exact le_of_lt hab2
      · exact le_of_lt hac2
    have hle2 : a1 ≤ a2 := by
      rcases h2 with rfl | rfl | rfl
      · exact le_rfl
      · exact le_of_lt hab1
      · exact le_of_lt hac1
    exact le_antisymm hle2 hle1
  subst ha_eq
  have hb_eq : b1 = b2 := by
    have h := congrArg (fun f : Perm (Fin 5) => f a1) heq
    rw [ha1, ha2] at h; exact h
  subst hb_eq
  have hc_eq : c1 = c2 := by
    have h := congrArg (fun f : Perm (Fin 5) => f b1) heq
    rw [hb1, hb2] at h; exact h
  subst hc_eq
  rfl

lemma mk5_injOn : Set.InjOn mk5 (T5 : Set (Fin 5 × Fin 5 × Fin 5 × Fin 5)) := by
  intro p hp q hq heq
  simp only [Finset.mem_coe, T5, mem_filter, mem_univ, true_and] at hp hq
  rcases p with ⟨b1, c1, d1, e1⟩
  rcases q with ⟨b2, c2, d2, e2⟩
  obtain ⟨h0b1, h0c1, h0d1, h0e1, hbc1, hbd1, hbe1, hcd1, hce1, hde1⟩ := hp
  obtain ⟨h0b2, h0c2, h0d2, h0e2, hbc2, hbd2, hbe2, hcd2, hce2, hde2⟩ := hq
  obtain ⟨h01, hb1, hc1, hd1, _⟩ := mk5_eval h0b1 h0c1 h0d1 h0e1 hbc1 hbd1 hbe1 hcd1 hce1 hde1
  obtain ⟨h02, hb2, hc2, hd2, _⟩ := mk5_eval h0b2 h0c2 h0d2 h0e2 hbc2 hbd2 hbe2 hcd2 hce2 hde2
  have hb_eq : b1 = b2 := by
    have h := congrArg (fun f : Perm (Fin 5) => f 0) heq; rw [h01, h02] at h; exact h
  subst hb_eq
  have hc_eq : c1 = c2 := by
    have h := congrArg (fun f : Perm (Fin 5) => f b1) heq; rw [hb1, hb2] at h; exact h
  subst hc_eq
  have hd_eq : d1 = d2 := by
    have h := congrArg (fun f : Perm (Fin 5) => f c1) heq; rw [hc1, hc2] at h; exact h
  subst hd_eq
  have he_eq : e1 = e2 := by
    have h := congrArg (fun f : Perm (Fin 5) => f d1) heq; rw [hd1, hd2] at h; exact h
  subst he_eq
  rfl

/-- Lift `mk2, mk3, mk5` into `Finset A5`. -/
def S1 : Finset A5 := {1}

def S2 : Finset A5 := T2.attach.image (fun p => ⟨mk2 p.1, mk2_mem_A5 p.2⟩)

def S3 : Finset A5 := T3.attach.image (fun p => ⟨mk3 p.1, mk3_mem_A5 p.2⟩)

def S5 : Finset A5 := T5.attach.image (fun p => ⟨mk5 p.1, mk5_mem_A5 p.2⟩)

lemma orderOf_subtype_A5 (g : A5) : orderOf g = orderOf (g.1 : Perm (Fin 5)) :=
  (Subgroup.orderOf_coe g).symm

lemma orderOf_mem_S1 {g : A5} (hg : g ∈ S1) : orderOf g = 1 := by
  simp only [S1, mem_singleton] at hg; subst hg; exact orderOf_one

lemma orderOf_mem_S2 {g : A5} (hg : g ∈ S2) : orderOf g = 2 := by
  simp only [S2, mem_image, mem_attach, true_and, Subtype.exists] at hg
  obtain ⟨p, hp, rfl⟩ := hg
  rw [orderOf_subtype_A5]; exact mk2_order hp

lemma orderOf_mem_S3 {g : A5} (hg : g ∈ S3) : orderOf g = 3 := by
  simp only [S3, mem_image, mem_attach, true_and, Subtype.exists] at hg
  obtain ⟨p, hp, rfl⟩ := hg
  rw [orderOf_subtype_A5]; exact mk3_order hp

lemma orderOf_mem_S5 {g : A5} (hg : g ∈ S5) : orderOf g = 5 := by
  simp only [S5, mem_image, mem_attach, true_and, Subtype.exists] at hg
  obtain ⟨p, hp, rfl⟩ := hg
  rw [orderOf_subtype_A5]; exact mk5_order hp

lemma card_S1 : S1.card = 1 := by simp [S1]

lemma card_S2 : S2.card = 15 := by
  unfold S2
  rw [card_image_of_injOn, card_attach, card_T2]
  intro p _ q _ h
  exact Subtype.ext (mk2_injOn p.2 q.2 (congrArg Subtype.val h))

lemma card_S3 : S3.card = 20 := by
  unfold S3
  rw [card_image_of_injOn, card_attach, card_T3]
  intro p _ q _ h
  exact Subtype.ext (mk3_injOn p.2 q.2 (congrArg Subtype.val h))

lemma card_S5 : S5.card = 24 := by
  unfold S5
  rw [card_image_of_injOn, card_attach, card_T5]
  intro p _ q _ h
  exact Subtype.ext (mk5_injOn p.2 q.2 (congrArg Subtype.val h))

lemma S_union_eq_univ : S1 ∪ S2 ∪ S3 ∪ S5 = (Finset.univ : Finset A5) := by
  have h12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun g h1 h2 => by
    have := orderOf_mem_S1 h1; have := orderOf_mem_S2 h2; omega
  have h12_3 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_left.mpr fun g h12g h3 => by
    have ho3 := orderOf_mem_S3 h3
    rcases mem_union.mp h12g with h1 | h2
    · have := orderOf_mem_S1 h1; omega
    · have := orderOf_mem_S2 h2; omega
  have h123_5 : Disjoint (S1 ∪ S2 ∪ S3) S5 := Finset.disjoint_left.mpr fun g h123g h5 => by
    have ho5 := orderOf_mem_S5 h5
    rcases mem_union.mp h123g with h12g | h3
    · rcases mem_union.mp h12g with h1 | h2
      · have := orderOf_mem_S1 h1; omega
      · have := orderOf_mem_S2 h2; omega
    · have := orderOf_mem_S3 h3; omega
  have hcard : (S1 ∪ S2 ∪ S3 ∪ S5).card = 60 := by
    rw [card_union_of_disjoint h123_5, card_union_of_disjoint h12_3, card_union_of_disjoint h12,
      card_S1, card_S2, card_S3, card_S5]
  exact Finset.eq_univ_of_card _ (by rw [hcard, card_A5])

/-- Every element of `A₅` has order in `{1, 2, 3, 5}`. -/
theorem orderOf_A5_cases (g : A5) :
    orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 5 := by
  have hg : g ∈ S1 ∪ S2 ∪ S3 ∪ S5 := S_union_eq_univ ▸ Finset.mem_univ g
  simp only [mem_union] at hg
  rcases hg with ((h1 | h2) | h3) | h5
  · exact Or.inl (orderOf_mem_S1 h1)
  · exact Or.inr (Or.inl (orderOf_mem_S2 h2))
  · exact Or.inr (Or.inr (Or.inl (orderOf_mem_S3 h3)))
  · exact Or.inr (Or.inr (Or.inr (orderOf_mem_S5 h5)))

lemma filter_order_eq_S1 : (Finset.univ.filter (fun g : A5 => orderOf g = 1)) = S1 := by
  ext g; simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro ho
    have hg : g ∈ S1 ∪ S2 ∪ S3 ∪ S5 := S_union_eq_univ ▸ Finset.mem_univ g
    simp only [mem_union] at hg
    rcases hg with ((h1 | h2) | h3) | h5
    · exact h1
    · exfalso; have := orderOf_mem_S2 h2; omega
    · exfalso; have := orderOf_mem_S3 h3; omega
    · exfalso; have := orderOf_mem_S5 h5; omega
  · exact orderOf_mem_S1

lemma filter_order_eq_S2 : (Finset.univ.filter (fun g : A5 => orderOf g = 2)) = S2 := by
  ext g; simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro ho
    have hg : g ∈ S1 ∪ S2 ∪ S3 ∪ S5 := S_union_eq_univ ▸ Finset.mem_univ g
    simp only [mem_union] at hg
    rcases hg with ((h1 | h2) | h3) | h5
    · exfalso; have := orderOf_mem_S1 h1; omega
    · exact h2
    · exfalso; have := orderOf_mem_S3 h3; omega
    · exfalso; have := orderOf_mem_S5 h5; omega
  · exact orderOf_mem_S2

lemma filter_order_eq_S3 : (Finset.univ.filter (fun g : A5 => orderOf g = 3)) = S3 := by
  ext g; simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro ho
    have hg : g ∈ S1 ∪ S2 ∪ S3 ∪ S5 := S_union_eq_univ ▸ Finset.mem_univ g
    simp only [mem_union] at hg
    rcases hg with ((h1 | h2) | h3) | h5
    · exfalso; have := orderOf_mem_S1 h1; omega
    · exfalso; have := orderOf_mem_S2 h2; omega
    · exact h3
    · exfalso; have := orderOf_mem_S5 h5; omega
  · exact orderOf_mem_S3

lemma filter_order_eq_S5 : (Finset.univ.filter (fun g : A5 => orderOf g = 5)) = S5 := by
  ext g; simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro ho
    have hg : g ∈ S1 ∪ S2 ∪ S3 ∪ S5 := S_union_eq_univ ▸ Finset.mem_univ g
    simp only [mem_union] at hg
    rcases hg with ((h1 | h2) | h3) | h5
    · exfalso; have := orderOf_mem_S1 h1; omega
    · exfalso; have := orderOf_mem_S2 h2; omega
    · exfalso; have := orderOf_mem_S3 h3; omega
    · exact h5
  · exact orderOf_mem_S5

/-- Exact element-order counts of `A₅`: `1`, `15`, `20`, `24`. -/
theorem card_order_A5 :
    (Finset.univ.filter (fun g : A5 => orderOf g = 1)).card = 1 ∧
    (Finset.univ.filter (fun g : A5 => orderOf g = 2)).card = 15 ∧
    (Finset.univ.filter (fun g : A5 => orderOf g = 3)).card = 20 ∧
    (Finset.univ.filter (fun g : A5 => orderOf g = 5)).card = 24 := by
  rw [filter_order_eq_S1, filter_order_eq_S2, filter_order_eq_S3, filter_order_eq_S5]
  exact ⟨card_S1, card_S2, card_S3, card_S5⟩

/-! ## Section 3: Exact Order-30 Characterization and Inclusion–Exclusion on `(A₅)^N` -/

/-- An element `g : Fin N → A₅` has exact order `30` iff it contains at least one coordinate of
    order `2`, at least one of order `3`, and at least one of order `5`. -/
theorem orderOf_pi_eq_30_iff (N : ℕ) (g : Fin N → A5) :
    orderOf g = 30 ↔
      (∃ i, orderOf (g i) = 2) ∧ (∃ i, orderOf (g i) = 3) ∧ (∃ i, orderOf (g i) = 5) := by
  have hpow_iff : ∀ n : ℕ, g ^ n = 1 ↔ ∀ i, orderOf (g i) ∣ n := by
    intro n
    constructor
    · intro h i
      have hi : (g i) ^ n = 1 := by
        have := congrFun h i
        simpa using this
      exact orderOf_dvd_of_pow_eq_one hi
    · intro h
      funext i
      exact (orderOf_dvd_iff_pow_eq_one.mp (h i))
  have h30 : g ^ 30 = 1 := (hpow_iff 30).mpr fun i => by
    rcases orderOf_A5_cases (g i) with h | h | h | h <;> rw [h] <;> decide
  have hdvd30 : orderOf g ∣ 30 := orderOf_dvd_of_pow_eq_one h30
  constructor
  · intro ho
    refine ⟨?_, ?_, ?_⟩
    · by_contra hno2
      push Not at hno2
      have h15 : g ^ 15 = 1 := (hpow_iff 15).mpr fun i => by
        rcases orderOf_A5_cases (g i) with h | h | h | h
        · rw [h]; decide
        · exact absurd h (hno2 i)
        · rw [h]; decide
        · rw [h]; decide
      have : 30 ∣ 15 := ho ▸ orderOf_dvd_of_pow_eq_one h15
      omega
    · by_contra hno3
      push Not at hno3
      have h10 : g ^ 10 = 1 := (hpow_iff 10).mpr fun i => by
        rcases orderOf_A5_cases (g i) with h | h | h | h
        · rw [h]; decide
        · rw [h]; decide
        · exact absurd h (hno3 i)
        · rw [h]; decide
      have : 30 ∣ 10 := ho ▸ orderOf_dvd_of_pow_eq_one h10
      omega
    · by_contra hno5
      push Not at hno5
      have h6 : g ^ 6 = 1 := (hpow_iff 6).mpr fun i => by
        rcases orderOf_A5_cases (g i) with h | h | h | h
        · rw [h]; decide
        · rw [h]; decide
        · rw [h]; decide
        · exact absurd h (hno5 i)
      have : 30 ∣ 6 := ho ▸ orderOf_dvd_of_pow_eq_one h6
      omega
  · rintro ⟨⟨i2, h2⟩, ⟨i3, h3⟩, ⟨i5, h5⟩⟩
    have hcoord : ∀ i, orderOf (g i) ∣ orderOf g :=
      (hpow_iff (orderOf g)).mp (pow_orderOf_eq_one g)
    have d2 : 2 ∣ orderOf g := by have h := hcoord i2; rw [h2] at h; exact h
    have d3 : 3 ∣ orderOf g := by have h := hcoord i3; rw [h3] at h; exact h
    have d5 : 5 ∣ orderOf g := by have h := hcoord i5; rw [h5] at h; exact h
    have d6 : 6 ∣ orderOf g := (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) d2 d3)
    have d30 : 30 ∣ orderOf g := (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) d6 d5)
    exact Nat.dvd_antisymm hdvd30 d30

/-- 3-set inclusion–exclusion over `ℤ` for the complement of a union of three finsets. -/
lemma card_sdiff_union_three {α : Type*} [Fintype α] [DecidableEq α]
    (A B C : Finset α) :
    ((Finset.univ \ (A ∪ B ∪ C)).card : ℤ) =
      (Fintype.card α : ℤ) - (A.card : ℤ) - (B.card : ℤ) - (C.card : ℤ)
      + ((A ∩ B).card : ℤ) + ((A ∩ C).card : ℤ) + ((B ∩ C).card : ℤ)
      - ((A ∩ B ∩ C).card : ℤ) := by
  have h1 : ((A ∪ B).card : ℤ) + ((A ∩ B).card : ℤ) = (A.card : ℤ) + (B.card : ℤ) := by
    exact_mod_cast Finset.card_union_add_card_inter A B
  have h2 : ((A ∪ B ∪ C).card : ℤ) + (((A ∪ B) ∩ C).card : ℤ) =
      ((A ∪ B).card : ℤ) + (C.card : ℤ) := by
    exact_mod_cast Finset.card_union_add_card_inter (A ∪ B) C
  have h3 : ((A ∩ C ∪ B ∩ C).card : ℤ) + (((A ∩ C) ∩ (B ∩ C)).card : ℤ) =
      ((A ∩ C).card : ℤ) + ((B ∩ C).card : ℤ) := by
    exact_mod_cast Finset.card_union_add_card_inter (A ∩ C) (B ∩ C)
  have hdist : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := Finset.union_inter_distrib_right A B C
  have hinter : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext x; simp only [mem_inter]; tauto
  have hsub : A ∪ B ∪ C ⊆ Finset.univ := Finset.subset_univ _
  have hsdiff : ((Finset.univ \ (A ∪ B ∪ C)).card : ℤ) + ((A ∪ B ∪ C).card : ℤ) =
      (Fintype.card α : ℤ) := by
    have := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_univ] at this
    exact_mod_cast this
  rw [hdist] at h2
  rw [hinter] at h3
  linarith

/-- Omission subsets of `A₅` avoiding elements of orders `2`, `3`, and `5`. -/
noncomputable def no2 : Finset A5 := Finset.univ.filter (fun g : A5 => orderOf g ≠ 2)
noncomputable def no3 : Finset A5 := Finset.univ.filter (fun g : A5 => orderOf g ≠ 3)
noncomputable def no5 : Finset A5 := Finset.univ.filter (fun g : A5 => orderOf g ≠ 5)

lemma card_no2 : no2.card = 45 := by
  have h : no2 = Finset.univ \ S2 := by
    ext g; simp [no2, ← filter_order_eq_S2]
  rw [h, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_A5, card_S2]

lemma card_no3 : no3.card = 40 := by
  have h : no3 = Finset.univ \ S3 := by
    ext g; simp [no3, ← filter_order_eq_S3]
  rw [h, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_A5, card_S3]

lemma card_no5 : no5.card = 36 := by
  have h : no5 = Finset.univ \ S5 := by
    ext g; simp [no5, ← filter_order_eq_S5]
  rw [h, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_A5, card_S5]

lemma card_no2_inter_no3 : (no2 ∩ no3).card = 25 := by
  have h : no2 ∩ no3 = S1 ∪ S5 := by
    ext g
    simp only [no2, no3, mem_inter, mem_filter, mem_univ, true_and, mem_union]
    rw [← filter_order_eq_S1, ← filter_order_eq_S5]
    simp only [mem_filter, mem_univ, true_and]
    rcases orderOf_A5_cases g with ho | ho | ho | ho <;> rw [ho] <;> decide
  have hdisj : Disjoint S1 S5 := Finset.disjoint_left.mpr fun g h1 h5 => by
    have := orderOf_mem_S1 h1; have := orderOf_mem_S5 h5; omega
  rw [h, card_union_of_disjoint hdisj, card_S1, card_S5]

lemma card_no2_inter_no5 : (no2 ∩ no5).card = 21 := by
  have h : no2 ∩ no5 = S1 ∪ S3 := by
    ext g
    simp only [no2, no5, mem_inter, mem_filter, mem_univ, true_and, mem_union]
    rw [← filter_order_eq_S1, ← filter_order_eq_S3]
    simp only [mem_filter, mem_univ, true_and]
    rcases orderOf_A5_cases g with ho | ho | ho | ho <;> rw [ho] <;> decide
  have hdisj : Disjoint S1 S3 := Finset.disjoint_left.mpr fun g h1 h3 => by
    have := orderOf_mem_S1 h1; have := orderOf_mem_S3 h3; omega
  rw [h, card_union_of_disjoint hdisj, card_S1, card_S3]

lemma card_no3_inter_no5 : (no3 ∩ no5).card = 16 := by
  have h : no3 ∩ no5 = S1 ∪ S2 := by
    ext g
    simp only [no3, no5, mem_inter, mem_filter, mem_univ, true_and, mem_union]
    rw [← filter_order_eq_S1, ← filter_order_eq_S2]
    simp only [mem_filter, mem_univ, true_and]
    rcases orderOf_A5_cases g with ho | ho | ho | ho <;> rw [ho] <;> decide
  have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun g h1 h2 => by
    have := orderOf_mem_S1 h1; have := orderOf_mem_S2 h2; omega
  rw [h, card_union_of_disjoint hdisj, card_S1, card_S2]

lemma card_no2_inter_no3_inter_no5 : (no2 ∩ no3 ∩ no5).card = 1 := by
  have h : no2 ∩ no3 ∩ no5 = S1 := by
    ext g
    simp only [no2, no3, no5, mem_inter, mem_filter, mem_univ, true_and]
    rw [← filter_order_eq_S1]
    simp only [mem_filter, mem_univ, true_and]
    rcases orderOf_A5_cases g with ho | ho | ho | ho <;> rw [ho] <;> decide
  rw [h, card_S1]

lemma piFinset_inter {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (s t : Finset α) :
    Fintype.piFinset (fun _ : ι => s) ∩ Fintype.piFinset (fun _ : ι => t) =
      Fintype.piFinset (fun _ : ι => s ∩ t) := by
  ext f
  simp only [mem_inter, Fintype.mem_piFinset, forall_and]

/-- **Exact Closed-Form Order-30 Count Formula (Tae Young / McCulloch 2026)**:
    For every `N : ℕ`, the number of elements of order `30` in `(A₅)^N` equals
    `60^N - 45^N - 40^N - 36^N + 25^N + 21^N + 16^N - 1`. -/
theorem card_order30_pow_A5 (N : ℕ) :
    ((Finset.univ.filter (fun g : Fin N → A5 => orderOf g = 30)).card : ℤ) =
      (60 : ℤ) ^ N - 45 ^ N - 40 ^ N - 36 ^ N + 25 ^ N + 21 ^ N + 16 ^ N - 1 := by
  let A : Finset (Fin N → A5) := Fintype.piFinset (fun _ => no2)
  let B : Finset (Fin N → A5) := Fintype.piFinset (fun _ => no3)
  let C : Finset (Fin N → A5) := Fintype.piFinset (fun _ => no5)
  have hfilt : Finset.univ.filter (fun g : Fin N → A5 => orderOf g = 30) =
      Finset.univ \ (A ∪ B ∪ C) := by
    ext g
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_union, A, B, C,
      Fintype.mem_piFinset, no2, no3, no5]
    rw [orderOf_pi_eq_30_iff]
    push Not
    tauto
  rw [hfilt, card_sdiff_union_three A B C]
  have hU : Fintype.card (Fin N → A5) = 60 ^ N := by
    rw [Fintype.card_fun, Fintype.card_fin, card_A5]
  have hA : A.card = 45 ^ N := by
    simp [A, Fintype.card_piFinset, card_no2]
  have hB : B.card = 40 ^ N := by
    simp [B, Fintype.card_piFinset, card_no3]
  have hC : C.card = 36 ^ N := by
    simp [C, Fintype.card_piFinset, card_no5]
  have hAB : (A ∩ B).card = 25 ^ N := by
    change (Fintype.piFinset (fun _ : Fin N => no2) ∩ Fintype.piFinset (fun _ : Fin N => no3)).card = _
    rw [piFinset_inter]
    simp [Fintype.card_piFinset, card_no2_inter_no3]
  have hAC : (A ∩ C).card = 21 ^ N := by
    change (Fintype.piFinset (fun _ : Fin N => no2) ∩ Fintype.piFinset (fun _ : Fin N => no5)).card = _
    rw [piFinset_inter]
    simp [Fintype.card_piFinset, card_no2_inter_no5]
  have hBC : (B ∩ C).card = 16 ^ N := by
    change (Fintype.piFinset (fun _ : Fin N => no3) ∩ Fintype.piFinset (fun _ : Fin N => no5)).card = _
    rw [piFinset_inter]
    simp [Fintype.card_piFinset, card_no3_inter_no5]
  have hABC : (A ∩ B ∩ C).card = 1 := by
    change ((Fintype.piFinset (fun _ : Fin N => no2) ∩ Fintype.piFinset (fun _ : Fin N => no3)) ∩
      Fintype.piFinset (fun _ : Fin N => no5)).card = _
    rw [piFinset_inter, piFinset_inter, Fintype.card_piFinset]
    simp only [card_no2_inter_no3_inter_no5, Finset.prod_const_one]
  rw [hU, hA, hB, hC, hAB, hAC, hBC, hABC]
  push_cast
  ring

/-- Concrete minimal witness `(A₅)⁵`: `|G| = 777,600,000`, elements of order `30` = `445,104,000`
    (`> 57.24%` of the group). -/
theorem card_order30_pow5_A5 :
    (Finset.univ.filter (fun g : Fin 5 → A5 => orderOf g = 30)).card = 445104000 := by
  have h := card_order30_pow_A5 5
  have hval : (60 : ℤ) ^ 5 - 45 ^ 5 - 40 ^ 5 - 36 ^ 5 + 25 ^ 5 + 21 ^ 5 + 16 ^ 5 - 1 = 445104000 := by
    norm_num
  rw [hval] at h
  exact_mod_cast h

/-- Threshold optimality: at `N = 4`, the order-30 fraction is `5,270,400 / 12,960,000 < 1/2`,
    so `N = 5` is the sharp minimal direct power of `A₅` refuting Kourovka 21.43. -/
theorem card_order30_pow4_A5 :
    (Finset.univ.filter (fun g : Fin 4 → A5 => orderOf g = 30)).card = 5270400 := by
  have h := card_order30_pow_A5 4
  have hval : (60 : ℤ) ^ 4 - 45 ^ 4 - 40 ^ 4 - 36 ^ 4 + 25 ^ 4 + 21 ^ 4 + 16 ^ 4 - 1 = 5270400 := by
    norm_num
  rw [hval] at h
  exact_mod_cast h

/-! ## Section 4: Verbatim Disproof of Kourovka 21.43 & Arbitrary-Density Strengthening -/

/-- **Tier-1 Verbatim Disproof of Kourovka Notebook 21st Edition Problem 21.43 (M. Deaconescu)**:
    It is FALSE that every finite group `G` having at least half its elements of a fixed positive
    order `k` must be solvable. Witness: `G = (Fin 5 → A₅)` and `k = 30`. -/
theorem kourovka_21_43_disproof :
    ¬ ∀ (G : Type) [Group G] [Fintype G] (k : ℕ), 0 < k →
      Fintype.card G ≤ 2 * (Finset.univ.filter (fun g : G => orderOf g = k)).card →
      Group.IsSolvable G := by
  intro hconj
  have hsolv := hconj (Fin 5 → A5) 30 (by decide) (by
    rw [Fintype.card_fun, Fintype.card_fin, card_A5, card_order30_pow5_A5]
    norm_num)
  exact not_isSolvable_pow_A5 (by decide : 0 < 5) hsolv

/-- **Asymptotic Strengthening (Density Arbitrarily Close to 1)**:
    For EVERY threshold `θ < 1`, there exists a finite non-solvable group `G` (namely `(A₅)^N` for
    sufficiently large `N ≥ 1`) in which strictly more than a `θ`-fraction of all elements have
    exact order `30`. -/
theorem kourovka_21_43_arbitrary_density_refutation (θ : ℝ) (hθ : θ < 1) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G),
      ¬ Group.IsSolvable G ∧
      θ * (Fintype.card G : ℝ) <
        ((Finset.univ.filter (fun g : G => orderOf g = 30)).card : ℝ) := by
  have hpos : (0 : ℝ) < (1 - θ) / 3 := by linarith
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hpos (show (3 / 4 : ℝ) < 1 by norm_num)
  let N : ℕ := M + 1
  have hN_pos : 0 < N := Nat.succ_pos M
  have hpow_le : (3 / 4 : ℝ) ^ N ≤ (3 / 4 : ℝ) ^ M :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ M)
  have hpow_lt : (3 / 4 : ℝ) ^ N < (1 - θ) / 3 := lt_of_le_of_lt hpow_le hM
  refine ⟨Fin N → A5, inferInstance, inferInstance, not_isSolvable_pow_A5 hN_pos, ?_⟩
  have hcnt_int := card_order30_pow_A5 N
  have hcnt_real : ((Finset.univ.filter (fun g : Fin N → A5 => orderOf g = 30)).card : ℝ) =
      (60 : ℝ) ^ N - 45 ^ N - 40 ^ N - 36 ^ N + 25 ^ N + 21 ^ N + 16 ^ N - 1 := by
    exact_mod_cast hcnt_int
  have hcard_real : (Fintype.card (Fin N → A5) : ℝ) = (60 : ℝ) ^ N := by
    rw [Fintype.card_fun, Fintype.card_fin, card_A5]
    push_cast; rfl
  have h40 : (40 : ℝ) ^ N ≤ (45 : ℝ) ^ N := pow_le_pow_left₀ (by norm_num) (by norm_num) N
  have h36 : (36 : ℝ) ^ N ≤ (45 : ℝ) ^ N := pow_le_pow_left₀ (by norm_num) (by norm_num) N
  have h25 : (1 : ℝ) ≤ (25 : ℝ) ^ N := one_le_pow₀ (by norm_num)
  have h21 : (0 : ℝ) ≤ (21 : ℝ) ^ N := by positivity
  have h16 : (0 : ℝ) ≤ (16 : ℝ) ^ N := by positivity
  have h60_pos : (0 : ℝ) < (60 : ℝ) ^ N := by positivity
  have h45_eq : (45 : ℝ) ^ N = (3 / 4 : ℝ) ^ N * (60 : ℝ) ^ N := by
    rw [← mul_pow]; norm_num
  have hlower : (60 : ℝ) ^ N - 3 * (45 : ℝ) ^ N ≤
      ((Finset.univ.filter (fun g : Fin N → A5 => orderOf g = 30)).card : ℝ) := by
    rw [hcnt_real]; linarith
  have hstrict : θ * (60 : ℝ) ^ N < (60 : ℝ) ^ N - 3 * (45 : ℝ) ^ N := by
    rw [h45_eq]
    have hmul : 3 * ((3 / 4 : ℝ) ^ N * (60 : ℝ) ^ N) < (1 - θ) * (60 : ℝ) ^ N := by
      have : 3 * (3 / 4 : ℝ) ^ N < 1 - θ := by linarith
      nlinarith
    linarith
  rw [hcard_real]
  exact lt_of_lt_of_le hstrict hlower

/-! ## Section 5: Axiom Audit -/

#print axioms not_isSolvable_A5
#print axioms not_isSolvable_pow_A5
#print axioms card_A5
#print axioms orderOf_A5_cases
#print axioms card_order_A5
#print axioms orderOf_pi_eq_30_iff
#print axioms card_order30_pow_A5
#print axioms card_order30_pow5_A5
#print axioms card_order30_pow4_A5
#print axioms kourovka_21_43_disproof
#print axioms kourovka_21_43_arbitrary_density_refutation

end Wave15.Kourovka21_43DeaconescuDisproof
