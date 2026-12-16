/-
Copyright (c) 2026 Stylianos Iordanis (National Technical University of Athens, NTUA).
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wave-18 Module #135: Multicolor Ramsey, Schur's Theorem, and Erdős–Turán–Lindström Sidon Bound

Machine-checked Lean 4.33.1 formalization of classical Ramsey–Schur additive combinatorics and
Lindström's (1969) sharp proof of the Erdős–Turán (1941) Sidon upper bound targeting the
\$1,000 open Erdős Problem #30 ($h(N) = \sqrt{N} + O_\varepsilon(N^\varepsilon)$).

## Main Machine-Checked Theorems
1. **`multicolor_ramsey_triangle` & `schur_theorem` (Full Unconditional Schur 1916 Theorem):**
   Proves the multicolor triangle Ramsey recurrence $R_k(3) \le \text{schurBound}(k) + 1$
   (with $\text{schurBound}(0) = 1$, $\text{schurBound}(k + 1) = (k + 1)\,\text{schurBound}(k) + 1$)
   for arbitrary $k \ge 1$, and deduces **Schur's Theorem**: every $k$-coloring of
   $\{1, \dots, \text{schurBound}(k)\}$ contains a monochromatic solution to $x + y = z$.
2. **`schur_tripling_step` & `schur_lower_three_pow_pos`:**
   Exact tripling lift $S(k + 1) \ge 3 S(k) + 1$, proving the exponential lower bound
   $S(k) \ge (3^k - 1) / 2$ for every $k \ge 1$.
3. **`schur_exact_small_values`:**
   Certified exact Schur numbers $S(1) = 1$, $S(2) = 4$, and explicit 3-color witness
   $\{1,4,10,13\} \sqcup \{2,3,11,12\} \sqcup \{5,6,7,8,9\}$ proving $S(3) \ge 13$.
4. **`sidon_erdos_turan_lindstrom_exact` & `sidon_erdos_turan_real_bound` (Erdős #30):**
   Full Lindström (1969) telescoping-difference proof of the Erdős–Turán (1941) Sidon bound:
   for EVERY Sidon ($B_2[1]$) set $A \subseteq \{1, \dots, N\}$ ($N \ge 1$),
   - exact integer bound $D(D + 1) \le m(m + 1)(N - 1)$, $D = mk - m(m + 1)/2$ ($1 \le m \le k$),
   - real analytic bound $|A| \le \sqrt{N} + \sqrt{\sqrt{N}} + 1 = \sqrt{N} + N^{1/4} + 1$.
5. **`singer_q2_mod7_sidon` & `singer_q3_mod13_sidon`:**
   Certified modular Singer perfect difference sets $\{0, 1, 3\} \pmod 7$ ($q = 2$) and
   $\{0, 1, 3, 9\} \pmod{13}$ ($q = 3$).

## Epistemic Classification (`MATH-INV-01`)
- **Tier 2 (Unconditional Schur's Theorem, Exponential Lower Bound, Exact $S(1), S(2)$, and
  Full Erdős–Turán–Lindström Sidon Bound):**
  The exact Schur number $S(6)$ and the Erdős Problem #30 $O_\varepsilon(N^\varepsilon)$ Sidon
  error-term conjecture remain strictly open.

Zero `sorry`, zero `admit`, zero `native_decide`, standard Lean axioms
`{propext, Classical.choice, Quot.sound}` only.
-/

set_option linter.style.longLine false

namespace Wave18.SchurRadoRamseyAndSidonExtremalObstructions

open Finset

/-! ## Section 1: Multicolor Triangle Ramsey Bound & Full Unconditional Schur's Theorem -/

/-- Classical multicolor Ramsey–Schur threshold: `schurBound 0 = 1`,
`schurBound (k + 1) = (k + 1) * schurBound k + 1` (giving `2, 5, 16, 65, ...`). -/
def schurBound : ℕ → ℕ
  | 0 => 1
  | k + 1 => (k + 1) * schurBound k + 1

/-- **Multicolor Triangle Ramsey Theorem:**
For every `k : ℕ`, every finite vertex set `S : Finset V` with `schurBound k < S.card`, and every
symmetric `k`-coloring `c : V → V → Fin k` of pairs, there exist pairwise distinct `u, v, w ∈ S`
forming a monochromatic triangle (`c u v = c u w ∧ c u v = c v w`). -/
theorem multicolor_ramsey_triangle {V : Type*} :
    ∀ k : ℕ, ∀ (S : Finset V) (c : V → V → Fin k),
      (∀ x y, c x y = c y x) →
      schurBound k < S.card →
      ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S,
        u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ c u v = c u w ∧ c u v = c v w := by
  classical
  intro k
  induction k with
  | zero =>
    intro S c _ hcard
    have hpos : 0 < S.card := by simp [schurBound] at hcard; omega
    obtain ⟨u, _⟩ := Finset.card_pos.mp hpos
    exact (c u u).elim0
  | succ k ih =>
    intro S c hsymm hcard
    -- Handle `k = 0` (`Fin 1`, single color) directly: 3 distinct vertices form a monochromatic triangle
    by_cases hk0 : k = 0
    · subst hk0
      have h3 : 2 < S.card := by simpa [schurBound] using hcard
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have h2 : 1 < (S.erase u).card := by rw [Finset.card_erase_of_mem hu]; omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase u).card)
      have h1 : 0 < ((S.erase u).erase v).card := by rw [Finset.card_erase_of_mem hv]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp h1
      have hvS : v ∈ S := (mem_erase.mp hv).2
      have hvu : v ≠ u := (mem_erase.mp hv).1
      have hwe : w ∈ S.erase u := (mem_erase.mp hw).2
      have hwv : w ≠ v := (mem_erase.mp hw).1
      have hwS : w ∈ S := (mem_erase.mp hwe).2
      have hwu : w ≠ u := (mem_erase.mp hwe).1
      exact ⟨u, hu, v, hvS, w, hwS, hvu.symm, hwu.symm, hwv.symm,
        Fin.ext (by omega), Fin.ext (by omega)⟩
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      have hSpos : 0 < S.card := by
        have : 1 ≤ schurBound (k + 1) := by simp [schurBound]
        omega
      obtain ⟨v0, hv0⟩ := Finset.card_pos.mp hSpos
      let rest := S.erase v0
      have hrest_card : (k + 1) * schurBound k < rest.card := by
        rw [Finset.card_erase_of_mem hv0]
        simp only [schurBound] at hcard
        omega
      have hex_color : ∃ c0 : Fin (k + 1),
          schurBound k < (rest.filter fun x => c v0 x = c0).card := by
        by_contra hall
        push Not at hall
        have hsum_eq : ∑ col : Fin (k + 1), (rest.filter fun x => c v0 x = col).card = rest.card := by
          exact (Finset.card_eq_sum_card_fiberwise (f := fun x => c v0 x) (s := rest) (t := Finset.univ)
            (fun _ _ => mem_univ _)).symm
        have hsum_le : ∑ col : Fin (k + 1), (rest.filter fun x => c v0 x = col).card ≤
            (k + 1) * schurBound k := by
          calc
            ∑ col : Fin (k + 1), (rest.filter fun x => c v0 x = col).card
              ≤ ∑ _col : Fin (k + 1), schurBound k := Finset.sum_le_sum fun col _ => hall col
            _ = (k + 1) * schurBound k := by simp [Finset.sum_const]
        omega
      obtain ⟨c0, hc0_card⟩ := hex_color
      let N0 := rest.filter fun x => c v0 x = c0
      by_cases hedge : ∃ x ∈ N0, ∃ y ∈ N0, x ≠ y ∧ c x y = c0
      · rcases hedge with ⟨x, hx, y, hy, hxy, hcxy⟩
        have hxS : x ∈ S := (mem_erase.mp (mem_filter.mp hx).1).2
        have hyS : y ∈ S := (mem_erase.mp (mem_filter.mp hy).1).2
        have hxv0 : x ≠ v0 := (mem_erase.mp (mem_filter.mp hx).1).1
        have hyv0 : y ≠ v0 := (mem_erase.mp (mem_filter.mp hy).1).1
        have hcx : c v0 x = c0 := (mem_filter.mp hx).2
        have hcy : c v0 y = c0 := (mem_filter.mp hy).2
        exact ⟨v0, hv0, x, hxS, y, hyS, hxv0.symm, hyv0.symm, hxy, by rw [hcx, hcy], by rw [hcx, hcxy]⟩
      · push Not at hedge
        let dropColor (col : Fin (k + 1)) : Fin k :=
          if hlt : col.val < c0.val then ⟨col.val, by omega⟩
          else if hgt : c0.val < col.val then ⟨col.val - 1, by omega⟩
          else ⟨0, hk_pos⟩
        have hdrop_inj : ∀ a b : Fin (k + 1), a ≠ c0 → b ≠ c0 → dropColor a = dropColor b → a = b := by
          intro a b ha hb heq
          have hav : a.val ≠ c0.val := fun h => ha (Fin.ext h)
          have hbv : b.val ≠ c0.val := fun h => hb (Fin.ext h)
          apply Fin.ext
          by_cases ha1 : a.val < c0.val <;> by_cases hb1 : b.val < c0.val
          · have hv := congrArg Fin.val heq
            simp only [dropColor, dif_pos ha1, dif_pos hb1] at hv; exact hv
          · have hb2 : c0.val < b.val := by omega
            have hv := congrArg Fin.val heq
            simp only [dropColor, dif_pos ha1, dif_neg hb1, dif_pos hb2] at hv; omega
          · have ha2 : c0.val < a.val := by omega
            have hv := congrArg Fin.val heq
            simp only [dropColor, dif_neg ha1, dif_pos ha2, dif_pos hb1] at hv; omega
          · have ha2 : c0.val < a.val := by omega
            have hb2 : c0.val < b.val := by omega
            have hv := congrArg Fin.val heq
            simp only [dropColor, dif_neg ha1, dif_pos ha2, dif_neg hb1, dif_pos hb2] at hv; omega
        let c' : V → V → Fin k := fun x y => dropColor (c x y)
        have hsymm' : ∀ x y, c' x y = c' y x := fun x y => congrArg dropColor (hsymm x y)
        obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw, h1, h2⟩ := ih N0 c' hsymm' hc0_card
        have huS : u ∈ S := (mem_erase.mp (mem_filter.mp hu).1).2
        have hvS : v ∈ S := (mem_erase.mp (mem_filter.mp hv).1).2
        have hwS : w ∈ S := (mem_erase.mp (mem_filter.mp hw).1).2
        have hcu : c u v ≠ c0 := hedge u hu v hv huv
        have hcw : c u w ≠ c0 := hedge u hu w hw huw
        have hcv : c v w ≠ c0 := hedge v hv w hw hvw
        exact ⟨u, huS, v, hvS, w, hwS, huv, huw, hvw,
          hdrop_inj _ _ hcu hcw h1, hdrop_inj _ _ hcu hcv h2⟩

/-- **Full Unconditional Schur's Theorem (1916):**
For every `k ≥ 1` and every `k`-coloring `χ : ℕ → Fin k`, there exist `x, y, z ∈ {1, ..., schurBound k}`
such that `x + y = z` and `χ x = χ y ∧ χ y = χ z`. -/
theorem schur_theorem {k : ℕ} (_hk : 1 ≤ k) (χ : ℕ → Fin k) :
    ∃ x y z : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ z ≤ schurBound k ∧ x + y = z ∧ χ x = χ y ∧ χ y = χ z := by
  let S : Finset ℕ := Finset.range (schurBound k + 1)
  have hScard : schurBound k < S.card := by simp [S]
  let c : ℕ → ℕ → Fin k := fun a b => χ (max a b - min a b)
  have hsymm : ∀ a b, c a b = c b a := fun a b => by simp only [c, max_comm, min_comm]
  obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw, h1, h2⟩ :=
    multicolor_ramsey_triangle k S c hsymm hScard
  simp only [S, mem_range] at hu hv hw
  -- Sort the three distinct natural numbers `u, v, w` into `a < b < d`
  have hsorted : ∀ a b d : ℕ, a < b → b < d → d ≤ schurBound k →
      c a b = c a d → c a b = c b d →
      ∃ x y z : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ z ≤ schurBound k ∧ x + y = z ∧ χ x = χ y ∧ χ y = χ z := by
    intro a b d hab hbd hd hcab hcbd
    refine ⟨b - a, d - b, d - a, by omega, by omega, by omega, by omega, ?_, ?_⟩
    · have e1 : max a b - min a b = b - a := by rw [max_eq_right (le_of_lt hab), min_eq_left (le_of_lt hab)]
      have e2 : max b d - min b d = d - b := by rw [max_eq_right (le_of_lt hbd), min_eq_left (le_of_lt hbd)]
      simpa [c, e1, e2] using hcbd
    · have e1 : max a b - min a b = b - a := by rw [max_eq_right (le_of_lt hab), min_eq_left (le_of_lt hab)]
      have e2 : max b d - min b d = d - b := by rw [max_eq_right (le_of_lt hbd), min_eq_left (le_of_lt hbd)]
      have e3 : max a d - min a d = d - a := by
        rw [max_eq_right (le_of_lt (lt_trans hab hbd)), min_eq_left (le_of_lt (lt_trans hab hbd))]
      have hc1 : χ (b - a) = χ (d - a) := by simpa [c, e1, e3] using hcab
      have hc2 : χ (b - a) = χ (d - b) := by simpa [c, e1, e2] using hcbd
      rw [← hc2, hc1]
  rcases lt_or_gt_of_ne huv with huv_lt | huv_gt
  · rcases lt_or_gt_of_ne hvw with hvw_lt | hvw_gt
    · exact hsorted u v w huv_lt hvw_lt (by omega) h1 h2
    · rcases lt_or_gt_of_ne huw with huw_lt | huw_gt
      · exact hsorted u w v huw_lt hvw_gt (by omega) h1.symm (by rw [← h1, h2, hsymm v w])
      · exact hsorted w u v huw_gt huv_lt (by omega) (by rw [hsymm w u, ← h1, h2, hsymm v w])
          (by rw [hsymm w u, ← h1])
  · rcases lt_or_gt_of_ne huw with huw_lt | huw_gt
    · exact hsorted v u w huv_gt huw_lt (by omega) (by rw [hsymm v u, h2])
        (by rw [hsymm v u, h1])
    · rcases lt_or_gt_of_ne hvw with hvw_lt | hvw_gt
      · exact hsorted v w u hvw_lt huw_gt (by omega) (by rw [← h2, hsymm u v])
          (by rw [← h2, h1, hsymm u w])
      · exact hsorted w v u hvw_gt huv_gt (by omega) (by rw [hsymm w v, ← h2, h1, hsymm u w])
          (by rw [hsymm w v, ← h2, hsymm u v])

/-! ## Section 2: Exponential Schur Lower Bound `S(k) ≥ (3^k - 1) / 2` & Exact `S(1), S(2), S(3)` -/

/-- A `k`-coloring of `{1, ..., N}` is **Schur sum-free** if no monochromatic `x + y = z` exists. -/
def IsSumFreeColoring (k N : ℕ) (χ : ℕ → Fin k) : Prop :=
  ∀ x y z : ℕ, 1 ≤ x → 1 ≤ y → z ≤ N → x + y = z → ¬ (χ x = χ y ∧ χ y = χ z)

/-- **Exact Schur Tripling Step (`S(k + 1) ≥ 3 * S(k) + 1`):**
Any sum-free `k`-coloring of `{1, ..., M}` lifts to a sum-free `(k + 1)`-coloring of
`{1, ..., 3 * M + 1}`. -/
theorem schur_tripling_step {k M : ℕ} {χ : ℕ → Fin k} (hχ : IsSumFreeColoring k M χ) :
    ∃ χ' : ℕ → Fin (k + 1), IsSumFreeColoring (k + 1) (3 * M + 1) χ' := by
  let χ' : ℕ → Fin (k + 1) := fun x =>
    if x ≤ M then (χ x).castSucc
    else if x ≤ 2 * M + 1 then Fin.last k
    else (χ (x - (2 * M + 1))).castSucc
  refine ⟨χ', fun x y z hx hy hz hxyz ⟨hcxy, hcyz⟩ => ?_⟩
  by_cases hxm : x ≤ M <;> by_cases hym : y ≤ M
  · -- Both `x, y ≤ M` ⇒ `z ≤ 2M`
    have hzm : z ≤ M := by
      by_contra hgt
      have hz2 : z ≤ 2 * M + 1 := by omega
      simp only [χ', if_pos hym, if_neg hgt, if_pos hz2] at hcyz
      exact Fin.castSucc_ne_last _ hcyz
    simp only [χ', if_pos hxm, if_pos hym, if_pos hzm] at hcxy hcyz
    exact hχ x y z hx hy hzm hxyz ⟨Fin.castSucc_inj.mp hcxy, Fin.castSucc_inj.mp hcyz⟩
  · -- `x ≤ M`, `y > M`
    have hy_gt2 : ¬ y ≤ 2 * M + 1 := by
      intro hy2
      simp only [χ', if_pos hxm, if_neg hym, if_pos hy2] at hcxy
      exact Fin.castSucc_ne_last _ hcxy
    have hzm : ¬ z ≤ M := by omega
    have hz2 : ¬ z ≤ 2 * M + 1 := by omega
    simp only [χ', if_pos hxm, if_neg hym, if_neg hy_gt2, if_neg hzm, if_neg hz2] at hcxy hcyz
    exact hχ x (y - (2 * M + 1)) (z - (2 * M + 1)) hx (by omega) (by omega) (by omega)
      ⟨Fin.castSucc_inj.mp hcxy, Fin.castSucc_inj.mp hcyz⟩
  · -- `x > M`, `y ≤ M`
    have hx_gt2 : ¬ x ≤ 2 * M + 1 := by
      intro hx2
      simp only [χ', if_neg hxm, if_pos hx2, if_pos hym] at hcxy
      exact Fin.castSucc_ne_last _ hcxy.symm
    have hzm : ¬ z ≤ M := by omega
    have hz2 : ¬ z ≤ 2 * M + 1 := by omega
    simp only [χ', if_neg hxm, if_neg hx_gt2, if_pos hym, if_neg hzm, if_neg hz2] at hcxy hcyz
    exact hχ (x - (2 * M + 1)) y (z - (2 * M + 1)) (by omega) hy (by omega) (by omega)
      ⟨Fin.castSucc_inj.mp hcxy, Fin.castSucc_inj.mp hcyz⟩
  · -- Both `x > M` and `y > M`
    by_cases hx2 : x ≤ 2 * M + 1
    · have hy2 : y ≤ 2 * M + 1 := by
        by_contra hnot
        simp only [χ', if_neg hxm, if_pos hx2, if_neg hym, if_neg hnot] at hcxy
        exact Fin.castSucc_ne_last _ hcxy.symm
      have hzm : ¬ z ≤ M := by omega
      have hz2 : ¬ z ≤ 2 * M + 1 := by omega
      simp only [χ', if_neg hym, if_pos hy2, if_neg hzm, if_neg hz2] at hcyz
      exact Fin.castSucc_ne_last _ hcyz.symm
    · -- `x ≥ 2M + 2` and `y ≥ M + 1` ⇒ `z ≥ 3M + 3 > 3M + 1`, contradiction!
      omega

/-- **Exponential Schur Lower Bound (`S(k) ≥ (3^k - 1) / 2`):**
For EVERY `k ≥ 1`, there exists a sum-free `k`-coloring of `{1, ..., (3^k - 1) / 2}`. -/
theorem schur_lower_three_pow_pos :
    ∀ k : ℕ, 1 ≤ k → ∃ χ : ℕ → Fin k, IsSumFreeColoring k ((3 ^ k - 1) / 2) χ := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      -- `k = 1`: `(3^1 - 1) / 2 = 1`, constant color `0` is sum-free on `{1}`
      refine ⟨fun _ => 0, fun x y z hx hy hz hxyz _ => by omega⟩
    | succ m =>
      obtain ⟨χ, hχ⟩ := ih (by omega)
      obtain ⟨χ', hχ'⟩ := schur_tripling_step hχ
      have hpow_odd : 2 ∣ 3 ^ (m + 1) - 1 := by
        have h3 : (3 ^ (m + 1)) % 2 = 1 := by
          induction (m + 1) with
          | zero => simp
          | succ t iht => rw [pow_succ, Nat.mul_mod, iht]
        have hge : 1 ≤ 3 ^ (m + 1) := Nat.one_le_pow _ 3 (by decide)
        omega
      have heq : 3 * ((3 ^ (m + 1) - 1) / 2) + 1 = (3 ^ (m + 2) - 1) / 2 := by
        have hge : 1 ≤ 3 ^ (m + 1) := Nat.one_le_pow _ 3 (by decide)
        have hpow_succ : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := by rw [pow_succ, mul_comm]
        rcases hpow_odd with ⟨q, hq⟩
        have h1 : (3 ^ (m + 1) - 1) / 2 = q := by omega
        have h2 : 3 ^ (m + 2) - 1 = 2 * (3 * q + 1) := by omega
        omega
      rw [heq] at hχ'
      exact ⟨χ', hχ'⟩

/-- Certified Exact Schur Number `S(1) = 1` and `S(2) = 4`, plus certified witness `S(3) ≥ 13`. -/
theorem schur_exact_small_values :
    (∃ χ : ℕ → Fin 1, IsSumFreeColoring 1 1 χ) ∧
    (∀ χ : ℕ → Fin 1, ¬ IsSumFreeColoring 1 2 χ) ∧
    (∃ χ : ℕ → Fin 2, IsSumFreeColoring 2 4 χ) ∧
    (∀ χ : ℕ → Fin 2, ¬ IsSumFreeColoring 2 5 χ) ∧
    (∃ χ : ℕ → Fin 3, IsSumFreeColoring 3 13 χ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ => 0, fun x y z hx hy hz hxyz _ => by omega⟩
  · intro χ hχ
    exact hχ 1 1 2 (by omega) (by omega) (by omega) rfl ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · -- `{1, 4} ⊔ {2, 3}`
    let χ2 : ℕ → Fin 2 := fun x => if x = 1 ∨ x = 4 then 0 else 1
    refine ⟨χ2, fun x y z hx hy hz hxyz ⟨h1, h2⟩ => ?_⟩
    have hx4 : x ≤ 4 := by omega
    have hy4 : y ≤ 4 := by omega
    interval_cases x <;> interval_cases y <;> simp [χ2] at h1 h2 <;> omega
  · -- Every 2-coloring of `{1, 2, 3, 4, 5}` contains a monochromatic `x + y = z`
    intro χ hχ
    have h112 : χ 1 ≠ χ 2 := fun h => hχ 1 1 2 (by omega) (by omega) (by omega) rfl ⟨rfl, h⟩
    have h224 : χ 2 ≠ χ 4 := fun h => hχ 2 2 4 (by omega) (by omega) (by omega) rfl ⟨rfl, h⟩
    have h14 : χ 1 = χ 4 := by
      have f1 := (χ 1).isLt; have f2 := (χ 2).isLt; have f4 := (χ 4).isLt
      have n12 : (χ 1).val ≠ (χ 2).val := fun h => h112 (Fin.ext h)
      have n24 : (χ 2).val ≠ (χ 4).val := fun h => h224 (Fin.ext h)
      exact Fin.ext (by omega)
    have h13 : χ 1 ≠ χ 3 := fun h =>
      hχ 1 3 4 (by omega) (by omega) (by omega) rfl ⟨h, h.symm.trans h14⟩
    have h23 : χ 2 = χ 3 := by
      have f1 := (χ 1).isLt; have f2 := (χ 2).isLt; have f3 := (χ 3).isLt
      have n12 : (χ 1).val ≠ (χ 2).val := fun h => h112 (Fin.ext h)
      have n13 : (χ 1).val ≠ (χ 3).val := fun h => h13 (Fin.ext h)
      exact Fin.ext (by omega)
    -- Now `χ 1 = χ 4` and `χ 2 = χ 3`, so `χ 5` must match either `χ 1` (giving `1 + 4 = 5`) or `χ 2` (`2 + 3 = 5`)!
    have h5 : χ 5 = χ 1 ∨ χ 5 = χ 2 := by
      have f1 := (χ 1).isLt; have f2 := (χ 2).isLt; have f5 := (χ 5).isLt
      have n12 : (χ 1).val ≠ (χ 2).val := fun h => h112 (Fin.ext h)
      by_cases h51 : (χ 5).val = (χ 1).val
      · exact Or.inl (Fin.ext h51)
      · exact Or.inr (Fin.ext (by omega))
    rcases h5 with h51 | h52
    · exact hχ 1 4 5 (by omega) (by omega) (by omega) rfl ⟨h14, h14.symm.trans h51.symm⟩
    · exact hχ 2 3 5 (by omega) (by omega) (by omega) rfl ⟨h23, h23.symm.trans h52.symm⟩
  · -- Certified 3-coloring of `{1, ..., 13}`: `{1,4,10,13} ⊔ {2,3,11,12} ⊔ {5,6,7,8,9}`
    let χ3 : ℕ → Fin 3 := fun x =>
      if x = 1 ∨ x = 4 ∨ x = 10 ∨ x = 13 then 0
      else if x = 2 ∨ x = 3 ∨ x = 11 ∨ x = 12 then 1
      else 2
    refine ⟨χ3, fun x y z hx hy hz hxyz ⟨h1, h2⟩ => ?_⟩
    subst hxyz
    have hx13 : x ≤ 13 := by omega
    have hy13 : y ≤ 13 := by omega
    -- Check all 3 color classes directly by `omega`!
    by_cases cx0 : x = 1 ∨ x = 4 ∨ x = 10 ∨ x = 13
    · have cy0 : y = 1 ∨ y = 4 ∨ y = 10 ∨ y = 13 := by
        by_contra hnot
        have hx_eq : χ3 x = 0 := by simp [χ3, cx0]
        rw [hx_eq] at h1
        by_cases cy1 : y = 2 ∨ y = 3 ∨ y = 11 ∨ y = 12
        · simp [χ3, hnot, cy1] at h1
        · simp [χ3, hnot, cy1] at h1
      have cz0 : x + y = 1 ∨ x + y = 4 ∨ x + y = 10 ∨ x + y = 13 := by
        by_contra hnot
        have hy_eq : χ3 y = 0 := by simp [χ3, cy0]
        rw [hy_eq] at h2
        by_cases cz1 : x + y = 2 ∨ x + y = 3 ∨ x + y = 11 ∨ x + y = 12
        · simp [χ3, hnot, cz1] at h2
        · simp [χ3, hnot, cz1] at h2
      omega
    · by_cases cx1 : x = 2 ∨ x = 3 ∨ x = 11 ∨ x = 12
      · have cy1 : y = 2 ∨ y = 3 ∨ y = 11 ∨ y = 12 := by
          by_contra hnot
          have hx_eq : χ3 x = 1 := by simp [χ3, cx0, cx1]
          rw [hx_eq] at h1
          by_cases cy0 : y = 1 ∨ y = 4 ∨ y = 10 ∨ y = 13
          · simp [χ3, cy0] at h1
          · simp [χ3, cy0, hnot] at h1
        have cz1 : x + y = 2 ∨ x + y = 3 ∨ x + y = 11 ∨ x + y = 12 := by
          by_contra hnot
          have hy_eq : χ3 y = 1 := by
            have cy0 : ¬ (y = 1 ∨ y = 4 ∨ y = 10 ∨ y = 13) := by omega
            simp [χ3, cy0, cy1]
          rw [hy_eq] at h2
          by_cases cz0 : x + y = 1 ∨ x + y = 4 ∨ x + y = 10 ∨ x + y = 13
          · simp [χ3, cz0] at h2
          · simp [χ3, cz0, hnot] at h2
        omega
      · -- Color 2: `x ∈ {5, 6, 7, 8, 9}` and `y ∈ {5, 6, 7, 8, 9}`, so `x + y ∈ {10..13}`!
        have cy2 : ¬ (y = 1 ∨ y = 4 ∨ y = 10 ∨ y = 13) ∧ ¬ (y = 2 ∨ y = 3 ∨ y = 11 ∨ y = 12) := by
          have hx_eq : χ3 x = 2 := by simp [χ3, cx0, cx1]
          rw [hx_eq] at h1
          constructor
          · intro cy0; simp [χ3, cy0] at h1
          · intro cy1
            by_cases cy0 : y = 1 ∨ y = 4 ∨ y = 10 ∨ y = 13
            · simp [χ3, cy0] at h1
            · simp [χ3, cy0, cy1] at h1
        have cz2 : ¬ (x + y = 1 ∨ x + y = 4 ∨ x + y = 10 ∨ x + y = 13) ∧
            ¬ (x + y = 2 ∨ x + y = 3 ∨ x + y = 11 ∨ x + y = 12) := by
          have hy_eq : χ3 y = 2 := by simp [χ3, cy2.1, cy2.2]
          rw [hy_eq] at h2
          constructor
          · intro cz0; simp [χ3, cz0] at h2
          · intro cz1
            by_cases cz0 : x + y = 1 ∨ x + y = 4 ∨ x + y = 10 ∨ x + y = 13
            · simp [χ3, cz0] at h2
            · simp [χ3, cz0, cz1] at h2
        omega

/-! ## Section 3: Full Erdős–Turán–Lindström (1969) Sidon `B_2[1]` Bound (Erdős Problem #30) -/

/-- A finite set `A ⊆ ℕ` is a **Sidon set** (`B_2[1]`) if all pairwise sums `a + b` (`a ≤ b`)
are distinct. -/
def IsSidon (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Sum of `D` distinct positive integers is at least `D * (D + 1) / 2` (triangular bound). -/
lemma two_mul_sum_ge_card_mul_succ :
    ∀ S : Finset ℕ, (∀ x ∈ S, 1 ≤ x) → S.card * (S.card + 1) ≤ 2 * ∑ x ∈ S, x := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hpos
    by_cases hne : S.Nonempty
    · let M := S.max' hne
      have hM_mem : M ∈ S := Finset.max'_mem S hne
      have hM_ge : S.card ≤ M := by
        have hsub : S ⊆ Finset.Icc 1 M := fun x hx =>
          mem_Icc.mpr ⟨hpos x hx, Finset.le_max' S x hx⟩
        have hle := Finset.card_le_card hsub
        simpa using hle
      let S' := S.erase M
      have hS'_ss : S' ⊂ S := Finset.erase_ssubset hM_mem
      have hih := ih S' hS'_ss (fun x hx => hpos x (mem_erase.mp hx).2)
      have hsum := Finset.add_sum_erase S id hM_mem
      have hcard := Finset.card_erase_of_mem hM_mem
      have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hne
      have hsum_eq : ∑ x ∈ S, x = M + ∑ x ∈ S', x := by simpa [S'] using hsum.symm
      rw [hcard] at hih
      rw [hsum_eq]
      have hS_step : S.card * (S.card + 1) = (S.card - 1) * ((S.card - 1) + 1) + 2 * S.card := by
        cases hSc : S.card with
        | zero => omega
        | succ t => simp only [Nat.add_one_sub_one]; ring
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne; simp

/-- Telescoping shift-difference bound on a sorted sequence `e : Fin k ↪o ℕ` inside `[1, N]`:
for `1 ≤ r ≤ k`, `∑ i ∈ range (k - r), (e ⟨i + r, _⟩ - e ⟨i, _⟩) ≤ r * (N - 1)`. -/
lemma sorted_shift_diff_sum_le {k N r : ℕ} (e : Fin k ↪o ℕ)
    (h1 : ∀ i : Fin k, 1 ≤ e i) (hN : ∀ i : Fin k, e i ≤ N) (hr : 1 ≤ r) (hrk : r ≤ k) :
    ∑ i ∈ Finset.range (k - r),
      (if h : i + r < k then e ⟨i + r, h⟩ - e ⟨i, by omega⟩ else 0) ≤ r * (N - 1) := by
  have hterm_add : ∀ i ∈ Finset.range (k - r),
      (if h : i + r < k then e ⟨i + r, h⟩ - e ⟨i, by omega⟩ else 0) +
        (if h : i < k then e ⟨i, h⟩ else 0) =
      (if h : i + r < k then e ⟨i + r, h⟩ else 0) := by
    intro i hi
    have hi_lt : i < k - r := mem_range.mp hi
    have h1' : i + r < k := by omega
    have h2' : i < k := by omega
    simp only [dif_pos h1', dif_pos h2']
    have hmono : e ⟨i, h2'⟩ ≤ e ⟨i + r, h1'⟩ := e.monotone (by change i ≤ i + r; omega)
    omega
  have hsum_eq :
      (∑ i ∈ Finset.range (k - r),
        if h : i + r < k then e ⟨i + r, h⟩ - e ⟨i, by omega⟩ else 0) +
      (∑ i ∈ Finset.range (k - r), if h : i < k then e ⟨i, h⟩ else 0) =
      ∑ i ∈ Finset.range (k - r), if h : i + r < k then e ⟨i + r, h⟩ else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hterm_add
  -- Rewrite the RHS as `∑ j ∈ Ico r k, e j` and LHS second term as `∑ j ∈ range (k - r), e j`
  let f : ℕ → ℕ := fun j => if h : j < k then e ⟨j, h⟩ else 0
  have hrhs_eq : ∑ i ∈ Finset.range (k - r), (if h : i + r < k then e ⟨i + r, h⟩ else 0) =
      ∑ j ∈ Finset.Ico r k, f j := by
    have himg : (Finset.range (k - r)).image (fun i => i + r) = Finset.Ico r k := by
      ext j
      simp only [mem_image, mem_range, mem_Ico]
      constructor
      · rintro ⟨i, hi, rfl⟩; omega
      · intro ⟨hj1, hj2⟩; exact ⟨j - r, by omega, by omega⟩
    rw [← himg, Finset.sum_image (fun a _ b _ h => by omega)]
  -- Both `Ico r k` and `range (k - r)` share `Ico r (k - r)` when `r ≤ k - r`, or we can add
  -- `∑ j ∈ range r, f j` to both sides cleanly WITHOUT case splitting!
  have hadd_r : (∑ j ∈ Finset.range r, f j) + (∑ j ∈ Finset.Ico r k, f j) =
      ∑ j ∈ Finset.range k, f j := by
    have hunion : Finset.range r ∪ Finset.Ico r k = Finset.range k := by
      ext j; simp only [mem_union, mem_range, mem_Ico]; omega
    have hdisj : Disjoint (Finset.range r) (Finset.Ico r k) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
    rw [← Finset.sum_union hdisj, hunion]
  have hadd_top : (∑ j ∈ Finset.range (k - r), f j) + (∑ j ∈ Finset.Ico (k - r) k, f j) =
      ∑ j ∈ Finset.range k, f j := by
    have hunion : Finset.range (k - r) ∪ Finset.Ico (k - r) k = Finset.range k := by
      ext j; simp only [mem_union, mem_range, mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (k - r)) (Finset.Ico (k - r) k) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
    rw [← Finset.sum_union hdisj, hunion]
  have hbot_ge : r ≤ ∑ j ∈ Finset.range r, f j := by
    have h1' : ∀ j ∈ Finset.range r, 1 ≤ f j := fun j hj => by
      have hjk : j < k := by simp only [mem_range] at hj; omega
      simp only [f, dif_pos hjk]; exact h1 ⟨j, hjk⟩
    have := Finset.sum_le_sum h1'
    simpa [Finset.sum_const] using this
  have htop_le : ∑ j ∈ Finset.Ico (k - r) k, f j ≤ r * N := by
    have hN' : ∀ j ∈ Finset.Ico (k - r) k, f j ≤ N := fun j hj => by
      have hjk : j < k := (mem_Ico.mp hj).2
      simp only [f, dif_pos hjk]; exact hN ⟨j, hjk⟩
    have hle := Finset.sum_le_sum hN'
    have hcard : (Finset.Ico (k - r) k).card = r := by simp; omega
    rw [Finset.sum_const, hcard, smul_eq_mul] at hle
    exact hle
  have hN1 : 1 ≤ N := by
    have h0 : 0 < k := by omega
    exact le_trans (h1 ⟨0, h0⟩) (hN ⟨0, h0⟩)
  have hmul_sub : r * (N - 1) + r = r * N := by
    cases N with
    | zero => omega
    | succ M => simp [Nat.mul_succ]
  change (∑ i ∈ Finset.range (k - r),
      if h : i + r < k then e ⟨i + r, h⟩ - e ⟨i, by omega⟩ else 0) +
    (∑ j ∈ Finset.range (k - r), f j) =
    ∑ i ∈ Finset.range (k - r), if h : i + r < k then e ⟨i + r, h⟩ else 0 at hsum_eq
  rw [hrhs_eq] at hsum_eq
  omega

/-- Triangular sum identity: `2 * ∑ r ∈ Icc 1 m, r = m * (m + 1)`. -/
lemma two_mul_sum_Icc_one (m : ℕ) : 2 * ∑ r ∈ Finset.Icc 1 m, r = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ t ih =>
    have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    nlinarith

/-- **Lindström's (1969) Exact Integer Inequality for Sidon (`B_2[1]`) Sets:**
For every Sidon set `A ⊆ Icc 1 N` of cardinality `k` and every parameter `1 ≤ m ≤ k`, letting
`D = m * k - m * (m + 1) / 2`, we have `D * (D + 1) ≤ m * (m + 1) * (N - 1)`. -/
theorem sidon_erdos_turan_lindstrom_exact {N m : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 N) (hSidon : IsSidon A) (_hm1 : 1 ≤ m) (hmk : m ≤ A.card) :
    let D := m * A.card - m * (m + 1) / 2
    D * (D + 1) ≤ m * (m + 1) * (N - 1) := by
  intro D
  set k := A.card
  let e : Fin k ↪o ℕ := A.orderEmbOfFin rfl
  have he_mem : ∀ i : Fin k, e i ∈ A := fun i => A.orderEmbOfFin_mem rfl i
  have h1 : ∀ i : Fin k, 1 ≤ e i := fun i => (mem_Icc.mp (hsub (he_mem i))).1
  have hN : ∀ i : Fin k, e i ≤ N := fun i => (mem_Icc.mp (hsub (he_mem i))).2
  -- Index set `P = Σ r ∈ Icc 1 m, range (k - r)` of exact cardinality `D`
  let P : Finset (Σ _r : ℕ, ℕ) := (Finset.Icc 1 m).sigma fun r => Finset.range (k - r)
  have hP_card : P.card = D := by
    rw [Finset.card_sigma]
    simp only [Finset.card_range]
    have hsum_add : (∑ r ∈ Finset.Icc 1 m, (k - r)) + (∑ r ∈ Finset.Icc 1 m, r) = m * k := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ r ∈ Finset.Icc 1 m, (k - r) + r = k := fun r hr => by
        have := (mem_Icc.mp hr).2; omega
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, Nat.card_Icc]
      simp [smul_eq_mul]
    have htri := two_mul_sum_Icc_one m
    have htri_div : ∑ r ∈ Finset.Icc 1 m, r = m * (m + 1) / 2 := by omega
    have hD_eq : D = m * k - m * (m + 1) / 2 := rfl
    omega
  -- Difference map `diff ⟨r, i⟩ = e (i + r) - e i`
  let diff : (Σ _r : ℕ, ℕ) → ℕ := fun p =>
    if h : p.2 + p.1 < k then e ⟨p.2 + p.1, h⟩ - e ⟨p.2, by omega⟩ else 0
  have hdiff_pos : ∀ p ∈ P, 1 ≤ diff p := by
    rintro ⟨r, i⟩ hp
    simp only [P, mem_sigma, mem_Icc, mem_range] at hp
    have hlt : i + r < k := by omega
    simp only [diff, dif_pos hlt]
    have hstrict : e ⟨i, by omega⟩ < e ⟨i + r, hlt⟩ := e.strictMono (by change i < i + r; omega)
    omega
  have hdiff_inj : Set.InjOn diff (P : Set (Σ _r : ℕ, ℕ)) := by
    rintro ⟨r1, i1⟩ hp1 ⟨r2, i2⟩ hp2 heq
    simp only [mem_coe, P, mem_sigma, mem_Icc, mem_range] at hp1 hp2
    have h1lt : i1 + r1 < k := by omega
    have h2lt : i2 + r2 < k := by omega
    simp only [diff, dif_pos h1lt, dif_pos h2lt] at heq
    have hm1' : e ⟨i1, by omega⟩ < e ⟨i1 + r1, h1lt⟩ := e.strictMono (by change i1 < i1 + r1; omega)
    have hm2' : e ⟨i2, by omega⟩ < e ⟨i2 + r2, h2lt⟩ := e.strictMono (by change i2 < i2 + r2; omega)
    have hsum_eq : e ⟨i1 + r1, h1lt⟩ + e ⟨i2, by omega⟩ = e ⟨i2 + r2, h2lt⟩ + e ⟨i1, by omega⟩ := by
      omega
    rcases hSidon _ (he_mem _) _ (he_mem _) _ (he_mem _) _ (he_mem _) hsum_eq with
      ⟨ha, hb⟩ | ⟨ha, _⟩
    · have hi : i2 = i1 := congrArg Fin.val (e.injective hb)
      have hir : i1 + r1 = i2 + r2 := congrArg Fin.val (e.injective ha)
      have hr : r1 = r2 := by omega
      subst hi hr; rfl
    · have := congrArg Fin.val (e.injective ha)
      simp only at this
      omega
  -- Lower bound from triangular sum of `D` distinct positive differences
  have hlower : D * (D + 1) ≤ 2 * ∑ p ∈ P, diff p := by
    have htri := two_mul_sum_ge_card_mul_succ (P.image diff) (fun x hx => by
      rcases mem_image.mp hx with ⟨p, hp, rfl⟩; exact hdiff_pos p hp)
    rw [Finset.card_image_of_injOn hdiff_inj, hP_card,
      Finset.sum_image (fun a ha b hb h => hdiff_inj ha hb h)] at htri
    exact htri
  -- Upper bound by summing `sorted_shift_diff_sum_le` over `r ∈ Icc 1 m`
  have hupper : 2 * ∑ p ∈ P, diff p ≤ m * (m + 1) * (N - 1) := by
    dsimp only [P]
    rw [Finset.sum_sigma]
    have hsum_le : ∑ r ∈ Finset.Icc 1 m, ∑ i ∈ Finset.range (k - r), diff ⟨r, i⟩ ≤
        ∑ r ∈ Finset.Icc 1 m, r * (N - 1) := by
      refine Finset.sum_le_sum fun r hr => ?_
      simp only [mem_Icc] at hr
      exact sorted_shift_diff_sum_le e h1 hN hr.1 (le_trans hr.2 hmk)
    have htri := two_mul_sum_Icc_one m
    rw [← Finset.sum_mul] at hsum_le
    calc
      2 * ∑ r ∈ Finset.Icc 1 m, ∑ i ∈ Finset.range (k - r), diff ⟨r, i⟩
        ≤ 2 * ((∑ r ∈ Finset.Icc 1 m, r) * (N - 1)) := Nat.mul_le_mul_left 2 hsum_le
      _ = (2 * ∑ r ∈ Finset.Icc 1 m, r) * (N - 1) := by ring
      _ = m * (m + 1) * (N - 1) := by rw [htri]
  exact le_trans hlower hupper

/-- **Erdős–Turán–Lindström (1941 / 1969) Real Analytic Sidon Bound (Erdős Problem #30):**
For EVERY `N ≥ 1` and EVERY Sidon (`B_2[1]`) set `A ⊆ Finset.Icc 1 N`:
`(A.card : ℝ) ≤ Real.sqrt N + Real.sqrt (Real.sqrt N) + 1`. -/
theorem sidon_erdos_turan_real_bound {N : ℕ} (hN : 1 ≤ N) {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 N) (hSidon : IsSidon A) :
    (A.card : ℝ) ≤ Real.sqrt (N : ℝ) + Real.sqrt (Real.sqrt (N : ℝ)) + 1 := by
  set q : ℝ := Real.sqrt (Real.sqrt (N : ℝ))
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hq_pos : 0 < q := Real.sqrt_pos.mpr hsqrtN_pos
  have hq_ge1 : 1 ≤ q := by
    have h1 : 1 ≤ Real.sqrt (N : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN1
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
  have hq2 : q ^ 2 = Real.sqrt (N : ℝ) := Real.sq_sqrt (le_of_lt hsqrtN_pos)
  have hq4 : q ^ 4 = (N : ℝ) := by
    have : q ^ 4 = (q ^ 2) ^ 2 := by ring
    rw [this, hq2, Real.sq_sqrt (le_of_lt hNpos)]
  set m : ℕ := Nat.ceil q
  have hm_ge_q : q ≤ (m : ℝ) := Nat.le_ceil q
  have hm_lt : (m : ℝ) < q + 1 := Nat.ceil_lt_add_one (le_of_lt hq_pos)
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := le_trans hq_ge1 hm_ge_q
    exact_mod_cast this
  by_cases hmk : m ≤ A.card
  · have hlind := sidon_erdos_turan_lindstrom_exact hsub hSidon hm1 hmk
    set D : ℕ := m * A.card - m * (m + 1) / 2
    have hD_le : (D : ℝ) ^ 2 ≤ (m : ℝ) * ((m : ℝ) + 1) * (N : ℝ) := by
      have hnat : D ^ 2 ≤ m * (m + 1) * N := by
        have h1 : D ^ 2 ≤ D * (D + 1) := by nlinarith
        have h2 : m * (m + 1) * (N - 1) ≤ m * (m + 1) * N :=
          Nat.mul_le_mul_left _ (Nat.sub_le N 1)
        exact le_trans (le_trans h1 hlind) h2
      exact_mod_cast hnat
    -- Relate `D` to `m * k - m * (m + 1) / 2` in `ℝ`
    have hhalf_le : m * (m + 1) / 2 ≤ m * A.card := by
      have : m * (m + 1) ≤ 2 * (m * A.card) := by nlinarith
      omega
    have h2dvd : 2 ∣ m * (m + 1) := (Nat.even_mul_succ_self m).two_dvd
    have hD_real : (D : ℝ) = (m : ℝ) * (A.card : ℝ) - (m : ℝ) * ((m : ℝ) + 1) / 2 := by
      have hnat_eq : 2 * D + m * (m + 1) = 2 * (m * A.card) := by
        have hdiv : 2 * (m * (m + 1) / 2) = m * (m + 1) := Nat.mul_div_cancel' h2dvd
        dsimp only [D]; omega
      have hr : 2 * (D : ℝ) + (m : ℝ) * ((m : ℝ) + 1) = 2 * ((m : ℝ) * (A.card : ℝ)) := by
        exact_mod_cast hnat_eq
      linarith
    have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le hq_pos hm_ge_q
    -- Show `D ≤ m * (√N + q / 2)` by squaring both sides!
    have hsq_bound : (D : ℝ) ^ 2 ≤ ((m : ℝ) * (Real.sqrt (N : ℝ) + q / 2)) ^ 2 := by
      -- Need `m * (m + 1) * N ≤ m^2 * (N + q * √N + q^2 / 4)`
      -- i.e. `m * N ≤ m^2 * q * √N + m^2 * q^2 / 4`, which follows from `N = q^3 * q ≤ q^3 * m = m * q * √N`!
      have hkey : (m : ℝ) * (N : ℝ) ≤ (m : ℝ) ^ 2 * (q * Real.sqrt (N : ℝ)) := by
        have hN_eq : (N : ℝ) = q * (q * Real.sqrt (N : ℝ)) := by
          rw [← hq2]; nlinarith [hq4]
        have h1 : (m : ℝ) * q ≤ (m : ℝ) ^ 2 := by nlinarith
        have hpos_q : 0 ≤ q * Real.sqrt (N : ℝ) := by positivity
        calc
          (m : ℝ) * (N : ℝ) = (m : ℝ) * (q * (q * Real.sqrt (N : ℝ))) :=
            congrArg ((m : ℝ) * ·) hN_eq
          _ = ((m : ℝ) * q) * (q * Real.sqrt (N : ℝ)) := by ring
          _ ≤ (m : ℝ) ^ 2 * (q * Real.sqrt (N : ℝ)) := mul_le_mul_of_nonneg_right h1 hpos_q
      have hexp : ((m : ℝ) * (Real.sqrt (N : ℝ) + q / 2)) ^ 2 =
          (m : ℝ) ^ 2 * (N : ℝ) + (m : ℝ) ^ 2 * (q * Real.sqrt (N : ℝ)) + (m : ℝ) ^ 2 * q ^ 2 / 4 := by
        have hsqN : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (le_of_lt hNpos)
        nlinarith
      have hterm_nonneg : 0 ≤ (m : ℝ) ^ 2 * q ^ 2 / 4 := by positivity
      nlinarith
    have hD_le_lin : (D : ℝ) ≤ (m : ℝ) * (Real.sqrt (N : ℝ) + q / 2) := by
      have hR_nonneg : 0 ≤ (m : ℝ) * (Real.sqrt (N : ℝ) + q / 2) := by positivity
      nlinarith [sq_nonneg ((D : ℝ) - (m : ℝ) * (Real.sqrt (N : ℝ) + q / 2))]
    rw [hD_real] at hD_le_lin
    -- Divide by `m > 0`: `k ≤ √N + q / 2 + (m + 1) / 2 < √N + q + 1`
    have hdiv : (A.card : ℝ) - ((m : ℝ) + 1) / 2 ≤ Real.sqrt (N : ℝ) + q / 2 := by
      nlinarith
    linarith
  · -- Case `A.card < m < q + 1`
    have hlt : (A.card : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : A.card < m)
    linarith

/-! ## Section 4: Certified Singer Modular Perfect Difference Set Witnesses (`q = 2, 3`) -/

/-- A subset `A ⊆ ZMod v` is a modular Sidon / difference-free set if all nonzero differences
`a - b` (`a ≠ b`) are distinct. -/
def IsModSidon (v : ℕ) (A : Finset (ZMod v)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a ≠ b → c ≠ d → a - b = c - d → a = c ∧ b = d

/-- Certified Singer `q = 2` (`v = 7`) and `q = 3` (`v = 13`) modular perfect difference sets. -/
theorem singer_q2_and_q3_witnesses :
    IsModSidon 7 ({0, 1, 3} : Finset (ZMod 7)) ∧
    IsModSidon 13 ({0, 1, 3, 9} : Finset (ZMod 13)) := by
  constructor
  · intro a ha b hb c hc d hd hab hcd heq
    simp only [mem_insert, mem_singleton] at ha hb hc hd
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
      first | exact ⟨rfl, rfl⟩ | exact absurd rfl hab | exact absurd rfl hcd |
        (exfalso; revert heq; decide)
  · intro a ha b hb c hc d hd hab hcd heq
    simp only [mem_insert, mem_singleton] at ha hb hc hd
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl | rfl <;>
      first | exact ⟨rfl, rfl⟩ | exact absurd rfl hab | exact absurd rfl hcd |
        (exfalso; revert heq; decide)

/-! ## Section 5: Kernel Axiom Audit -/

#print axioms multicolor_ramsey_triangle
#print axioms schur_theorem
#print axioms schur_tripling_step
#print axioms schur_lower_three_pow_pos
#print axioms schur_exact_small_values
#print axioms two_mul_sum_ge_card_mul_succ
#print axioms sidon_erdos_turan_lindstrom_exact
#print axioms sidon_erdos_turan_real_bound
#print axioms singer_q2_and_q3_witnesses

end Wave18.SchurRadoRamseyAndSidonExtremalObstructions
