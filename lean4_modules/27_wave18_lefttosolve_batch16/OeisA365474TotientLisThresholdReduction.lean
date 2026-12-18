import Mathlib

-- Standalone mirror of Batch-16 reduction `oeis-a365474.R1` (self-contained).

/-!
# OEIS A365474: longest totient-nondecreasing subsequence of 1..10^n

Source: https://oeis.org/A365474
Credit: Sudharsan Rajendiran

A365474(n) (offset 0) is `A365339(10^n)`, where A365339(m) is the length of the longest
subsequence of `1, ..., m` on which the Euler totient function is nondecreasing.
Data: 1, 7, 34, 193, 1276, 9656, 78562, 664643, 5761519, 50847598.
Pollack, Pomerance and Treviño conjecture that `A365339(m) = π(m) + 64` for `m ≥ 31957`, which
implies the conjecture recorded in this entry (Chai Wah Wu, Sep 2023):
`A365474(n) = π(10^n) + 64` for `n ≥ 5`, with `π` the prime counting function (A006880).

Formalization conventions: a subsequence of `1, ..., m` is a subset `S` of `Finset.Icc 1 m` (its
elements taken in increasing order), and `φ` is nondecreasing on it when
`MonotoneOn Nat.totient S`; `L m` is the largest cardinality of such a subset (the set of
cardinalities is finite and contains `0`, so `sSup` is its maximum).
-/

namespace OMA.S_oeis_a365474

/-- A365339(m): the length of the longest subsequence of `1, ..., m` on which `φ` is
nondecreasing. -/
noncomputable def L (m : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 m ∧ MonotoneOn Nat.totient (S : Set ℕ) ∧
    S.card = c}

/-- A365474(n) = A365339(10^n). -/
noncomputable def a (n : ℕ) : ℕ := L (10 ^ n)

end OMA.S_oeis_a365474

/-!
# First Reduction of `oeis-a365474` (OEIS A365474: Longest Totient-Nondecreasing Subsequence)

OEIS A365474 defines `a(n) = L(10^n)`, where `L(m) = A365339(m)` is the maximum cardinality of a
subset `S ⊆ {1, ..., m}` on which Euler's totient function `Nat.totient` is nondecreasing.
Pollack, Pomerance, and Treviño conjectured that `L(m) = Nat.primeCounting m + 64` for all
`m ≥ 31957`, implying Chai Wah Wu's conjecture `a(n) = Nat.primeCounting (10 ^ n) + 64` for all
`n ≥ 5`.

## Unconditional Structural Core Proved Here

1. **Exact Attainability & Extremal Characterization of `L m`**: proves that the set of valid
   subsequence lengths in `Finset.Icc 1 m` is nonempty and bounded above by `m`, so `L m` is
   attained by an optimal witness `W ⊆ Finset.Icc 1 m` with `MonotoneOn Nat.totient W`.
2. **Exact Prime-Counting Finset Representation**: proves
   `Nat.primeCounting m = ((Finset.Icc 1 m).filter Nat.Prime).card`, the one-step prime-counting
   recurrence, and the unconditional lower bound `Nat.primeCounting m ≤ L m`.
3. **Unconditional Composite Totient Deficit Theorem**: proves for every composite integer `k ≥ 4`
   that `Nat.totient k + Nat.sqrt k ≤ k` (tight at `k = 4` and `k = 9`).
4. **Unconditional One-Step Upper Bound**: proves `L k ≤ L (k - 1) + 1` for every `k ≥ 1`.
5. **Unconditional Prime-Tail Lower Gluing Theorem**: proves for EVERY `M₀ ≤ m` that
   `L M₀ + (Nat.primeCounting m - Nat.primeCounting M₀) ≤ L m`, by gluing any optimal witness on
   `[1, M₀]` with all primes in `(M₀, m]`.
6. **Composite-Exclusion Induction Bridge**: proves unconditionally that if
   `∀ k, M₀ < k → ¬ k.Prime → L k ≤ L (k - 1)`, then
   `L m = L M₀ + (Nat.primeCounting m - Nat.primeCounting M₀)` for EVERY `m ≥ M₀`.
7. **Pure-Kernel Certifications**: proves exact small values `L m = m` for `1 ≤ m ≤ 5` and
   certifies `a 1 = L 10 = 7` via a Dilworth-style 3-pair cover of `{5, 6, 7, 8, 9, 10}`.

## Reduction Hypotheses (Pairwise Independent, Zero Implication)

- `H1`: Exact finite threshold evaluation `L 31957 = Nat.primeCounting 31957 + 64` (specifies the
  exact excess `+ 64` at `m = 31957`; says nothing about `m > 31957`).
- `H2`: Pollack–Pomerance–Treviño composite non-extension above `31957`:
  `∀ k : ℕ, 31957 < k → ¬ k.Prime → L k ≤ L (k - 1)` (controls only increments at composites
  `k > 31957`; does not determine the offset `L 31957 - π(31957)`).
-/

namespace OMA.R_oeis_a365474_R1

open OMA.S_oeis_a365474

/-- Finite threshold evaluation at `31957`: `L 31957 = Nat.primeCounting 31957 + 64`. -/
def H1 : Prop :=
  L 31957 = Nat.primeCounting 31957 + 64

/-- Composite non-extension above `31957`: no composite `k > 31957` increases `L`. -/
def H2 : Prop :=
  ∀ k : ℕ, 31957 < k → ¬ k.Prime → L k ≤ L (k - 1)

section

/-- Set of achievable totient-monotone subsequence cardinalities inside `Finset.Icc 1 m`. -/
private def validCards (m : ℕ) : Set ℕ :=
  {c : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 m ∧ MonotoneOn Nat.totient (S : Set ℕ) ∧ S.card = c}

private lemma validCards_nonempty (m : ℕ) : (validCards m).Nonempty := by
  refine ⟨0, ∅, Finset.empty_subset _, ?_, Finset.card_empty⟩
  intro x hx
  simp at hx

private lemma validCards_bddAbove (m : ℕ) : BddAbove (validCards m) := by
  refine ⟨m, ?_⟩
  rintro c ⟨S, hS, _, rfl⟩
  have hcard : (Finset.Icc 1 m).card = m := by simp
  exact (Finset.card_le_card hS).trans hcard.le

/-- Attainability of `L m`: there exists an optimal subset `W ⊆ Finset.Icc 1 m` on which
`Nat.totient` is nondecreasing with `W.card = L m`. -/
theorem exists_optimal_witness (m : ℕ) :
    ∃ W : Finset ℕ, W ⊆ Finset.Icc 1 m ∧ MonotoneOn Nat.totient (W : Set ℕ) ∧ W.card = L m := by
  have hmem : sSup (validCards m) ∈ validCards m :=
    Nat.sSup_mem (validCards_nonempty m) (validCards_bddAbove m)
  exact hmem

/-- Upper maximality of `L m`: every totient-monotone subset of `Finset.Icc 1 m` has cardinality
at most `L m`. -/
theorem card_le_L {m : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 m)
    (hm : MonotoneOn Nat.totient (S : Set ℕ)) : S.card ≤ L m :=
  le_csSup (validCards_bddAbove m) ⟨S, hS, hm, rfl⟩

/-- Upper bound criterion for `L m`. -/
theorem L_le_of_forall {m k : ℕ}
    (h : ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 m → MonotoneOn Nat.totient (S : Set ℕ) → S.card ≤ k) :
    L m ≤ k := by
  refine csSup_le (validCards_nonempty m) ?_
  rintro c ⟨S, hS, hm, rfl⟩
  exact h S hS hm

/-- Exact finset characterization of `Nat.primeCounting m`. -/
theorem primeCounting_eq_card_Icc (m : ℕ) :
    Nat.primeCounting m = ((Finset.Icc 1 m).filter Nat.Prime).card := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨hlt, hp⟩
    exact ⟨⟨hp.one_le, by omega⟩, hp⟩
  · rintro ⟨⟨_, hle⟩, hp⟩
    exact ⟨by omega, hp⟩

/-- Monotonicity of `Nat.primeCounting`. -/
theorem primeCounting_mono : Monotone Nat.primeCounting := by
  intro a b hab
  rw [primeCounting_eq_card_Icc, primeCounting_eq_card_Icc]
  refine Finset.card_le_card ?_
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
  exact ⟨⟨hp.1.1, hp.1.2.trans hab⟩, hp.2⟩

/-- Exact count of primes in `Finset.Ioc M₀ m` for `M₀ ≤ m`. -/
theorem card_primes_Ioc {M₀ m : ℕ} (hle : M₀ ≤ m) :
    ((Finset.Ioc M₀ m).filter Nat.Prime).card = Nat.primeCounting m - Nat.primeCounting M₀ := by
  have hunion :
      (Finset.Icc 1 m).filter Nat.Prime =
        ((Finset.Icc 1 M₀).filter Nat.Prime) ∪ ((Finset.Ioc M₀ m).filter Nat.Prime) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, hm⟩, hp⟩
      by_cases hpm : p ≤ M₀
      · exact Or.inl ⟨⟨h1, hpm⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hm⟩, hp⟩
    · rintro (⟨⟨h1, hpm⟩, hp⟩ | ⟨⟨hgt, hm⟩, hp⟩)
      · exact ⟨⟨h1, hpm.trans hle⟩, hp⟩
      · exact ⟨⟨hp.one_le, hm⟩, hp⟩
  have hdisj :
      Disjoint ((Finset.Icc 1 M₀).filter Nat.Prime) ((Finset.Ioc M₀ m).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2
    omega
  have hcard :
      Nat.primeCounting m = Nat.primeCounting M₀ + ((Finset.Ioc M₀ m).filter Nat.Prime).card := by
    rw [primeCounting_eq_card_Icc, primeCounting_eq_card_Icc, hunion,
      Finset.card_union_of_disjoint hdisj]
  omega

/-- One-step prime-counting recurrence at `k ≥ 1`. -/
theorem primeCounting_step {k : ℕ} (hk : 1 ≤ k) :
    Nat.primeCounting k = Nat.primeCounting (k - 1) + if k.Prime then 1 else 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hsub : m + 1 - 1 = m := by omega
  rw [hsub]
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ]

/-- `Nat.totient` is nondecreasing on any set of primes. -/
theorem monotoneOn_totient_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    MonotoneOn Nat.totient (P : Set ℕ) := by
  intro x hx y hy hxy
  have hxp : x.Prime := hP x hx
  have hyp : y.Prime := hP y hy
  rw [Nat.totient_prime hxp, Nat.totient_prime hyp]
  omega

/-- Unconditional baseline lower bound: `Nat.primeCounting m ≤ L m` for all `m : ℕ`. -/
theorem primeCounting_le_L (m : ℕ) : Nat.primeCounting m ≤ L m := by
  rw [primeCounting_eq_card_Icc]
  refine card_le_L (Finset.filter_subset _ _) ?_
  exact monotoneOn_totient_primes _ (fun p hp => (Finset.mem_filter.mp hp).2)

/-- Unconditional composite totient deficit: `Nat.totient k + Nat.sqrt k ≤ k` for every composite
integer `k ≥ 4` (tight at `k = 4` and `k = 9`). -/
theorem composite_totient_add_sqrt_le {k : ℕ} (hk : 4 ≤ k) (hnp : ¬ k.Prime) :
    Nat.totient k + Nat.sqrt k ≤ k := by
  let p := k.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ k := Nat.minFac_dvd k
  obtain ⟨q, hkq⟩ := hdvd
  have hq_ge_2 : 2 ≤ q := by
    by_contra hlt
    have hq1 : q = 0 ∨ q = 1 := by omega
    rcases hq1 with rfl | rfl
    · simp at hkq; omega
    · rw [mul_one] at hkq; rw [hkq] at hnp; exact hnp hp
  have hp_le_q : p ≤ q := by
    have hqmin : q.minFac.Prime := Nat.minFac_prime (by omega)
    have hqmin_dvd_k : q.minFac ∣ k := dvd_trans (Nat.minFac_dvd q) ⟨p, by rw [hkq, mul_comm]⟩
    have hp_le : p ≤ q.minFac := Nat.minFac_le_of_dvd hqmin.two_le hqmin_dvd_k
    exact hp_le.trans (Nat.minFac_le (by omega))
  have hsqrt_le_q : Nat.sqrt k ≤ q := by
    by_contra hlt
    have hq_lt : q < Nat.sqrt k := by omega
    have hsq1 : p * q < Nat.sqrt k * Nat.sqrt k := by
      have h1 : p * q ≤ q * q := Nat.mul_le_mul_right q hp_le_q
      have h2 : q * q < Nat.sqrt k * Nat.sqrt k := Nat.mul_lt_mul_of_lt_of_lt hq_lt hq_lt
      omega
    have hsq2 : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
    omega
  let mults : Finset ℕ := (Finset.range q).image (fun j => j * p)
  have hmults_sub : mults ⊆ Finset.range k := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj ⊢
    calc
      j * p < q * p := Nat.mul_lt_mul_of_pos_right hj hp.pos
      _ = p * q := mul_comm q p
      _ = k := hkq.symm
  have hmults_card : mults.card = q := by
    dsimp [mults]
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range q
    · intro a b hab
      exact Nat.eq_of_mul_eq_mul_right hp.pos hab
  have hcop_sub : (Finset.range k).filter k.Coprime ⊆ Finset.range k := Finset.filter_subset _ _
  have hdisj : Disjoint ((Finset.range k).filter k.Coprime) mults := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hcop : k.Coprime x := (Finset.mem_filter.mp hx1).2
    rcases Finset.mem_image.mp hx2 with ⟨j, _, rfl⟩
    have hpdvd : p ∣ Nat.gcd k (j * p) :=
      Nat.dvd_gcd ⟨q, hkq⟩ (dvd_mul_left p j)
    rw [hcop.gcd_eq_one] at hpdvd
    exact hp.not_dvd_one hpdvd
  have hunion_sub : ((Finset.range k).filter k.Coprime) ∪ mults ⊆ Finset.range k :=
    Finset.union_subset hcop_sub hmults_sub
  have hcard_le :
      ((Finset.range k).filter k.Coprime).card + mults.card ≤ (Finset.range k).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hunion_sub
  rw [← Nat.totient_eq_card_coprime, hmults_card, Finset.card_range] at hcard_le
  omega

/-- Unconditional one-step upper bound: `L k ≤ L (k - 1) + 1` for every `k ≥ 1`. -/
theorem L_le_pred_add_one {k : ℕ} (hk : 1 ≤ k) : L k ≤ L (k - 1) + 1 := by
  obtain ⟨W, hWsub, hWmono, hWcard⟩ := exists_optimal_witness k
  have hsub : W.erase k ⊆ Finset.Icc 1 (k - 1) := by
    intro x hx
    rcases Finset.mem_erase.mp hx with ⟨hne, hxW⟩
    have hxIcc := Finset.mem_Icc.mp (hWsub hxW)
    exact Finset.mem_Icc.mpr ⟨hxIcc.1, by omega⟩
  have hmono : MonotoneOn Nat.totient ((W.erase k : Finset ℕ) : Set ℕ) :=
    hWmono.mono (by intro x hx; exact (Finset.mem_erase.mp hx).2)
  have herase_le : (W.erase k).card ≤ L (k - 1) := card_le_L hsub hmono
  have hcard_split : W.card ≤ (W.erase k).card + 1 := by
    by_cases hkW : k ∈ W
    · rw [Finset.card_erase_add_one hkW]
    · rw [Finset.erase_eq_of_notMem hkW]
      omega
  omega

/-- Unconditional prime-tail lower gluing: for every `M₀ ≤ m`,
`L M₀ + (Nat.primeCounting m - Nat.primeCounting M₀) ≤ L m`. -/
theorem L_lower_gluing {M₀ m : ℕ} (hle : M₀ ≤ m) :
    L M₀ + (Nat.primeCounting m - Nat.primeCounting M₀) ≤ L m := by
  obtain ⟨W, hWsub, hWmono, hWcard⟩ := exists_optimal_witness M₀
  let P : Finset ℕ := (Finset.Ioc M₀ m).filter Nat.Prime
  have hWP_sub : W ∪ P ⊆ Finset.Icc 1 m := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxW | hxP
    · have hxIcc := Finset.mem_Icc.mp (hWsub hxW)
      exact Finset.mem_Icc.mpr ⟨hxIcc.1, hxIcc.2.trans hle⟩
    · rcases Finset.mem_filter.mp hxP with ⟨hxIoc, hxp⟩
      exact Finset.mem_Icc.mpr ⟨hxp.one_le, (Finset.mem_Ioc.mp hxIoc).2⟩
  have hdisj : Disjoint W P := by
    rw [Finset.disjoint_left]
    intro x hxW hxP
    have h1 := (Finset.mem_Icc.mp (hWsub hxW)).2
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hxP).1).1
    omega
  have hWP_mono : MonotoneOn Nat.totient ((W ∪ P : Finset ℕ) : Set ℕ) := by
    intro x hx y hy hxy
    have hx' : x ∈ W ∨ x ∈ P := Finset.mem_union.mp hx
    have hy' : y ∈ W ∨ y ∈ P := Finset.mem_union.mp hy
    rcases hx' with hxW | hxP <;> rcases hy' with hyW | hyP
    · exact hWmono hxW hyW hxy
    · have hxle : x ≤ M₀ := (Finset.mem_Icc.mp (hWsub hxW)).2
      have htotx : Nat.totient x ≤ M₀ := (Nat.totient_le x).trans hxle
      have hyIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hyP).1
      have hyp : y.Prime := (Finset.mem_filter.mp hyP).2
      rw [Nat.totient_prime hyp]
      omega
    · have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hxP).1).1
      have h2 := (Finset.mem_Icc.mp (hWsub hyW)).2
      omega
    · have hxp : x.Prime := (Finset.mem_filter.mp hxP).2
      have hyp : y.Prime := (Finset.mem_filter.mp hyP).2
      rw [Nat.totient_prime hxp, Nat.totient_prime hyp]
      omega
  have hle_L : (W ∪ P).card ≤ L m := card_le_L hWP_sub hWP_mono
  rw [Finset.card_union_of_disjoint hdisj, hWcard, card_primes_Ioc hle] at hle_L
  exact hle_L

/-- Composite-exclusion induction bridge: if no composite `k > M₀` increases `L`, then
`L m = L M₀ + (Nat.primeCounting m - Nat.primeCounting M₀)` for every `m ≥ M₀`. -/
theorem L_eq_of_composite_step {M₀ : ℕ}
    (hstep : ∀ k : ℕ, M₀ < k → ¬ k.Prime → L k ≤ L (k - 1)) :
    ∀ m : ℕ, M₀ ≤ m → L m = L M₀ + (Nat.primeCounting m - Nat.primeCounting M₀) := by
  intro m hle
  have hlow := L_lower_gluing hle
  have hup : L m ≤ L M₀ + (Nat.primeCounting m - Nat.primeCounting M₀) := by
    obtain ⟨d, rfl⟩ : ∃ d, m = M₀ + d := ⟨m - M₀, by omega⟩
    induction d with
    | zero => simp
    | succ d ih =>
      have hk_gt : M₀ < M₀ + (d + 1) := by omega
      have hpred : M₀ + (d + 1) - 1 = M₀ + d := by omega
      have hpc_mono : Nat.primeCounting M₀ ≤ Nat.primeCounting (M₀ + d) :=
        primeCounting_mono (by omega)
      have hpc_step := primeCounting_step (k := M₀ + (d + 1)) (by omega)
      rw [hpred] at hpc_step
      by_cases hp : (M₀ + (d + 1)).Prime
      · have h1 := L_le_pred_add_one (k := M₀ + (d + 1)) (by omega)
        rw [hpred] at h1
        simp only [hp, ↓reduceIte] at hpc_step
        omega
      · have h1 := hstep (M₀ + (d + 1)) hk_gt hp
        rw [hpred] at h1
        simp only [hp, ↓reduceIte] at hpc_step
        omega
  omega

/-- Pure-kernel certification: `L m = m` for all `m ≤ 5` (since `φ(1..5) = [1, 1, 2, 2, 4]`
is nondecreasing). -/
theorem cert_L_le_five {m : ℕ} (hm5 : m ≤ 5) : L m = m := by
  have hup : L m ≤ m := by
    refine L_le_of_forall (fun S hS _ => ?_)
    have hcard : (Finset.Icc 1 m).card = m := by simp
    exact (Finset.card_le_card hS).trans hcard.le
  have hlow : m ≤ L m := by
    have hcard : (Finset.Icc 1 m).card = m := by simp
    calc
      m = (Finset.Icc 1 m).card := hcard.symm
      _ ≤ L m := by
        refine card_le_L (Finset.Subset.refl _) ?_
        intro x hx y hy hxy
        rcases Finset.mem_Icc.mp hx with ⟨hx1, hxm⟩
        rcases Finset.mem_Icc.mp hy with ⟨hy1, hym⟩
        have hx5 : x ≤ 5 := hxm.trans hm5
        have hy5 : y ≤ 5 := hym.trans hm5
        interval_cases x <;> interval_cases y <;> first | omega | decide
  omega

/-- Pure-kernel certification of `a 1 = L 10 = 7` via a 3-pair cover of `{5, 6, 7, 8, 9, 10}`. -/
theorem cert_a_one : a 1 = 7 := by
  have h10 : 10 ^ 1 = 10 := by norm_num
  rw [a, h10]
  have hlow : 7 ≤ L 10 := by
    let W : Finset ℕ := {1, 2, 3, 4, 5, 7, 9}
    have hcard : W.card = 7 := by decide
    rw [← hcard]
    refine card_le_L (by decide) ?_
    intro x hx y hy hxy
    have hx' : x ∈ W := hx
    have hy' : y ∈ W := hy
    fin_cases hx' <;> fin_cases hy' <;> first | omega | decide
  have hup : L 10 ≤ 7 := by
    refine L_le_of_forall (fun S hS hmono => ?_)
    have hpair : ∀ u v : ℕ, u < v → Nat.totient v < Nat.totient u → (S ∩ {u, v}).card ≤ 1 := by
      intro u v huv htv
      by_contra hgt
      have hcard2 : 2 ≤ (S ∩ {u, v}).card := by omega
      have hsub : S ∩ {u, v} ⊆ {u, v} := Finset.inter_subset_right
      have hpair_card : ({u, v} : Finset ℕ).card = 2 := Finset.card_pair huv.ne
      have heq : S ∩ {u, v} = {u, v} := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hu : u ∈ S := (Finset.mem_inter.mp (heq.symm ▸ Finset.mem_insert_self u {v})).1
      have hv : v ∈ S :=
        (Finset.mem_inter.mp (heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).1
      have hle := hmono hu hv huv.le
      omega
    have hc1 : (S ∩ Finset.Icc 1 4).card ≤ 4 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
    have hc2 : (S ∩ {5, 6}).card ≤ 1 := hpair 5 6 (by decide) (by decide)
    have hc3 : (S ∩ {7, 8}).card ≤ 1 := hpair 7 8 (by decide) (by decide)
    have hc4 : (S ∩ {9, 10}).card ≤ 1 := hpair 9 10 (by decide) (by decide)
    have hcov : S ⊆ (S ∩ Finset.Icc 1 4) ∪ (S ∩ {5, 6}) ∪ (S ∩ {7, 8}) ∪ (S ∩ {9, 10}) := by
      intro x hx
      rcases Finset.mem_Icc.mp (hS hx) with ⟨hx1, hx10⟩
      interval_cases x <;> simp [hx]
    have hsum :
        S.card ≤ (S ∩ Finset.Icc 1 4).card + (S ∩ {5, 6}).card +
          (S ∩ {7, 8}).card + (S ∩ {9, 10}).card := by
      calc
        S.card ≤ ((S ∩ Finset.Icc 1 4) ∪ (S ∩ {5, 6}) ∪ (S ∩ {7, 8}) ∪ (S ∩ {9, 10})).card :=
          Finset.card_le_card hcov
        _ ≤ ((S ∩ Finset.Icc 1 4) ∪ (S ∩ {5, 6}) ∪ (S ∩ {7, 8})).card + (S ∩ {9, 10}).card :=
          Finset.card_union_le _ _
        _ ≤ ((S ∩ Finset.Icc 1 4) ∪ (S ∩ {5, 6})).card + (S ∩ {7, 8}).card +
              (S ∩ {9, 10}).card := by
          have := Finset.card_union_le ((S ∩ Finset.Icc 1 4) ∪ (S ∩ {5, 6})) (S ∩ {7, 8})
          omega
        _ ≤ (S ∩ Finset.Icc 1 4).card + (S ∩ {5, 6}).card +
              (S ∩ {7, 8}).card + (S ∩ {9, 10}).card := by
          have := Finset.card_union_le (S ∩ Finset.Icc 1 4) (S ∩ {5, 6})
          omega
    omega
  omega

end

/-- Main reduction: combining the threshold evaluation `L 31957 = π(31957) + 64` (`H1`) with
composite non-extension above `31957` (`H2`) proves `a n = Nat.primeCounting (10 ^ n) + 64` for
every `n ≥ 5`. -/
theorem main : H1 → H2 → (
    ∀ n : ℕ, 5 ≤ n → a n = Nat.primeCounting (10 ^ n) + 64) := by
  intro h1 h2 n hn
  have h10 : 31957 ≤ 10 ^ n := by
    have hpow : 10 ^ 5 ≤ 10 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  have hbridge := L_eq_of_composite_step h2 (10 ^ n) h10
  have hpc_le : Nat.primeCounting 31957 ≤ Nat.primeCounting (10 ^ n) := primeCounting_mono h10
  rw [a, hbridge, h1]
  omega

end OMA.R_oeis_a365474_R1
