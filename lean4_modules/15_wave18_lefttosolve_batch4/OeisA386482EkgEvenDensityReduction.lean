import Mathlib

-- Standalone mirror of Batch-4 reduction `oeis-a386482.R1` (self-contained).

/-!
# OEIS A386482: EKG-like sequence preferring the closest smaller unused number

Source: https://oeis.org/A386482
Credit: Sudharsan Rajendiran

A386482 is defined by `a(1) = 1`, `a(2) = 2`; thereafter `a(n)` is either the greatest number
`k < a(n-1)` not already used such that `gcd(k, a(n-1)) > 1`, or if no such `k` exists then `a(n)`
is the smallest number `k > a(n-1)` not already used such that `gcd(k, a(n-1)) > 1` (offset 1).
The entry states the conjecture (from emails of Geoffrey Caveney) that every positive number
appears. We state: for every `k ≥ 1` there is `n ≥ 1` with `a(n) = k`.

Conventions: numbers are positive integers (so `k = 0` is never a candidate). `terms n` is the list
`[a(1), ..., a(n+2)]`; `next L` computes the term following the list `L` of previous terms, whose
last entry is `p = a(n-1)`: `below L` is the finset of candidates `0 < k < p` not in `L` with
`1 < gcd(k, p)`; if it is nonempty its maximum is taken, otherwise the least `k > p` not in `L`
with `1 < gcd(k, p)` (which exists, e.g. among the multiples of `p`; `p ≥ 2` always holds).
-/

namespace OMA.S_oeis_a386482

/-- Candidates below the last term `p` of `L`: `0 < k < p`, `k ∉ L`, `gcd(k, p) > 1`. -/
def below (L : List ℕ) : Finset ℕ :=
  (Finset.range (L.getLastD 0)).filter (fun k => 0 < k ∧ k ∉ L ∧ 1 < Nat.gcd k (L.getLastD 0))

/-- The term following the list `L` of previous terms. -/
noncomputable def next (L : List ℕ) : ℕ :=
  if (below L).Nonempty then (below L).sup id
  else sInf {k : ℕ | L.getLastD 0 < k ∧ k ∉ L ∧ 1 < Nat.gcd k (L.getLastD 0)}

/-- `terms n = [a(1), ..., a(n+2)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1, 2]
  | n + 1 => terms n ++ [next (terms n)]

/-- A386482(n), for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).getD (n - 1) 0

end OMA.S_oeis_a386482

/-!
# Reduction 1 of `oeis-a386482` (Caveney's EKG-like sequence: all even integers appear)

OEIS A386482 starts with `a(1) = 1`, `a(2) = 2`, and thereafter chooses the greatest unused
`k < a(n - 1)` sharing a nontrivial factor with `a(n - 1)`, or if none exists, the least unused
`k > a(n - 1)` sharing a nontrivial factor with `a(n - 1)`.

We prove unconditionally in `main`:
1. Full structural invariants of `terms` and `a`: length, prefix stability, `Nodup`, positivity,
   strict injectivity on `n ≥ 1`, `2 ≤ a n` for `n ≥ 2`, and `1 < gcd (a n) (a (n + 1))`.
2. Exact backward even descent: if `2 * (m + 1)` appears (`m ≥ 1`), then `2 * m` also appears
   (either earlier, or immediately at the next step because `gcd (2m + 1) (2m + 2) = 1`).
3. Smallest-prime-factor even trap: infinitely many even integers appear in the sequence
   (if all even terms were bounded by `B`, any odd term `x > (B + 2)^2 + 2` forces its successor
   to be `2 * x` when `x` is prime or `x - x.minFac` when `x` is composite, both even and `> B`).
4. Complete density-1/2 discharge: `1` and every positive even integer `2 * m` appear in A386482.

This reduces `OMA.S_oeis_a386482.main` cleanly to odd integers `≥ 3`, split into odd composites
(`H1`) and odd primes (`H2`).
-/

namespace OMA.R_oeis_a386482_R1

open OMA.S_oeis_a386482

/-- Every odd composite positive integer appears in A386482. -/
def H1 : Prop :=
  ∀ k : ℕ, Odd k → 1 < k → ¬ k.Prime → ∃ n : ℕ, 1 ≤ n ∧ a n = k

/-- Every odd prime appears in A386482. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → ∃ n : ℕ, 1 ≤ n ∧ a n = p

section

private lemma terms_length (n : ℕ) : (terms n).length = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [terms, ih]

private lemma terms_getD_succ_of_lt (n i : ℕ) (hi : i < (terms n).length) :
    (terms (n + 1)).getD i 0 = (terms n).getD i 0 := by
  simp only [terms, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma terms_getD_le (n m i : ℕ) (hnm : n ≤ m) (hi : i < (terms n).length) :
    (terms m).getD i 0 = (terms n).getD i 0 := by
  induction hnm with
  | refl => rfl
  | @step k hnk ih =>
    have hnk' : n ≤ k := hnk
    have hln := terms_length n
    have hlk := terms_length k
    have hik : i < (terms k).length := by omega
    rw [terms_getD_succ_of_lt k i hik, ih]

private lemma a_one : a 1 = 1 := by
  simp [a, terms]

private lemma a_two : a 2 = 2 := by
  simp [a, terms]

private lemma a_eq_terms_getD (j : ℕ) : a (j + 1) = (terms j).getD j 0 := by
  simp [a]

private lemma a_eq_terms_getD_of_le (i n : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n + 2) :
    a i = (terms n).getD (i - 1) 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simp only [a, Nat.add_sub_cancel]
  by_cases hkn : k ≤ n
  · have hlt : k < (terms k).length := by rw [terms_length]; omega
    exact (terms_getD_le k n k hkn hlt).symm
  · have hkeq : k = n + 1 := by omega
    subst hkeq
    have hlt : n + 1 < (terms n).length := by rw [terms_length]; omega
    exact terms_getD_succ_of_lt n (n + 1) hlt

private lemma getLastD_append_singleton (L : List ℕ) (x : ℕ) :
    (L ++ [x]).getLastD 0 = x := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' =>
      simp [List.getLastD]

private lemma getLastD_eq_getD_last (L : List ℕ) (hne : L ≠ []) :
    L.getLastD 0 = L.getD (L.length - 1) 0 := by
  induction L with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' =>
      have hne' : b :: t' ≠ [] := by simp
      have ih' := ih hne'
      simp only [List.getLastD, List.length_cons, Nat.add_sub_cancel] at ih' ⊢
      simpa [List.getD] using ih'

private lemma terms_getLastD_eq (n : ℕ) : (terms n).getLastD 0 = a (n + 2) := by
  have hlen : (terms n).length = n + 2 := terms_length n
  have hne : terms n ≠ [] := by
    intro h
    rw [h] at hlen
    simp at hlen
  rw [getLastD_eq_getD_last (terms n) hne, hlen]
  simpa using (a_eq_terms_getD_of_le (n + 2) n (by omega) (by omega)).symm

private lemma a_add_three_eq_next (n : ℕ) : a (n + 3) = next (terms n) := by
  have h1 : a (n + 3) = (terms (n + 1)).getD (n + 2) 0 :=
    a_eq_terms_getD_of_le (n + 3) (n + 1) (by omega) (by omega)
  rw [h1]
  have hlen : (terms n).length = n + 2 := terms_length n
  simp [terms, List.getD_eq_getElem?_getD, hlen]

private lemma mem_terms_iff (n x : ℕ) :
    x ∈ terms n ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ n + 2 ∧ a i = x := by
  constructor
  · intro hx
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨k, hk, rfl⟩
    refine ⟨k + 1, by omega, ?_, ?_⟩
    · rw [terms_length] at hk; omega
    · rw [a_eq_terms_getD_of_le (k + 1) n (by omega) (by rw [terms_length] at hk; omega)]
      simp [List.getD_eq_getElem?_getD, hk]
  · rintro ⟨i, hi1, hin, rfl⟩
    rw [a_eq_terms_getD_of_le i n hi1 hin]
    have hlt : i - 1 < (terms n).length := by rw [terms_length]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact List.getElem_mem hlt

private lemma above_nonempty (L : List ℕ) (hp : 2 ≤ L.getLastD 0) :
    {k : ℕ | L.getLastD 0 < k ∧ k ∉ L ∧ 1 < Nat.gcd k (L.getLastD 0)}.Nonempty := by
  set p := L.getLastD 0
  set m := (L.sum + 2) * p
  refine ⟨m, ?_, ?_, ?_⟩
  · have : 2 * p ≤ m := Nat.mul_le_mul_right p (by omega)
    omega
  · intro hmem
    have hle : m ≤ L.sum := List.le_sum_of_mem hmem
    have : (L.sum + 2) * 2 ≤ m := Nat.mul_le_mul_left (L.sum + 2) hp
    omega
  · have hdvd : p ∣ Nat.gcd m p := Nat.dvd_gcd (dvd_mul_left p _) (dvd_refl p)
    have hpos : 0 < Nat.gcd m p := Nat.gcd_pos_of_pos_right m (by omega)
    have hle : p ≤ Nat.gcd m p := Nat.le_of_dvd hpos hdvd
    omega

private lemma next_spec (L : List ℕ) (hp : 2 ≤ L.getLastD 0) :
    0 < next L ∧ next L ∉ L ∧ 1 < Nat.gcd (next L) (L.getLastD 0) ∧ 2 ≤ next L := by
  unfold next
  split_ifs with hne
  · obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup (below L) hne id
    set s := (below L).sup id
    have hmem : s ∈ below L := by simpa [s, hmax] using hk
    rw [below, Finset.mem_filter] at hmem
    rcases hmem with ⟨_, hpos, hnot, hgcd⟩
    refine ⟨hpos, hnot, hgcd, ?_⟩
    by_contra hlt
    have h1 : s = 1 := by omega
    rw [h1, Nat.gcd_one_left] at hgcd
    omega
  · have hS := above_nonempty L hp
    have hmem := Nat.sInf_mem hS
    rcases hmem with ⟨hlt, hnot, hgcd⟩
    refine ⟨by omega, hnot, hgcd, by omega⟩

private lemma terms_inv (n : ℕ) :
    (terms n).Nodup ∧ 2 ≤ (terms n).getLastD 0 := by
  induction n with
  | zero =>
    constructor
    · simp [terms]
    · simp [terms]
  | succ n ih =>
    rcases ih with ⟨hnodup, hlast⟩
    have hspec := next_spec (terms n) hlast
    constructor
    · simp only [terms, List.nodup_append, List.nodup_singleton, true_and]
      refine ⟨hnodup, ?_⟩
      intro x hx y hy hxy
      simp only [List.mem_singleton] at hy
      subst hy
      subst hxy
      exact hspec.2.1 hx
    · simp only [terms]
      rw [getLastD_append_singleton]
      exact hspec.2.2.2

private lemma a_injective_on_pos {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (heq : a i = a j) :
    i = j := by
  set n := max i j
  have hnodup : (terms n).Nodup := (terms_inv n).1
  have hli : i - 1 < (terms n).length := by rw [terms_length]; omega
  have hlj : j - 1 < (terms n).length := by rw [terms_length]; omega
  have hai : a i = (terms n)[i - 1] := by
    rw [a_eq_terms_getD_of_le i n hi (by omega)]
    simp [List.getD_eq_getElem?_getD, hli]
  have haj : a j = (terms n)[j - 1] := by
    rw [a_eq_terms_getD_of_le j n hj (by omega)]
    simp [List.getD_eq_getElem?_getD, hlj]
  rw [hai, haj] at heq
  have hidx := (List.Nodup.getElem_inj_iff hnodup).mp heq
  omega

private lemma a_ge_two (n : ℕ) (hn : 2 ≤ n) : 2 ≤ a n := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  rw [← terms_getLastD_eq j]
  exact (terms_inv j).2

private lemma even_pred_appears (m : ℕ) (hm : 1 ≤ m)
    (hsucc : ∃ n : ℕ, 1 ≤ n ∧ a n = 2 * (m + 1)) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = 2 * m := by
  rcases hsucc with ⟨n, hn1, han⟩
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1' : n = 1 := by omega
    subst hn1'
    rw [a_one] at han
    omega
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  have hlast : (terms j).getLastD 0 = 2 * (m + 1) := by
    rw [terms_getLastD_eq j, han]
  by_cases hmem : 2 * m ∈ terms j
  · rcases (mem_terms_iff j (2 * m)).mp hmem with ⟨i, hi1, _, hai⟩
    exact ⟨i, hi1, hai⟩
  · have hmem_below : 2 * m ∈ below (terms j) := by
      rw [below, Finset.mem_filter, Finset.mem_range, hlast]
      refine ⟨by omega, by omega, hmem, ?_⟩
      have hdvd : 2 ∣ Nat.gcd (2 * m) (2 * (m + 1)) :=
        Nat.dvd_gcd (dvd_mul_right 2 m) (dvd_mul_right 2 (m + 1))
      have hpos : 0 < Nat.gcd (2 * m) (2 * (m + 1)) :=
        Nat.gcd_pos_of_pos_left _ (by omega)
      have hle : 2 ≤ Nat.gcd (2 * m) (2 * (m + 1)) := Nat.le_of_dvd hpos hdvd
      omega
    have hle_below : ∀ k ∈ below (terms j), k ≤ 2 * m := by
      intro k hk
      rw [below, Finset.mem_filter, Finset.mem_range, hlast] at hk
      rcases hk with ⟨hklt, _, _, hgcd⟩
      by_contra hgt
      have hkeq : k = 2 * m + 1 := by omega
      subst hkeq
      have hcop : Nat.gcd (2 * m + 1) (2 * (m + 1)) = 1 := by
        have : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [this, Nat.gcd_self_add_right]
        simp
      omega
    have hne : (below (terms j)).Nonempty := ⟨2 * m, hmem_below⟩
    have hsup : (below (terms j)).sup id = 2 * m := by
      apply le_antisymm
      · exact Finset.sup_le fun k hk => hle_below k hk
      · exact Finset.le_sup (f := id) hmem_below
    refine ⟨j + 3, by omega, ?_⟩
    rw [a_add_three_eq_next j, next, if_pos hne, hsup]

private lemma exists_term_gt (N : ℕ) : ∃ j : ℕ, N < a (j + 2) := by
  by_contra h
  push Not at h
  let S : Finset ℕ := Finset.range (N + 2)
  have hsub : S.image (fun j => a (j + 2)) ⊆ Finset.range (N + 1) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    rw [Finset.mem_range]
    have := h j
    omega
  have hinj : Set.InjOn (fun j => a (j + 2)) (S : Set ℕ) := by
    intro i _ j _ hij
    have h1 := a_injective_on_pos (i := i + 2) (j := j + 2) (by omega) (by omega) hij
    omega
  have hcard : (S.image (fun j => a (j + 2))).card = N + 2 := by
    rw [Finset.card_image_of_injOn hinj]
    simp [S]
  have hle : (S.image (fun j => a (j + 2))).card ≤ (Finset.range (N + 1)).card :=
    Finset.card_le_card hsub
  simp [hcard] at hle

private lemma exists_even_gt (B : ℕ) : ∃ n : ℕ, 1 ≤ n ∧ Even (a n) ∧ B < a n := by
  by_contra hno
  have hbound : ∀ n : ℕ, 1 ≤ n → Even (a n) → a n ≤ B := by
    intro n hn hev
    by_contra hgt
    exact hno ⟨n, hn, hev, by omega⟩
  obtain ⟨j, hj⟩ := exists_term_gt ((B + 2) ^ 2 + 2)
  set x := a (j + 2)
  have hlast : (terms j).getLastD 0 = x := terms_getLastD_eq j
  have hx_big : (B + 2) ^ 2 + 2 < x := hj
  have hx_odd : Odd x := by
    rw [← Nat.not_even_iff_odd]
    intro hev
    have hle := hbound (j + 2) (by omega) hev
    nlinarith
  by_cases hprime : x.Prime
  · have hbelow_empty : below (terms j) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk
      rw [below, Finset.mem_filter, Finset.mem_range, hlast] at hk
      rcases hk with ⟨hklt, hkpos, _, hgcd⟩
      have hcop : Nat.Coprime x k :=
        hprime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hkpos hklt)
      have h1 : Nat.gcd k x = 1 := hcop.symm.gcd_eq_one
      omega
    have h2x_not_mem : 2 * x ∉ terms j := by
      intro hmem
      rcases (mem_terms_iff j (2 * x)).mp hmem with ⟨i, hi1, _, hai⟩
      have hle := hbound i hi1 (by rw [hai]; exact even_two_mul x)
      nlinarith
    have h2x_mem : 2 * x ∈ {k : ℕ | x < k ∧ k ∉ terms j ∧ 1 < Nat.gcd k x} := by
      refine ⟨by omega, h2x_not_mem, ?_⟩
      have hdvd : x ∣ Nat.gcd (2 * x) x := Nat.dvd_gcd (dvd_mul_left x 2) (dvd_refl x)
      have hpos : 0 < Nat.gcd (2 * x) x := Nat.gcd_pos_of_pos_right _ (by omega)
      have hle : x ≤ Nat.gcd (2 * x) x := Nat.le_of_dvd hpos hdvd
      have hx2 : 2 ≤ x := hprime.two_le
      omega
    have hmin : ∀ k ∈ {k : ℕ | x < k ∧ k ∉ terms j ∧ 1 < Nat.gcd k x}, 2 * x ≤ k := by
      intro k hk
      rcases hk with ⟨hklt, _, hgcd⟩
      have hdvd : x ∣ k := by
        have hgd : Nat.gcd k x ∣ x := Nat.gcd_dvd_right k x
        rcases hprime.eq_one_or_self_of_dvd _ hgd with h1 | hx
        · omega
        · rw [← hx]
          exact Nat.gcd_dvd_left k x
      rcases hdvd with ⟨q, rfl⟩
      have hq2 : 2 ≤ q := by
        rcases eq_or_ne q 0 with rfl | hq0
        · simp at hklt
        · rcases eq_or_ne q 1 with rfl | hq1
          · simp at hklt
          · omega
      nlinarith
    have hnext_eq : next (terms j) = 2 * x := by
      rw [next, if_neg (by simp [hbelow_empty]), hlast]
      exact le_antisymm (Nat.sInf_le h2x_mem) (le_csInf ⟨2 * x, h2x_mem⟩ hmin)
    have hle := hbound (j + 3) (by omega)
      (by rw [a_add_three_eq_next j, hnext_eq]; exact even_two_mul x)
    rw [a_add_three_eq_next j, hnext_eq] at hle
    nlinarith
  · set p := x.minFac
    have hx_ne1 : x ≠ 1 := by omega
    have hp_prime : p.Prime := Nat.minFac_prime hx_ne1
    have hp_dvd : p ∣ x := Nat.minFac_dvd x
    have hp_sq : p * p ≤ x := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hprime
    have hp_le_x : p ≤ x := Nat.le_of_dvd (by omega) hp_dvd
    have hp_odd : Odd p := by
      rw [← Nat.not_even_iff_odd]
      intro hp_ev
      have h2x : Even x :=
        even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hp_ev) hp_dvd)
      exact (Nat.not_even_iff_odd.mpr hx_odd) h2x
    have hxp_gt_B : B < x - p := by
      have hp2 : 2 ≤ p := hp_prime.two_le
      by_cases hpb : p ≤ B + 2
      · have h1 : B + p < (B + 2) ^ 2 + 2 := by nlinarith
        omega
      · have h1 : B + p < p * p := by nlinarith
        omega
    have hxp_even : Even (x - p) := by
      rcases hx_odd with ⟨u, hu⟩
      rcases hp_odd with ⟨v, hv⟩
      refine ⟨u - v, ?_⟩
      omega
    have hxp_not_mem : x - p ∉ terms j := by
      intro hmem
      rcases (mem_terms_iff j (x - p)).mp hmem with ⟨i, hi1, _, hai⟩
      have hle := hbound i hi1 (by rw [hai]; exact hxp_even)
      omega
    have hxp_mem : x - p ∈ below (terms j) := by
      have hp2 : 2 ≤ p := hp_prime.two_le
      rw [below, Finset.mem_filter, Finset.mem_range, hlast]
      refine ⟨by omega, by omega, hxp_not_mem, ?_⟩
      have hdvd : p ∣ Nat.gcd (x - p) x := Nat.dvd_gcd (Nat.dvd_sub hp_dvd (dvd_refl p)) hp_dvd
      have hpos : 0 < Nat.gcd (x - p) x := Nat.gcd_pos_of_pos_right _ (by omega)
      have hle : p ≤ Nat.gcd (x - p) x := Nat.le_of_dvd hpos hdvd
      omega
    have hle_below : ∀ k ∈ below (terms j), k ≤ x - p := by
      intro k hk
      rw [below, Finset.mem_filter, Finset.mem_range, hlast] at hk
      rcases hk with ⟨hklt, _, _, hgcd⟩
      by_contra hgt
      set q := (Nat.gcd k x).minFac
      have hq_prime : q.Prime := Nat.minFac_prime (by omega)
      have hq_dvd_g : q ∣ Nat.gcd k x := Nat.minFac_dvd _
      have hq_dvd_k : q ∣ k := dvd_trans hq_dvd_g (Nat.gcd_dvd_left k x)
      have hq_dvd_x : q ∣ x := dvd_trans hq_dvd_g (Nat.gcd_dvd_right k x)
      have hpq : p ≤ q := Nat.minFac_le_of_dvd hq_prime.two_le hq_dvd_x
      have hq_dvd_diff : q ∣ x - k := Nat.dvd_sub hq_dvd_x hq_dvd_k
      have hq_le_diff : q ≤ x - k := Nat.le_of_dvd (by omega) hq_dvd_diff
      omega
    have hne : (below (terms j)).Nonempty := ⟨x - p, hxp_mem⟩
    have hsup : (below (terms j)).sup id = x - p := by
      apply le_antisymm
      · exact Finset.sup_le fun k hk => hle_below k hk
      · exact Finset.le_sup (f := id) hxp_mem
    have hnext_eq : next (terms j) = x - p := by
      rw [next, if_pos hne, hsup]
    have hle := hbound (j + 3) (by omega) (by rw [a_add_three_eq_next j, hnext_eq]; exact hxp_even)
    rw [a_add_three_eq_next j, hnext_eq] at hle
    omega

private lemma even_descent_diff (d m : ℕ) (hm : 1 ≤ m)
    (h : ∃ n : ℕ, 1 ≤ n ∧ a n = 2 * (m + d)) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = 2 * m := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    apply ih
    have hstep : ∃ n : ℕ, 1 ≤ n ∧ a n = 2 * ((m + d) + 1) := by
      simpa [Nat.add_assoc] using h
    exact even_pred_appears (m + d) (by omega) hstep

private lemma all_evens_appear (m : ℕ) (hm : 1 ≤ m) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = 2 * m := by
  obtain ⟨n, hn, hev, hgt⟩ := exists_even_gt (2 * m)
  rcases hev with ⟨M, hM⟩
  have h2M : a n = 2 * M := by omega
  have hmM : m ≤ M := by omega
  refine even_descent_diff (M - m) m hm ⟨n, hn, ?_⟩
  have : m + (M - m) = M := by omega
  rw [this, h2M]

end

theorem main : H1 → H2 → (
    ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ a n = k) := by
  intro h1 h2 k hk
  by_cases hk1 : k = 1
  · subst hk1
    exact ⟨1, le_rfl, a_one⟩
  · by_cases hev : Even k
    · rcases hev with ⟨m, hm⟩
      have hm1 : 1 ≤ m := by omega
      have hkeq : k = 2 * m := by omega
      rw [hkeq]
      exact all_evens_appear m hm1
    · have hodd : Odd k := Nat.not_even_iff_odd.mp hev
      by_cases hprime : k.Prime
      · exact h2 k hprime hodd
      · exact h1 k hodd (by omega) hprime

end OMA.R_oeis_a386482_R1
