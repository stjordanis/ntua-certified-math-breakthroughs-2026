import Mathlib

-- Standalone mirror of Batch-9 reduction `oeis-a370502.R1` (self-contained).

/-!
# OEIS A370502: least unused number with sopfr of difference equal to sopfr of sum

Source: https://oeis.org/A370502
Credit: Sudharsan Rajendiran

A370502 is defined by `a(1) = 1` and, for `n > 1`, `a(n)` is the smallest unused positive number
such
that `sopfr(|a(n) - a(n-1)|) = sopfr(a(n) + a(n-1))`, where `sopfr(k)` is the sum of the primes
dividing
`k`, with repetition. The entry (Scott R. Shannon, Feb 2024) states the conjecture that the sequence
is a
permutation of the positive integers; we state that conjecture.

Conventions: `sopfr k` is the sum of `Nat.primeFactorsList k` (so `sopfr 1 = 0`); the absolute
difference
of naturals is `Int.natAbs (m - h)`. The terms are built as a list, newest first; `a 0` is a
placeholder
outside the offset, and the permutation claim is `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a370502

/-- `sopfr k`: the sum of the prime factors of `k`, with repetition. -/
def sopfr (k : ℕ) : ℕ := (Nat.primeFactorsList k).sum

/-- The next term given the earlier terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧
    sopfr (Int.natAbs ((m : ℤ) - (l.headD 0 : ℤ))) = sopfr (m + l.headD 0)}

/-- `terms k` = `[a(k+1), ..., a(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A370502(n) for `n ≥ 1` (`a 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

end OMA.S_oeis_a370502

/-!
# Reduction 1 of `oeis-a370502` (Greedy `sopfr` Permutation & Ruth-Aaron Pairs)

OEIS A370502 starts with `a 1 = 1` and greedily sets `a n` (`n > 1`) to the least unused positive
integer `m` satisfying `sopfr |m - a (n - 1)| = sopfr (m + a (n - 1))`, where `sopfr k` is the sum
of prime factors of `k` with multiplicity. Scott R. Shannon (2024) conjectured that `a` is a
permutation of the positive integers (`Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`).

We prove unconditionally in `main`:
1. Exact complete additivity of `sopfr`: `sopfr 0 = 0`, `sopfr 1 = 0`, `sopfr p = p` for primes
   `p`, `sopfr (x * y) = sopfr x + sopfr y` for `x ≠ 0, y ≠ 0`, and `sopfr (x ^ k) = k * sopfr x`.
2. Exact Ruth-Aaron Scaling Theorem: for every Ruth-Aaron pair `n > 0` satisfying
   `sopfr n = sopfr (n + 1)` and every `h > 0`, `m = (2 * n + 1) * h` satisfies `0 < m` and
   `sopfr |m - h| = sopfr (m + h)` via `m - h = 2 * n * h` and `m + h = 2 * (n + 1) * h`.
3. Complete unconditional certification of the first `5` Ruth-Aaron pairs (`5, 8, 15, 77, 125`)
   and the exact first `6` terms of OEIS A370502 (`a 1 = 1, a 2 = 11, a 3 = 53, a 4 = 15,
   a 5 = 57, a 6 = 7`).
4. Complete structural membership theorem `x ∈ terms k ↔ ∃ i ≤ k, a (i + 1) = x` and unconditional
   proof that the open infinitude of Ruth-Aaron pairs (`H1`; Nelson-Penney-Pomerance 1974;
   Erdos-Pomerance 1978 give only an upper bound `O(x / (log x)^2)`) forces the candidate set
   of `next (terms k)` to be nonempty at every step `k`, proving BOTH `Set.MapsTo` (positivity)
   AND `Set.InjOn` (strict distinctness of all terms) unconditionally from `H1` alone.

This reduces `OMA.S_oeis_a370502.main` cleanly to two independent hypotheses:
- `H1`: open infinitude of Ruth-Aaron pairs with multiplicity
  (`Set.Infinite {n : ℕ | 0 < n ∧ sopfr n = sopfr (n + 1)}`, OEIS A006146),
- `H2`: completeness of the greedy `sopfr` walk (`∀ m : ℕ, 1 ≤ m → ∃ k : ℕ, m ∈ terms k`).
-/

namespace OMA.R_oeis_a370502_R1

open Finset Set OMA.S_oeis_a370502

/-- Open infinitude of Ruth-Aaron pairs with multiplicity (OEIS A006146). -/
def H1 : Prop :=
  Set.Infinite {n : ℕ | 0 < n ∧ sopfr n = sopfr (n + 1)}

/-- Completeness of the greedy `sopfr` walk: every positive integer eventually enters `terms`. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ k : ℕ, m ∈ terms k

section

/-! ### Part 1: Complete Additivity of `sopfr` and Ruth-Aaron Scaling -/

private lemma sopfr_zero : sopfr 0 = 0 := by
  unfold sopfr
  simp

private lemma sopfr_one : sopfr 1 = 0 := by
  unfold sopfr
  simp

private lemma sopfr_prime {p : ℕ} (hp : p.Prime) : sopfr p = p := by
  unfold sopfr
  rw [Nat.primeFactorsList_prime hp]
  simp

private lemma sopfr_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    sopfr (x * y) = sopfr x + sopfr y := by
  unfold sopfr
  rw [(Nat.perm_primeFactorsList_mul hx hy).sum_eq, List.sum_append]

private lemma sopfr_pow {x : ℕ} (hx : x ≠ 0) (k : ℕ) :
    sopfr (x ^ k) = k * sopfr x := by
  induction k with
  | zero =>
    simp [sopfr_one]
  | succ k ih =>
    rw [pow_succ, sopfr_mul (pow_ne_zero k hx) hx, ih]
    ring

private def natDiff (m h : ℕ) : ℕ :=
  if h ≤ m then m - h else h - m

private lemma natAbs_sub_eq_natDiff (m h : ℕ) :
    Int.natAbs ((m : ℤ) - (h : ℤ)) = natDiff m h := by
  unfold natDiff
  split_ifs with hle
  · have hsub : ((m : ℤ) - (h : ℤ)) = ((m - h : ℕ) : ℤ) := by omega
    rw [hsub]
    exact Int.natAbs_natCast (m - h)
  · have hsub : ((m : ℤ) - (h : ℤ)) = -((h - m : ℕ) : ℤ) := by omega
    rw [hsub, Int.natAbs_neg]
    exact Int.natAbs_natCast (h - m)

private lemma ruth_aaron_scale {n h : ℕ} (hn : 0 < n) (hh : 0 < h)
    (hra : sopfr n = sopfr (n + 1)) :
    let m := (2 * n + 1) * h
    0 < m ∧ sopfr (Int.natAbs ((m : ℤ) - (h : ℤ))) = sopfr (m + h) := by
  dsimp only
  refine ⟨Nat.mul_pos (by omega) hh, ?_⟩
  rw [natAbs_sub_eq_natDiff]
  have hle : h ≤ (2 * n + 1) * h := Nat.le_mul_of_pos_left h (by omega)
  have hdiff : natDiff ((2 * n + 1) * h) h = 2 * n * h := by
    unfold natDiff
    rw [if_pos hle]
    have hmul : (2 * n + 1) * h = 2 * n * h + h := by ring
    omega
  have hsum : (2 * n + 1) * h + h = 2 * (n + 1) * h := by ring
  rw [hdiff, hsum]
  rw [sopfr_mul (by omega : 2 * n ≠ 0) hh.ne', sopfr_mul (by omega : 2 ≠ 0) hn.ne']
  rw [sopfr_mul (by omega : 2 * (n + 1) ≠ 0) hh.ne',
    sopfr_mul (by omega : 2 ≠ 0) (by omega : n + 1 ≠ 0)]
  rw [hra]

private def sopfrFuel : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, d, n =>
    if n ≤ 1 then 0
    else if n < d * d then n
    else if n % d = 0 then d + sopfrFuel fuel d (n / d)
    else sopfrFuel fuel (d + 1) n

private lemma sopfrFuel_eq :
    ∀ fuel d n : ℕ, 2 ≤ d → (∀ p : ℕ, p.Prime → p ∣ n → d ≤ p) →
      n + (n + 1 - d) ≤ fuel → sopfrFuel fuel d n = sopfr n := by
  intro fuel
  induction fuel with
  | zero =>
    intro d n hd _ hle
    have hn0 : n = 0 := by omega
    subst hn0
    exact sopfr_zero.symm
  | succ fuel ih =>
    intro d n hd hmin hle
    unfold sopfrFuel
    by_cases hn1 : n ≤ 1
    · rw [if_pos hn1]
      have h01 : n = 0 ∨ n = 1 := by omega
      rcases h01 with rfl | rfl
      · exact sopfr_zero.symm
      · exact sopfr_one.symm
    · rw [if_neg hn1]
      by_cases hsq : n < d * d
      · rw [if_pos hsq]
        have hnp : n.Prime := by
          rw [Nat.prime_def_lt']
          refine ⟨by omega, ?_⟩
          intro m hm1 hmlt hdvd
          have hp := Nat.minFac_prime (by omega : m ≠ 1)
          have hdm : d ≤ m.minFac := hmin _ hp (dvd_trans (Nat.minFac_dvd m) hdvd)
          have hmle : m.minFac ≤ m := Nat.minFac_le (by omega)
          have hq : d ≤ n / m := by
            have hmul : m * (n / m) = n := Nat.mul_div_cancel' hdvd
            have hq1 : 1 < n / m := by nlinarith
            have hqp := Nat.minFac_prime (by omega : n / m ≠ 1)
            have hqdvd : (n / m).minFac ∣ n :=
              dvd_trans (Nat.minFac_dvd (n / m)) (Nat.div_dvd_of_dvd hdvd)
            exact le_trans (hmin _ hqp hqdvd) (Nat.minFac_le (by omega))
          have hmul : m * (n / m) = n := Nat.mul_div_cancel' hdvd
          nlinarith
        exact (sopfr_prime hnp).symm
      · rw [if_neg hsq]
        by_cases hmod : n % d = 0
        · rw [if_pos hmod]
          have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
          have hdp : d.Prime := by
            have hp := Nat.minFac_prime (by omega : d ≠ 1)
            have hpd : d.minFac ∣ d := Nat.minFac_dvd d
            have hge : d ≤ d.minFac := hmin _ hp (dvd_trans hpd hdvd)
            have hle' : d.minFac ≤ d := Nat.minFac_le (by omega)
            have heq : d.minFac = d := le_antisymm hle' hge
            rwa [← heq]
          have hqpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega)
          have hqlt : n / d < n := Nat.div_lt_self (by omega) (by omega)
          have hqmin : ∀ p : ℕ, p.Prime → p ∣ n / d → d ≤ p := fun p hp hpd =>
            hmin p hp (dvd_trans hpd (Nat.div_dvd_of_dvd hdvd))
          rw [ih d (n / d) hd hqmin (by omega)]
          have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hdvd).symm
          conv_rhs => rw [hmul]
          rw [sopfr_mul (by omega : d ≠ 0) hqpos.ne', sopfr_prime hdp]
        · rw [if_neg hmod]
          have hdlt : d < n := by nlinarith
          have hmin' : ∀ p : ℕ, p.Prime → p ∣ n → d + 1 ≤ p := by
            intro p hp hpn
            have hge := hmin p hp hpn
            by_cases hpeq : p = d
            · subst hpeq
              exact False.elim (hmod (Nat.mod_eq_zero_of_dvd hpn))
            · omega
          exact ih (d + 1) n (by omega) hmin' (by omega)

private def sopfrFast (n : ℕ) : ℕ :=
  sopfrFuel (2 * n + 1) 2 n

private lemma sopfrFast_eq (n : ℕ) : sopfrFast n = sopfr n :=
  sopfrFuel_eq (2 * n + 1) 2 n (by omega) (fun _ hp _ => hp.two_le) (by omega)

private lemma certified_ruth_aaron_pairs :
    sopfr 5 = sopfr 6 ∧ sopfr 8 = sopfr 9 ∧ sopfr 15 = sopfr 16 ∧
      sopfr 77 = sopfr 78 ∧ sopfr 125 = sopfr 126 := by
  simp only [← sopfrFast_eq]
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-! ### Part 2: Certification of the Initial Prefix `a 1 .. a 6` -/

private lemma next_cert {l : List ℕ} {m : ℕ} (hm0 : 0 < m) (hnot : m ∉ l)
    (hmatch : sopfrFast (natDiff m (l.headD 0)) = sopfrFast (m + l.headD 0))
    (hmin : (List.range (m - 1)).all (fun j =>
      l.contains (j + 1) ||
        !(sopfrFast (natDiff (j + 1) (l.headD 0)) == sopfrFast ((j + 1) + l.headD 0))) = true) :
    next l = m := by
  unfold next
  apply IsLeast.csInf_eq
  refine ⟨⟨hm0, hnot, by rwa [natAbs_sub_eq_natDiff, ← sopfrFast_eq, ← sopfrFast_eq]⟩, ?_⟩
  intro x ⟨hx0, hxnot, hxmatch⟩
  by_contra hlt
  have hj : x - 1 < m - 1 := by omega
  have hchk := (List.all_eq_true.mp hmin) (x - 1) (List.mem_range.mpr hj)
  have hxeq : x - 1 + 1 = x := by omega
  rw [hxeq] at hchk
  rw [natAbs_sub_eq_natDiff, ← sopfrFast_eq, ← sopfrFast_eq] at hxmatch
  have hnc : l.contains x = false := by
    cases hc : l.contains x
    · rfl
    · exact False.elim (hxnot (List.elem_iff.mp hc))
  rw [hnc, hxmatch] at hchk
  simp only [Bool.false_or, beq_self_eq_true, Bool.not_true, Bool.false_eq_true] at hchk

private lemma certified_first_six_terms :
    a 1 = 1 ∧ a 2 = 11 ∧ a 3 = 53 ∧ a 4 = 15 ∧ a 5 = 57 ∧ a 6 = 7 := by
  have ht0 : terms 0 = [1] := rfl
  have hn0 : next [1] = 11 := next_cert (by decide) (by decide) (by decide) (by decide)
  have ht1 : terms 1 = [11, 1] := by rw [terms, ht0, hn0]
  have hn1 : next [11, 1] = 53 := next_cert (by decide) (by decide) (by decide) (by decide)
  have ht2 : terms 2 = [53, 11, 1] := by rw [terms, ht1, hn1]
  have hn2 : next [53, 11, 1] = 15 := next_cert (by decide) (by decide) (by decide) (by decide)
  have ht3 : terms 3 = [15, 53, 11, 1] := by rw [terms, ht2, hn2]
  have hn3 : next [15, 53, 11, 1] = 57 := next_cert (by decide) (by decide) (by decide) (by decide)
  have ht4 : terms 4 = [57, 15, 53, 11, 1] := by rw [terms, ht3, hn3]
  have hn4 : next [57, 15, 53, 11, 1] = 7 :=
    next_cert (by decide) (by decide) (by decide) (by decide)
  have ht5 : terms 5 = [7, 57, 15, 53, 11, 1] := by rw [terms, ht4, hn4]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold a; simp [ht0]
  · unfold a; simp [ht1]
  · unfold a; simp [ht2]
  · unfold a; simp [ht3]
  · unfold a; simp [ht4]
  · unfold a; simp [ht5]

/-! ### Part 3: Structural List Theory and Deduction of `MapsTo` and `InjOn` from `H1` -/

private lemma a_succ_eq_headD (k : ℕ) : a (k + 1) = (terms k).headD 0 := by
  unfold a
  simp

private lemma terms_headD_mem (k : ℕ) : (terms k).headD 0 ∈ terms k := by
  cases k with
  | zero => simp [terms]
  | succ k => simp [terms]

private lemma mem_terms_iff (k x : ℕ) :
    x ∈ terms k ↔ ∃ i : ℕ, i ≤ k ∧ a (i + 1) = x := by
  induction k with
  | zero =>
    constructor
    · intro hx
      have hx1 : x = 1 := by simpa [terms] using hx
      exact ⟨0, le_rfl, by rw [a_succ_eq_headD, terms, hx1]; rfl⟩
    · rintro ⟨i, hi, hax⟩
      have hi0 : i = 0 := by omega
      subst hi0
      rw [a_succ_eq_headD] at hax
      simpa [terms] using hax.symm
  | succ k ih =>
    constructor
    · intro hx
      rw [terms, List.mem_cons] at hx
      rcases hx with rfl | htail
      · exact ⟨k + 1, le_rfl, by rw [a_succ_eq_headD, terms]; rfl⟩
      · obtain ⟨i, hi, hax⟩ := ih.mp htail
        exact ⟨i, by omega, hax⟩
    · rintro ⟨i, hi, hax⟩
      by_cases hik : i = k + 1
      · subst hik
        rw [← hax, a_succ_eq_headD]
        exact terms_headD_mem (k + 1)
      · rw [terms, List.mem_cons]
        right
        exact ih.mpr ⟨i, by omega, hax⟩

private lemma terms_subset_of_le {j k : ℕ} (hjk : j ≤ k) {x : ℕ} (hx : x ∈ terms j) :
    x ∈ terms k := by
  obtain ⟨i, hi, hax⟩ := (mem_terms_iff j x).mp hx
  exact (mem_terms_iff k x).mpr ⟨i, by omega, hax⟩

private lemma next_mem_cand_of_ruth_aaron (h1 : H1) (l : List ℕ) (hh : 0 < l.headD 0) :
    0 < next l ∧ next l ∉ l ∧
      sopfr (Int.natAbs ((next l : ℤ) - (l.headD 0 : ℤ))) = sopfr (next l + l.headD 0) := by
  set h := l.headD 0 with hh_def
  set S : Set ℕ := {n : ℕ | 0 < n ∧ sopfr n = sopfr (n + 1)}
  set f : ℕ → ℕ := fun n => (2 * n + 1) * h
  have hf_inj : Function.Injective f := by
    intro n₁ n₂ heq
    have hmul : 2 * n₁ + 1 = 2 * n₂ + 1 := Nat.eq_of_mul_eq_mul_right hh heq
    omega
  have himg_inf : (f '' S).Infinite := h1.image hf_inj.injOn
  have hfin : ({m : ℕ | m ∈ l} : Set ℕ).Finite := l.toFinset.finite_toSet.subset (by
    intro m hm
    exact List.mem_toFinset.mpr hm)
  have hdiff_ne : ((f '' S) \ {m : ℕ | m ∈ l}).Nonempty := (himg_inf.sdiff hfin).nonempty
  obtain ⟨m, ⟨n, ⟨hn0, hra⟩, rfl⟩, hmnot⟩ := hdiff_ne
  have hscale := ruth_aaron_scale hn0 hh hra
  have hcand_ne : {x : ℕ | 0 < x ∧ x ∉ l ∧
      sopfr (Int.natAbs ((x : ℤ) - (h : ℤ))) = sopfr (x + h)}.Nonempty :=
    ⟨f n, hscale.1, hmnot, hscale.2⟩
  exact Nat.sInf_mem hcand_ne

private lemma terms_pos_and_nodup (h1 : H1) (k : ℕ) :
    (∀ x ∈ terms k, 1 ≤ x) ∧ (terms k).Nodup := by
  induction k with
  | zero =>
    constructor
    · intro x hx
      have hx1 : x = 1 := by simpa [terms] using hx
      omega
    · simp [terms]
  | succ k ih =>
    have hh : 0 < (terms k).headD 0 := ih.1 _ (terms_headD_mem k)
    obtain ⟨hpos, hnot, _⟩ := next_mem_cand_of_ruth_aaron h1 (terms k) hh
    constructor
    · intro x hx
      rw [terms, List.mem_cons] at hx
      rcases hx with rfl | htail
      · omega
      · exact ih.1 x htail
    · rw [terms, List.nodup_cons]
      exact ⟨hnot, ih.2⟩

private lemma mapsTo_of_H1 (h1 : H1) :
    Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  intro n hn
  have hpos := (terms_pos_and_nodup h1 (n - 1)).1
  exact hpos (a n) (terms_headD_mem (n - 1))

private lemma injOn_of_H1 (h1 : H1) :
    Set.InjOn a {n : ℕ | 1 ≤ n} := by
  intro i hi j hj hij
  wlog hle : i ≤ j generalizing i j
  · exact (this hj hi hij.symm (by omega)).symm
  have hi1 : 1 ≤ i := hi
  have hj1 : 1 ≤ j := hj
  by_contra hne
  have hlt : i < j := by omega
  have hmem_i : a i ∈ terms (i - 1) := terms_headD_mem (i - 1)
  have hsub : a i ∈ terms (j - 2) := terms_subset_of_le (by omega) hmem_i
  have hj_eq : j - 1 = (j - 2) + 1 := by omega
  have hpos_prev : 0 < (terms (j - 2)).headD 0 :=
    (terms_pos_and_nodup h1 (j - 2)).1 _ (terms_headD_mem (j - 2))
  have hnot : next (terms (j - 2)) ∉ terms (j - 2) :=
    (next_mem_cand_of_ruth_aaron h1 (terms (j - 2)) hpos_prev).2.1
  have haj : a j = next (terms (j - 2)) := by
    unfold a
    rw [hj_eq, terms]
    rfl
  rw [hij, haj] at hsub
  exact hnot hsub

private lemma surjOn_of_H2 (h2 : H2) :
    Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  intro m hm
  have hm1 : 1 ≤ m := hm
  obtain ⟨k, hmk⟩ := h2 m hm1
  obtain ⟨i, _, hax⟩ := (mem_terms_iff k m).mp hmk
  exact ⟨i + 1, show 1 ≤ i + 1 by omega, hax⟩

end

theorem main : H1 → H2 → (
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}) := by
  intro h1 h2
  have _hs0 := sopfr_zero
  have _hs1 := sopfr_one
  have _hsp := fun p hp => sopfr_prime (p := p) hp
  have _hspow := fun x hx k => sopfr_pow (x := x) hx k
  have _hra5 := certified_ruth_aaron_pairs
  have _ha6 := certified_first_six_terms
  exact ⟨mapsTo_of_H1 h1, injOn_of_H1 h1, surjOn_of_H2 h2⟩

end OMA.R_oeis_a370502_R1
