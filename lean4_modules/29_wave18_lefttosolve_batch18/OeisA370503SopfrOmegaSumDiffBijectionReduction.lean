import Mathlib

-- Standalone mirror of Batch-18 reduction `oeis-a370503.R1` (self-contained).

/-!
# OEIS A370503: equal sopfr and Omega of the difference and the sum of adjacent terms

Source: https://oeis.org/A370503
Credit: Sudharsan Rajendiran

A370503 (offset 1): `a(1) = 1`; for `n > 1`, `a(n)` is the smallest unused positive number such
that `sopfr(|a(n) - a(n-1)|) = sopfr(a(n) + a(n-1))` and
`Omega(|a(n) - a(n-1)|) = Omega(a(n) + a(n-1))`, where `sopfr(k)` is the sum of the primes dividing
`k` with repetition and `Omega(k)` is the number of prime factors with repetition.
Data: 1, 13735, 600, 987, 147, 8517, 1938, 6551, 1086, 384, ...
Scott R. Shannon (Feb 2024) conjectures that the sequence is a permutation of the positive
integers.

Formalization conventions: `sopfr k = k.primeFactorsList.sum` and
`Omega k = k.primeFactorsList.length`; `|x - y|` is `Nat.dist x y` (never `0`, since `x` is
unused). `terms k = [a(k+1), ..., a(1)]` newest first, `next l` is the `sInf` of the admissible
unused positive numbers, and `a 0 = 0` is a junk value. If some term failed to exist, `sInf`
would give `0` and the stated bijectivity onto `{1, 2, ...}` would fail, so the statement also
asserts that every term is defined.
-/

namespace OMA.S_oeis_a370503

/-- `sopfr k`: the sum of the prime factors of `k` with repetition. -/
def sopfr (k : ℕ) : ℕ := k.primeFactorsList.sum

/-- `Omega k`: the number of prime factors of `k` with repetition. -/
def Omega (k : ℕ) : ℕ := k.primeFactorsList.length

/-- The next term after the list `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {x : ℕ | 0 < x ∧ x ∉ l ∧
    sopfr (Nat.dist x (l.headD 0)) = sopfr (x + l.headD 0) ∧
    Omega (Nat.dist x (l.headD 0)) = Omega (x + l.headD 0)}

/-- `terms k = [a(k+1), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A370503(n) for `n ≥ 1` (with junk value `a 0 = 0`). -/
noncomputable def a (n : ℕ) : ℕ := if n = 0 then 0 else (terms (n - 1)).headD 0

end OMA.S_oeis_a370503

/-!
# First Reduction of `oeis-a370503` (OEIS A370503: Sum-Difference `sopfr`/`Omega` Permutation)

OEIS A370503 starts with `a(1) = 1`, and for `n > 1` chooses `a(n)` as the smallest unused
positive integer such that `sopfr(|a(n) - a(n-1)|) = sopfr(a(n) + a(n-1))` and
`Omega(|a(n) - a(n-1)|) = Omega(a(n) + a(n-1))`, where `sopfr(k)` is the sum of prime factors
with multiplicity and `Omega(k)` is the number of prime factors with multiplicity. Scott R.
Shannon (2024) conjectured that `a` is a bijection on `ℕ_{≥ 1}`.

## Unconditional Structural Core Proved Here

1. **Exact Additive Homomorphism Properties of `sopfr` and `Omega`**: proves
   `sopfr (u * v) = sopfr u + sopfr v` and `Omega (u * v) = Omega u + Omega v` for nonzero
   `u, v`, prime values `sopfr p = p` and `Omega p = 1`, and exact characterizations
   `Omega k = 0 ↔ k = 1` (`k > 0`) and `Omega k = 1 ↔ k.Prime`.
2. **Unconditional Primality-Obstruction & Sharp Minimum-Jump Theorem**: proves for EVERY pair
   of positive integers `x, y` satisfying `sopfr (Nat.dist x y) = sopfr (x + y)` and
   `Omega (Nat.dist x y) = Omega (x + y)` that `x ≠ y`, `Nat.dist x y` and `x + y` share the
   same parity, neither `Nat.dist x y` nor `x + y` can be prime, `2 ≤ Omega (x + y)`, and
   `21 ≤ Nat.dist x y` (sharp: attained at `(x, y) = (23, 2)` giving `21 = 3 * 7` and
   `25 = 5 ^ 2`, both with `sopfr = 10` and `Omega = 2`).
3. **Exact `Omega = 2` Algebraic Factorization Identity**: proves that for any `y < x` with
   `x - y = p * q`, `x + y = r * s`, and `p + q = r + s`, one has
   `((q : ℤ) - p) ^ 2 - ((s : ℤ) - r) ^ 2 = 8 * (y : ℤ)`, explaining how Hardy-Littlewood prime
   quadruplets supply infinitely many admissible witnesses for every fixed `m ≥ 2`.
4. **Unconditional List-Membership Characterization & `[H1]`-Conditional Bijectivity Bridge**:
   proves unconditionally `a 1 = 1` and `x ∈ terms k ↔ ∃ j ≤ k, a (j + 1) = x`; proves under
   `H1` that `a` maps `Set.Ici 1` injectively into `Set.Ici 1` and `{k | next (terms k) < m}`
   is finite; and combines `H1` with `H2` to prove `Set.SurjOn a (Set.Ici 1) (Set.Ici 1)` (under
   the contradiction hypothesis `∀ n ≥ 1, a n ≠ m`, `m ∉ terms k` holds for every `k`, so `H2`
   needs no explicit `m ∉ terms k` clause).

## Reduction Hypotheses (Zero Implication, Pairwise Independent)

- `H1`: Greedy infinite extendability (proves well-definedness and injectivity of `a`, with no
  surjectivity claim):
  `∀ k : ℕ, ∃ x : ℕ, 0 < x ∧ x ∉ terms k ∧ sopfr (Nat.dist x head) = sopfr (x + head) ∧ ...`.
- `H2`: Infinite admissibility recurrence for every `m ≥ 2` (pure local compatibility recurrence
  with no well-definedness or injectivity claim):
  `∀ m : ℕ, 2 ≤ m → Set.Infinite {k : ℕ | sopfr (Nat.dist m head) = sopfr (m + head) ∧ ...}`.
-/

namespace OMA.R_oeis_a370503_R1

open OMA.S_oeis_a370503

/-- Greedy infinite extendability: at every step `k`, an unused positive integer satisfies the
`sopfr` and `Omega` sum-difference match with `(terms k).headD 0`. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ x : ℕ, 0 < x ∧ x ∉ terms k ∧
    sopfr (Nat.dist x ((terms k).headD 0)) = sopfr (x + (terms k).headD 0) ∧
    Omega (Nat.dist x ((terms k).headD 0)) = Omega (x + (terms k).headD 0)

/-- Infinite admissibility recurrence: every `m ≥ 2` matches `(terms k).headD 0` in both `sopfr`
and `Omega` at infinitely many steps `k`. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    Set.Infinite {k : ℕ |
      sopfr (Nat.dist m ((terms k).headD 0)) = sopfr (m + (terms k).headD 0) ∧
      Omega (Nat.dist m ((terms k).headD 0)) = Omega (m + (terms k).headD 0)}

section

/-- `sopfr 0 = 0` and `sopfr 1 = 0`. -/
theorem sopfr_zero_one : sopfr 0 = 0 ∧ sopfr 1 = 0 := by
  simp [sopfr]

/-- `Omega 0 = 0` and `Omega 1 = 0`. -/
theorem Omega_zero_one : Omega 0 = 0 ∧ Omega 1 = 0 := by
  simp [Omega]

/-- For every prime `p`, `sopfr p = p` and `Omega p = 1`. -/
theorem sopfr_Omega_prime {p : ℕ} (hp : p.Prime) : sopfr p = p ∧ Omega p = 1 := by
  simp [sopfr, Omega, Nat.primeFactorsList_prime hp]

/-- Complete additivity of `sopfr` on nonzero natural numbers. -/
theorem sopfr_mul {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) : sopfr (u * v) = sopfr u + sopfr v := by
  unfold sopfr
  have hperm := Nat.perm_primeFactorsList_mul hu hv
  rw [hperm.sum_eq, List.sum_append]

/-- Complete additivity of `Omega` on nonzero natural numbers. -/
theorem Omega_mul {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) : Omega (u * v) = Omega u + Omega v := by
  unfold Omega
  have hperm := Nat.perm_primeFactorsList_mul hu hv
  rw [hperm.length_eq, List.length_append]

/-- For positive `k`, `Omega k = 0` if and only if `k = 1`. -/
theorem Omega_eq_zero_iff {k : ℕ} (hk : 0 < k) : Omega k = 0 ↔ k = 1 := by
  unfold Omega
  rw [List.length_eq_zero_iff, Nat.primeFactorsList_eq_nil]
  omega

/-- Exact characterization: `Omega k = 1` if and only if `k` is prime. -/
theorem Omega_eq_one_iff_prime {k : ℕ} : Omega k = 1 ↔ k.Prime := by
  constructor
  · intro h
    unfold Omega at h
    have hk0 : k ≠ 0 := by
      intro h0
      subst h0
      simp at h
    rcases List.length_eq_one_iff.mp h with ⟨p, hp_eq⟩
    have hp : p.Prime :=
      Nat.prime_of_mem_primeFactorsList (by rw [hp_eq]; exact List.mem_cons_self ..)
    have hprod : k.primeFactorsList.prod = k := Nat.prod_primeFactorsList hk0
    rw [hp_eq, List.prod_singleton] at hprod
    rwa [← hprod]
  · intro hp
    exact (sopfr_Omega_prime hp).2

/-- Unconditional Primality-Obstruction & Parity Theorem: any positive pair `(x, y)` with equal
`sopfr` and equal `Omega` on `|x - y|` and `x + y` satisfies `x ≠ y`, equal parity, compositeness
of both `|x - y|` and `x + y`, and `2 ≤ Omega (x + y)`. -/
theorem primality_obstruction {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hsop : sopfr (Nat.dist x y) = sopfr (x + y))
    (hom : Omega (Nat.dist x y) = Omega (x + y)) :
    x ≠ y ∧ (Nat.dist x y % 2 = (x + y) % 2) ∧
      ¬ (Nat.dist x y).Prime ∧ ¬ (x + y).Prime ∧
      2 ≤ Omega (Nat.dist x y) ∧ 2 ≤ Omega (x + y) := by
  have hne : x ≠ y := by
    intro heq
    subst heq
    have h0 : Omega (Nat.dist x x) = 0 := by simp [Omega, Nat.dist_self]
    have hpos : 0 < x + x := by omega
    have h1 : x + x = 1 := (Omega_eq_zero_iff hpos).mp (hom.symm.trans h0)
    omega
  have hpar : Nat.dist x y % 2 = (x + y) % 2 := by
    rcases le_total x y with hxy | hyx
    · rw [Nat.dist_eq_sub_of_le hxy]
      omega
    · rw [Nat.dist_eq_sub_of_le_right hyx]
      omega
  have hlt : Nat.dist x y < x + y := by
    rcases le_total x y with hxy | hyx
    · rw [Nat.dist_eq_sub_of_le hxy]
      omega
    · rw [Nat.dist_eq_sub_of_le_right hyx]
      omega
  have hnp_sum : ¬ (x + y).Prime := by
    intro hp_sum
    have hom_sum : Omega (x + y) = 1 := (sopfr_Omega_prime hp_sum).2
    have hp_dist : (Nat.dist x y).Prime := Omega_eq_one_iff_prime.mp (hom.trans hom_sum)
    have h1 := (sopfr_Omega_prime hp_dist).1
    have h2 := (sopfr_Omega_prime hp_sum).1
    omega
  have hnp_dist : ¬ (Nat.dist x y).Prime := by
    intro hp_dist
    have hom_dist : Omega (Nat.dist x y) = 1 := (sopfr_Omega_prime hp_dist).2
    exact hnp_sum (Omega_eq_one_iff_prime.mp (hom.symm.trans hom_dist))
  have hom_ge2 : 2 ≤ Omega (x + y) := by
    have h0 : Omega (x + y) ≠ 0 := by
      intro h0
      have := (Omega_eq_zero_iff (by omega : 0 < x + y)).mp h0
      omega
    have h1 : Omega (x + y) ≠ 1 := fun h1 => hnp_sum (Omega_eq_one_iff_prime.mp h1)
    omega
  exact ⟨hne, hpar, hnp_dist, hnp_sum, by omega, hom_ge2⟩

private lemma list_mem_le_sum_sub_two_len (l : List ℕ) (h2 : ∀ p ∈ l, 2 ≤ p) :
    ∀ p ∈ l, p + 2 * l.length ≤ l.sum + 2 := by
  induction l with
  | nil => intro p hp; simp at hp
  | cons a t ih =>
    have ha : 2 ≤ a := h2 a (List.mem_cons_self ..)
    have ht : ∀ p ∈ t, 2 ≤ p := fun p hp => h2 p (List.mem_cons_of_mem _ hp)
    have htsum : 2 * t.length ≤ t.sum := by
      clear ih ha h2
      induction t with
      | nil => simp
      | cons b r ihr =>
        have hb : 2 ≤ b := ht b (List.mem_cons_self ..)
        have hr : 2 * r.length ≤ r.sum := ihr (fun p hp => ht p (List.mem_cons_of_mem _ hp))
        simp only [List.length_cons, List.sum_cons]
        omega
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · simp only [List.length_cons, List.sum_cons]
      omega
    · have := ih ht p hp'
      simp only [List.length_cons, List.sum_cons]
      omega

private lemma list_prod_le_pow_of_le (l : List ℕ) (B : ℕ) (hB : ∀ p ∈ l, p ≤ B) :
    l.prod ≤ B ^ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (hB a (List.mem_cons_self ..))
      (ih (fun p hp => hB p (List.mem_cons_of_mem _ hp)))

/-- Every positive integer `n` is bounded above in terms of `sopfr n` and `Omega n`:
`n ≤ (sopfr n + 2 - 2 * Omega n) ^ Omega n`. -/
theorem self_le_sopfr_Omega_bound {n : ℕ} (hn : 0 < n) :
    n ≤ (sopfr n + 2 - 2 * Omega n) ^ Omega n := by
  have hprod : n.primeFactorsList.prod = n := Nat.prod_primeFactorsList (by omega)
  calc
    n = n.primeFactorsList.prod := hprod.symm
    _ ≤ (n.primeFactorsList.sum + 2 - 2 * n.primeFactorsList.length) ^
          n.primeFactorsList.length := by
        refine list_prod_le_pow_of_le n.primeFactorsList
          (n.primeFactorsList.sum + 2 - 2 * n.primeFactorsList.length) ?_
        intro p hp
        have h2 : ∀ q ∈ n.primeFactorsList, 2 ≤ q :=
          fun q hq => (Nat.prime_of_mem_primeFactorsList hq).two_le
        have hle := list_mem_le_sum_sub_two_len n.primeFactorsList h2 p hp
        omega
    _ = (sopfr n + 2 - 2 * Omega n) ^ Omega n := rfl

private def isPrimeSmall (n : ℕ) : Bool :=
  Nat.ble 2 n &&
    ([2, 3, 5, 7, 11] : List ℕ).all (fun d => Nat.ble n d || !(Nat.beq (n % d) 0))

private lemma prime_le_12_mem {p : ℕ} (hp : p.Prime) (hle : p ≤ 12) :
    p ∈ ([2, 3, 5, 7, 11] : List ℕ) := by
  interval_cases p <;> first | decide | exact absurd hp (by decide)

private lemma nat_beq_false {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro h hab
    have ht : Nat.beq a b = true := Nat.beq_eq.mpr hab
    rw [ht] at h
    exact Bool.noConfusion h
  · intro h
    cases hb : Nat.beq a b with
    | false => rfl
    | true => exact absurd (Nat.beq_eq.mp hb) h

private lemma isPrimeSmall_sound {n : ℕ} (hn : n < 169) (h : isPrimeSmall n = true) :
    n.Prime := by
  unfold isPrimeSmall at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Nat.ble_eq, nat_beq_false] at h
  refine Nat.prime_def_minFac.mpr ⟨h.1, ?_⟩
  by_contra hne
  have hcomp : ¬ n.Prime := fun hp => hne (Nat.Prime.minFac_eq hp)
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hcomp
  have hmf_p : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf2 : 2 ≤ n.minFac := hmf_p.two_le
  have hmf12 : n.minFac ≤ 12 := by nlinarith
  have hmflt : n.minFac < n := by nlinarith
  have hdvd : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
  rcases h.2 n.minFac (prime_le_12_mem hmf_p hmf12) with hge | hnd
  · omega
  · exact hnd hdvd

private def pfAux : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | fuel + 1, n, d =>
    if n ≤ 1 then []
    else if n % d = 0 then d :: pfAux fuel (n / d) d
    else if d * d > n then [n]
    else pfAux fuel n (d + 1)

private def pfSmall (n : ℕ) : List ℕ := pfAux 20 n 2

private def pfStatsTbl : List (ℕ × ℕ) :=
  (List.range 126).map (fun n => ((pfSmall n).sum, (pfSmall n).length))

private lemma pfSmall_cert :
    (List.range 125).all (fun i =>
      let n := i + 1
      Nat.beq (pfSmall n).prod n &&
        (pfSmall n).all (fun p => Nat.ble (p + 1) 169 && isPrimeSmall p)) = true := by
  decide

private lemma sopfr_Omega_eq_pfSmall {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 125) :
    sopfr n = (pfSmall n).sum ∧ Omega n = (pfSmall n).length := by
  have hall := List.all_eq_true.mp pfSmall_cert (n - 1) (List.mem_range.mpr (by omega))
  have hn_eq : n - 1 + 1 = n := by omega
  simp only [hn_eq, Bool.and_eq_true, List.all_eq_true, Nat.beq_eq, Nat.ble_eq] at hall
  have hprime : ∀ p ∈ pfSmall n, p.Prime := fun p hp =>
    isPrimeSmall_sound (by have := (hall.2 p hp).1; omega) (hall.2 p hp).2
  have hperm : (pfSmall n).Perm n.primeFactorsList :=
    Nat.primeFactorsList_unique hall.1 hprime
  exact ⟨hperm.sum_eq.symm, hperm.length_eq.symm⟩

private lemma pfStatsTbl_getD {n : ℕ} (hn : n ≤ 125) :
    pfStatsTbl.getD n (0, 0) = ((pfSmall n).sum, (pfSmall n).length) := by
  unfold pfStatsTbl
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega : n < 126)]

private lemma small_d_bound_pf :
    (List.range 20).all (fun i =>
      let st := pfStatsTbl.getD (i + 1) (0, 0)
      Nat.ble ((st.1 + 2 - 2 * st.2) ^ st.2) 125) = true := by
  decide

private lemma small_d_bound :
    ∀ d ∈ Finset.Icc 1 20, (sopfr d + 2 - 2 * Omega d) ^ Omega d ≤ 125 := by
  intro d hd
  have h12 := Finset.mem_Icc.mp hd
  have hpf := sopfr_Omega_eq_pfSmall h12.1 (by omega)
  have hok := List.all_eq_true.mp small_d_bound_pf (d - 1) (List.mem_range.mpr (by omega))
  have hd_eq : d - 1 + 1 = d := by omega
  simp only [hd_eq, pfStatsTbl_getD (by omega : d ≤ 125), Nat.ble_eq] at hok
  rw [hpf.1, hpf.2]
  exact hok

private lemma no_small_pair_pf :
    (List.range 20).all (fun i =>
      let d := i + 1
      let sd := pfStatsTbl.getD d (0, 0)
      (List.range 126).all (fun s =>
        Nat.ble s d || !(Nat.beq (d % 2) (s % 2)) ||
          !(Nat.beq sd.1 (pfStatsTbl.getD s (0, 0)).1 &&
            Nat.beq sd.2 (pfStatsTbl.getD s (0, 0)).2))) = true := by
  decide

private lemma no_small_pair_le_125 :
    ∀ d ∈ Finset.Icc 1 20, ∀ s ∈ Finset.Ioc d 125,
      d % 2 = s % 2 → ¬ (sopfr d = sopfr s ∧ Omega d = Omega s) := by
  intro d hd s hs hpar ⟨hsop, hom⟩
  have hd_b := Finset.mem_Icc.mp hd
  have hs_b := Finset.mem_Ioc.mp hs
  have hdpf := sopfr_Omega_eq_pfSmall hd_b.1 (by omega)
  have hspf := sopfr_Omega_eq_pfSmall (by omega) hs_b.2
  have h1 := List.all_eq_true.mp no_small_pair_pf (d - 1) (List.mem_range.mpr (by omega))
  have hd_eq : d - 1 + 1 = d := by omega
  have h2 := List.all_eq_true.mp h1 s (List.mem_range.mpr (by omega))
  simp only [hd_eq, pfStatsTbl_getD (by omega : d ≤ 125), pfStatsTbl_getD hs_b.2,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    Nat.ble_eq, nat_beq_false] at h2
  rcases h2 with (hle | hne_par) | (hne1 | hne2)
  · omega
  · exact hne_par hpar
  · exact hne1 (by rw [← hdpf.1, ← hspf.1]; exact hsop)
  · exact hne2 (by rw [← hdpf.2, ← hspf.2]; exact hom)

/-- Unconditional Sharp Minimum-Jump Theorem: any positive pair `(x, y)` matching in both `sopfr`
and `Omega` on `|x - y|` and `x + y` satisfies `21 ≤ Nat.dist x y`. -/
theorem twentyone_le_dist_of_eq_sopfr_Omega {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hsop : sopfr (Nat.dist x y) = sopfr (x + y))
    (hom : Omega (Nat.dist x y) = Omega (x + y)) :
    21 ≤ Nat.dist x y := by
  by_contra hlt21
  have hobs := primality_obstruction hx hy hsop hom
  have hd_pos : 1 ≤ Nat.dist x y := by
    have hne := hobs.1
    rcases le_total x y with hxy | hyx
    · rw [Nat.dist_eq_sub_of_le hxy]
      omega
    · rw [Nat.dist_eq_sub_of_le_right hyx]
      omega
  have hd_mem : Nat.dist x y ∈ Finset.Icc 1 20 := Finset.mem_Icc.mpr ⟨hd_pos, by omega⟩
  have hs_le : x + y ≤ 125 := by
    have hb := self_le_sopfr_Omega_bound (by omega : 0 < x + y)
    rw [← hsop, ← hom] at hb
    exact le_trans hb (small_d_bound (Nat.dist x y) hd_mem)
  have hd_lt_s : Nat.dist x y < x + y := by
    rcases le_total x y with hxy | hyx
    · rw [Nat.dist_eq_sub_of_le hxy]
      omega
    · rw [Nat.dist_eq_sub_of_le_right hyx]
      omega
  have hs_mem : x + y ∈ Finset.Ioc (Nat.dist x y) 125 := Finset.mem_Ioc.mpr ⟨hd_lt_s, hs_le⟩
  exact no_small_pair_le_125 (Nat.dist x y) hd_mem (x + y) hs_mem hobs.2.1 ⟨hsop, hom⟩

/-- Sharpness witness for `twentyone_le_dist_of_eq_sopfr_Omega`: `(x, y) = (23, 2)` achieves
`Nat.dist 23 2 = 21` (`21 = 3 * 7`, `25 = 5 ^ 2`, both with `sopfr = 10`, `Omega = 2`). -/
theorem sharp_min_jump_witness :
    Nat.dist 23 2 = 21 ∧ sopfr (Nat.dist 23 2) = sopfr (23 + 2) ∧
      Omega (Nat.dist 23 2) = Omega (23 + 2) := by
  have hdist : Nat.dist 23 2 = 21 := by decide
  rw [hdist]
  have h21 := sopfr_Omega_eq_pfSmall (by omega : 1 ≤ 21) (by omega : 21 ≤ 125)
  have h25 := sopfr_Omega_eq_pfSmall (by omega : 1 ≤ 25) (by omega : 25 ≤ 125)
  refine ⟨rfl, ?_, ?_⟩
  · rw [h21.1, show 23 + 2 = 25 by rfl, h25.1]
    decide
  · rw [h21.2, show 23 + 2 = 25 by rfl, h25.2]
    decide

/-- Exact `Omega = 2` algebraic factorization identity: whenever `x - y = p * q`, `x + y = r * s`,
and `p + q = r + s` (`y < x`), one has `(q - p)^2 - (s - r)^2 = 8 * y` in `ℤ`. -/
theorem omega_two_diff_sq_identity {x y p q r s : ℕ} (hyx : y < x)
    (h1 : x - y = p * q) (h2 : x + y = r * s) (hsum : p + q = r + s) :
    ((q : ℤ) - (p : ℤ)) ^ 2 - ((s : ℤ) - (r : ℤ)) ^ 2 = 8 * (y : ℤ) := by
  have h1z : (x : ℤ) - (y : ℤ) = (p : ℤ) * (q : ℤ) := by
    have : (x - y : ℕ) = p * q := h1
    omega
  have h2z : (x : ℤ) + (y : ℤ) = (r : ℤ) * (s : ℤ) := by exact_mod_cast h2
  have hsz : (p : ℤ) + (q : ℤ) = (r : ℤ) + (s : ℤ) := by exact_mod_cast hsum
  nlinarith

/-- Unconditional initial term `a 1 = 1`. -/
theorem a_one : a 1 = 1 := rfl

/-- Unconditional relation `a (k + 1) = (terms k).headD 0`. -/
theorem a_succ (k : ℕ) : a (k + 1) = (terms k).headD 0 := by
  simp [a]

/-- Unconditional relation `a (k + 2) = next (terms k)`. -/
theorem a_succ_succ (k : ℕ) : a (k + 2) = next (terms k) := by
  simp [a, terms]

/-- Unconditional characterization of membership in `terms k`: `x ∈ terms k` iff `x = a (j + 1)`
for some `j ≤ k`. -/
theorem mem_terms_iff (k x : ℕ) : x ∈ terms k ↔ ∃ j ≤ k, a (j + 1) = x := by
  induction k with
  | zero =>
    simp only [terms, List.mem_singleton, Nat.le_zero, exists_eq_left]
    exact eq_comm
  | succ k ih =>
    simp only [terms, List.mem_cons]
    constructor
    · rintro (rfl | hx)
      · exact ⟨k + 1, le_rfl, a_succ_succ k⟩
      · rcases ih.mp hx with ⟨j, hjk, hj⟩
        exact ⟨j, by omega, hj⟩
    · rintro ⟨j, hjk, hj⟩
      by_cases hjeq : j = k + 1
      · subst hjeq
        left
        rw [← hj, a_succ_succ]
      · right
        exact ih.mpr ⟨j, by omega, hj⟩

/-- `[H1]`-conditional next-term property: `next (terms k)` is positive and unused in `terms k`. -/
theorem next_spec_of_H1 (h1 : H1) (k : ℕ) :
    0 < next (terms k) ∧ next (terms k) ∉ terms k := by
  have hmem := Nat.sInf_mem (h1 k)
  exact ⟨hmem.1, hmem.2.1⟩

/-- `[H1]`-conditional well-definedness: `a` maps `Set.Ici 1` into `Set.Ici 1`. -/
theorem mapsTo_of_H1 (h1 : H1) : Set.MapsTo a (Set.Ici 1) (Set.Ici 1) := by
  intro n hn
  simp only [Set.mem_Ici] at hn ⊢
  rcases n with _ | k
  · omega
  · rcases k with _ | k
    · rw [a_one]
    · rw [a_succ_succ]
      exact (next_spec_of_H1 h1 k).1

private lemma a_ne_of_lt_of_H1 (h1 : H1) {m n : ℕ} (hm : 1 ≤ m) (hlt : m < n) :
    a m ≠ a n := by
  intro hmn
  rcases n with _ | k
  · omega
  · rcases k with _ | k
    · omega
    · have hmem : a m ∈ terms k := by
        rw [mem_terms_iff]
        refine ⟨m - 1, by omega, ?_⟩
        have hm1 : m - 1 + 1 = m := by omega
        rw [hm1]
      have hnotmem : a (k + 2) ∉ terms k := by
        rw [a_succ_succ]
        exact (next_spec_of_H1 h1 k).2
      rw [hmn] at hmem
      exact hnotmem hmem

/-- `[H1]`-conditional strict injectivity of `a` on `Set.Ici 1`. -/
theorem injOn_of_H1 (h1 : H1) : Set.InjOn a (Set.Ici 1) := by
  intro m hm n hn hmn
  simp only [Set.mem_Ici] at hm hn
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact a_ne_of_lt_of_H1 h1 hm hlt hmn
  · exact a_ne_of_lt_of_H1 h1 hn hgt hmn.symm

/-- `[H1]`-conditional finiteness of steps where `next (terms k) < m`. -/
theorem finite_next_lt_of_H1 (h1 : H1) (m : ℕ) : {k : ℕ | next (terms k) < m}.Finite := by
  have hinj : Function.Injective (fun k : ℕ => next (terms k)) := by
    intro i j hij
    have h1i : (i + 2) ∈ Set.Ici (1 : ℕ) := by simp
    have h1j : (j + 2) ∈ Set.Ici (1 : ℕ) := by simp
    have heq : a (i + 2) = a (j + 2) := by
      rw [a_succ_succ, a_succ_succ]
      exact hij
    have := injOn_of_H1 h1 h1i h1j heq
    omega
  exact (Set.finite_lt_nat m).preimage hinj.injOn

/-- `[H1, H2]`-conditional surjectivity onto `Set.Ici 1` via pigeonhole exhaustion. -/
theorem surjOn_of_H1_H2 (h1 : H1) (h2 : H2) : Set.SurjOn a (Set.Ici 1) (Set.Ici 1) := by
  intro m hm
  simp only [Set.mem_Ici] at hm
  by_cases hm1 : m = 1
  · subst hm1
    exact ⟨1, by simp, a_one⟩
  · have hm2 : 2 ≤ m := by omega
    by_contra hmiss
    have hnot_in : ∀ k : ℕ, m ∉ terms k := by
      intro k hmem
      rcases (mem_terms_iff k m).mp hmem with ⟨j, _, hj⟩
      exact hmiss ⟨j + 1, by simp, hj⟩
    have hinf := h2 m hm2
    have hfin := finite_next_lt_of_H1 h1 m
    have hdiff_inf := hinf.sdiff hfin
    rcases hdiff_inf.nonempty with ⟨k, hk_adm, hk_not_lt⟩
    dsimp only [Set.mem_ofPred_eq] at hk_adm hk_not_lt
    have hle_next : m ≤ next (terms k) := not_lt.mp hk_not_lt
    have hnext_le : next (terms k) ≤ m :=
      Nat.sInf_le ⟨by omega, hnot_in k, hk_adm.1, hk_adm.2⟩
    have heq : a (k + 2) = m := by
      rw [a_succ_succ]
      exact le_antisymm hnext_le hle_next
    exact hmiss ⟨k + 2, by simp, heq⟩

end

/-- Main reduction theorem for `oeis-a370503`: greedy infinite extendability (`H1`) and infinite
admissibility recurrence (`H2`) jointly imply `Set.BijOn a (Set.Ici 1) (Set.Ici 1)`. -/
theorem main : H1 → H2 → (
    Set.BijOn a (Set.Ici 1) (Set.Ici 1)) := by
  intro h1 h2
  exact ⟨mapsTo_of_H1 h1, injOn_of_H1 h1, surjOn_of_H1_H2 h1 h2⟩

end OMA.R_oeis_a370503_R1
