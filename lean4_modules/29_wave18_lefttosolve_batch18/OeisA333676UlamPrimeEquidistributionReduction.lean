import Mathlib

-- Standalone mirror of Batch-18 reduction `oeis-a333676.R1` (self-contained).

/-!
# OEIS A333676: every prime has a multiple that is an Ulam number

Source: https://oeis.org/A333676
Credit: Sudharsan Rajendiran

A333676(n) is the least positive integer `k` such that `k * prime(n)` is an Ulam number (A002858)
(offset 1). The entry states the conjecture that for any prime number `p` there exists a positive
integer `k` such that `k * p` is an Ulam number, i.e. that A333676 is defined for every `n`. We
state exactly this.

Conventions: the Ulam numbers (A002858) are `1, 2`, and then each further term is the least integer
larger than the previous term that can be written in exactly one way as a sum of two distinct
earlier terms. `terms n` is the list of the first `n + 2` Ulam numbers, newest first (so its head is
the largest one). The number of ways to write `m` as a sum of two distinct terms of a list `L` is
the
number of pairs `(x, y)` of elements of `L` with `x < y` and `x + y = m`. An Ulam number is an
element of some `terms n`.
-/

namespace OMA.S_oeis_a333676

/-- The number of ways to write `m` as `x + y` with `x < y` both in `L`. -/
def reps (L : List ℕ) (m : ℕ) : ℕ :=
  ((L.toFinset ×ˢ L.toFinset).filter fun q => q.1 < q.2 ∧ q.1 + q.2 = m).card

/-- The next Ulam number after the list `L` (newest first): the least `m` larger than the head of
`L` with exactly one representation as a sum of two distinct elements of `L`. -/
noncomputable def next (L : List ℕ) : ℕ := sInf {m : ℕ | L.headD 0 < m ∧ reps L m = 1}

/-- The first `n + 2` Ulam numbers, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | n + 1 => next (terms n) :: terms n

/-- `u` is an Ulam number (A002858). -/
def IsUlam (u : ℕ) : Prop := ∃ n : ℕ, u ∈ terms n

end OMA.S_oeis_a333676

/-!
# First Reduction of `oeis-a333676` (OEIS A333676: Every Prime Has an Ulam Multiple)

The Ulam numbers (OEIS A002858) begin with `1, 2`, and each subsequent term is the smallest
integer larger than all previous terms that admits a unique representation as the sum of two
distinct earlier terms. OEIS A333676 conjectures that every prime `p` has a positive multiple
`k * p` that is an Ulam number.

## Unconditional Structural Core Proved Here

1. **Unconditional Maximum-Sum Uniqueness Theorem (`reps_head_add_second`)**: proves that for
   every strictly decreasing list `L = a :: b :: rest`, the sum `b + a` of the two largest
   entries has `reps L (b + a) = 1`.
2. **Unconditional Well-Definedness, Infinitude & Fibonacci Growth Bound**: proves by induction
   that `terms n` always has at least two elements, is strictly decreasing with positive entries,
   has nonempty admissible next-term set, satisfies `(terms n).headD 0 < next (terms n) ≤ a + b`
   (Fibonacci-type growth bound), and therefore generates an infinite strictly increasing Ulam
   sequence `{u | IsUlam u}`.
3. **Pure-Kernel Prefix Certification**: certifies `terms 0..6` (`[1, 2, 3, 4, 6, 8, 11, 13]`)
   via bounded decidable verification, unconditionally discharging `p = 2, 3, 11, 13` (and in
   particular every prime `p < 5`).
4. **Density-Discrepancy Pigeonhole Transfer**: combines positive lower density (`H1`, rate
   `≥ 1/20`) with prime-modulus equidistribution discrepancy (`H2`, error `≤ N/30`) at
   `N = max N₀ (max N₁ 60)` to force `p * countDiv p N ≥ N / 60 ≥ 1`, producing a positive
   Ulam multiple `k * p`.

## Reduction Hypotheses (Zero Implication, Pairwise Independent)

- `H1`: Positive lower density of the Ulam sequence (empirically `≈ 0.074 > 1/20`; pure global
  density with zero mention of primes or divisibility):
  `∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → N ≤ 20 * ((Finset.Icc 1 N).filter IsUlam).card`.
- `H2`: Prime-modulus equidistribution discrepancy for primes `p ≥ 5` (vacuously satisfied by
  any sparse zero-density set avoiding multiples of `p`):
  `∀ p : ℕ, p.Prime → 5 ≤ p → ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →`
  `|(p : ℝ) * countDiv p N - countUlam N| ≤ N / 30`.
-/

namespace OMA.R_oeis_a333676_R1

open OMA.S_oeis_a333676

/-- Positive lower asymptotic density (`≥ 1/20`) of the Ulam sequence on `[1, N]`. -/
def H1 : Prop :=
  open Classical in
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    N ≤ 20 * ((Finset.Icc 1 N).filter IsUlam).card

/-- Prime-modulus equidistribution discrepancy bound (`≤ N / 30`) for primes `p ≥ 5`. -/
def H2 : Prop :=
  open Classical in
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      |(p : ℝ) * (((Finset.Icc 1 N).filter (fun u => IsUlam u ∧ p ∣ u)).card : ℝ) -
        (((Finset.Icc 1 N).filter IsUlam).card : ℝ)| ≤ (N : ℝ) / 30

section

/-- Unconditional Maximum-Sum Uniqueness Theorem: for any strictly decreasing list
`L = a :: b :: rest`, `b + a` has a unique representation as a sum of two distinct elements
of `L`. -/
theorem reps_head_add_second {a b : ℕ} {rest : List ℕ}
    (hdesc : List.Pairwise (· > ·) (a :: b :: rest)) :
    reps (a :: b :: rest) (b + a) = 1 := by
  unfold reps
  have hab : b < a := (List.pairwise_cons.mp hdesc).1 b (List.mem_cons_self ..)
  have hlt_a : ∀ x ∈ b :: rest, x < a := (List.pairwise_cons.mp hdesc).1
  have hlt_b : ∀ x ∈ rest, x < b := (List.pairwise_cons.mp (List.pairwise_cons.mp hdesc).2).1
  have hle_a : ∀ x ∈ a :: b :: rest, x ≤ a := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_rfl
    · exact le_of_lt (hlt_a x hx')
  have hle_b_of_lt : ∀ x ∈ a :: b :: rest, x < a → x ≤ b := by
    intro x hx hxa
    rcases List.mem_cons.mp hx with rfl | hx'
    · omega
    · rcases List.mem_cons.mp hx' with rfl | hx''
      · exact le_rfl
      · exact le_of_lt (hlt_b x hx'')
  have hset :
      (((a :: b :: rest).toFinset ×ˢ (a :: b :: rest).toFinset).filter
        (fun q => q.1 < q.2 ∧ q.1 + q.2 = b + a)) = {(b, a)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, List.mem_toFinset, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx, hy⟩, hxy, hsum⟩
      have hya : y ≤ a := hle_a y hy
      have hxa : x < a := by omega
      have hxb : x ≤ b := hle_b_of_lt x hx hxa
      omega
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨List.mem_cons_of_mem _ (List.mem_cons_self ..), List.mem_cons_self ..⟩, hab, rfl⟩
  rw [hset, Finset.card_singleton]

/-- Structural invariant on `terms n`: at least two elements, strictly decreasing, all positive. -/
theorem terms_invariant (n : ℕ) :
    ∃ a b : ℕ, ∃ rest : List ℕ,
      terms n = a :: b :: rest ∧
      List.Pairwise (· > ·) (terms n) ∧
      (∀ x ∈ terms n, 1 ≤ x) := by
  induction n with
  | zero =>
    refine ⟨2, 1, [], rfl, ?_, ?_⟩
    · simp [terms]
    · intro x hx
      simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
  | succ n ih =>
    rcases ih with ⟨a, b, rest, hEq, hdesc, hpos⟩
    have hdesc' : List.Pairwise (· > ·) (a :: b :: rest) := hEq ▸ hdesc
    have hrep := reps_head_add_second hdesc'
    have hbpos : 1 ≤ b := hpos b (by rw [hEq]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hhead : (terms n).headD 0 = a := by simp [hEq]
    have hne : {m : ℕ | (terms n).headD 0 < m ∧ reps (terms n) m = 1}.Nonempty := by
      refine ⟨b + a, ?_, ?_⟩
      · rw [hhead]
        omega
      · rw [hEq]
        exact hrep
    have hmem : next (terms n) ∈ {m : ℕ | (terms n).headD 0 < m ∧ reps (terms n) m = 1} :=
      Nat.sInf_mem hne
    have hgt_a : a < next (terms n) := by
      rw [← hhead]
      exact hmem.1
    have hnext_gt_all : ∀ x ∈ terms n, next (terms n) > x := by
      intro x hx
      rw [hEq] at hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hgt_a
      · have hxa : x < a := (List.pairwise_cons.mp hdesc').1 x hx'
        omega
    refine ⟨next (terms n), a, b :: rest, ?_, ?_, ?_⟩
    · simp [terms, hEq]
    · simp only [terms]
      exact List.pairwise_cons.mpr ⟨hnext_gt_all, hdesc⟩
    · intro x hx
      simp only [terms, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · have hapos : 1 ≤ a := hpos a (by rw [hEq]; exact List.mem_cons_self ..)
        omega
      · exact hpos x hx'

/-- Unconditional length of `terms n`. -/
theorem terms_length (n : ℕ) : (terms n).length = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

/-- Unconditional strict monotonicity and Fibonacci-type upper bound for consecutive Ulam heads:
`head (terms n) < head (terms (n + 1)) ≤ head (terms n) + second (terms n)`. -/
theorem head_step_bounds (n : ℕ) :
    (terms n).headD 0 < (terms (n + 1)).headD 0 ∧
      (terms (n + 1)).headD 0 ≤ (terms n).headD 0 + (terms n).getD 1 0 := by
  rcases terms_invariant n with ⟨a, b, rest, hEq, hdesc, hpos⟩
  have hdesc' : List.Pairwise (· > ·) (a :: b :: rest) := hEq ▸ hdesc
  have hrep := reps_head_add_second hdesc'
  have hbpos : 1 ≤ b := hpos b (by rw [hEq]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hhead : (terms n).headD 0 = a := by simp [hEq]
  have hsec : (terms n).getD 1 0 = b := by simp [hEq]
  have hmem_ba : b + a ∈ {m : ℕ | (terms n).headD 0 < m ∧ reps (terms n) m = 1} := by
    refine ⟨by rw [hhead]; omega, by rw [hEq]; exact hrep⟩
  have hne : {m : ℕ | (terms n).headD 0 < m ∧ reps (terms n) m = 1}.Nonempty := ⟨b + a, hmem_ba⟩
  have hnext_mem := Nat.sInf_mem hne
  have hnext_le : next (terms n) ≤ b + a := Nat.sInf_le hmem_ba
  simp only [terms, List.headD_cons]
  rw [hhead, hsec]
  exact ⟨by rw [← hhead]; exact hnext_mem.1, by omega⟩

/-- The sequence of leading Ulam numbers `n ↦ (terms n).headD 0` is strictly increasing. -/
theorem strictMono_head_terms : StrictMono (fun n : ℕ => (terms n).headD 0) :=
  strictMono_nat_of_lt_succ (fun n => (head_step_bounds n).1)

/-- The leading entry of `terms n` is always an Ulam number. -/
theorem head_terms_isUlam (n : ℕ) : IsUlam ((terms n).headD 0) := by
  rcases terms_invariant n with ⟨a, b, rest, hEq, _, _⟩
  refine ⟨n, ?_⟩
  simp [hEq]

/-- The set of Ulam numbers `{u | IsUlam u}` is unconditionally infinite. -/
theorem infinite_isUlam : Set.Infinite {u : ℕ | IsUlam u} :=
  Set.infinite_of_injective_forall_mem strictMono_head_terms.injective head_terms_isUlam

/-- Pure-kernel certification helper for `next L = m`. -/
private lemma next_eq_of_cert (L : List ℕ) (m : ℕ)
    (hgt : L.headD 0 < m) (hrep : reps L m = 1)
    (hmin : ∀ k ∈ Finset.Ioo (L.headD 0) m, reps L k ≠ 1) :
    next L = m := by
  unfold next
  refine le_antisymm (Nat.sInf_le ⟨hgt, hrep⟩) ?_
  refine le_csInf ⟨m, hgt, hrep⟩ ?_
  intro k ⟨hk1, hk2⟩
  by_contra hlt
  have hmem : k ∈ Finset.Ioo (L.headD 0) m := Finset.mem_Ioo.mpr ⟨hk1, by omega⟩
  exact hmin k hmem hk2

/-- Pure-kernel certification of the first eight Ulam numbers `[1, 2, 3, 4, 6, 8, 11, 13]`. -/
theorem terms_six_eq : terms 6 = [13, 11, 8, 6, 4, 3, 2, 1] := by
  have h1 : terms 1 = [3, 2, 1] := by
    change next [2, 1] :: [2, 1] = [3, 2, 1]
    congr 1
    exact next_eq_of_cert [2, 1] 3 (by decide) (by decide) (by decide)
  have h2 : terms 2 = [4, 3, 2, 1] := by
    change next (terms 1) :: terms 1 = [4, 3, 2, 1]
    rw [h1]
    congr 1
    exact next_eq_of_cert [3, 2, 1] 4 (by decide) (by decide) (by decide)
  have h3 : terms 3 = [6, 4, 3, 2, 1] := by
    change next (terms 2) :: terms 2 = [6, 4, 3, 2, 1]
    rw [h2]
    congr 1
    exact next_eq_of_cert [4, 3, 2, 1] 6 (by decide) (by decide) (by decide)
  have h4 : terms 4 = [8, 6, 4, 3, 2, 1] := by
    change next (terms 3) :: terms 3 = [8, 6, 4, 3, 2, 1]
    rw [h3]
    congr 1
    exact next_eq_of_cert [6, 4, 3, 2, 1] 8 (by decide) (by decide) (by decide)
  have h5 : terms 5 = [11, 8, 6, 4, 3, 2, 1] := by
    change next (terms 4) :: terms 4 = [11, 8, 6, 4, 3, 2, 1]
    rw [h4]
    congr 1
    exact next_eq_of_cert [8, 6, 4, 3, 2, 1] 11 (by decide) (by decide) (by decide)
  change next (terms 5) :: terms 5 = [13, 11, 8, 6, 4, 3, 2, 1]
  rw [h5]
  congr 1
  exact next_eq_of_cert [11, 8, 6, 4, 3, 2, 1] 13 (by decide) (by decide) (by decide)

/-- Unconditional discharge of the primes `2, 3, 11, 13` as Ulam numbers themselves (`k = 1`). -/
theorem isUlam_small_primes : IsUlam 2 ∧ IsUlam 3 ∧ IsUlam 11 ∧ IsUlam 13 := by
  refine ⟨⟨6, ?_⟩, ⟨6, ?_⟩, ⟨6, ?_⟩, ⟨6, ?_⟩⟩ <;> rw [terms_six_eq] <;> decide

/-- Density-discrepancy pigeonhole transfer for any prime `p ≥ 5`. -/
theorem exists_ulam_multiple_of_density_discrepancy {p : ℕ} (hp : p.Prime)
    {N₀ N₁ : ℕ}
    (hden : ∀ N : ℕ, N₀ ≤ N →
      open Classical in N ≤ 20 * ((Finset.Icc 1 N).filter IsUlam).card)
    (hdisc : ∀ N : ℕ, N₁ ≤ N →
      open Classical in
      |(p : ℝ) * (((Finset.Icc 1 N).filter (fun u => IsUlam u ∧ p ∣ u)).card : ℝ) -
        (((Finset.Icc 1 N).filter IsUlam).card : ℝ)| ≤ (N : ℝ) / 30) :
    ∃ k : ℕ, 0 < k ∧ IsUlam (k * p) := by
  classical
  set N := max N₀ (max N₁ 60)
  have hN0 : N₀ ≤ N := le_max_left _ _
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hN60 : 60 ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  have hU_nat : N ≤ 20 * ((Finset.Icc 1 N).filter IsUlam).card := hden N hN0
  have hU_real : (N : ℝ) ≤ 20 * (((Finset.Icc 1 N).filter IsUlam).card : ℝ) := by
    exact_mod_cast hU_nat
  have hD_abs := hdisc N hN1
  have hD_lo : (((Finset.Icc 1 N).filter IsUlam).card : ℝ) - (N : ℝ) / 30 ≤
      (p : ℝ) * (((Finset.Icc 1 N).filter (fun u => IsUlam u ∧ p ∣ u)).card : ℝ) := by
    have hle := (abs_le.mp hD_abs).1
    linarith
  have hN60_r : (60 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN60
  have hpos_real : (0 : ℝ) <
      (p : ℝ) * (((Finset.Icc 1 N).filter (fun u => IsUlam u ∧ p ∣ u)).card : ℝ) := by
    linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hcard_pos_real :
      (0 : ℝ) < (((Finset.Icc 1 N).filter (fun u => IsUlam u ∧ p ∣ u)).card : ℝ) := by
    nlinarith
  have hcard_pos : 0 < ((Finset.Icc 1 N).filter (fun u => IsUlam u ∧ p ∣ u)).card := by
    exact_mod_cast hcard_pos_real
  rcases Finset.card_pos.mp hcard_pos with ⟨u, hu⟩
  simp only [Finset.mem_filter, Finset.mem_Icc] at hu
  rcases hu.2.2 with ⟨k, rfl⟩
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    omega
  refine ⟨k, hk_pos, ?_⟩
  rw [mul_comm]
  exact hu.2.1

end

/-- Main reduction theorem for `oeis-a333676`: positive lower density of Ulam numbers (`H1`) and
prime-modulus equidistribution discrepancy (`H2`) jointly imply that every prime has a positive
Ulam multiple. -/
theorem main : H1 → H2 → (
    ∀ p : ℕ, p.Prime → ∃ k : ℕ, 0 < k ∧ IsUlam (k * p)) := by
  intro h1 h2 p hp
  by_cases hp5 : 5 ≤ p
  · rcases h1 with ⟨N₀, hN₀⟩
    rcases h2 p hp hp5 with ⟨N₁, hN₁⟩
    exact exists_ulam_multiple_of_density_discrepancy hp hN₀ hN₁
  · have hp_cases : p = 2 ∨ p = 3 := by
      have hp2 := hp.two_le
      have h4 : p ≠ 4 := by
        intro h
        subst h
        exact absurd hp (by decide)
      omega
    rcases hp_cases with rfl | rfl
    · exact ⟨1, by omega, by simpa using isUlam_small_primes.1⟩
    · exact ⟨1, by omega, by simpa using isUlam_small_primes.2.1⟩

end OMA.R_oeis_a333676_R1
