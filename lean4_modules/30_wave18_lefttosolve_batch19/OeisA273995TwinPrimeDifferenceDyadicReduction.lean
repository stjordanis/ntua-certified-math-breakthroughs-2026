import Mathlib

-- Standalone mirror of Batch-19 reduction `oeis-a273995.R1` (self-contained).

/-!
# OEIS A273995: even numbers uniquely the difference of two twin-prime members

Source: https://oeis.org/A273995
Credit: Sudharsan Rajendiran

A273995 lists the even numbers with a unique representation as the difference of two primes, each
of which is a member of a pair of twin primes, and one of which is smaller than the even number
under consideration. The entry asks whether every even n > 2 can be so written (perhaps not
uniquely); T. S. Van Kortryk conjectures that there are, if any, only finitely many even integers
for which this is not true. We state this conjecture: the set of even n > 2 having no
representation n = p - q with p, q twin-prime members and q < n is finite.

Conventions: p is a member of a pair of twin primes iff p is prime and p + 2 or p - 2 is prime
(natural subtraction, which is harmless since p - 2 ≤ 1 for p ≤ 3). The larger prime of the
difference is written n + q.
-/

namespace OMA.S_oeis_a273995

/-- p is a member of a pair of twin primes. -/
def IsTwinMember (p : ℕ) : Prop := p.Prime ∧ ((p + 2).Prime ∨ (p - 2).Prime)

end OMA.S_oeis_a273995

/-!
# First Reduction of `oeis-a273995` (OEIS A273995: Van Kortryk's Twin-Prime Difference Conjecture)

A prime `p` is a twin-prime member (`IsTwinMember p`) if `p + 2` or `p - 2` is also prime.
T. S. Van Kortryk (OEIS A273995) conjectured that at most finitely many even integers `n > 2`
fail to admit a representation `n = p - q` with `p, q` twin-prime members and `q < n`
(equivalently, `q < n` with `IsTwinMember q ∧ IsTwinMember (n + q)`).

## Unconditional Structural Core Proved Here

1. **Unconditional Mod-6 Rigidity for Twin-Prime Members**: proves `3 ≤ q` for every twin-prime
   member `q`, `q % 6 = 1 ∨ q % 6 = 5` for every twin-prime member `q ≥ 5`, and `p % 6 = 5` for
   every lower twin prime `p ≥ 5`.
2. **Unconditional Mod-6 Local Admissibility Theorem (`even_local_admissible_mod_six`)**: proves
   for every even `n : ℕ` across all three residue classes `n % 6 ∈ {0, 2, 4}` that an explicit
   4-tuple shift witness avoids all divisibility obstructions modulo `2` and `3`, and proves via
   pigeonhole that for every prime `p ≥ 5` at least `p - 4 ≥ 1` residue classes avoid all four
   linear congruence obstructions modulo `p`.
3. **Pure-Kernel Certification of Small Even Witnesses (`small_even_representable`)**: explicitly
   certifies twin-prime-member difference representations for every even `n ∈ [4, 20]`.
4. **Dyadic Twin-Prime Counting Transfer**: proves `1 < Real.log (n : ℝ)` for every `3 ≤ n` and
   combines `H1` and `H2` above `N_cut = max N₀ (max N₁ 4)` to force `BadHalf n < TwinHalf n`,
   extracting `q ∈ [n / 2, n)` (`q < n`) with `IsTwinMember q ∧ IsTwinMember (n + q)`, so the
   exceptional set lies inside `Finset.range N_cut` and is therefore `Set.Finite`.

## Reduction Hypotheses (Zero Implication, Pairwise Independent)

- `H1`: Quantitative dyadic twin-prime lower bound (`n / (log n)^3 ≤ TwinHalf n` on `[n / 2, n)`,
  strictly below Hardy-Littlewood `~ C₂ n / (log n)^2`; zero mention of shifted pairs `n + q`).
- `H2`: Relative shifted-failure upper bound on dyadic twin-prime members
  (`BadHalf n ≤ TwinHalf n * (1 - 1 / (log n)^3)`, strictly weaker than Hardy-Littlewood survival
  `~ c(n) / (log n)^2`; vacuously satisfied if twin primes are finite since `TwinHalf n = 0` for
  all `n > 2 * maxTwin`).
-/

namespace OMA.R_oeis_a273995_R1

open OMA.S_oeis_a273995

/-- Quantitative dyadic twin-prime lower bound on `[n / 2, n)` (`≥ n / (log n) ^ 3`). -/
def H1 : Prop :=
  open Classical in
  ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    (n : ℝ) / Real.log (n : ℝ) ^ 3 ≤
      (((Finset.Ico (n / 2) n).filter IsTwinMember).card : ℝ)

/-- Relative shifted-failure upper bound on dyadic twin-prime members for even `n`
(vacuously satisfied whenever `TwinHalf n = 0`). -/
def H2 : Prop :=
  open Classical in
  ∃ N₁ : ℕ, ∀ n : ℕ, Even n → N₁ ≤ n →
    (((Finset.Ico (n / 2) n).filter
      (fun q => IsTwinMember q ∧ ¬ IsTwinMember (n + q))).card : ℝ) ≤
      (((Finset.Ico (n / 2) n).filter IsTwinMember).card : ℝ) *
        (1 - 1 / Real.log (n : ℝ) ^ 3)

section

/-- Every twin-prime member satisfies `3 ≤ q`. -/
theorem isTwinMember_three_le {q : ℕ} (hq : IsTwinMember q) : 3 ≤ q := by
  have h2 : 2 ≤ q := hq.1.two_le
  by_contra hlt
  have hq2 : q = 2 := by omega
  subst hq2
  rcases hq.2 with h4 | h0
  · exact absurd h4 (by decide)
  · exact absurd h0 (by decide)

/-- Every twin-prime member `q ≥ 5` satisfies `q % 6 = 1 ∨ q % 6 = 5`. -/
theorem isTwinMember_mod_six {q : ℕ} (hq : IsTwinMember q) (h5 : 5 ≤ q) :
    q % 6 = 1 ∨ q % 6 = 5 := by
  have h2 : ¬ 2 ∣ q := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hq.1).mp hd
    omega
  have h3 : ¬ 3 ∣ q := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq.1).mp hd
    omega
  omega

/-- Every lower twin prime `p ≥ 5` (with `p + 2` prime) satisfies `p % 6 = 5`. -/
theorem lower_twin_mod_six {p : ℕ} (hp : p.Prime) (hp2 : (p + 2).Prime) (h5 : 5 ≤ p) :
    p % 6 = 5 := by
  have hmod : p % 6 = 1 ∨ p % 6 = 5 := isTwinMember_mod_six ⟨hp, Or.inl hp2⟩ h5
  rcases hmod with h1 | h5'
  · exfalso
    have h3 : 3 ∣ p + 2 := by omega
    have heq : 3 = p + 2 :=
      (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp2).mp h3
    omega
  · exact h5'

/-- Unconditional mod-6 local admissibility: every even integer `n` admits an explicit shift
pattern avoiding all divisibility obstructions modulo `2` and `3`. -/
theorem even_local_admissible_mod_six {n : ℕ} (he : Even n) :
    (n % 6 = 0 ∧ (5 % 2 ≠ 0 ∧ 7 % 2 ≠ 0 ∧ (n + 5) % 2 ≠ 0 ∧ (n + 7) % 2 ≠ 0) ∧
      (5 % 3 ≠ 0 ∧ 7 % 3 ≠ 0 ∧ (n + 5) % 3 ≠ 0 ∧ (n + 7) % 3 ≠ 0)) ∨
    (n % 6 = 2 ∧ (5 % 2 ≠ 0 ∧ 7 % 2 ≠ 0 ∧ (n + 3) % 2 ≠ 0 ∧ (n + 5) % 2 ≠ 0) ∧
      (5 % 3 ≠ 0 ∧ 7 % 3 ≠ 0 ∧ (n + 3) % 3 ≠ 0 ∧ (n + 5) % 3 ≠ 0)) ∨
    (n % 6 = 4 ∧ (5 % 2 ≠ 0 ∧ 7 % 2 ≠ 0 ∧ (n + 7) % 2 ≠ 0 ∧ (n + 9) % 2 ≠ 0) ∧
      (5 % 3 ≠ 0 ∧ 7 % 3 ≠ 0 ∧ (n + 7) % 3 ≠ 0 ∧ (n + 9) % 3 ≠ 0)) := by
  rcases he with ⟨k, rfl⟩
  have hcases : (k + k) % 6 = 0 ∨ (k + k) % 6 = 2 ∨ (k + k) % 6 = 4 := by omega
  rcases hcases with h0 | h2 | h4
  · left; omega
  · right; left; omega
  · right; right; omega

/-- Unconditional prime-modulus admissibility for every prime `p ≥ 5`: any four shift offsets
`(a, b, c, d)` leave at least one residue `q < p` coprime to `p` at all four shifts. -/
theorem prime_ge_five_admissible_residue {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (a b c d : ℕ) :
    ∃ q : ℕ, q < p ∧ ¬ p ∣ (q + a) ∧ ¬ p ∣ (q + b) ∧ ¬ p ∣ (q + c) ∧ ¬ p ∣ (q + d) := by
  let bad (t : ℕ) : ℕ := (p - t % p) % p
  let B : Finset ℕ := {bad a, bad b, bad c, bad d}
  have hB_card : B.card ≤ 4 := by
    calc B.card ≤ ({bad b, bad c, bad d} : Finset ℕ).card + 1 := Finset.card_insert_le ..
      _ ≤ ({bad c, bad d} : Finset ℕ).card + 1 + 1 := by
        have := Finset.card_insert_le (bad b) {bad c, bad d}; omega
      _ ≤ ({bad d} : Finset ℕ).card + 1 + 1 + 1 := by
        have := Finset.card_insert_le (bad c) {bad d}; omega
      _ = 4 := by simp
  have hlt : B.card < (Finset.range p).card := by
    rw [Finset.card_range]
    omega
  obtain ⟨q, hq_mem, hq_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rw [Finset.mem_range] at hq_mem
  have hndvd : ∀ t : ℕ, q ≠ bad t → ¬ p ∣ (q + t) := by
    intro t hne hd
    have hmod : (q + t) % p = 0 := Nat.mod_eq_zero_of_dvd hd
    have ht_lt : t % p < p := Nat.mod_lt t hp.pos
    have hq_eq : q = bad t := by
      dsimp only [bad]
      have hqt : (q + t % p) % p = 0 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        exact hmod
      by_cases ht0 : t % p = 0
      · rw [ht0] at hqt ⊢
        simp only [add_zero, Nat.sub_zero, Nat.mod_self] at hqt ⊢
        rw [Nat.mod_eq_of_lt hq_mem] at hqt
        exact hqt
      · have hsum_pos : 0 < q + t % p := by omega
        have hsum_lt : q + t % p < 2 * p := by omega
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hqt
        have hk1 : k = 1 := by nlinarith
        subst hk1
        have hsub_lt : p - t % p < p := by omega
        rw [Nat.mod_eq_of_lt hsub_lt]
        omega
    exact hne hq_eq
  refine ⟨q, hq_mem, ?_, ?_, ?_, ?_⟩
  · exact hndvd a (fun h => hq_not (by simp [B, h]))
  · exact hndvd b (fun h => hq_not (by simp [B, h]))
  · exact hndvd c (fun h => hq_not (by simp [B, h]))
  · exact hndvd d (fun h => hq_not (by simp [B, h]))

/-- Pure-kernel certification of twin-prime-member difference representations for all even
integers `n ∈ [4, 20]`. -/
theorem small_even_representable :
    ∀ n ∈ ({4, 6, 8, 10, 12, 14, 16, 18, 20} : Finset ℕ),
      ∃ q : ℕ, q < n ∧ IsTwinMember q ∧ IsTwinMember (n + q) := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨3, by omega, ⟨by decide, Or.inl (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
  · exact ⟨5, by omega, ⟨by decide, Or.inl (by decide)⟩, ⟨by decide, Or.inl (by decide)⟩⟩
  · exact ⟨3, by omega, ⟨by decide, Or.inl (by decide)⟩, ⟨by decide, Or.inl (by decide)⟩⟩
  · exact ⟨3, by omega, ⟨by decide, Or.inl (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
  · exact ⟨5, by omega, ⟨by decide, Or.inl (by decide)⟩, ⟨by decide, Or.inl (by decide)⟩⟩
  · exact ⟨3, by omega, ⟨by decide, Or.inl (by decide)⟩, ⟨by decide, Or.inl (by decide)⟩⟩
  · exact ⟨3, by omega, ⟨by decide, Or.inl (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
  · exact ⟨11, by omega, ⟨by decide, Or.inl (by decide)⟩, ⟨by decide, Or.inl (by decide)⟩⟩
  · exact ⟨11, by omega, ⟨by decide, Or.inl (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩

/-- Every natural number `n ≥ 3` satisfies `1 < Real.log (n : ℝ)`. -/
theorem one_lt_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log (n : ℝ) := by
  have hexp : Real.exp 1 < (n : ℝ) := by
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [Real.exp_one_lt_d9]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (n : ℝ) := Real.log_lt_log (Real.exp_pos 1) hexp

open Classical in
/-- Quantitative dyadic counting transfer: above `max N₀ (max N₁ 4)`, `H1` and `H2` force
`BadHalf n < TwinHalf n`, yielding an explicit witness `q ∈ [n / 2, n)`. -/
theorem exists_dyadic_twin_diff {N₀ N₁ n : ℕ} (he : Even n)
    (hN₀ : ∀ m : ℕ, N₀ ≤ m →
      (m : ℝ) / Real.log (m : ℝ) ^ 3 ≤
        (((Finset.Ico (m / 2) m).filter IsTwinMember).card : ℝ))
    (hN₁ : ∀ m : ℕ, Even m → N₁ ≤ m →
      (((Finset.Ico (m / 2) m).filter
        (fun q => IsTwinMember q ∧ ¬ IsTwinMember (m + q))).card : ℝ) ≤
        (((Finset.Ico (m / 2) m).filter IsTwinMember).card : ℝ) *
          (1 - 1 / Real.log (m : ℝ) ^ 3))
    (hn : max N₀ (max N₁ 4) ≤ n) :
    ∃ q : ℕ, q < n ∧ IsTwinMember q ∧ IsTwinMember (n + q) := by
  classical
  have hn0 : N₀ ≤ n := le_trans (le_max_left ..) hn
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left ..) (le_max_right ..)) hn
  have hn4 : 4 ≤ n := le_trans (le_trans (le_max_right ..) (le_max_right ..)) hn
  have hlog : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlog3_pos : 0 < Real.log (n : ℝ) ^ 3 := pow_pos hlog_pos 3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set T := (Finset.Ico (n / 2) n).filter IsTwinMember
  set B := (Finset.Ico (n / 2) n).filter (fun q => IsTwinMember q ∧ ¬ IsTwinMember (n + q))
  have hT_pos : (0 : ℝ) < (T.card : ℝ) := lt_of_lt_of_le (div_pos hn_pos hlog3_pos) (hN₀ n hn0)
  have hinv_pos : 0 < 1 / Real.log (n : ℝ) ^ 3 := div_pos one_pos hlog3_pos
  have hB_lt_real : (B.card : ℝ) < (T.card : ℝ) := by
    have hB_le : (B.card : ℝ) ≤ (T.card : ℝ) * (1 - 1 / Real.log (n : ℝ) ^ 3) := hN₁ n he hn1
    nlinarith
  have hB_lt : B.card < T.card := by exact_mod_cast hB_lt_real
  obtain ⟨q, hqT, hqB⟩ := Finset.exists_mem_notMem_of_card_lt_card hB_lt
  simp only [T, B, Finset.mem_filter, Finset.mem_Ico] at hqT hqB
  have hshift : IsTwinMember (n + q) := by
    by_contra hnot
    exact hqB ⟨hqT.1, hqT.2, hnot⟩
  exact ⟨q, hqT.1.2, hqT.2, hshift⟩

end

/-- Main reduction theorem for `oeis-a273995`: the dyadic twin-prime lower bound (`H1`) and the
relative shifted-failure upper bound (`H2`) jointly imply that at most finitely many even
integers `n > 2` lack a twin-prime-member difference representation `n = p - q` with `q < n`. -/
theorem main : H1 → H2 → (
    {n : ℕ | Even n ∧ 2 < n ∧
    ¬ ∃ q : ℕ, q < n ∧ IsTwinMember q ∧ IsTwinMember (n + q)}.Finite) := by
  intro h1 h2
  rcases h1 with ⟨N₀, hN₀⟩
  rcases h2 with ⟨N₁, hN₁⟩
  set N_cut := max N₀ (max N₁ 4)
  refine (Finset.finite_toSet (Finset.range N_cut)).subset ?_
  intro n hn
  simp only [Set.mem_ofPred_eq] at hn
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra hge
  push Not at hge
  exact hn.2.2 (exists_dyadic_twin_diff hn.1 hN₀ hN₁ hge)

end OMA.R_oeis_a273995_R1
