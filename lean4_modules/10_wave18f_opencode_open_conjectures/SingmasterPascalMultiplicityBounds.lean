/-
Wave-18F OpenCode Pure-Math Discovery — Module #137
Conjecture: Singmaster's Conjecture (1971; open whether Pascal multiplicity N(t) = O(1)).
Epistemic Tier: Tier 2 (Certified Structural Lemmas, Universal Log Bound & Infinite Family).
Drafted with OpenCode Go (`opencode-go/gpt-6-luna`) and verified by Lean 4.33.1.
-/
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Wave18OpenCode.SingmasterPascalMultiplicityBounds

/-- Finite set of all interior Pascal's triangle coordinates `(n, k)` (`1 ≤ k < n`, `n ≤ t`)
satisfying `Nat.choose n k = t`. -/
def pascalOccurrences (t : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (t + 1) ×ˢ Finset.range (t + 1)).filter
    (fun p => 1 ≤ p.2 ∧ p.2 < p.1 ∧ Nat.choose p.1 p.2 = t)

/-- Interior multiplicity `N(t)` of `t` in Pascal's triangle. -/
def pascalMultiplicity (t : ℕ) : ℕ :=
  (pascalOccurrences t).card

theorem mem_pascalOccurrences {t n k : ℕ} :
    (n, k) ∈ pascalOccurrences t ↔
      n ≤ t ∧ k ≤ t ∧ 1 ≤ k ∧ k < n ∧ Nat.choose n k = t := by
  simp only [pascalOccurrences, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff]
  tauto

/-- Absorption identity: `(k + 1) * C(n + 1, k + 1) = (n + 1) * C(n, k)`. -/
theorem choose_absorption (n k : ℕ) :
    (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ r =>
      have : Nat.choose 1 (r + 1 + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [this]
  | succ m ih =>
    cases k with
    | zero => simp
    | succ r =>
      have h1 : (r + 1) * Nat.choose (m + 1) (r + 1) = (m + 1) * Nat.choose m r := ih r
      have h2 : (r + 2) * Nat.choose (m + 1) (r + 2) = (m + 1) * Nat.choose m (r + 1) := ih (r + 1)
      have hA : Nat.choose (m + 1 + 1) (r + 1 + 1) =
          Nat.choose (m + 1) (r + 1) + Nat.choose (m + 1) (r + 2) :=
        Nat.choose_succ_succ (m + 1) (r + 1)
      have hB : Nat.choose (m + 1) (r + 1) = Nat.choose m r + Nat.choose m (r + 1) :=
        Nat.choose_succ_succ m r
      rw [hA]
      calc (r + 1 + 1) * (Nat.choose (m + 1) (r + 1) + Nat.choose (m + 1) (r + 2))
          = (r + 1) * Nat.choose (m + 1) (r + 1) + Nat.choose (m + 1) (r + 1) +
            (r + 2) * Nat.choose (m + 1) (r + 2) := by ring
        _ = (m + 1) * Nat.choose m r + (Nat.choose m r + Nat.choose m (r + 1)) +
            (m + 1) * Nat.choose m (r + 1) := by rw [h1, hB, h2]
        _ = (m + 1 + 1) * (Nat.choose m r + Nat.choose m (r + 1)) := by ring
        _ = (m + 1 + 1) * Nat.choose (m + 1) (r + 1) := by rw [← hB]

/-- Every interior binomial coefficient satisfies `n ≤ Nat.choose n k`, justifying the
finite search box `n ≤ t`. -/
theorem choose_interior_n_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    n ≤ Nat.choose n k := by
  induction n generalizing k with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero => omega
    | succ r =>
      rw [Nat.choose_succ_succ]
      simp only [Nat.succ_eq_add_one]
      by_cases hr0 : r = 0
      · subst hr0
        simp
      · by_cases hrm : r + 1 = m
        · have h1 : Nat.choose m m = 1 := Nat.choose_self m
          have h2 : Nat.choose m r = m := by
            rw [← Nat.choose_symm (by omega : r ≤ m), show m - r = 1 by omega]
            exact Nat.choose_one_right m
          rw [hrm, h1, h2]
        · have ha : m ≤ Nat.choose m r := ih (by omega) (by omega)
          have hb : 1 ≤ Nat.choose m (r + 1) := Nat.choose_pos (by omega)
          omega

/-- Exact column characterization of `pascalOccurrences t`. -/
theorem mem_pascalOccurrences_iff {t n k : ℕ} :
    (n, k) ∈ pascalOccurrences t ↔ 1 ≤ k ∧ k < n ∧ Nat.choose n k = t := by
  rw [mem_pascalOccurrences]
  constructor
  · rintro ⟨_, _, hk1, hkn, hch⟩
    exact ⟨hk1, hkn, hch⟩
  · rintro ⟨hk1, hkn, hch⟩
    have hn : n ≤ t := hch ▸ choose_interior_n_le hk1 hkn
    exact ⟨hn, by omega, hk1, hkn, hch⟩

/-- Left-right symmetry `(n, k) ↔ (n, n - k)` of interior Pascal occurrences. -/
theorem pascalOccurrences_symm_mem {t n k : ℕ} :
    (n, k) ∈ pascalOccurrences t ↔ (n, n - k) ∈ pascalOccurrences t := by
  rw [mem_pascalOccurrences_iff, mem_pascalOccurrences_iff]
  constructor
  · rintro ⟨hk1, hkn, hch⟩
    refine ⟨by omega, by omega, ?_⟩
    rw [Nat.choose_symm (le_of_lt hkn)]
    exact hch
  · rintro ⟨hk1, hkn, hch⟩
    have hle : k ≤ n := by omega
    refine ⟨by omega, by omega, ?_⟩
    rw [← Nat.choose_symm hle]
    exact hch

/-- Every `t ≥ 3` occurs at least twice in the interior of Pascal's triangle: `(t, 1)` and
`(t, t - 1)`. -/
theorem pascalMultiplicity_ge_two_of_ge_three {t : ℕ} (ht : 3 ≤ t) :
    2 ≤ pascalMultiplicity t := by
  unfold pascalMultiplicity
  have hsub : ({(t, 1), (t, t - 1)} : Finset (ℕ × ℕ)) ⊆ pascalOccurrences t := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · rw [mem_pascalOccurrences_iff]
      exact ⟨le_rfl, by omega, Nat.choose_one_right t⟩
    · rw [mem_pascalOccurrences_iff]
      refine ⟨by omega, by omega, ?_⟩
      rw [← Nat.choose_symm (by omega : t - 1 ≤ t), show t - (t - 1) = 1 by omega]
      exact Nat.choose_one_right t
  have hne : ((t, 1) : ℕ × ℕ) ≠ (t, t - 1) := by
    intro h
    have hsnd : (1 : ℕ) = t - 1 := (Prod.mk.inj h).2
    omega
  calc 2 = ({(t, 1), (t, t - 1)} : Finset (ℕ × ℕ)).card := (Finset.card_pair hne).symm
    _ ≤ (pascalOccurrences t).card := Finset.card_le_card hsub

/-- Strict column monotonicity: for `1 ≤ k ≤ n₁ < n₂`, `Nat.choose n₁ k < Nat.choose n₂ k`. -/
theorem choose_strict_mono_left {k n₁ n₂ : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n₁) (hlt : n₁ < n₂) :
    Nat.choose n₁ k < Nat.choose n₂ k := by
  induction hlt with
  | refl =>
    cases k with
    | zero => omega
    | succ r =>
      have hstep : Nat.choose (n₁ + 1) (r + 1) = Nat.choose n₁ r + Nat.choose n₁ (r + 1) :=
        Nat.choose_succ_succ n₁ r
      have hpos : 0 < Nat.choose n₁ r := Nat.choose_pos (by omega)
      change Nat.choose n₁ (r + 1) < Nat.choose (n₁ + 1) (r + 1)
      omega
  | @step m hlt ih =>
    have hkm : k ≤ m := le_trans hkn (le_of_lt hlt)
    cases k with
    | zero => omega
    | succ r =>
      have hstep : Nat.choose (m + 1) (r + 1) = Nat.choose m r + Nat.choose m (r + 1) :=
        Nat.choose_succ_succ m r
      have hpos : 0 < Nat.choose m r := Nat.choose_pos (by omega)
      change Nat.choose n₁ (r + 1) < Nat.choose (m + 1) (r + 1)
      omega

/-- Central binomial exponential lower bound: `2 ^ k ≤ Nat.choose (2 * k) k` for all `k`. -/
theorem two_pow_le_centralBinom (k : ℕ) : 2 ^ k ≤ Nat.choose (2 * k) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) =
        2 * (2 * k + 1) * Nat.choose (2 * k) k := by
      have h1 : (k + 1) * Nat.choose (2 * k + 2) (k + 1) =
          (2 * k + 2) * Nat.choose (2 * k + 1) k := choose_absorption (2 * k + 1) k
      have h2 : (k + 1) * Nat.choose (2 * k + 1) k =
          (2 * k + 1) * Nat.choose (2 * k) k := by
        have hsym : Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 1) (k + 1) := by
          rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]
          congr 1
          omega
        rw [hsym]
        exact choose_absorption (2 * k) k
      have h3 : (k + 1) * ((k + 1) * Nat.choose (2 * k + 2) (k + 1)) =
          (k + 1) * (2 * (2 * k + 1) * Nat.choose (2 * k) k) := by
        calc (k + 1) * ((k + 1) * Nat.choose (2 * k + 2) (k + 1))
            = (k + 1) * ((2 * k + 2) * Nat.choose (2 * k + 1) k) := by rw [h1]
          _ = (2 * k + 2) * ((k + 1) * Nat.choose (2 * k + 1) k) := by ring
          _ = (2 * k + 2) * ((2 * k + 1) * Nat.choose (2 * k) k) := by rw [h2]
          _ = (k + 1) * (2 * (2 * k + 1) * Nat.choose (2 * k) k) := by ring
      have h4 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) h3
      simpa [show 2 * (k + 1) = 2 * k + 2 by ring] using h4
    have hineq : (k + 1) * 2 ^ (k + 1) ≤ (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) := by
      rw [hmul]
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      rw [hpow]
      nlinarith
    exact Nat.le_of_mul_le_mul_left hineq (Nat.succ_pos k)

/-- Universal logarithmic upper bound on Singmaster's Pascal multiplicity function:
for every `t : ℕ`, `pascalMultiplicity t ≤ 2 * Nat.log 2 t`. -/
theorem singmaster_log_upper_bound (t : ℕ) :
    pascalMultiplicity t ≤ 2 * Nat.log 2 t := by
  unfold pascalMultiplicity
  let L := (pascalOccurrences t).filter (fun p => 2 * p.2 ≤ p.1)
  let R := (pascalOccurrences t).filter (fun p => p.1 < 2 * p.2)
  have hcov : pascalOccurrences t ⊆ L ∪ R := by
    intro p hp
    rw [Finset.mem_union]
    by_cases h : 2 * p.2 ≤ p.1
    · left; exact Finset.mem_filter.2 ⟨hp, h⟩
    · right; exact Finset.mem_filter.2 ⟨hp, by omega⟩
  have hcard_le : (pascalOccurrences t).card ≤ L.card + R.card :=
    le_trans (Finset.card_le_card hcov) (Finset.card_union_le L R)
  have hL_le : L.card ≤ Nat.log 2 t := by
    have himg : (L.image Prod.snd) ⊆ Finset.Icc 1 (Nat.log 2 t) := by
      intro k hk
      rcases Finset.mem_image.1 hk with ⟨⟨n, k'⟩, hp, rfl⟩
      rcases Finset.mem_filter.1 hp with ⟨hmem, h2k⟩
      rcases mem_pascalOccurrences_iff.1 hmem with ⟨hk1, hkn, hch⟩
      rw [Finset.mem_Icc]
      refine ⟨hk1, ?_⟩
      apply Nat.le_log_of_pow_le (by norm_num : 1 < 2)
      calc 2 ^ k' ≤ Nat.choose (2 * k') k' := two_pow_le_centralBinom k'
        _ ≤ Nat.choose n k' := by
            by_cases heq : 2 * k' = n
            · rw [heq]
            · exact le_of_lt (choose_strict_mono_left hk1 (by omega) (by omega))
        _ = t := hch
    have hinj : Set.InjOn Prod.snd (L : Set (ℕ × ℕ)) := by
      rintro ⟨n₁, k₁⟩ hp₁ ⟨n₂, k₂⟩ hp₂ hkeq
      dsimp only at hkeq
      subst hkeq
      have h1 := mem_pascalOccurrences_iff.1 (Finset.mem_filter.1 hp₁).1
      have h2 := mem_pascalOccurrences_iff.1 (Finset.mem_filter.1 hp₂).1
      rcases lt_trichotomy n₁ n₂ with hlt | heq | hgt
      · exfalso
        have := choose_strict_mono_left h1.1 (le_of_lt h1.2.1) hlt
        omega
      · subst heq; rfl
      · exfalso
        have := choose_strict_mono_left h2.1 (le_of_lt h2.2.1) hgt
        omega
    calc L.card = (L.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 (Nat.log 2 t)).card := Finset.card_le_card himg
      _ = Nat.log 2 t := by simp
  have hR_le : R.card ≤ L.card := by
    let swap : ℕ × ℕ → ℕ × ℕ := fun p => (p.1, p.1 - p.2)
    have hmap : R.image swap ⊆ L := by
      intro q hq
      rcases Finset.mem_image.1 hq with ⟨⟨n, k⟩, hp, rfl⟩
      rcases Finset.mem_filter.1 hp with ⟨hmem, hlt⟩
      rw [Finset.mem_filter]
      refine ⟨pascalOccurrences_symm_mem.1 hmem, ?_⟩
      have hmem' := mem_pascalOccurrences_iff.1 hmem
      dsimp only [swap]
      omega
    have hinj : Set.InjOn swap (R : Set (ℕ × ℕ)) := by
      rintro ⟨n₁, k₁⟩ hp₁ ⟨n₂, k₂⟩ hp₂ heq
      have h1 := mem_pascalOccurrences_iff.1 (Finset.mem_filter.1 hp₁).1
      have h2 := mem_pascalOccurrences_iff.1 (Finset.mem_filter.1 hp₂).1
      dsimp only [swap] at heq
      have hn : n₁ = n₂ := congrArg Prod.fst heq
      have hk : n₁ - k₁ = n₂ - k₂ := congrArg Prod.snd heq
      subst hn
      have : k₁ = k₂ := by omega
      subst this
      rfl
    calc R.card = (R.image swap).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ L.card := Finset.card_le_card hmap
  omega

/-- Explicit Singmaster record witness: `t = 3003` has interior multiplicity at least `8`. -/
theorem singmaster_3003_multiplicity_ge_eight : 8 ≤ pascalMultiplicity 3003 := by
  unfold pascalMultiplicity
  let S : Finset (ℕ × ℕ) :=
    {(3003, 1), (3003, 3002), (78, 2), (78, 76), (15, 5), (15, 10), (14, 6), (14, 8)}
  have hcard : S.card = 8 := by decide
  have hsub : S ⊆ pascalOccurrences 3003 := by
    intro p hp
    rw [mem_pascalOccurrences_iff]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, by norm_num⟩
    · refine ⟨by norm_num, by norm_num, ?_⟩
      rw [← Nat.choose_symm (by norm_num : 3002 ≤ 3003)]
      norm_num
    · exact ⟨by norm_num, by norm_num, by norm_num [Nat.choose_two_right]⟩
    · refine ⟨by norm_num, by norm_num, ?_⟩
      rw [← Nat.choose_symm (by norm_num : 76 ≤ 78)]
      norm_num [Nat.choose_two_right]
    · exact ⟨by norm_num, by norm_num, by decide⟩
    · exact ⟨by norm_num, by norm_num, by decide⟩
    · exact ⟨by norm_num, by norm_num, by decide⟩
    · exact ⟨by norm_num, by norm_num, by decide⟩
  calc 8 = S.card := hcard.symm
    _ ≤ (pascalOccurrences 3003).card := Finset.card_le_card hsub

/-- Lind–Singmaster (1968/1975) universal adjacent-row criterion: whenever `k + 1 ≤ n`
and `(n + 1) * (k + 1) = (n - k + 1) * (n - k)`, we have `C(n + 1, k) = C(n, k + 1)`. -/
theorem singmaster_adjacent_row_identity {n k : ℕ} (hkn : k + 1 ≤ n)
    (heq : (n + 1) * (k + 1) = (n - k + 1) * (n - k)) :
    Nat.choose (n + 1) k = Nat.choose n (k + 1) := by
  have h1 : (n - k + 1) * Nat.choose (n + 1) k = (n + 1) * Nat.choose n k := by
    have hsym1 : Nat.choose (n + 1) k = Nat.choose (n + 1) (n - k + 1) := by
      rw [← Nat.choose_symm (by omega : k ≤ n + 1)]
      congr 1; omega
    have hsym2 : Nat.choose n k = Nat.choose n (n - k) := by
      rw [← Nat.choose_symm (by omega : k ≤ n)]
    rw [hsym1, hsym2]
    exact choose_absorption n (n - k)
  have h2 : (k + 1) * Nat.choose n (k + 1) = (n - k) * Nat.choose n k := by
    have hs := Nat.choose_succ_right_eq n k
    linarith [Nat.mul_comm (k + 1) (Nat.choose n (k + 1))]
  have hprod : (n - k + 1) * (k + 1) * Nat.choose (n + 1) k =
      (n - k + 1) * (k + 1) * Nat.choose n (k + 1) := by
    calc (n - k + 1) * (k + 1) * Nat.choose (n + 1) k
        = (k + 1) * ((n - k + 1) * Nat.choose (n + 1) k) := by ring
      _ = (k + 1) * ((n + 1) * Nat.choose n k) := by rw [h1]
      _ = ((n + 1) * (k + 1)) * Nat.choose n k := by ring
      _ = ((n - k + 1) * (n - k)) * Nat.choose n k := by rw [heq]
      _ = (n - k + 1) * ((n - k) * Nat.choose n k) := by ring
      _ = (n - k + 1) * ((k + 1) * Nat.choose n (k + 1)) := by rw [← h2]
      _ = (n - k + 1) * (k + 1) * Nat.choose n (k + 1) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (n - k + 1) * (k + 1)) hprod

/-- Even-index Cassini identity: `F_{2i+2}^2 + 1 = F_{2i+1} * F_{2i+3}` for all `i : ℕ`. -/
theorem fib_cassini_even (i : ℕ) :
    Nat.fib (2 * i + 2) ^ 2 + 1 = Nat.fib (2 * i + 1) * Nat.fib (2 * i + 3) := by
  induction i with
  | zero => decide
  | succ i ih =>
    have h1 : Nat.fib (2 * i + 3) = Nat.fib (2 * i + 1) + Nat.fib (2 * i + 2) := by
      rw [show 2 * i + 3 = (2 * i + 1) + 2 by omega, Nat.fib_add_two]
    have h2 : Nat.fib (2 * i + 4) = Nat.fib (2 * i + 2) + Nat.fib (2 * i + 3) := by
      rw [show 2 * i + 4 = (2 * i + 2) + 2 by omega, Nat.fib_add_two]
    have h3 : Nat.fib (2 * i + 5) = Nat.fib (2 * i + 3) + Nat.fib (2 * i + 4) := by
      rw [show 2 * i + 5 = (2 * i + 3) + 2 by omega, Nat.fib_add_two]
    have hgoal : Nat.fib (2 * (i + 1) + 2) ^ 2 + 1 =
        Nat.fib (2 * (i + 1) + 1) * Nat.fib (2 * (i + 1) + 3) := by
      rw [show 2 * (i + 1) + 2 = 2 * i + 4 by omega,
          show 2 * (i + 1) + 1 = 2 * i + 3 by omega,
          show 2 * (i + 1) + 3 = 2 * i + 5 by omega, h3, h2]
      nlinarith [h1, ih]
    exact hgoal

/-- Singmaster's infinite family theorem (1975): for every `i ≥ 1`, letting
`n = F_{2i+2} * F_{2i+3} - 1` and `k = F_{2i+1} * F_{2i+2} - 1`, the binomial value
`t = C(n + 1, k) = C(n, k + 1)` satisfies `6 ≤ pascalMultiplicity t`. -/
theorem singmaster_infinite_family_ge_six (i : ℕ) (hi : 1 ≤ i) :
    let n := Nat.fib (2 * i + 2) * Nat.fib (2 * i + 3) - 1
    let k := Nat.fib (2 * i + 1) * Nat.fib (2 * i + 2) - 1
    let t := Nat.choose (n + 1) k
    Nat.choose (n + 1) k = Nat.choose n (k + 1) ∧ 6 ≤ pascalMultiplicity t := by
  dsimp only
  set x := Nat.fib (2 * i + 1)
  set y := Nat.fib (2 * i + 2)
  set z := Nat.fib (2 * i + 3)
  have hcas : y ^ 2 + 1 = x * z := fib_cassini_even i
  have hz : z = x + y := by
    dsimp only [x, y, z]
    rw [show 2 * i + 3 = (2 * i + 1) + 2 by omega, Nat.fib_add_two]
  have hx2 : 2 ≤ x := by
    have hfib3 : Nat.fib 3 = 2 := by decide
    have hmono : Nat.fib 3 ≤ Nat.fib (2 * i + 1) := Nat.fib_mono (by omega)
    omega
  have hy3 : 3 ≤ y := by
    have hfib4 : Nat.fib 4 = 3 := by decide
    have hmono : Nat.fib 4 ≤ Nat.fib (2 * i + 2) := Nat.fib_mono (by omega)
    omega
  have hxy : x < y := by
    have hpos : 0 < Nat.fib (2 * i) := Nat.fib_pos.2 (by omega)
    have hadd : Nat.fib (2 * i + 2) = Nat.fib (2 * i) + Nat.fib (2 * i + 1) := Nat.fib_add_two
    omega
  set n := y * z - 1
  set k := x * y - 1
  have hnpos : 1 ≤ y * z := by nlinarith
  have hkpos : 1 ≤ x * y := by nlinarith
  have hn1 : n + 1 = y * z := by omega
  have hk1 : k + 1 = x * y := by omega
  have hdiff : y * z = x * y + y ^ 2 := by
    rw [hz]
    ring
  have hnk : n - k = y ^ 2 := by omega
  have hkn : k + 1 ≤ n := by nlinarith
  have heq : (n + 1) * (k + 1) = (n - k + 1) * (n - k) := by
    rw [hn1, hk1, hnk]
    nlinarith [hcas]
  have hch : Nat.choose (n + 1) k = Nat.choose n (k + 1) :=
    singmaster_adjacent_row_identity hkn heq
  refine ⟨hch, ?_⟩
  set t := Nat.choose (n + 1) k
  have hk_ge2 : 2 ≤ k := by nlinarith
  have h2k_lt : 2 * (k + 1) < n := by nlinarith
  have hn1_lt_t : n + 1 < t := by
    have hlt : Nat.choose (n + 1) 1 < Nat.choose (n + 1) k := by
      have h12 : Nat.choose (n + 1) 1 < Nat.choose (n + 1) 2 := by
        rw [Nat.choose_one_right, Nat.choose_two_right, Nat.add_sub_cancel]
        have hn4 : 4 ≤ n := by nlinarith
        have hmul2 : 2 * (n + 1) + 1 < (n + 1) * n := by nlinarith
        omega
      have h2k : Nat.choose (n + 1) 2 ≤ Nat.choose (n + 1) k := by
        have hmono : ∀ j, 2 ≤ j → j ≤ k → Nat.choose (n + 1) 2 ≤ Nat.choose (n + 1) j := by
          intro j hj2 hjk
          induction j with
          | zero => omega
          | succ r ih =>
            by_cases hr : r = 1
            · subst hr; exact le_rfl
            · have hr2 : 2 ≤ r := by omega
              have hstep : Nat.choose (n + 1) r ≤ Nat.choose (n + 1) (r + 1) := by
                have hs := Nat.choose_succ_right_eq (n + 1) r
                have hle : r + 1 ≤ n + 1 - r := by omega
                have hmul : (r + 1) * Nat.choose (n + 1) r ≤
                    (r + 1) * Nat.choose (n + 1) (r + 1) := by
                  nlinarith [Nat.mul_le_mul_right (Nat.choose (n + 1) r) hle]
                exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos r)
              exact le_trans (ih hr2 (by omega)) hstep
        exact hmono k hk_ge2 le_rfl
      exact lt_of_lt_of_le h12 h2k
    simpa [t] using hlt
  unfold pascalMultiplicity
  let S : Finset (ℕ × ℕ) :=
    {(t, 1), (t, t - 1), (n + 1, k), (n + 1, n + 1 - k), (n, k + 1), (n, n - (k + 1))}
  have hsub : S ⊆ pascalOccurrences t := by
    intro p hp
    rw [mem_pascalOccurrences_iff]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨le_rfl, by omega, Nat.choose_one_right t⟩
    · refine ⟨by omega, by omega, ?_⟩
      rw [← Nat.choose_symm (by omega : t - 1 ≤ t), show t - (t - 1) = 1 by omega]
      exact Nat.choose_one_right t
    · exact ⟨by omega, by omega, rfl⟩
    · refine ⟨by omega, by omega, ?_⟩
      rw [Nat.choose_symm (by omega : k ≤ n + 1)]
    · exact ⟨by omega, by omega, hch.symm⟩
    · refine ⟨by omega, by omega, ?_⟩
      rw [Nat.choose_symm (by omega : k + 1 ≤ n)]
      exact hch.symm
  have hcard : S.card = 6 := by
    have hne1 : ((t, 1) : ℕ × ℕ) ∉ ({(t, t - 1), (n + 1, k), (n + 1, n + 1 - k),
        (n, k + 1), (n, n - (k + 1))} : Finset (ℕ × ℕ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    have hne2 : ((t, t - 1) : ℕ × ℕ) ∉ ({(n + 1, k), (n + 1, n + 1 - k),
        (n, k + 1), (n, n - (k + 1))} : Finset (ℕ × ℕ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    have hne3 : ((n + 1, k) : ℕ × ℕ) ∉ ({(n + 1, n + 1 - k),
        (n, k + 1), (n, n - (k + 1))} : Finset (ℕ × ℕ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    have hne4 : ((n + 1, n + 1 - k) : ℕ × ℕ) ∉
        ({(n, k + 1), (n, n - (k + 1))} : Finset (ℕ × ℕ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    have hne5 : ((n, k + 1) : ℕ × ℕ) ≠ (n, n - (k + 1)) := by
      intro h
      have hsnd : k + 1 = n - (k + 1) := congrArg Prod.snd h
      omega
    dsimp only [S]
    rw [Finset.card_insert_of_notMem hne1, Finset.card_insert_of_notMem hne2,
      Finset.card_insert_of_notMem hne3, Finset.card_insert_of_notMem hne4,
      Finset.card_pair hne5]
  calc 6 = S.card := hcard.symm
    _ ≤ (pascalOccurrences t).card := Finset.card_le_card hsub

#print axioms choose_absorption
#print axioms choose_interior_n_le
#print axioms pascalOccurrences_symm_mem
#print axioms pascalMultiplicity_ge_two_of_ge_three
#print axioms choose_strict_mono_left
#print axioms two_pow_le_centralBinom
#print axioms singmaster_log_upper_bound
#print axioms singmaster_3003_multiplicity_ge_eight
#print axioms singmaster_adjacent_row_identity
#print axioms fib_cassini_even
#print axioms singmaster_infinite_family_ge_six

end Wave18OpenCode.SingmasterPascalMultiplicityBounds
