/-
Wave-18F OpenCode Pure-Math Discovery — Module #138
Conjecture: Erdős–Moser Conjecture (1953; open Diophantine equation ∑_{j=1}^{m-1} j^k = m^k).
Epistemic Tier: Tier 2 (Certified Structural Lemmas & Universal Diophantine Obstructions).
Drafted with OpenCode Go (`opencode-go/claude-haiku-5-5`) and verified by Lean 4.33.1.
-/
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Wave18OpenCode.ErdosMoserDiophantineObstructions

/-- `(m, k)` is a solution of the Erdős–Moser Diophantine equation
`1^k + 2^k + ... + (m - 1)^k = m^k` with `m ≥ 1, k ≥ 1`. -/
def IsErdosMoser (m k : ℕ) : Prop :=
  1 ≤ m ∧ 1 ≤ k ∧ (∑ j ∈ Finset.Ico 1 m, j ^ k) = m ^ k

theorem isErdosMoser_def {m k : ℕ} :
    IsErdosMoser m k ↔ 1 ≤ m ∧ 1 ≤ k ∧ (∑ j ∈ Finset.Ico 1 m, j ^ k) = m ^ k :=
  Iff.rfl

theorem sum_linear_formula (n : ℕ) :
    2 * ∑ j ∈ Finset.Ico 1 (n + 1), j = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1), mul_add, ih]
    ring

theorem sum_sq_formula (n : ℕ) :
    6 * ∑ j ∈ Finset.Ico 1 (n + 1), j ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1), mul_add, ih]
    ring

theorem cube_sum_formula (n : ℕ) :
    4 * ∑ j ∈ Finset.Ico 1 (n + 1), j ^ 3 = (n * (n + 1)) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1), mul_add, ih]
    ring

theorem fourth_pow_sum_formula (n : ℕ) :
    30 * ∑ j ∈ Finset.Ico 1 (n + 1), j ^ 4 =
      n * (n + 1) * (2 * n + 1) * (3 * n ^ 2 + 3 * n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1), mul_add, ih]
    cases n with
    | zero => norm_num
    | succ m =>
      zify [show 1 ≤ 3 * (m + 1) ^ 2 + 3 * (m + 1) by nlinarith,
            show 1 ≤ 3 * (m + 1 + 1) ^ 2 + 3 * (m + 1 + 1) by nlinarith]
      ring

theorem one_add_two_pow_lt (n : ℕ) : 1 + 2 ^ (n + 2) < 3 ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h2 : (2 : ℕ) ^ (n + 1 + 2) = 2 ^ (n + 2) * 2 := by ring
    have h3 : (3 : ℕ) ^ (n + 1 + 2) = 3 ^ (n + 2) * 3 := by ring
    rw [h2, h3]
    omega

theorem pow_succ_sub_le (k n : ℕ) :
    (n + 1) ^ (k + 1) ≤ n ^ (k + 1) + (k + 1) * (n + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := Nat.mul_le_mul (le_refl (n + 1)) ih
    have hD : n ^ (k + 1) ≤ (n + 1) ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
    have hE : (n + 1) * (n + 1) ^ k = (n + 1) ^ (k + 1) := by ring
    have hF : (k + 1) * ((n + 1) * (n + 1) ^ k) = (k + 1) * (n + 1) ^ (k + 1) := by
      rw [hE]
    have hA : (n + 1) ^ (k + 1 + 1) = (n + 1) * (n + 1) ^ (k + 1) := by ring
    have hB : n ^ (k + 1 + 1) = n * n ^ (k + 1) := by ring
    rw [hA, hB]
    nlinarith [h1, hD, hE, hF]

theorem sum_pow_lower (k n : ℕ) :
    n ^ (k + 1) ≤ (k + 1) * ∑ j ∈ Finset.Ico 1 (n + 1), j ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1)]
    have := pow_succ_sub_le k n
    linarith

/-- The unique known Erdős–Moser solution: `1^1 + 2^1 = 3^1`. -/
theorem erdos_moser_witness_3_1 : IsErdosMoser 3 1 := by
  refine isErdosMoser_def.2 ⟨by norm_num, by norm_num, ?_⟩
  rw [show Finset.Ico 1 3 = ({1, 2} : Finset ℕ) by decide,
    Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)]
  norm_num

/-- Exact uniqueness for `k = 1`: `m = 3` is the sole solution. -/
theorem erdos_moser_k1_unique (m : ℕ) : IsErdosMoser m 1 ↔ m = 3 := by
  constructor
  · intro h
    obtain ⟨h1, _, h3⟩ := isErdosMoser_def.1 h
    simp only [pow_one] at h3
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have h4 := sum_linear_formula n
    rw [h3] at h4
    have key : (n + 1) * n = (n + 1) * 2 := by nlinarith [h4]
    have hn2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < n + 1) key
    omega
  · rintro rfl
    exact erdos_moser_witness_3_1

/-- No Erdős–Moser solution exists for `k = 2`. -/
theorem erdos_moser_no_k2 : ¬ ∃ m, IsErdosMoser m 2 := by
  rintro ⟨m, hm⟩
  obtain ⟨h1, _, h3⟩ := isErdosMoser_def.1 hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h6 := sum_sq_formula n
  rw [h3] at h6
  have key : (n + 1) * (6 * (n + 1)) = (n + 1) * (n * (2 * n + 1)) := by nlinarith [h6]
  have key2 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) key
  by_cases hn : n < 4
  · interval_cases n <;> omega
  · nlinarith [key2]

/-- No Erdős–Moser solution exists for `k = 3`. -/
theorem erdos_moser_no_k3 : ¬ ∃ m, IsErdosMoser m 3 := by
  rintro ⟨m, hm⟩
  obtain ⟨h1, _, h3⟩ := isErdosMoser_def.1 hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h4 := cube_sum_formula n
  rw [h3] at h4
  have key : (n + 1) ^ 2 * (4 * (n + 1)) = (n + 1) ^ 2 * (n * n) := by nlinarith [h4]
  have key2 := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (n + 1) ^ 2) key
  by_cases hn : n < 5
  · interval_cases n <;> omega
  · nlinarith [key2]

/-- No Erdős–Moser solution exists for `k = 4`. -/
theorem erdos_moser_no_k4 : ¬ ∃ m, IsErdosMoser m 4 := by
  rintro ⟨m, hm⟩
  obtain ⟨h1, _, h3⟩ := isErdosMoser_def.1 hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h30 := fourth_pow_sum_formula n
  rw [h3] at h30
  have key : (n + 1) * (30 * (n + 1) ^ 3) =
      (n + 1) * (n * (2 * n + 1) * (3 * n ^ 2 + 3 * n - 1)) := by
    nlinarith [h30]
  have key2 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) key
  by_cases hn : n < 7
  · interval_cases n <;> omega
  · have hsub : 1 ≤ 3 * n ^ 2 + 3 * n := by nlinarith
    have keyZ : (30 : ℤ) * ((n : ℤ) + 1) ^ 3 =
        (n : ℤ) * (2 * (n : ℤ) + 1) * (3 * (n : ℤ) ^ 2 + 3 * (n : ℤ) - 1) := by
      zify [hsub] at key2
      exact key2
    have hnZ : (7 : ℤ) ≤ (n : ℤ) := by exact_mod_cast (by omega : 7 ≤ n)
    set t : ℤ := (n : ℤ) - 7 with ht_def
    have ht : 0 ≤ t := by linarith
    have hdiff : (n : ℤ) * (2 * (n : ℤ) + 1) * (3 * (n : ℤ) ^ 2 + 3 * (n : ℤ) - 1) -
        30 * ((n : ℤ) + 1) ^ 3 =
        6 * t ^ 4 + 147 * t ^ 3 + 1234 * t ^ 2 + 3808 * t + 2175 := by
      have hn_eq : (n : ℤ) = t + 7 := by linarith
      rw [hn_eq]
      ring
    have hpos : (0 : ℤ) < 6 * t ^ 4 + 147 * t ^ 3 + 1234 * t ^ 2 + 3808 * t + 2175 := by
      positivity
    linarith

/-- Every solution with `k ≥ 2` satisfies `m ≥ 4`. -/
theorem erdos_moser_m_ge_four_of_k_ge_two {m k : ℕ} (h : IsErdosMoser m k) (hk : 2 ≤ k) :
    4 ≤ m := by
  by_contra hlt
  have hlt' : m < 4 := by omega
  obtain ⟨h1, _, h3⟩ := isErdosMoser_def.1 h
  interval_cases m
  · simp at h3
  · rw [show Finset.Ico 1 2 = ({1} : Finset ℕ) by decide, Finset.sum_singleton, one_pow] at h3
    have h4 : 4 ≤ 2 ^ k := by
      calc (4 : ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  · rw [show Finset.Ico 1 3 = ({1, 2} : Finset ℕ) by decide,
      Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2), one_pow] at h3
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
    have := one_add_two_pow_lt n
    omega

/-- Universal integral/telescoping bounds on any Erdős–Moser solution `(m, k)`. -/
theorem erdos_moser_upper_integral_bound {m k : ℕ} (h : IsErdosMoser m k) :
    m ^ k ≤ (m - 1) * (m - 1) ^ k ∧ (m - 1) ^ (k + 1) ≤ (k + 1) * m ^ k := by
  obtain ⟨h1, _, h3⟩ := isErdosMoser_def.1 h
  constructor
  · calc m ^ k = ∑ j ∈ Finset.Ico 1 m, j ^ k := h3.symm
      _ ≤ ∑ j ∈ Finset.Ico 1 m, (m - 1) ^ k := by
          apply Finset.sum_le_sum
          intro j hj
          have := (Finset.mem_Ico.1 hj).2
          exact Nat.pow_le_pow_left (by omega) k
      _ = (m - 1) * (m - 1) ^ k := by
          rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  · have hm : m - 1 + 1 = m := by omega
    have := sum_pow_lower k (m - 1)
    rw [hm, h3] at this
    exact this

/-- Universal mod-2 parity identity: `j^k ≡ j [MOD 2]` for every `k ≥ 1`. -/
theorem pow_mod_two_eq (j k : ℕ) (hk : 1 ≤ k) : j ^ k % 2 = j % 2 := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [h]

/-- Universal mod-4 obstruction (for ALL `k ≥ 1`): every Erdős–Moser solution `(m, k)`
satisfies `m ≡ 0 [MOD 4]` or `m ≡ 3 [MOD 4]`. -/
theorem erdos_moser_mod_four {m k : ℕ} (h : IsErdosMoser m k) :
    m % 4 = 0 ∨ m % 4 = 3 := by
  obtain ⟨h1, hk, h3⟩ := isErdosMoser_def.1 h
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hsum_mod : (∑ j ∈ Finset.Ico 1 (n + 1), j ^ k) % 2 =
      (∑ j ∈ Finset.Ico 1 (n + 1), j) % 2 := by
    have hcongr : ∀ s : Finset ℕ, (∑ j ∈ s, j ^ k) % 2 = (∑ j ∈ s, j) % 2 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        conv_lhs => rw [Nat.add_mod, pow_mod_two_eq a k hk, ih]
        rw [← Nat.add_mod]
    exact hcongr _
  have hlin := sum_linear_formula n
  have hhalf : ∑ j ∈ Finset.Ico 1 (n + 1), j = n * (n + 1) / 2 := by omega
  have hrhs : (n + 1) ^ k % 2 = (n + 1) % 2 := pow_mod_two_eq (n + 1) k hk
  rw [h3, hrhs, hhalf] at hsum_mod
  have hdiv : n * (n + 1) / 2 % 2 = (n + 1) % 2 := hsum_mod.symm
  have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h4 with h0 | h1' | h2' | h3'
  · obtain ⟨q, hq⟩ : ∃ q, n = 4 * q := ⟨n / 4, by omega⟩
    subst hq
    have hmul : 4 * q * (4 * q + 1) = 2 * (2 * (q * (4 * q + 1))) := by ring
    have hqdiv : 4 * q * (4 * q + 1) / 2 = 2 * (q * (4 * q + 1)) := by
      rw [hmul, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    rw [hqdiv] at hdiv
    omega
  · obtain ⟨q, hq⟩ : ∃ q, n = 4 * q + 1 := ⟨n / 4, by omega⟩
    subst hq
    have hmul : (4 * q + 1) * (4 * q + 1 + 1) = 2 * ((4 * q + 1) * (2 * q + 1)) := by ring
    have hqdiv : (4 * q + 1) * (4 * q + 1 + 1) / 2 = (4 * q + 1) * (2 * q + 1) := by
      rw [hmul, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    have hodd : ((4 * q + 1) * (2 * q + 1)) % 2 = 1 := by
      rw [Nat.mul_mod]
      have ha : (4 * q + 1) % 2 = 1 := by omega
      have hb : (2 * q + 1) % 2 = 1 := by omega
      rw [ha, hb]
    rw [hqdiv, hodd] at hdiv
    omega
  · right
    omega
  · left
    omega

#print axioms erdos_moser_witness_3_1
#print axioms erdos_moser_k1_unique
#print axioms erdos_moser_no_k2
#print axioms erdos_moser_no_k3
#print axioms erdos_moser_no_k4
#print axioms erdos_moser_m_ge_four_of_k_ge_two
#print axioms erdos_moser_upper_integral_bound
#print axioms erdos_moser_mod_four

end Wave18OpenCode.ErdosMoserDiophantineObstructions
