import Mathlib

-- Standalone mirror of Batch-4 reduction `oeis-a396908.R1` (self-contained).

/-!
# OEIS A396908: decimal places known from n terms of the continued fraction A390946

Source: https://oeis.org/A396908
Credit: Sudharsan Rajendiran

A390946 is the concatenation of the continued fraction expansions of the rationals
`prime(i)/prime(j)` for `i = 2, 3, 4, ...` and `j = 1, ..., i-1` (in this order; equivalently of
`prime(j)/prime(i)` with the integer part `0` omitted). Let `c(n) = [0; s_1, ..., s_n]` be the
continued fraction built from the
first `n` terms `s_1, s_2, ...` of A390946. A396908(n) is the number of decimal places known after
`n` terms: the length of agreement of `c(n)` and the worst-case continuation
`[0; s_1, ..., s_n, 1]`. Jwalin Bhatt conjectured (Jul 2026) that `n / a(n)` tends to Lochs's
constant `6 ln 2 ln 10 / Pi^2` (A086819).

Conventions: continued fraction expansions of rationals are computed by the Euclidean algorithm
(`cfList p q`, with a fuel bound `q + 1`, which always suffices); this is the canonical expansion
(last term at least 2 unless it has a single term), as in the entry's program. The agreement
length is counted as in the entry's example, including the integer digit `0`: it is the least
`k ≥ 0` with `floor(10^k c(n)) ≠ floor(10^k c'(n))`, where `c'(n)` is the continued fraction with
the extra term `1` (for `n = 0` this gives `0`, as `c(0) = 0` and `c'(0) = 1`). The definition
reproduces all 69 listed terms. Here `prime(k) = Nat.nth Nat.Prime (k - 1)`.
-/

namespace OMA.S_oeis_a396908

/-- Continued fraction expansion of `p/q` by the Euclidean algorithm, with fuel `f`. -/
def cfAux : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | f + 1, p, q => if q = 0 then [] else p / q :: cfAux f q (p % q)

/-- The continued fraction expansion of `p/q` (`q ≥ 1`). -/
def cfList (p q : ℕ) : List ℕ := cfAux (q + 1) p q

/-- The `k`-th prime, `prime(1) = 2`. -/
noncomputable def prime (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The rows of A390946 for `i = 2, ..., N + 1`. -/
noncomputable def block (N : ℕ) : List ℕ :=
  (List.range' 2 N).flatMap fun i =>
    (List.range' 1 (i - 1)).flatMap fun j => cfList (prime i) (prime j)

/-- The first `n` terms of A390946. -/
noncomputable def s (n : ℕ) : List ℕ := (block (n + 2)).take n

/-- The value of the finite continued fraction `[a_0; a_1, ..., a_m]`. -/
def ev : List ℕ → ℚ
  | [] => 0
  | [x] => x
  | x :: l => x + 1 / ev l

/-- A396908(n): the number of decimal places of `c(n)` that agree with the worst-case
continuation. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | ⌊(10 : ℚ) ^ k * ev (0 :: s n)⌋ ≠ ⌊(10 : ℚ) ^ k * ev ((0 :: s n) ++ [1])⌋}

end OMA.S_oeis_a396908

/-!
# Reduction 1 of `oeis-a396908` (Lochs's constant for the prime-ratio continued fraction A390946)

OEIS A396908 defines `a(n)` as the decimal-place agreement length between the `n`-th convergent
`c(n) = ev (0 :: s n)` and its mediant continuation `c'(n) = ev ((0 :: s n) ++ [1])` for the
concatenated prime-ratio continued fraction `s` (A390946), and conjectures that
`n / a(n) → 6 ln 2 ln 10 / π^2` (Lochs's constant).

We prove unconditionally in `main`:
1. Prefix positivity and length: for every `1 ≤ j < i`, `cfList (prime i) (prime j)` is nonempty
   with all partial quotients `≥ 1`, `s n` begins with `[1, 2]` for `n ≥ 2`, `(s n).length = n`,
   and every entry of `s n` is `≥ 1`.
2. Exact reduced-fraction and determinant theorem for `ev`: for every nonempty list `l` of positive
   integers, `ev (0 :: l)` and `ev ((0 :: l) ++ [1])` have reduced denominators `p` and `p'`
   satisfying `p < p' ≤ 2 * p` and the exact mediant gap identity
   `|ev (0 :: l) - ev ((0 :: l) ++ [1])| = 1 / (p * p')`.
3. Nonemptiness of the defining `sInf` set of `a n`, `1 ≤ a n` for `n ≥ 2`, and the unconditional
   Lochs upper bound `10 ^ (a n - 1) < 2 * ((ev (0 :: s n)).den) ^ 2`, giving
   `(a n : ℝ) ≤ 2 * Real.log ((ev (0 :: s n)).den : ℝ) / Real.log 10 + 2` for all `n ≥ 2`.
4. Exact Lochs–Lévy algebraic bridge `(Real.log 10) / (2 * (Real.pi ^ 2 / (12 * Real.log 2))) =
   6 * Real.log 2 * Real.log 10 / Real.pi ^ 2`.

This reduces `OMA.S_oeis_a396908.main` cleanly to the two canonical Lochs–Lévy hypotheses in terms
of the reduced convergent denominator `(ev (0 :: s n)).den`:
- `H1`: Lévy growth law `Real.log ((ev (0 :: s n)).den : ℝ) / n → Real.pi ^ 2 / (12 * Real.log 2)`,
- `H2`: no anomalous decimal straddling (matching lower bound
  `∀ ε > 0, ∀ᶠ n, (2 / Real.log 10 - ε) * Real.log ((ev (0 :: s n)).den : ℝ) ≤ (a n : ℝ)`).
-/

namespace OMA.R_oeis_a396908_R1

open Filter Topology OMA.S_oeis_a396908

/-- Lévy's exponential denominator growth law for the prime-ratio continued fraction A390946. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ => Real.log ((ev (0 :: s n)).den : ℝ) / (n : ℝ)) atTop
    (𝓝 (Real.pi ^ 2 / (12 * Real.log 2)))

/-- Matching lower bound ruling out anomalous decimal straddling between `ev (0 :: s n)` and
`ev ((0 :: s n) ++ [1])`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (2 / Real.log 10 - ε) * Real.log ((ev (0 :: s n)).den : ℝ) ≤ (a n : ℝ)

section

private lemma cfAux_pos_entries (f p q : ℕ) (hpq : q ≤ p) :
    ∀ x ∈ cfAux f p q, 1 ≤ x := by
  induction f generalizing p q with
  | zero =>
    intro x hx
    simp [cfAux] at hx
  | succ f ih =>
    intro x hx
    simp only [cfAux] at hx
    split_ifs at hx with hq0
    · simp at hx
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | htail
      · exact Nat.div_pos hpq (Nat.pos_of_ne_zero hq0)
      · exact ih q (p % q) (Nat.le_of_lt (Nat.mod_lt p (Nat.pos_of_ne_zero hq0))) x htail

private lemma cfList_pos_entries (p q : ℕ) (hpq : q ≤ p) :
    ∀ x ∈ cfList p q, 1 ≤ x :=
  cfAux_pos_entries (q + 1) p q hpq

private lemma cfList_nonempty (p q : ℕ) (hq : 1 ≤ q) : cfList p q ≠ [] := by
  unfold cfList cfAux
  have hq0 : q ≠ 0 := by omega
  simp [hq0]

private lemma prime_strictMono {j i : ℕ} (hj : 1 ≤ j) (hji : j < i) :
    prime j < prime i := by
  unfold prime
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

private lemma prime_one : prime 1 = 2 := by
  unfold prime
  simp [Nat.nth_prime_zero_eq_two]

private lemma prime_two : prime 2 = 3 := by
  unfold prime
  simp [Nat.nth_prime_one_eq_three]

private lemma block_pos_entries (N : ℕ) : ∀ x ∈ block N, 1 ≤ x := by
  intro x hx
  unfold block at hx
  rw [List.mem_flatMap] at hx
  rcases hx with ⟨i, hi, hx⟩
  rw [List.mem_range'] at hi
  rw [List.mem_flatMap] at hx
  rcases hx with ⟨j, hj, hx⟩
  rw [List.mem_range'] at hj
  have hlt : prime j < prime i := prime_strictMono (by omega) (by omega)
  exact cfList_pos_entries (prime i) (prime j) (Nat.le_of_lt hlt) x hx

private lemma block_length_ge (N : ℕ) : N ≤ (block N).length := by
  unfold block
  have h1 : ∀ i ∈ List.range' 2 N,
      1 ≤ ((List.range' 1 (i - 1)).flatMap fun j => cfList (prime i) (prime j)).length := by
    intro i hi
    rw [List.mem_range'] at hi
    have h1mem : 1 ∈ List.range' 1 (i - 1) := by
      obtain ⟨m, hm⟩ : ∃ m, i - 1 = m + 1 := ⟨i - 2, by omega⟩
      rw [hm, List.range'_succ]
      simp
    have hne : cfList (prime i) (prime 1) ≠ [] := by
      apply cfList_nonempty
      rw [prime_one]
      omega
    have hpos : 1 ≤ (cfList (prime i) (prime 1)).length := List.length_pos_iff.mpr hne
    have hle : (cfList (prime i) (prime 1)).length ≤
        ((List.range' 1 (i - 1)).flatMap fun j => cfList (prime i) (prime j)).length := by
      rw [List.length_flatMap]
      have hmem_map : (cfList (prime i) (prime 1)).length ∈
          (List.range' 1 (i - 1)).map (fun j => (cfList (prime i) (prime j)).length) :=
        List.mem_map_of_mem h1mem
      exact List.le_sum_of_mem hmem_map
    omega
  rw [List.length_flatMap]
  have hsum : (List.range' 2 N).length ≤
      ((List.range' 2 N).map fun i =>
        ((List.range' 1 (i - 1)).flatMap fun j => cfList (prime i) (prime j)).length).sum := by
    have haux : ∀ (L : List ℕ) (f : ℕ → ℕ), (∀ a ∈ L, 1 ≤ f a) → L.length ≤ (L.map f).sum := by
      intro L f hf
      induction L with
      | nil => simp
      | cons a t ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have ha := hf a (by simp)
        have ht := ih fun b hb => hf b (by simp [hb])
        omega
    exact haux _ _ h1
  simpa using hsum

private lemma s_pos_entries (n : ℕ) : ∀ x ∈ s n, 1 ≤ x := by
  intro x hx
  exact block_pos_entries (n + 2) x (List.mem_of_mem_take hx)

private lemma s_length (n : ℕ) : (s n).length = n := by
  unfold s
  rw [List.length_take]
  have hlen : n + 2 ≤ (block (n + 2)).length := block_length_ge (n + 2)
  omega

private lemma block_prefix_two (N : ℕ) (hN : 1 ≤ N) :
    ∃ rest : List ℕ, block N = 1 :: 2 :: rest := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  unfold block
  rw [List.range'_succ, List.flatMap_cons]
  have hr1 : List.range' 1 (2 - 1) = [1] := rfl
  rw [hr1, List.flatMap_singleton, prime_two, prime_one]
  have hcf : cfList 3 2 = [1, 2] := by decide
  rw [hcf]
  exact ⟨_, rfl⟩

private lemma s_prefix_two (n : ℕ) (hn : 2 ≤ n) :
    ∃ rest : List ℕ, s n = 1 :: 2 :: rest := by
  obtain ⟨rest, hblk⟩ := block_prefix_two (n + 2) (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  unfold s
  rw [hblk]
  exact ⟨rest.take k, rfl⟩

/-- Reduced `(p, q)` of `ev l` for a nonempty list `l` of positive integers. -/
private def cfFrac : List ℕ → ℕ × ℕ
  | [] => (1, 0)
  | [x] => (x, 1)
  | x :: y :: t =>
    let pq := cfFrac (y :: t)
    (x * pq.1 + pq.2, pq.1)

private lemma cfFrac_props (l : List ℕ) (hne : l ≠ []) (hpos : ∀ x ∈ l, 1 ≤ x) :
    1 ≤ (cfFrac l).1 ∧ 1 ≤ (cfFrac l).2 ∧
    Nat.Coprime (cfFrac l).1 (cfFrac l).2 ∧
    ev l = ((cfFrac l).1 : ℚ) / ((cfFrac l).2 : ℚ) := by
  match l with
  | [] => exact absurd rfl hne
  | [x] =>
    have hx : 1 ≤ x := hpos x (by simp)
    refine ⟨hx, le_rfl, Nat.coprime_one_right x, ?_⟩
    simp [cfFrac, ev]
  | x :: y :: t =>
    have hx : 1 ≤ x := hpos x (by simp)
    have htail : ∀ z ∈ y :: t, 1 ≤ z := fun z hz => hpos z (by simp [hz])
    obtain ⟨hp, hq, hcop, hev⟩ := cfFrac_props (y :: t) (by simp) htail
    set p := (cfFrac (y :: t)).1
    set q := (cfFrac (y :: t)).2
    have hcop' : Nat.Coprime (x * p + q) p := by
      have hcomm : x * p + q = q + x * p := add_comm _ _
      rw [hcomm]
      exact (Nat.coprime_add_mul_right_left q p x).mpr hcop.symm
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    refine ⟨?_, hp, hcop', ?_⟩
    · change 1 ≤ x * p + q
      nlinarith
    · change (x : ℚ) + 1 / ev (y :: t) = ((x * p + q : ℕ) : ℚ) / (p : ℚ)
      rw [hev]
      push_cast
      field_simp [hp0, hq0]

private lemma cfFrac_append_one (l : List ℕ) (hne : l ≠ []) (hpos : ∀ x ∈ l, 1 ≤ x) :
    let pq := cfFrac l
    let pq' := cfFrac (l ++ [1])
    pq.1 < pq'.1 ∧ pq'.1 ≤ 2 * pq.1 ∧
    pq.2 ≤ pq'.2 ∧ pq'.2 ≤ 2 * pq.2 ∧
    (pq.1 : ℤ) * (pq'.2 : ℤ) - (pq.2 : ℤ) * (pq'.1 : ℤ) = (-1 : ℤ) ^ l.length := by
  match l with
  | [] => exact absurd rfl hne
  | [x] =>
    have hx : 1 ≤ x := hpos x (by simp)
    simp only [List.singleton_append, cfFrac, List.length_singleton, pow_one]
    refine ⟨by omega, by omega, le_rfl, by omega, ?_⟩
    push_cast
    ring
  | x :: y :: t =>
    have hx : 1 ≤ x := hpos x (by simp)
    have htail : ∀ z ∈ y :: t, 1 ≤ z := fun z hz => hpos z (by simp [hz])
    obtain ⟨hp_lt, hp_le, hq_le1, hq_le2, hdet⟩ := cfFrac_append_one (y :: t) (by simp) htail
    set p := (cfFrac (y :: t)).1
    set q := (cfFrac (y :: t)).2
    set p' := (cfFrac ((y :: t) ++ [1])).1
    set q' := (cfFrac ((y :: t) ++ [1])).2
    have hcf1 : cfFrac (x :: y :: t) = (x * p + q, p) := rfl
    have hcf2 : cfFrac ((x :: y :: t) ++ [1]) = (x * p' + q', p') := by
      simp only [List.cons_append, cfFrac]
      rfl
    simp only [hcf1, hcf2, List.length_cons, pow_succ]
    refine ⟨by nlinarith, by nlinarith, by omega, hp_le, ?_⟩
    rw [List.length_cons, pow_succ] at hdet
    calc
      ((x * p + q : ℕ) : ℤ) * (p' : ℤ) - (p : ℤ) * ((x * p' + q' : ℕ) : ℤ)
          = -((p : ℤ) * (q' : ℤ) - (q : ℤ) * (p' : ℤ)) := by push_cast; ring
      _ = -((-1 : ℤ) ^ t.length * -1) := by rw [hdet]
      _ = (-1 : ℤ) ^ t.length * -1 * -1 := by ring

private lemma ev_zero_cons_eq (l : List ℕ) (hne : l ≠ []) (hpos : ∀ x ∈ l, 1 ≤ x) :
    ev (0 :: l) = ((cfFrac l).2 : ℚ) / ((cfFrac l).1 : ℚ) ∧
    (ev (0 :: l)).den = (cfFrac l).1 := by
  obtain ⟨hp, hq, hcop, hev⟩ := cfFrac_props l hne hpos
  set p := (cfFrac l).1
  set q := (cfFrac l).2
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hval : ev (0 :: l) = (q : ℚ) / (p : ℚ) := by
    cases l with
    | nil => exact absurd rfl hne
    | cons y t =>
      change (0 : ℚ) + 1 / ev (y :: t) = (q : ℚ) / (p : ℚ)
      rw [hev]
      field_simp [hp0, hq0]
      ring
  refine ⟨hval, ?_⟩
  set r : ℚ := ev (0 :: l)
  have hr_nonneg : 0 ≤ r := by
    rw [show r = (q : ℚ) / (p : ℚ) from hval]
    positivity
  have hr_num_nonneg : 0 ≤ r.num := Rat.num_nonneg.mpr hr_nonneg
  have hr_den_ne : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have hcross_q : (r.num : ℚ) * (p : ℚ) = (q : ℚ) * (r.den : ℚ) := by
    have hnd : (r.num : ℚ) / (r.den : ℚ) = (q : ℚ) / (p : ℚ) := by
      rw [Rat.num_div_den r, hval]
    have h1 := congrArg (fun z : ℚ => z * ((r.den : ℚ) * (p : ℚ))) hnd
    field_simp [hr_den_ne, hp0] at h1
    linarith
  have hcross_z : r.num * (p : ℤ) = (q : ℤ) * (r.den : ℤ) := by exact_mod_cast hcross_q
  have hcross_n : r.num.natAbs * p = q * r.den := by
    have hcast : ((r.num.natAbs * p : ℕ) : ℤ) = ((q * r.den : ℕ) : ℤ) := by
      push_cast
      rw [abs_of_nonneg hr_num_nonneg]
      exact hcross_z
    exact_mod_cast hcast
  have hp_dvd : p ∣ r.den := by
    have h1 : p ∣ q * r.den := ⟨r.num.natAbs, by rw [← hcross_n, mul_comm]⟩
    exact hcop.dvd_of_dvd_mul_left h1
  have hden_dvd : r.den ∣ p := by
    have h1 : r.den ∣ r.num.natAbs * p := ⟨q, by rw [hcross_n, mul_comm]⟩
    exact r.reduced.symm.dvd_of_dvd_mul_left h1
  exact Nat.dvd_antisymm hden_dvd hp_dvd

private lemma mediant_gap_identity (l : List ℕ) (hne : l ≠ []) (hpos : ∀ x ∈ l, 1 ≤ x) :
    let p := (ev (0 :: l)).den
    let p' := (ev ((0 :: l) ++ [1])).den
    p < p' ∧ p' ≤ 2 * p ∧ 1 ≤ p ∧
    |ev (0 :: l) - ev ((0 :: l) ++ [1])| = 1 / ((p : ℚ) * (p' : ℚ)) := by
  have hpos' : ∀ x ∈ l ++ [1], 1 ≤ x := by
    intro x hx
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hpos x hx
    · exact le_rfl
  obtain ⟨hev1, hden1⟩ := ev_zero_cons_eq l hne hpos
  obtain ⟨hev2, hden2⟩ := ev_zero_cons_eq (l ++ [1]) (by simp) hpos'
  obtain ⟨hp1, _, _, _⟩ := cfFrac_props l hne hpos
  obtain ⟨hp_lt, hp_le, _, _, hdet⟩ := cfFrac_append_one l hne hpos
  have happ : (0 :: l) ++ [1] = 0 :: (l ++ [1]) := rfl
  simp only [happ, hden1, hden2]
  set p := (cfFrac l).1
  set q := (cfFrac l).2
  set p' := (cfFrac (l ++ [1])).1
  set q' := (cfFrac (l ++ [1])).2
  refine ⟨hp_lt, hp_le, hp1, ?_⟩
  rw [hev1, hev2]
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hp'0 : (p' : ℚ) ≠ 0 := by exact_mod_cast (show p' ≠ 0 by omega)
  have hdiff : (q : ℚ) / (p : ℚ) - (q' : ℚ) / (p' : ℚ) =
      ((q : ℚ) * (p' : ℚ) - (p : ℚ) * (q' : ℚ)) / ((p : ℚ) * (p' : ℚ)) := by
    field_simp [hp0, hp'0]
  rw [hdiff, abs_div]
  have hnum_z : (q : ℤ) * (p' : ℤ) - (p : ℤ) * (q' : ℤ) = -((-1 : ℤ) ^ l.length) := by
    linarith
  have hnum_abs : |(q : ℚ) * (p' : ℚ) - (p : ℚ) * (q' : ℚ)| = 1 := by
    have hqcast : (q : ℚ) * (p' : ℚ) - (p : ℚ) * (q' : ℚ) =
        (((q : ℤ) * (p' : ℤ) - (p : ℤ) * (q' : ℤ) : ℤ) : ℚ) := by push_cast; ring
    rw [hqcast, hnum_z]
    push_cast
    rw [abs_neg, abs_pow, abs_neg, abs_one, one_pow]
  have hden_pos : (0 : ℚ) < (p : ℚ) * (p' : ℚ) := by
    have hppos : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
    have hp'pos : (0 : ℚ) < p' := by exact_mod_cast (show 0 < p' by omega)
    exact mul_pos hppos hp'pos
  rw [hnum_abs, abs_of_pos hden_pos]

private lemma ev_zero_lt_one_of_two (l : List ℕ) (hpos : ∀ x ∈ l, 1 ≤ x) :
    0 ≤ ev (0 :: 1 :: 2 :: l) ∧ ev (0 :: 1 :: 2 :: l) < 1 := by
  have htail_pos : ∀ x ∈ 2 :: l, 1 ≤ x := by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · exact hpos x hx
  obtain ⟨hp, hq, _, hev⟩ := cfFrac_props (2 :: l) (by simp) htail_pos
  have hev_pos : (0 : ℚ) < ev (2 :: l) := by
    rw [hev]
    exact div_pos (by exact_mod_cast (show 0 < (cfFrac (2 :: l)).1 by omega))
      (by exact_mod_cast (show 0 < (cfFrac (2 :: l)).2 by omega))
  have h1 : 1 < ev (1 :: 2 :: l) := by
    change (1 : ℚ) < 1 + 1 / ev (2 :: l)
    have : (0 : ℚ) < 1 / ev (2 :: l) := one_div_pos.mpr hev_pos
    linarith
  have hev0 : ev (0 :: 1 :: 2 :: l) = 1 / ev (1 :: 2 :: l) := by
    change (0 : ℚ) + 1 / ev (1 :: 2 :: l) = 1 / ev (1 :: 2 :: l)
    ring
  rw [hev0]
  constructor
  · exact le_of_lt (one_div_pos.mpr (by linarith))
  · exact (div_lt_one (by linarith)).mpr h1

private lemma a_pos_and_upper_bound (n : ℕ) (hn : 2 ≤ n) :
    1 ≤ a n ∧
    (a n : ℝ) ≤ 2 * Real.log ((ev (0 :: s n)).den : ℝ) / Real.log 10 + 2 := by
  have hne : s n ≠ [] := by
    intro h
    have := s_length n
    rw [h] at this
    simp at this
    omega
  have hpos := s_pos_entries n
  obtain ⟨hp_lt, hp_le, hp1, hgap⟩ := mediant_gap_identity (s n) hne hpos
  set p := (ev (0 :: s n)).den
  set p' := (ev ((0 :: s n) ++ [1])).den
  -- 1. Nonemptiness of the sInf set
  have hS_ne : {k : ℕ | ⌊(10 : ℚ) ^ k * ev (0 :: s n)⌋ ≠
      ⌊(10 : ℚ) ^ k * ev ((0 :: s n) ++ [1])⌋}.Nonempty := by
    set K := p * p'
    refine ⟨K, ?_⟩
    intro heq
    have hlt1 : |(10 : ℚ) ^ K * ev (0 :: s n) - (10 : ℚ) ^ K * ev ((0 :: s n) ++ [1])| < 1 := by
      have h1 := Int.floor_le ((10 : ℚ) ^ K * ev (0 :: s n))
      have h2 := Int.lt_floor_add_one ((10 : ℚ) ^ K * ev (0 :: s n))
      have h3 := Int.floor_le ((10 : ℚ) ^ K * ev ((0 :: s n) ++ [1]))
      have h4 := Int.lt_floor_add_one ((10 : ℚ) ^ K * ev ((0 :: s n) ++ [1]))
      rw [heq] at h1 h2
      rw [abs_lt]
      constructor <;> linarith
    have hfac : |(10 : ℚ) ^ K * ev (0 :: s n) - (10 : ℚ) ^ K * ev ((0 :: s n) ++ [1])| =
        (10 : ℚ) ^ K * |ev (0 :: s n) - ev ((0 :: s n) ++ [1])| := by
      rw [← mul_sub, abs_mul, abs_of_pos (pow_pos (by norm_num : (0 : ℚ) < 10) K)]
    rw [hfac, hgap] at hlt1
    have hpow_gt : (K : ℚ) < (10 : ℚ) ^ K := by
      have hnat : K < 10 ^ K := by
        have h2 : K < 2 ^ K := Nat.lt_two_pow_self
        have h210 : 2 ^ K ≤ 10 ^ K := Nat.pow_le_pow_left (by decide) K
        omega
      exact_mod_cast hnat
    have hKpos : (0 : ℚ) < (p : ℚ) * (p' : ℚ) := by
      have hppos : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
      have hp'pos : (0 : ℚ) < p' := by exact_mod_cast (show 0 < p' by omega)
      exact mul_pos hppos hp'pos
    have hge1 : (1 : ℚ) ≤ (10 : ℚ) ^ K * (1 / ((p : ℚ) * (p' : ℚ))) := by
      rw [mul_one_div, le_div_iff₀ hKpos, one_mul]
      have hKeq : ((K : ℕ) : ℚ) = (p : ℚ) * (p' : ℚ) := by simp [K]
      linarith
    linarith
  -- 2. At k = 0, both values lie in [0, 1), so floors both equal 0, forcing 1 ≤ a n
  have ha_ge1 : 1 ≤ a n := by
    obtain ⟨rest, hpre⟩ := s_prefix_two n hn
    have hrest_pos : ∀ x ∈ rest, 1 ≤ x := by
      intro x hx
      exact hpos x (by rw [hpre]; simp [hx])
    have hb1 := ev_zero_lt_one_of_two rest hrest_pos
    have hrest1_pos : ∀ x ∈ rest ++ [1], 1 ≤ x := by
      intro x hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hrest_pos x hx
      · exact le_rfl
    have hb2 := ev_zero_lt_one_of_two (rest ++ [1]) hrest1_pos
    have hfl1 : ⌊ev (0 :: s n)⌋ = 0 := by
      rw [hpre]
      exact Int.floor_eq_zero_iff.mpr hb1
    have hfl2 : ⌊ev (0 :: (s n ++ [1]))⌋ = 0 := by
      rw [hpre]
      exact Int.floor_eq_zero_iff.mpr hb2
    have h0_not : 0 ∉ {k : ℕ | ⌊(10 : ℚ) ^ k * ev (0 :: s n)⌋ ≠
        ⌊(10 : ℚ) ^ k * ev ((0 :: s n) ++ [1])⌋} := by
      simp [hfl1, hfl2]
    have ha_mem : a n ∈ {k : ℕ | ⌊(10 : ℚ) ^ k * ev (0 :: s n)⌋ ≠
        ⌊(10 : ℚ) ^ k * ev ((0 :: s n) ++ [1])⌋} := Nat.sInf_mem hS_ne
    by_contra hlt
    have ha0 : a n = 0 := by omega
    rw [ha0] at ha_mem
    exact h0_not ha_mem
  -- 3. At k = a n - 1, floors agree, forcing 10^(a n - 1) < p * p' ≤ 2 * p^2
  have hprev_eq : ⌊(10 : ℚ) ^ (a n - 1) * ev (0 :: s n)⌋ =
      ⌊(10 : ℚ) ^ (a n - 1) * ev ((0 :: s n) ++ [1])⌋ := by
    by_contra hneq
    have hle : a n ≤ a n - 1 := Nat.sInf_le hneq
    omega
  have hgap_lt : |(10 : ℚ) ^ (a n - 1) * ev (0 :: s n) -
      (10 : ℚ) ^ (a n - 1) * ev ((0 :: s n) ++ [1])| < 1 := by
    have h1 := Int.floor_le ((10 : ℚ) ^ (a n - 1) * ev (0 :: s n))
    have h2 := Int.lt_floor_add_one ((10 : ℚ) ^ (a n - 1) * ev (0 :: s n))
    have h3 := Int.floor_le ((10 : ℚ) ^ (a n - 1) * ev ((0 :: s n) ++ [1]))
    have h4 := Int.lt_floor_add_one ((10 : ℚ) ^ (a n - 1) * ev ((0 :: s n) ++ [1]))
    rw [hprev_eq] at h1 h2
    rw [abs_lt]
    constructor <;> linarith
  have hfac : |(10 : ℚ) ^ (a n - 1) * ev (0 :: s n) -
      (10 : ℚ) ^ (a n - 1) * ev ((0 :: s n) ++ [1])| =
      (10 : ℚ) ^ (a n - 1) * |ev (0 :: s n) - ev ((0 :: s n) ++ [1])| := by
    rw [← mul_sub, abs_mul, abs_of_pos (pow_pos (by norm_num : (0 : ℚ) < 10) _)]
  rw [hfac, hgap] at hgap_lt
  have hpp_pos : (0 : ℚ) < (p : ℚ) * (p' : ℚ) := by
    have hppos : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
    have hp'pos : (0 : ℚ) < p' := by exact_mod_cast (show 0 < p' by omega)
    exact mul_pos hppos hp'pos
  have hpow_lt_q : (10 : ℚ) ^ (a n - 1) < (p : ℚ) * (p' : ℚ) := by
    rw [mul_one_div, div_lt_one hpp_pos] at hgap_lt
    exact hgap_lt
  have hpow_lt_r : (10 : ℝ) ^ (a n - 1) < 2 * (p : ℝ) ^ 2 := by
    have hnat : 10 ^ (a n - 1) < p * p' := by exact_mod_cast hpow_lt_q
    have hnat2 : 10 ^ (a n - 1) < 2 * p ^ 2 := by
      have : p * p' ≤ p * (2 * p) := Nat.mul_le_mul_left p hp_le
      nlinarith
    exact_mod_cast hnat2
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hp_rpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hlog_le : Real.log ((10 : ℝ) ^ (a n - 1)) ≤ Real.log (2 * (p : ℝ) ^ 2) :=
    Real.log_le_log (pow_pos (by norm_num) _) (le_of_lt hpow_lt_r)
  rw [Real.log_pow, Real.log_mul (by norm_num) (pow_ne_zero 2 hp_rpos.ne'), Real.log_pow] at hlog_le
  have hlog2_lt_log10 : Real.log 2 ≤ Real.log 10 := Real.log_le_log (by norm_num) (by norm_num)
  have ha_sub : ((a n - 1 : ℕ) : ℝ) = (a n : ℝ) - 1 := by
    rw [Nat.cast_sub ha_ge1, Nat.cast_one]
  rw [ha_sub] at hlog_le
  refine ⟨ha_ge1, ?_⟩
  have hstep : ((a n : ℝ) - 1) * Real.log 10 ≤ Real.log 10 + 2 * Real.log (p : ℝ) := by
    push_cast at hlog_le
    linarith
  have hdiv : (a n : ℝ) - 1 ≤ (Real.log 10 + 2 * Real.log (p : ℝ)) / Real.log 10 :=
    (le_div_iff₀ hlog10_pos).mpr hstep
  have hsplit : (Real.log 10 + 2 * Real.log (p : ℝ)) / Real.log 10 =
      1 + 2 * Real.log (p : ℝ) / Real.log 10 := by
    field_simp [hlog10_pos.ne']
  linarith

private lemma lochs_const_identity :
    ((2 / Real.log 10) * (Real.pi ^ 2 / (12 * Real.log 2)))⁻¹ =
      6 * Real.log 2 * Real.log 10 / Real.pi ^ 2 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlog10 : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hlog2, hlog10, hpi]
  ring

end

theorem main : H1 → H2 → (
    Filter.Tendsto (fun n : ℕ => (n : ℝ) / (a n : ℝ)) Filter.atTop
    (nhds (6 * Real.log 2 * Real.log 10 / Real.pi ^ 2))) := by
  intro h1 h2
  set L : ℝ := Real.pi ^ 2 / (12 * Real.log 2)
  set C : ℝ := (2 / Real.log 10) * L
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hL_pos : 0 < L := div_pos (sq_pos_of_pos Real.pi_pos) (by positivity)
  have hC_pos : 0 < C := mul_pos (div_pos (by norm_num) hlog10_pos) hL_pos
  have h_an_div_n : Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) atTop (𝓝 C) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hδ_pos : 0 < min (ε / (4 * L)) (1 / Real.log 10) :=
      lt_min (div_pos hε (by positivity)) (div_pos one_pos hlog10_pos)
    set δ := min (ε / (4 * L)) (1 / Real.log 10)
    have h2_ev := (Filter.eventually_atTop.mp (h2 δ hδ_pos))
    rcases h2_ev with ⟨N₂, hN₂⟩
    have hη_pos : 0 < min (L / 2) (ε / (4 * (2 / Real.log 10))) :=
      lt_min (half_pos hL_pos) (div_pos hε (by positivity))
    obtain ⟨N₁, hN₁⟩ :=
      Metric.tendsto_atTop.mp h1 (min (L / 2) (ε / (4 * (2 / Real.log 10)))) hη_pos
    obtain ⟨N₃, hN₃⟩ := exists_nat_gt (4 / ε)
    refine ⟨max (max N₁ N₂) (max N₃ 2), fun n hn => ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn_ge2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlog_dist := hN₁ n hn1
    rw [Real.dist_eq, abs_lt] at hlog_dist
    have hlog_lo : L - min (L / 2) (ε / (4 * (2 / Real.log 10))) <
        Real.log ((ev (0 :: s n)).den : ℝ) / (n : ℝ) := by linarith
    have hlog_hi : Real.log ((ev (0 :: s n)).den : ℝ) / (n : ℝ) <
        L + min (L / 2) (ε / (4 * (2 / Real.log 10))) := by linarith
    have hlog_le_2L : Real.log ((ev (0 :: s n)).den : ℝ) / (n : ℝ) ≤ 2 * L := by
      have : min (L / 2) (ε / (4 * (2 / Real.log 10))) ≤ L / 2 := min_le_left _ _
      linarith
    have hlog_nonneg : 0 ≤ Real.log ((ev (0 :: s n)).den : ℝ) / (n : ℝ) := by
      have : min (L / 2) (ε / (4 * (2 / Real.log 10))) ≤ L / 2 := min_le_left _ _
      linarith
    have hupper := (a_pos_and_upper_bound n hn_ge2).2
    have hlower := hN₂ n hn2
    have hupper_div : (a n : ℝ) / (n : ℝ) ≤
        (2 / Real.log 10) * (Real.log ((ev (0 :: s n)).den : ℝ) / (n : ℝ)) + 2 / (n : ℝ) := by
      rw [div_le_iff₀ hn_pos]
      have hmul : ((2 / Real.log 10) * (Real.log ((ev (0 :: s n)).den : ℝ) / (n : ℝ)) +
          2 / (n : ℝ)) * (n : ℝ) =
          2 * Real.log ((ev (0 :: s n)).den : ℝ) / Real.log 10 + 2 := by
        field_simp [hn_pos.ne', hlog10_pos.ne']
      linarith
    have hlower_div : (2 / Real.log 10 - δ) * (Real.log ((ev (0 :: s n)).den : ℝ) / (n : ℝ)) ≤
        (a n : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      have hmul : (2 / Real.log 10 - δ) * (Real.log ((ev (0 :: s n)).den : ℝ) / (n : ℝ)) * (n : ℝ) =
          (2 / Real.log 10 - δ) * Real.log ((ev (0 :: s n)).den : ℝ) := by
        field_simp [hn_pos.ne']
      linarith
    have h2n_lt : 2 / (n : ℝ) < ε / 2 := by
      have hN3_le : (N₃ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      have h4e : 4 / ε < (n : ℝ) := lt_of_lt_of_le hN₃ hN3_le
      have h1 : 4 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp h4e
      rw [div_lt_iff₀ hn_pos]
      linarith
    have hterm_hi :
        (2 / Real.log 10) * (Real.log ((ev (0 :: s n)).den : ℝ) / (n : ℝ)) < C + ε / 4 := by
      have hmin : min (L / 2) (ε / (4 * (2 / Real.log 10))) ≤ ε / (4 * (2 / Real.log 10)) :=
        min_le_right _ _
      have h2l_pos : 0 < 2 / Real.log 10 := div_pos (by norm_num) hlog10_pos
      have hmul := mul_lt_mul_of_pos_left hlog_hi h2l_pos
      have hcancel : (2 / Real.log 10) * (ε / (4 * (2 / Real.log 10))) = ε / 4 := by
        field_simp [h2l_pos.ne']
      have hstep : (2 / Real.log 10) * (L + min (L / 2) (ε / (4 * (2 / Real.log 10)))) ≤
          C + ε / 4 := by
        have hle2 := mul_le_mul_of_nonneg_left hmin h2l_pos.le
        rw [mul_add, hcancel] at *
        linarith
      linarith
    have hterm_lo :
        C - ε / 4 < (2 / Real.log 10) * (Real.log ((ev (0 :: s n)).den : ℝ) / (n : ℝ)) := by
      have hmin : min (L / 2) (ε / (4 * (2 / Real.log 10))) ≤ ε / (4 * (2 / Real.log 10)) :=
        min_le_right _ _
      have h2l_pos : 0 < 2 / Real.log 10 := div_pos (by norm_num) hlog10_pos
      have hmul := mul_lt_mul_of_pos_left hlog_lo h2l_pos
      have hcancel : (2 / Real.log 10) * (ε / (4 * (2 / Real.log 10))) = ε / 4 := by
        field_simp [h2l_pos.ne']
      have hstep : C - ε / 4 ≤
          (2 / Real.log 10) * (L - min (L / 2) (ε / (4 * (2 / Real.log 10)))) := by
        have hle2 := mul_le_mul_of_nonneg_left hmin h2l_pos.le
        rw [mul_sub, hcancel] at *
        linarith
      linarith
    have hδ_err : δ * (Real.log ((ev (0 :: s n)).den : ℝ) / (n : ℝ)) ≤ ε / 2 := by
      have hδ1 : δ ≤ ε / (4 * L) := min_le_left _ _
      calc
        δ * (Real.log ((ev (0 :: s n)).den : ℝ) / (n : ℝ))
            ≤ (ε / (4 * L)) * (2 * L) :=
              mul_le_mul hδ1 hlog_le_2L hlog_nonneg (div_nonneg hε.le (by positivity))
        _ = ε / 2 := by field_simp [hL_pos.ne']; ring
    rw [Real.dist_eq, abs_lt]
    constructor
    · rw [sub_mul] at hlower_div
      linarith
    · linarith
  have hinv : Tendsto (fun n : ℕ => ((a n : ℝ) / (n : ℝ))⁻¹) atTop (𝓝 C⁻¹) :=
    h_an_div_n.inv₀ hC_pos.ne'
  rw [show C⁻¹ = 6 * Real.log 2 * Real.log 10 / Real.pi ^ 2 from lochs_const_identity] at hinv
  refine hinv.congr fun n => ?_
  rw [inv_div]

end OMA.R_oeis_a396908_R1
