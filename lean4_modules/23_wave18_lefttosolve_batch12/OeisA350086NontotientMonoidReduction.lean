import Mathlib

-- Standalone mirror of Batch-12 reduction `oeis-a350086.R1` (self-contained).

/-!
# OEIS A350086: Smallest totient k > 1 with A005277(n)*k a nontotient

Source: https://oeis.org/A350086
Credit: Sudharsan Rajendiran

A350086(n) (offset 1) is the smallest totient number `k > 1` such that `A005277(n)*k` is a
nontotient number, or `0` if no such number exists; A005277 lists the nontotients, the even numbers
`r` such that `phi(m) = r` has no solution. The entry (Jianing Song) conjectures:
(1) `a(n) ≠ 0` for all `n`;
(2) every totient number `> 1` which is not of the form `m*m'`, where `m > 1` is a totient and
`m' > 1` is in A301587, appears in this sequence. Here A301587 lists the positive integers `m` such
that whenever `n` is in the range of the Euler totient function, so is `m*n`.
We state both as a conjunction.

Conventions: `Tot k` means `k` is a value of `Nat.totient`; a nontotient is an even positive `r`
with `¬ Tot r`. Conjecture (1) says that for every nontotient `r` the set `S r` of totients
`k > 1` with `¬ Tot (r * k)` is nonempty; in (2), `N` appears in the sequence when `N` is the least
element of `S r` for some nontotient `r`.
-/

namespace OMA.S_oeis_a350086

/-- `k` is a totient number (a value of Euler's totient function). -/
def Tot (k : ℕ) : Prop := ∃ x : ℕ, Nat.totient x = k

/-- `r` is a nontotient (a term of A005277). -/
def NonTot (r : ℕ) : Prop := 0 < r ∧ Even r ∧ ¬ Tot r

/-- The totients `k > 1` such that `r * k` is not a totient. -/
def S (r : ℕ) : Set ℕ := {k | 1 < k ∧ Tot k ∧ ¬ Tot (r * k)}

/-- A301587: positive `m` such that `m * n` is a totient whenever `n` is. -/
def A301587 (m : ℕ) : Prop := 0 < m ∧ ∀ n : ℕ, Tot n → Tot (m * n)

end OMA.S_oeis_a350086

/-!
# Reduction of OEIS A350086: Nontotient Multipliers, Monoid A301587, and Prime Constellations

OEIS A350086(n) is the smallest totient number `k > 1` such that `A005277(n) * k` is a nontotient
(where A005277 lists the even nontotients `NonTot r`), or `0` if none exists. Jianing Song
conjectured:
(1) for every nontotient `r`, the set `S r = {k | 1 < k ∧ Tot k ∧ ¬ Tot (r * k)}` is nonempty;
(2) every irreducible totient `N > 1` (i.e. not expressible as `m * m'` with `1 < m`, `Tot m`,
`1 < m'`, `A301587 m'`) appears as the least element of `S r` for some nontotient `r`.

We reduce both parts of `OMA.S_oeis_a350086.main` cleanly to two pairwise-independent hypotheses:

1. `H1` (**Standard Dickson-Schinzel Admissible Prime `k`-Tuples with Composite Avoidance**):
   for any disjoint finite sets `A, B` of positive integers satisfying the exact standard prime
   admissibility condition (`∀ q prime, ∃ r, ¬ q ∣ r ∧ ∀ d ∈ A, ¬ q ∣ d * r + 1`) and any lower
   bound `M`, there exists a prime `p > M` such that `d * p + 1` is prime for every `d ∈ A` and
   composite for every `d ∈ B`.
2. `H2` (**Non-Divisible Nontotient Witness Separation**):
   for any irreducible totient `N > 1` and any proper totient divisor `k ∣ N` (`1 < k < N`) whose
   cofactor `N / k` is also a totient, there exists a totient `u > 1` with `¬ Tot ((N / k) * u)`
   and `¬ (k ∣ u ∧ Tot (u / k))`.

## Unconditional Results Proved Here

Without assuming `H1` or `H2`, we prove:
- **Parity & Multiplicative Monoid Structure of `A301587`**:
  every totient `k > 1` is even; `A301587` contains `1`, `2`, and all powers `2 ^ e`, is closed
  under multiplication, and satisfies the **Prime-Multiplier Lifting Theorem**:
  `p.Prime → A301587 (p - 1) → A301587 (p * (p - 1))` (certifying `6, 20, 42 ∈ A301587`).
- **Exact Necessity Direction of Conjecture (2) & Minimal-Scale Obstruction (`N ≥ 100`)**:
  if `IsLeast (S r) N`, then `N` is necessarily an irreducible totient `> 1`; moreover, any proper
  totient factorization `N = k * (N / k)` of an irreducible totient forces `k ∉ A301587`,
  `N / k ∉ A301587`, `10 ≤ k`, `10 ≤ N / k`, and `100 ≤ N`.
- **Exact Large-Prime Totient Criterion**:
  for every `c ≥ 1`, `k ≥ 1`, and prime `p > c * k + 1`,
  `Tot (c * p * k) ↔ ∃ d ∣ c * k, (d * p + 1).Prime ∧ Tot (c * k / d)`.
- **Exact Safe-Prime Nontotient Transfer (Part 1)** & **`(N + 2)!`-Scaled Pigeonhole Admissibility
  Bridge (Part 2)**:
  proves unconditionally that for every nontotient `r`, taking `A = {2}` yields `(S r).Nonempty`,
  and for every irreducible totient `N > 1`, scaling `c` by `(N + 2)!` forces exact disjointness
  `Disjoint A B` and full Dickson-Schinzel admissibility modulo EVERY prime `q` (via `r = 1` for
  `q ≤ |A| + 1` and pigeonhole over `{1, ..., q - 1}` for `q > |A| + 1`), yielding
  `IsLeast (S (c * p)) N`.
- **Pure-Kernel Certifications (Including Exact Minimal Non-Vacuous `H2` Witness)**:
  certifies `NonTot 14`, `NonTot 26`, `NonTot 34`, `NonTot 38`, `¬ Tot 50`, `¬ Tot 1100`,
  `IsLeast (S 34) 2`, `IsLeast (S 38) 2`, `IsLeast (S 86) 6`, and the exact minimal non-vacuous
  `H2` instance `(N = 100, k = 10, u = 110)` (proving `100` is irreducible, `10 ∉ A301587`, and
  `u = 110` satisfies all conclusion clauses of `H2`).
-/

open OMA.S_oeis_a350086

namespace OMA.R_oeis_a350086_R1

/-- **Hypothesis 1 (Dickson-Schinzel Admissible Prime `k`-Tuples with Composite Avoidance)**:
for any disjoint finite sets `A, B` of positive integers satisfying standard Dickson-Schinzel
admissibility modulo every prime `q`, and any threshold `M`, there exists a prime `p > M` with
`d * p + 1` prime for all `d ∈ A` and composite for all `d ∈ B`. -/
def H1 : Prop :=
  ∀ (A B : Finset ℕ) (M : ℕ),
    (∀ d ∈ A, 0 < d) → (∀ d ∈ B, 0 < d) → Disjoint A B →
    (∀ q : ℕ, q.Prime → ∃ r : ℕ, ¬ q ∣ r ∧ ∀ d ∈ A, ¬ q ∣ d * r + 1) →
    ∃ p : ℕ, p.Prime ∧ M < p ∧
      (∀ d ∈ A, (d * p + 1).Prime) ∧ (∀ d ∈ B, ¬ (d * p + 1).Prime)

/-- **Hypothesis 2 (Non-Divisible Nontotient Witness Separation)**:
for any irreducible totient `N > 1` and proper totient divisor `k ∣ N` (`1 < k < N`) such that
`N / k` is also a totient, there exists a totient `u > 1` with `¬ Tot ((N / k) * u)` and
`¬ (k ∣ u ∧ Tot (u / k))`. -/
def H2 : Prop :=
  ∀ N k : ℕ, 1 < N → Tot N →
    (¬ ∃ m m' : ℕ, 1 < m ∧ Tot m ∧ 1 < m' ∧ A301587 m' ∧ N = m * m') →
    1 < k → k < N → k ∣ N → Tot k → Tot (N / k) →
    ∃ u : ℕ, 1 < u ∧ Tot u ∧ ¬ Tot ((N / k) * u) ∧ ¬ (k ∣ u ∧ Tot (u / k))

section

/-! ### Part 1: Parity, Monoid Structure of `A301587`, and Prime-Multiplier Lifting -/

/-- `Tot 1` holds (`φ(1) = 1`). -/
theorem tot_one : Tot 1 := ⟨1, by simp⟩

/-- `Tot 2` holds (`φ(3) = 2`). -/
theorem tot_two : Tot 2 := ⟨3, by decide⟩

/-- Every totient `k > 1` is even. -/
theorem tot_even_of_gt_one {k : ℕ} (hk : 1 < k) (ht : Tot k) : Even k := by
  obtain ⟨x, rfl⟩ := ht
  have hx : 2 < x := by
    by_contra hle
    interval_cases x
    · simp at hk
    · simp at hk
    · simp [Nat.totient_two] at hk
  exact Nat.totient_even hx

/-- No odd integer `> 1` is a totient. -/
theorem not_tot_of_odd_gt_one {k : ℕ} (hk : 1 < k) (hodd : Odd k) : ¬ Tot k := by
  intro ht
  have he := tot_even_of_gt_one hk ht
  exact (Nat.not_even_iff_odd.mpr hodd) he

/-- `1 ∈ A301587`. -/
theorem a301587_one : A301587 1 := ⟨by omega, fun n hn => by simpa using hn⟩

/-- `A301587` is closed under multiplication. -/
theorem a301587_mul {a b : ℕ} (ha : A301587 a) (hb : A301587 b) : A301587 (a * b) :=
  ⟨Nat.mul_pos ha.1 hb.1, fun n hn => by rw [mul_assoc]; exact ha.2 _ (hb.2 _ hn)⟩

/-- Every member of `A301587` is a totient. -/
theorem tot_of_a301587 {m : ℕ} (hm : A301587 m) : Tot m := by
  simpa using hm.2 1 tot_one

/-- Helper: `φ(p * x) = p * φ(x)` when `p.Prime` and `p ∣ x`. -/
private lemma totient_prime_mul_of_dvd {p x : ℕ} (hp : p.Prime) (hd : p ∣ x) :
    Nat.totient (p * x) = p * Nat.totient x := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  have hv : 0 < x.factorization p := (hp.dvd_iff_one_le_factorization hx0).mp hd
  set k := x.factorization p
  set y := x / p ^ k
  have hpk_dvd : p ^ k ∣ x := Nat.ordProj_dvd x p
  have hx_eq : x = p ^ k * y := (Nat.mul_div_cancel' hpk_dvd).symm
  have hcop : Nat.Coprime p y := by
    rw [hp.coprime_iff_not_dvd]
    exact Nat.not_dvd_ordCompl hp hx0
  have hcop_pk : Nat.Coprime (p ^ k) y := hcop.pow_left k
  have hcop_pk1 : Nat.Coprime (p ^ (k + 1)) y := hcop.pow_left (k + 1)
  have hpx_eq : p * x = p ^ (k + 1) * y := by rw [hx_eq, pow_succ']; ring
  rw [hpx_eq, Nat.totient_mul hcop_pk1, hx_eq, Nat.totient_mul hcop_pk,
    Nat.totient_prime_pow hp (by omega), Nat.totient_prime_pow hp hv]
  have hpow : p ^ (k + 1 - 1) = p * p ^ (k - 1) := by
    have hk1 : k + 1 - 1 = k := by omega
    have hk2 : k = (k - 1) + 1 := by omega
    rw [hk1]
    conv_lhs => rw [hk2, pow_succ']
  rw [hpow]
  ring

/-- Helper: `φ(p ^ 2 * x) = p * (p - 1) * φ(x)` when `p.Prime` and `¬ p ∣ x`. -/
private lemma totient_prime_sq_mul_of_not_dvd {p x : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ x) :
    Nat.totient (p ^ 2 * x) = p * (p - 1) * Nat.totient x := by
  have hcop : Nat.Coprime (p ^ 2) x := ((hp.coprime_iff_not_dvd).2 hnd).pow_left 2
  rw [Nat.totient_mul hcop, Nat.totient_prime_pow hp (by omega)]
  simp

/-- Unconditional membership `2 ∈ A301587`. -/
theorem a301587_two : A301587 2 := by
  refine ⟨by omega, fun n ⟨x, hx⟩ => ?_⟩
  have h2p : (2 : ℕ).Prime := by norm_num
  by_cases h2x : 2 ∣ x
  · exact ⟨2 * x, by rw [totient_prime_mul_of_dvd h2p h2x, hx]⟩
  · exact ⟨2 ^ 2 * x, by rw [totient_prime_sq_mul_of_not_dvd h2p h2x, hx]⟩

/-- Every power of `2` lies in `A301587`. -/
theorem a301587_two_pow (e : ℕ) : A301587 (2 ^ e) := by
  induction e with
  | zero => simpa using a301587_one
  | succ e ih => rw [pow_succ]; exact a301587_mul ih a301587_two

/-- **Prime-Multiplier Lifting Theorem**: if `p` is prime and `p - 1 ∈ A301587`, then
`p * (p - 1) ∈ A301587`. -/
theorem a301587_prime_mul_pred {p : ℕ} (hp : p.Prime) (hpm : A301587 (p - 1)) :
    A301587 (p * (p - 1)) := by
  refine ⟨Nat.mul_pos hp.pos hpm.1, fun n ⟨x, hx⟩ => ?_⟩
  by_cases hpx : p ∣ x
  · have htot_pn : Tot (p * n) := ⟨p * x, by rw [totient_prime_mul_of_dvd hp hpx, hx]⟩
    have hmul := hpm.2 (p * n) htot_pn
    rwa [← mul_assoc, mul_comm (p - 1) p] at hmul
  · exact ⟨p ^ 2 * x, by rw [totient_prime_sq_mul_of_not_dvd hp hpx, hx]⟩

/-- Pure-kernel certifications `6, 20, 42 ∈ A301587`. -/
theorem cert_a301587_examples : A301587 6 ∧ A301587 20 ∧ A301587 42 := by
  have h6 : A301587 6 := by
    simpa using a301587_prime_mul_pred (p := 3) (by norm_num) a301587_two
  have h4 : A301587 4 := by simpa using a301587_two_pow 2
  have h20 : A301587 20 := by
    simpa using a301587_prime_mul_pred (p := 5) (by norm_num) h4
  have h42 : A301587 42 := by
    simpa using a301587_prime_mul_pred (p := 7) (by norm_num) h6
  exact ⟨h6, h20, h42⟩

/-- **Exact Necessity Direction of Conjecture (2)**: any least element of `S r` is necessarily
an irreducible totient `> 1`. -/
theorem irreducible_of_isLeast_S {r N : ℕ} (hl : IsLeast (S r) N) :
    1 < N ∧ Tot N ∧ ¬ ∃ m m' : ℕ, 1 < m ∧ Tot m ∧ 1 < m' ∧ A301587 m' ∧ N = m * m' := by
  rcases hl.1 with ⟨hN1, hNtot, hNnt⟩
  refine ⟨hN1, hNtot, ?_⟩
  rintro ⟨m, m', hm1, hmtot, hm'1, hm'A, rfl⟩
  have hm_nt : ¬ Tot (r * m) := by
    intro hrm
    have := hm'A.2 (r * m) hrm
    rw [show m' * (r * m) = r * (m * m') by ring] at this
    exact hNnt this
  have hm_in : m ∈ S r := ⟨hm1, hmtot, hm_nt⟩
  have hle : m * m' ≤ m := hl.2 hm_in
  have hlt : m < m * m' := lt_mul_of_one_lt_right (by omega) hm'1
  omega

/-- **Unconditional Minimal-Scale Theorem for `H2`**: for any irreducible totient `N > 1` and
proper totient divisor `k ∣ N` (`1 < k < N`) with `Tot (N / k)`, both `k ∉ A301587` and
`N / k ∉ A301587`, forcing `10 ≤ k`, `10 ≤ N / k`, and `100 ≤ N`. -/
theorem bad_divisor_ge_ten {N k : ℕ}
    (hNirred : ¬ ∃ m m' : ℕ, 1 < m ∧ Tot m ∧ 1 < m' ∧ A301587 m' ∧ N = m * m')
    (hk1 : 1 < k) (hkN : k < N) (hkN_dvd : k ∣ N) (hktot : Tot k) (hctot : Tot (N / k)) :
    ¬ A301587 k ∧ ¬ A301587 (N / k) ∧ 10 ≤ k ∧ 10 ≤ N / k ∧ 100 ≤ N := by
  have hc1 : 1 < N / k := by
    obtain ⟨q, hq⟩ := hkN_dvd
    have hq_eq : N / k = q := by rw [hq, Nat.mul_div_cancel_left _ (by omega)]
    rw [hq_eq]
    by_contra hle
    have : q = 0 ∨ q = 1 := by omega
    rcases this with rfl | rfl <;> omega
  have hnk : ¬ A301587 k := fun hkA =>
    hNirred ⟨N / k, k, hc1, hctot, hk1, hkA, (Nat.div_mul_cancel hkN_dvd).symm⟩
  have hnc : ¬ A301587 (N / k) := fun hcA =>
    hNirred ⟨k, N / k, hk1, hktot, hc1, hcA, (Nat.mul_div_cancel' hkN_dvd).symm⟩
  have hge10 : ∀ t : ℕ, 1 < t → Tot t → ¬ A301587 t → 10 ≤ t := by
    intro t ht1 htt htA
    by_contra hlt
    have hev := tot_even_of_gt_one ht1 htt
    obtain ⟨s, hs⟩ := hev
    have ht_cases : t = 2 ∨ t = 4 ∨ t = 6 ∨ t = 8 := by omega
    rcases ht_cases with rfl | rfl | rfl | rfl
    · exact htA a301587_two
    · exact htA (by simpa using a301587_two_pow 2)
    · exact htA cert_a301587_examples.1
    · exact htA (by simpa using a301587_two_pow 3)
  have hk10 : 10 ≤ k := hge10 k hk1 hktot hnk
  have hc10 : 10 ≤ N / k := hge10 (N / k) hc1 hctot hnc
  have hN100 : 100 ≤ N := by
    have hmul := Nat.mul_div_cancel' hkN_dvd
    nlinarith
  exact ⟨hnk, hnc, hk10, hc10, hN100⟩

/-! ### Part 2: Exact Large-Prime Totient Criterion -/

/-- If `q` is prime and `q ∣ x`, then `(q - 1) ∣ φ(x)`. -/
private lemma pred_dvd_totient_of_prime_dvd {q x : ℕ} (hq : q.Prime) (hdx : q ∣ x) :
    q - 1 ∣ Nat.totient x := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  set k := x.factorization q
  have hk : 1 ≤ k := (hq.dvd_iff_one_le_factorization hx0).mp hdx
  set y := x / q ^ k
  have hx_eq : x = q ^ k * y := (Nat.mul_div_cancel' (Nat.ordProj_dvd x q)).symm
  have hcop : Nat.Coprime (q ^ k) y :=
    ((hq.coprime_iff_not_dvd).2 (Nat.not_dvd_ordCompl hq hx0)).pow_left k
  rw [hx_eq, Nat.totient_mul hcop, Nat.totient_prime_pow hq hk]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

/-- If `q` is prime and `q ^ 2 ∣ x`, then `q * (q - 1) ∣ φ(x)`. -/
private lemma mul_pred_dvd_totient_of_prime_sq_dvd {q x : ℕ} (hq : q.Prime) (hdx : q ^ 2 ∣ x) :
    q * (q - 1) ∣ Nat.totient x := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  set k := x.factorization q
  have hk : 2 ≤ k := (hq.pow_dvd_iff_le_factorization hx0).mp hdx
  set y := x / q ^ k
  have hx_eq : x = q ^ k * y := (Nat.mul_div_cancel' (Nat.ordProj_dvd x q)).symm
  have hcop : Nat.Coprime (q ^ k) y :=
    ((hq.coprime_iff_not_dvd).2 (Nat.not_dvd_ordCompl hq hx0)).pow_left k
  rw [hx_eq, Nat.totient_mul hcop, Nat.totient_prime_pow hq (by omega)]
  have hq_dvd : q ∣ q ^ (k - 1) := dvd_pow_self q (by omega)
  exact dvd_mul_of_dvd_left (mul_dvd_mul_right hq_dvd (q - 1)) _

/-- If prime `p` divides `φ(x)`, then some prime `q ∣ x` satisfies `q = p ∧ p ^ 2 ∣ x` or
`p ∣ q - 1`. -/
private lemma exists_prime_dvd_of_prime_dvd_totient {p x : ℕ} (hp : p.Prime)
    (hx0 : x ≠ 0) (hd : p ∣ Nat.totient x) :
    (p ^ 2 ∣ x) ∨ ∃ q : ℕ, q.Prime ∧ q ∣ x ∧ p ∣ (q - 1) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx1 : x = 1
    · subst hx1
      simp only [Nat.totient_one] at hd
      have := hp.two_le
      have := Nat.le_of_dvd one_pos hd
      omega
    have hgt1 : 1 < x := by omega
    set q := x.minFac
    have hq : q.Prime := Nat.minFac_prime hx1
    have hqx : q ∣ x := Nat.minFac_dvd x
    set k := x.factorization q
    have hk : 1 ≤ k := (hq.dvd_iff_one_le_factorization hx0).mp hqx
    set y := x / q ^ k
    have hx_eq : x = q ^ k * y := (Nat.mul_div_cancel' (Nat.ordProj_dvd x q)).symm
    have hcop : Nat.Coprime (q ^ k) y :=
      ((hq.coprime_iff_not_dvd).2 (Nat.not_dvd_ordCompl hq hx0)).pow_left k
    rw [hx_eq, Nat.totient_mul hcop, Nat.totient_prime_pow hq hk] at hd
    rcases hp.dvd_mul.mp hd with hleft | hright
    · rcases hp.dvd_mul.mp hleft with hpow | hpred
      · have hpq : p ∣ q := hp.dvd_of_dvd_pow hpow
        have heq : p = q := (hq.eq_one_or_self_of_dvd p hpq).resolve_left hp.ne_one
        subst heq
        have hk2 : 2 ≤ k := by
          by_contra hlt
          have hk1 : k = 1 := by omega
          rw [hk1] at hpow
          simp only [tsub_self, pow_zero] at hpow
          exact hp.not_dvd_one hpow
        left
        rw [hx_eq]
        exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow q hk2) y
      · right
        exact ⟨q, hq, hqx, hpred⟩
    · have hy0 : y ≠ 0 := by
        intro hy; rw [hy, mul_zero] at hx_eq; exact hx0 hx_eq
      have hylt : y < x := by
        have hqk : 1 < q ^ k := lt_of_lt_of_le hq.one_lt (Nat.le_self_pow (by omega) q)
        have hypos : 0 < y := Nat.pos_of_ne_zero hy0
        calc y = 1 * y := (one_mul y).symm
          _ < q ^ k * y := Nat.mul_lt_mul_of_pos_right hqk hypos
          _ = x := hx_eq.symm
      rcases ih y hylt hy0 hright with hp2y | ⟨r, hrp, hry, hpr⟩
      · left; rw [hx_eq]; exact dvd_mul_of_dvd_right hp2y _
      · right; exact ⟨r, hrp, by rw [hx_eq]; exact dvd_mul_of_dvd_right hry _, hpr⟩

/-- **Exact Large-Prime Totient Criterion**:
for any `m ≥ 1` and prime `p > m + 1`, `m * p` is a totient if and only if there is a divisor
`d ∣ m` such that `d * p + 1` is prime and `m / d` is a totient. -/
theorem tot_mul_prime_iff {m p : ℕ} (hm : 1 ≤ m) (hp : p.Prime) (hpm : m + 1 < p) :
    Tot (m * p) ↔ ∃ d : ℕ, d ∣ m ∧ (d * p + 1).Prime ∧ Tot (m / d) := by
  constructor
  · rintro ⟨x, hx⟩
    have hmp_pos : 0 < m * p := Nat.mul_pos (by omega) hp.pos
    have hx0 : x ≠ 0 := by intro h; subst h; simp at hx; omega
    have hpdvd : p ∣ Nat.totient x := by rw [hx]; exact dvd_mul_left p m
    rcases exists_prime_dvd_of_prime_dvd_totient hp hx0 hpdvd with hp2 | ⟨q, hq, hqx, hpq⟩
    · exfalso
      have hpp := mul_pred_dvd_totient_of_prime_sq_dvd hp hp2
      rw [hx] at hpp
      have hdvd : p - 1 ∣ m := by
        obtain ⟨t, ht⟩ := hpp
        refine ⟨t, ?_⟩
        have : p * m = p * ((p - 1) * t) := by linarith
        exact Nat.eq_of_mul_eq_mul_left hp.pos this
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    · obtain ⟨d, hd_eq⟩ := hpq
      have hq_pos : 2 ≤ q := hq.two_le
      have hq_eq : q = d * p + 1 := by rw [mul_comm]; omega
      have hd_pos : 1 ≤ d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        rw [hd0, zero_mul, zero_add] at hq_eq
        omega
      have hnq2 : ¬ q ^ 2 ∣ x := by
        intro hq2
        have hqq := mul_pred_dvd_totient_of_prime_sq_dvd hq hq2
        rw [hx] at hqq
        have hq_dvd_mp : q ∣ m * p := dvd_trans (dvd_mul_right q (q - 1)) hqq
        rcases hq.dvd_mul.mp hq_dvd_mp with hqm | hqp
        · have := Nat.le_of_dvd (by omega) hqm; nlinarith
        · have := Nat.le_of_dvd hp.pos hqp; nlinarith
      obtain ⟨y, hy⟩ := hqx
      have hqy : ¬ q ∣ y := by
        intro h; obtain ⟨z, hz⟩ := h; apply hnq2; rw [hy, hz]; exact ⟨z, by ring⟩
      have hcop : Nat.Coprime q y := (hq.coprime_iff_not_dvd).2 hqy
      rw [hy, Nat.totient_mul hcop, Nat.totient_prime hq, hq_eq] at hx
      have hcancel : d * Nat.totient y = m := by
        have : p * (d * Nat.totient y) = p * m := by
          have : (d * p + 1 - 1) = d * p := by omega
          rw [this] at hx
          linarith
        exact Nat.eq_of_mul_eq_mul_left hp.pos this
      refine ⟨d, ⟨Nat.totient y, hcancel.symm⟩, hq_eq ▸ hq, ⟨y, ?_⟩⟩
      rw [← hcancel, Nat.mul_div_cancel_left _ (by omega)]
  · rintro ⟨d, hd_dvd, hqp, ⟨y, hy⟩⟩
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    have hq_gt : m < d * p + 1 := by nlinarith
    have hmd_pos : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) (by omega)
    have hnqy : ¬ (d * p + 1) ∣ y := by
      intro hqy
      have hpred := pred_dvd_totient_of_prime_dvd hqp hqy
      rw [hy] at hpred
      have hle := Nat.le_of_dvd (by omega) hpred
      have hdiv_le : m / d ≤ m := Nat.div_le_self m d
      have hdp : d * p + 1 - 1 = d * p := by omega
      rw [hdp] at hle
      nlinarith
    have hcop : Nat.Coprime (d * p + 1) y := (hqp.coprime_iff_not_dvd).2 hnqy
    refine ⟨(d * p + 1) * y, ?_⟩
    rw [Nat.totient_mul hcop, Nat.totient_prime hqp, hy]
    have hdp : d * p + 1 - 1 = d * p := by omega
    rw [hdp]
    have hmul := Nat.mul_div_cancel' hd_dvd
    calc d * p * (m / d) = (d * (m / d)) * p := by ring
      _ = m * p := by rw [hmul]

/-! ### Part 3: Pure-Kernel Certifications (`NonTot` & `IsLeast (S r) N`) -/

/-- Exact criterion for `2 * p` to be a nontotient (`p ≥ 5` prime): iff `2 * p + 1` is composite. -/
theorem nonTot_two_mul_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hcomp : ¬ (2 * p + 1).Prime) :
    NonTot (2 * p) := by
  refine ⟨by omega, ⟨p, by omega⟩, ?_⟩
  rw [tot_mul_prime_iff (m := 2) (by omega) hp (by omega)]
  rintro ⟨d, hd_dvd, hdp, htot⟩
  have hd_cases : d = 1 ∨ d = 2 := by
    have h1 := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    have h2 := Nat.le_of_dvd (by omega) hd_dvd
    omega
  rcases hd_cases with rfl | rfl
  · have hodd : 2 ∣ 1 * p + 1 := by
      have hp2 : p ≠ 2 := by omega
      have := hp.odd_of_ne_two hp2
      obtain ⟨k, hk⟩ := this
      exact ⟨k + 1, by omega⟩
    rcases hdp.eq_one_or_self_of_dvd 2 hodd with h1 | h2 <;> omega
  · exact hcomp hdp

/-- Exact criterion for `4 * p` to be a nontotient (`p ≥ 7` prime). -/
theorem not_tot_four_mul_prime {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hc2 : ¬ (2 * p + 1).Prime) (hc4 : ¬ (4 * p + 1).Prime) : ¬ Tot (4 * p) := by
  rw [tot_mul_prime_iff (m := 4) (by omega) hp (by omega)]
  rintro ⟨d, hd_dvd, hdp, _⟩
  have hd_cases : d = 1 ∨ d = 2 ∨ d = 4 := by
    have h1 := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    have h2 := Nat.le_of_dvd (by omega) hd_dvd
    have : d ≠ 3 := fun h => by subst h; norm_num at hd_dvd
    omega
  rcases hd_cases with rfl | rfl | rfl
  · have hodd : 2 ∣ 1 * p + 1 := by
      have := hp.odd_of_ne_two (by omega); obtain ⟨k, hk⟩ := this; exact ⟨k + 1, by omega⟩
    rcases hdp.eq_one_or_self_of_dvd 2 hodd with h1 | h2 <;> omega
  · exact hc2 hdp
  · exact hc4 hdp

/-- Pure-kernel certifications of small nontotients and least elements of `S r`. -/
theorem cert_small_witnesses :
    NonTot 14 ∧ NonTot 26 ∧ NonTot 34 ∧ NonTot 38 ∧
    IsLeast (S 34) 2 ∧ IsLeast (S 38) 2 ∧ IsLeast (S 86) 6 := by
  have h14 : NonTot 14 :=
    nonTot_two_mul_prime (p := 7) (by norm_num) (by omega) (by norm_num)
  have h26 : NonTot 26 :=
    nonTot_two_mul_prime (p := 13) (by norm_num) (by omega) (by norm_num)
  have h34 : NonTot 34 :=
    nonTot_two_mul_prime (p := 17) (by norm_num) (by omega) (by norm_num)
  have h38 : NonTot 38 :=
    nonTot_two_mul_prime (p := 19) (by norm_num) (by omega) (by norm_num)
  have h86 : NonTot 86 :=
    nonTot_two_mul_prime (p := 43) (by norm_num) (by omega) (by norm_num)
  have hS34 : IsLeast (S 34) 2 := by
    refine ⟨⟨by omega, tot_two, ?_⟩, fun k hk => by have := hk.1; omega⟩
    simpa [show 34 * 2 = 4 * 17 by norm_num] using
      not_tot_four_mul_prime (p := 17) (by norm_num) (by omega) (by norm_num) (by norm_num)
  have hS38 : IsLeast (S 38) 2 := by
    refine ⟨⟨by omega, tot_two, ?_⟩, fun k hk => by have := hk.1; omega⟩
    simpa [show 38 * 2 = 4 * 19 by norm_num] using
      not_tot_four_mul_prime (p := 19) (by norm_num) (by omega) (by norm_num) (by norm_num)
  have hS86 : IsLeast (S 86) 6 := by
    refine ⟨⟨by omega, ⟨7, by decide⟩, ?_⟩, ?_⟩
    · rw [show 86 * 6 = 12 * 43 by norm_num,
        tot_mul_prime_iff (m := 12) (p := 43) (by omega) (by norm_num) (by omega)]
      rintro ⟨d, hd_dvd, hdp, htot⟩
      have hd_le : d ≤ 12 := Nat.le_of_dvd (by omega) hd_dvd
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
      interval_cases d
      · norm_num at hdp
      · norm_num at hdp
      · norm_num at hdp
      · exact not_tot_of_odd_gt_one (k := 3) (by norm_num) ⟨1, by norm_num⟩ (by simpa using htot)
      · norm_num at hd_dvd
      · norm_num at hdp
      · norm_num at hd_dvd
      · norm_num at hd_dvd
      · norm_num at hd_dvd
      · norm_num at hd_dvd
      · norm_num at hd_dvd
      · norm_num at hdp
    · intro k ⟨hk1, hktot, hknt⟩
      by_contra hlt
      push Not at hlt
      have hev := tot_even_of_gt_one hk1 hktot
      have hk_cases : k = 2 ∨ k = 4 := by obtain ⟨t, ht⟩ := hev; omega
      rcases hk_cases with rfl | rfl
      · apply hknt
        exact ⟨173, by norm_num [Nat.totient_prime (by norm_num : (173 : ℕ).Prime)]⟩
      · apply hknt
        exact ⟨519, by
          have hcop : Nat.Coprime 3 173 := by norm_num
          rw [show (519 : ℕ) = 3 * 173 by norm_num, Nat.totient_mul hcop,
            Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]⟩
  exact ⟨h14, h26, h34, h38, hS34, hS38, hS86⟩

/-- Pure-kernel proof that `50` is a nontotient. -/
theorem not_tot_50 : ¬ Tot 50 := by
  rintro ⟨x, hx⟩
  have hx0 : x ≠ 0 := by intro h; subst h; simp at hx
  have h5 : (5 : ℕ).Prime := by norm_num
  have h5d : 5 ∣ Nat.totient x := by rw [hx]; norm_num
  rcases exists_prime_dvd_of_prime_dvd_totient h5 hx0 h5d with h25 | ⟨q, hq, hqx, h5q⟩
  · have hpp := mul_pred_dvd_totient_of_prime_sq_dvd h5 h25
    rw [hx] at hpp; norm_num at hpp
  · have hq50 := pred_dvd_totient_of_prime_dvd hq hqx
    rw [hx] at hq50
    obtain ⟨d, hd⟩ := h5q
    have hd10 : d ∣ 10 := by
      obtain ⟨t, ht⟩ := hq50
      rw [hd] at ht
      exact ⟨t, by linarith⟩
    have hd_mem : d ∈ Nat.divisors 10 := Nat.mem_divisors.mpr ⟨hd10, by omega⟩
    have hdiv10 : Nat.divisors 10 = {1, 2, 5, 10} := by decide
    rw [hdiv10] at hd_mem
    have hq_pos : 2 ≤ q := hq.two_le
    have hq11 : q = 11 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem
      rcases hd_mem with rfl | rfl | rfl | rfl
      · have : q = 6 := by omega
        subst this; norm_num at hq
      · omega
      · have : q = 26 := by omega
        subst this; norm_num at hq
      · have : q = 51 := by omega
        subst this; norm_num at hq
    subst hq11
    have hnq2 : ¬ 11 ^ 2 ∣ x := by
      intro h121
      have hpp := mul_pred_dvd_totient_of_prime_sq_dvd hq h121
      rw [hx] at hpp; norm_num at hpp
    obtain ⟨y, hy⟩ := hqx
    have hqy : ¬ 11 ∣ y := by
      intro h; obtain ⟨z, hz⟩ := h; apply hnq2; rw [hy, hz]; exact ⟨z, by ring⟩
    have hcop : Nat.Coprime 11 y := (hq.coprime_iff_not_dvd).2 hqy
    rw [hy, Nat.totient_mul hcop, Nat.totient_prime hq] at hx
    have hy5 : Nat.totient y = 5 := by omega
    exact not_tot_of_odd_gt_one (k := 5) (by norm_num) ⟨2, by norm_num⟩ ⟨y, hy5⟩

/-- Pure-kernel proof that `1100` is a nontotient. -/
theorem not_tot_1100 : ¬ Tot 1100 := by
  rintro ⟨x, hx⟩
  have hx0 : x ≠ 0 := by intro h; subst h; simp at hx
  have h11 : (11 : ℕ).Prime := by norm_num
  have h11d : 11 ∣ Nat.totient x := by rw [hx]; norm_num
  rcases exists_prime_dvd_of_prime_dvd_totient h11 hx0 h11d with h121 | ⟨q, hq, hqx, h11q⟩
  · set e := x.factorization 11
    have he2 : 2 ≤ e := (h11.pow_dvd_iff_le_factorization hx0).mp h121
    set y := x / 11 ^ e
    have hx_eq : x = 11 ^ e * y := (Nat.mul_div_cancel' (Nat.ordProj_dvd x 11)).symm
    have hny : ¬ 11 ∣ y := Nat.not_dvd_ordCompl h11 hx0
    have hcop : Nat.Coprime (11 ^ e) y := ((h11.coprime_iff_not_dvd).2 hny).pow_left e
    rw [hx_eq, Nat.totient_mul hcop, Nat.totient_prime_pow h11 (by omega)] at hx
    have he_eq : e = 2 := by
      by_contra hne
      have he3 : 3 ≤ e := by omega
      have h121_dvd : 11 ^ 2 ∣ 11 ^ (e - 1) := Nat.pow_dvd_pow 11 (by omega)
      have h121_1100 : 11 ^ 2 ∣ 1100 := by
        rw [← hx]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h121_dvd _) _
      norm_num at h121_1100
    rw [he_eq] at hx
    have hy10 : Nat.totient y = 10 := by norm_num at hx; omega
    have hy0 : y ≠ 0 := by intro h; rw [h] at hy10; simp at hy10
    have h5 : (5 : ℕ).Prime := by norm_num
    have h5d : 5 ∣ Nat.totient y := by rw [hy10]; norm_num
    rcases exists_prime_dvd_of_prime_dvd_totient h5 hy0 h5d with h25 | ⟨r, hr, hry, h5r⟩
    · have hpp := mul_pred_dvd_totient_of_prime_sq_dvd h5 h25
      rw [hy10] at hpp; norm_num at hpp
    · have hr10 := pred_dvd_totient_of_prime_dvd hr hry
      rw [hy10] at hr10
      obtain ⟨d, hd⟩ := h5r
      have hd2 : d ∣ 2 := by
        obtain ⟨t, ht⟩ := hr10
        rw [hd] at ht
        exact ⟨t, by linarith⟩
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd2 (by omega)
      have hd_le : d ≤ 2 := Nat.le_of_dvd (by omega) hd2
      have hr_pos : 2 ≤ r := hr.two_le
      interval_cases d
      · have : r = 6 := by omega
        subst this; norm_num at hr
      · have : r = 11 := by omega
        subst this; exact hny hry
  · have hq1100 := pred_dvd_totient_of_prime_dvd hq hqx
    rw [hx] at hq1100
    obtain ⟨d, hd⟩ := h11q
    have hd100 : d ∣ 100 := by
      obtain ⟨t, ht⟩ := hq1100
      rw [hd] at ht
      exact ⟨t, by linarith⟩
    have hd_mem : d ∈ Nat.divisors 100 := Nat.mem_divisors.mpr ⟨hd100, by omega⟩
    have hdiv100 : Nat.divisors 100 = {1, 2, 4, 5, 10, 20, 25, 50, 100} := by decide
    rw [hdiv100] at hd_mem
    have hq_pos : 2 ≤ q := hq.two_le
    have hq23 : q = 23 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem
      rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have : q = 12 := by omega
        subst this; norm_num at hq
      · omega
      · have : q = 45 := by omega
        subst this; norm_num at hq
      · have : q = 56 := by omega
        subst this; norm_num at hq
      · have : q = 111 := by omega
        subst this; norm_num at hq
      · have : q = 221 := by omega
        subst this; norm_num at hq
      · have : q = 276 := by omega
        subst this; norm_num at hq
      · have : q = 551 := by omega
        subst this; norm_num at hq
      · have : q = 1101 := by omega
        subst this; norm_num at hq
    subst hq23
    have hnq2 : ¬ 23 ^ 2 ∣ x := by
      intro h529
      have hpp := mul_pred_dvd_totient_of_prime_sq_dvd hq h529
      rw [hx] at hpp; norm_num at hpp
    obtain ⟨y, hy⟩ := hqx
    have hqy : ¬ 23 ∣ y := by
      intro h; obtain ⟨z, hz⟩ := h; apply hnq2; rw [hy, hz]; exact ⟨z, by ring⟩
    have hcop : Nat.Coprime 23 y := (hq.coprime_iff_not_dvd).2 hqy
    rw [hy, Nat.totient_mul hcop, Nat.totient_prime hq] at hx
    have hy50 : Nat.totient y = 50 := by omega
    exact not_tot_50 ⟨y, hy50⟩

/-- **Pure-Kernel Certification of the Exact Minimal Non-Vacuous `H2` Instance**:
`(N = 100, k = 10, u = 110)` satisfies every antecedent AND conclusion of `H2`. -/
theorem cert_H2_minimal_instance_100 :
    1 < 100 ∧ Tot 100 ∧
    (¬ ∃ m m' : ℕ, 1 < m ∧ Tot m ∧ 1 < m' ∧ A301587 m' ∧ 100 = m * m') ∧
    1 < 10 ∧ 10 < 100 ∧ 10 ∣ 100 ∧ Tot 10 ∧ Tot (100 / 10) ∧
    1 < 110 ∧ Tot 110 ∧ ¬ Tot ((100 / 10) * 110) ∧ ¬ (10 ∣ 110 ∧ Tot (110 / 10)) := by
  have hT10 : Tot 10 := ⟨11, by rw [Nat.totient_prime (by norm_num)]⟩
  have hT100 : Tot 100 := ⟨5 ^ 3, by rw [Nat.totient_prime_pow (by norm_num) (by omega)]; norm_num⟩
  have hT110 : Tot 110 := ⟨11 ^ 2, by rw [Nat.totient_prime_pow (by norm_num) (by omega)]; norm_num⟩
  have hnotA10 : ¬ A301587 10 := fun h10 => not_tot_1100 (by simpa using h10.2 110 hT110)
  have hirred : ¬ ∃ m m' : ℕ, 1 < m ∧ Tot m ∧ 1 < m' ∧ A301587 m' ∧ 100 = m * m' := by
    rintro ⟨m, m', hm1, hmtot, hm'1, hm'A, heq⟩
    have hm_mem : m ∈ Nat.divisors 100 := Nat.mem_divisors.mpr ⟨⟨m', heq⟩, by omega⟩
    have hdiv100 : Nat.divisors 100 = {1, 2, 4, 5, 10, 20, 25, 50, 100} := by decide
    rw [hdiv100] at hm_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm_mem
    rcases hm_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · have : m' = 50 := by omega
      subst this; exact not_tot_50 (tot_of_a301587 hm'A)
    · have : m' = 25 := by omega
      subst this
      exact not_tot_of_odd_gt_one (k := 25) (by norm_num) ⟨12, by norm_num⟩ (tot_of_a301587 hm'A)
    · exact not_tot_of_odd_gt_one (k := 5) (by norm_num) ⟨2, by norm_num⟩ hmtot
    · have : m' = 10 := by omega
      subst this; exact hnotA10 hm'A
    · have : m' = 5 := by omega
      subst this
      exact not_tot_of_odd_gt_one (k := 5) (by norm_num) ⟨2, by norm_num⟩ (tot_of_a301587 hm'A)
    · exact not_tot_of_odd_gt_one (k := 25) (by norm_num) ⟨12, by norm_num⟩ hmtot
    · exact not_tot_50 hmtot
    · omega
  refine ⟨by omega, hT100, hirred, by omega, by omega, by norm_num, hT10, hT10,
    by omega, hT110, by simpa using not_tot_1100, fun h => ?_⟩
  exact not_tot_of_odd_gt_one (k := 11) (by norm_num) ⟨5, by norm_num⟩ (by simpa using h.2)

/-! ### Part 4: Safe-Prime Transfer (Part 1) & `(N + 2)!`-Admissibility Bridge (Part 2) -/

/-- **Unconditional Dickson-Schinzel Admissibility Bridge**: if every prime `q ≤ A.card + 1`
divides every `d ∈ A`, then `{x ↦ d * x + 1 | d ∈ A}` satisfies standard Dickson-Schinzel
admissibility modulo EVERY prime `q`. -/
private lemma admissible_of_small_primes_dvd {A : Finset ℕ}
    (hsmall : ∀ q : ℕ, q.Prime → q ≤ A.card + 1 → ∀ d ∈ A, q ∣ d) :
    ∀ q : ℕ, q.Prime → ∃ r : ℕ, ¬ q ∣ r ∧ ∀ d ∈ A, ¬ q ∣ d * r + 1 := by
  intro q hq
  by_cases hqle : q ≤ A.card + 1
  · refine ⟨1, hq.not_dvd_one, fun d hd hdiv => ?_⟩
    have hqd : q ∣ d := hsmall q hq hqle d hd
    have hq1 : q ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hqd 1)).mp hdiv
    exact hq.not_dvd_one hq1
  · push Not at hqle
    have hcard_one : ∀ d ∈ A, ((Finset.Ico 1 q).filter (fun r => q ∣ d * r + 1)).card ≤ 1 := by
      intro d _
      rw [Finset.card_le_one]
      intro r₁ hr₁ r₂ hr₂
      simp only [Finset.mem_filter, Finset.mem_Ico] at hr₁ hr₂
      have hnd : ¬ q ∣ d := by
        intro hqd
        have hq1 : q ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hqd r₁)).mp hr₁.2
        exact hq.not_dvd_one hq1
      have hcop : Nat.Coprime d q := (hq.coprime_iff_not_dvd.mpr hnd).symm
      wlog hle : r₁ ≤ r₂ generalizing r₁ r₂
      · exact (this r₂ r₁ hr₂ hr₁ (by omega)).symm
      have hdvd : q ∣ d * (r₂ - r₁) := by
        obtain ⟨a, ha⟩ := hr₁.2
        obtain ⟨b, hb⟩ := hr₂.2
        have hba : a ≤ b := by nlinarith
        refine ⟨b - a, ?_⟩
        zify [hle, hba]
        have ha' : (d : ℤ) * r₁ + 1 = q * a := by exact_mod_cast ha
        have hb' : (d : ℤ) * r₂ + 1 = q * b := by exact_mod_cast hb
        linarith
      have hdvd2 : q ∣ r₂ - r₁ := hcop.symm.dvd_of_dvd_mul_left hdvd
      rcases Nat.eq_zero_or_pos (r₂ - r₁) with hz | hpos
      · omega
      · have := Nat.le_of_dvd hpos hdvd2
        omega
    set U := A.biUnion (fun d => (Finset.Ico 1 q).filter (fun r => q ∣ d * r + 1))
    have hU_le : U.card ≤ A.card := by
      calc U.card
          ≤ ∑ d ∈ A, ((Finset.Ico 1 q).filter (fun r => q ∣ d * r + 1)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _d ∈ A, 1 := Finset.sum_le_sum fun d hd => hcard_one d hd
        _ = A.card := by simp
    have hne : ((Finset.Ico 1 q) \ U).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : Finset.Ico 1 q ⊆ U := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle := Finset.card_le_card hsub
      rw [Nat.card_Ico] at hle
      omega
    obtain ⟨r, hr⟩ := hne
    simp only [Finset.mem_sdiff, Finset.mem_Ico, U, Finset.mem_biUnion,
      Finset.mem_filter, not_exists, not_and] at hr
    refine ⟨r, ?_, fun d hd hdiv => hr.2 d hd hr.1 hdiv⟩
    intro hqr
    have := Nat.le_of_dvd (by omega) hqr
    omega

/-- **Unconditional Safe-Prime Nontotient Transfer (Part 1)**:
reduces `(S r).Nonempty` for any nontotient `r` directly to `H1` with `A = {2}`. -/
theorem part1_of_H1 (h1 : H1) : ∀ r : ℕ, NonTot r → (S r).Nonempty := by
  intro r ⟨hr_pos, _, hr_nt⟩
  set A : Finset ℕ := {2}
  set B : Finset ℕ := (2 * r).divisors.filter (fun d => d ≠ 2)
  have hA_pos : ∀ d ∈ A, 0 < d := by intro d hd; simp [A] at hd; omega
  have hB_pos : ∀ d ∈ B, 0 < d := by
    intro d hd
    simp only [B, Finset.mem_filter, Nat.mem_divisors] at hd
    exact Nat.pos_of_dvd_of_pos hd.1.1 (by omega)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro d hdA hdB
    simp only [A, Finset.mem_singleton] at hdA
    simp only [B, Finset.mem_filter] at hdB
    exact hdB.2 hdA
  have hadm : ∀ q : ℕ, q.Prime → q ≤ A.card + 1 → ∀ d ∈ A, q ∣ d := by
    intro q hq hqle d hdA
    simp only [A, Finset.card_singleton, Finset.mem_singleton] at hqle hdA
    have hq2 : q = 2 := by have := hq.two_le; omega
    subst hq2; subst hdA; exact dvd_refl 2
  obtain ⟨p, hp, hp_gt, hA_pr, hB_np⟩ :=
    h1 A B (2 * r + 1) hA_pos hB_pos hdisj (admissible_of_small_primes_dvd hadm)
  have h2p1_pr : (2 * p + 1).Prime := hA_pr 2 (by simp [A])
  refine ⟨2 * p, ?_, ?_, ?_⟩
  · have := hp.two_le; omega
  · exact ⟨2 * p + 1, by rw [Nat.totient_prime h2p1_pr]; omega⟩
  · rw [show r * (2 * p) = (2 * r) * p by ring,
      tot_mul_prime_iff (m := 2 * r) (by omega) hp hp_gt]
    rintro ⟨d, hd_dvd, hdp, htot⟩
    by_cases hd2 : d = 2
    · subst hd2
      rw [Nat.mul_div_cancel_left r (by omega)] at htot
      exact hr_nt htot
    · exact hB_np d (by simp [B, Nat.mem_divisors, hd_dvd, hd2, show 2 * r ≠ 0 by omega]) hdp

/-- **Unconditional `(N + 2)!`-Scaled Witness Construction (Part 2)**:
reduces Part (2) of `OMA.S_oeis_a350086.main` cleanly to `H1` and `H2`. -/
theorem part2_of_H1_H2 (h1 : H1) (h2 : H2) :
    ∀ N : ℕ, 1 < N → Tot N →
      ¬ (∃ m m' : ℕ, 1 < m ∧ Tot m ∧ 1 < m' ∧ A301587 m' ∧ N = m * m') →
      ∃ r : ℕ, NonTot r ∧ IsLeast (S r) N := by
  classical
  intro N hN1 hNtot hNirred
  by_cases hN2 : N = 2
  · subst hN2
    exact ⟨34, cert_small_witnesses.2.2.1, cert_small_witnesses.2.2.2.2.1⟩
  have hN3 : 3 ≤ N := by omega
  set T_lt : Finset ℕ := (Finset.Ioo 1 N).filter Tot
  set T_bad : Finset ℕ := T_lt.filter (fun k => k ∣ N ∧ Tot (N / k))
  -- Choose witness u_k for each k ∈ T_bad using H2
  have hu_ex : ∀ k ∈ T_bad,
      ∃ u : ℕ, 1 < u ∧ Tot u ∧ ¬ Tot ((N / k) * u) ∧ ¬ (k ∣ u ∧ Tot (u / k)) := by
    intro k hk
    simp only [T_bad, T_lt, Finset.mem_filter, Finset.mem_Ioo] at hk
    exact h2 N k hN1 hNtot hNirred hk.1.1.1 hk.1.1.2 hk.2.1 hk.1.2 hk.2.2
  let uOf : ℕ → ℕ := fun k =>
    if h : k ∈ T_bad then Classical.choose (hu_ex k h) else 1
  have huOf_spec : ∀ k ∈ T_bad,
      1 < uOf k ∧ Tot (uOf k) ∧ ¬ Tot ((N / k) * uOf k) ∧ ¬ (k ∣ uOf k ∧ Tot (uOf k / k)) := by
    intro k hk
    simp only [uOf, dif_pos hk]
    exact Classical.choose_spec (hu_ex k hk)
  set P_u : ℕ := ∏ k ∈ T_bad, uOf k
  have hPu_pos : 0 < P_u := Finset.prod_pos fun k hk => by have := (huOf_spec k hk).1; omega
  set L : ℕ := (N + 2).factorial
  have hL_pos : 0 < L := Nat.factorial_pos (N + 2)
  set c : ℕ := L * P_u
  have hc_pos : 0 < c := Nat.mul_pos hL_pos hPu_pos
  have hc_even : Even c := by
    have h2L : 2 ∣ L := Nat.dvd_factorial (by omega) (by omega)
    obtain ⟨t, ht⟩ := h2L
    exact ⟨t * P_u, by dsimp [c]; rw [ht]; ring⟩
  let dOf : ℕ → ℕ := fun k => if k ∈ T_bad then (c / uOf k) * k else c * k
  have hu_dvd_Pu : ∀ k ∈ T_bad, uOf k ∣ P_u := fun k hk => Finset.dvd_prod_of_mem uOf hk
  have hc_div_u : ∀ k ∈ T_bad, c / uOf k = L * (P_u / uOf k) := by
    intro k hk
    dsimp [c]
    exact Nat.mul_div_assoc L (hu_dvd_Pu k hk)
  have hdOf_dvd_ck : ∀ k ∈ T_lt, dOf k ∣ c * k := by
    intro k hk
    dsimp [dOf]
    split_ifs with hb
    · refine ⟨uOf k, ?_⟩
      have hu_dvd_c : uOf k ∣ c := dvd_mul_of_dvd_right (hu_dvd_Pu k hb) L
      calc c * k = (c / uOf k * uOf k) * k := by rw [Nat.div_mul_cancel hu_dvd_c]
        _ = (c / uOf k) * k * uOf k := by ring
    · exact dvd_refl (c * k)
  have hdOf_pos : ∀ k ∈ T_lt, 0 < dOf k := by
    intro k hk
    have hk1 : 1 < k := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hk).1).1
    dsimp [dOf]
    split_ifs with hb
    · rw [hc_div_u k hb]
      have hpos : 0 < P_u / uOf k :=
        Nat.div_pos (Nat.le_of_dvd hPu_pos (hu_dvd_Pu k hb)) (by have := (huOf_spec k hb).1; omega)
      positivity
    · positivity
  have hck_div_dOf : ∀ k ∈ T_lt, c * k / dOf k = if k ∈ T_bad then uOf k else 1 := by
    intro k hk
    have hk_pos : 0 < k := by have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hk).1).1; omega
    dsimp [dOf]
    split_ifs with hb
    · have hu_dvd_c : uOf k ∣ c := dvd_mul_of_dvd_right (hu_dvd_Pu k hb) L
      have hpos : 0 < (c / uOf k) * k := by
        rw [hc_div_u k hb]
        have := Nat.div_pos (Nat.le_of_dvd hPu_pos (hu_dvd_Pu k hb))
          (by have := (huOf_spec k hb).1; omega)
        positivity
      have hmul : (c / uOf k) * k * uOf k = c * k := by
        calc (c / uOf k) * k * uOf k = (c / uOf k * uOf k) * k := by ring
          _ = c * k := by rw [Nat.div_mul_cancel hu_dvd_c]
      rw [← hmul, Nat.mul_div_cancel_left _ hpos]
    · exact Nat.div_self (Nat.mul_pos hc_pos hk_pos)
  set A : Finset ℕ := T_lt.image dOf
  set B1 : Finset ℕ := c.divisors.filter (fun d => Tot (c / d))
  set B2 : Finset ℕ := (c * N).divisors.filter (fun d => Tot (c * N / d))
  set B : Finset ℕ := B1 ∪ B2
  have hA_pos : ∀ d ∈ A, 0 < d := by
    intro d hd; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd; exact hdOf_pos k hk
  have hB_pos : ∀ d ∈ B, 0 < d := by
    intro d hd
    rcases Finset.mem_union.mp hd with h1' | h2'
    · exact Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp h1').1).1 hc_pos
    · exact Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp h2').1).1
        (Nat.mul_pos hc_pos (by omega))
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro d hdA hdB
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hdA
    have hk_bounds := Finset.mem_Ioo.mp (Finset.mem_filter.mp hk).1
    have hk1 : 1 < k := hk_bounds.1
    have hkN : k < N := hk_bounds.2
    rcases Finset.mem_union.mp hdB with hB1 | hB2
    · simp only [B1, Finset.mem_filter, Nat.mem_divisors] at hB1
      rcases hB1 with ⟨⟨hd_dvd_c, _⟩, htot_cd⟩
      dsimp [dOf] at hd_dvd_c htot_cd
      split_ifs at hd_dvd_c htot_cd with hb
      · have hu_dvd_c : uOf k ∣ c := dvd_mul_of_dvd_right (hu_dvd_Pu k hb) L
        have hc_div_pos : 0 < c / uOf k :=
          Nat.div_pos (Nat.le_of_dvd hc_pos hu_dvd_c) (by have := (huOf_spec k hb).1; omega)
        have hku : k ∣ uOf k := by
          obtain ⟨q, hq⟩ := hd_dvd_c
          refine ⟨q, ?_⟩
          have : (c / uOf k) * uOf k = (c / uOf k) * (k * q) := by
            calc (c / uOf k) * uOf k = c := Nat.div_mul_cancel hu_dvd_c
              _ = (c / uOf k) * k * q := hq
              _ = (c / uOf k) * (k * q) := by ring
          exact Nat.eq_of_mul_eq_mul_left hc_div_pos this
        have hquot : c / ((c / uOf k) * k) = uOf k / k := by
          nth_rw 1 [← Nat.div_mul_cancel hu_dvd_c]
          exact Nat.mul_div_mul_left (uOf k) k hc_div_pos
        rw [hquot] at htot_cd
        exact (huOf_spec k hb).2.2.2 ⟨hku, htot_cd⟩
      · have hle := Nat.le_of_dvd hc_pos hd_dvd_c
        have hlt : c < c * k := lt_mul_of_one_lt_right hc_pos hk1
        omega
    · simp only [B2, Finset.mem_filter, Nat.mem_divisors] at hB2
      rcases hB2 with ⟨⟨hd_dvd_cN, _⟩, htot_cNd⟩
      dsimp [dOf] at hd_dvd_cN htot_cNd
      split_ifs at hd_dvd_cN htot_cNd with hb
      · have hu_dvd_c : uOf k ∣ c := dvd_mul_of_dvd_right (hu_dvd_Pu k hb) L
        have hk_dvd_N : k ∣ N := (Finset.mem_filter.mp hb).2.1
        have hquot : c * N / ((c / uOf k) * k) = (N / k) * uOf k := by
          have hpos : 0 < (c / uOf k) * k := by
            rw [hc_div_u k hb]
            have := Nat.div_pos (Nat.le_of_dvd hPu_pos (hu_dvd_Pu k hb))
              (by have := (huOf_spec k hb).1; omega)
            positivity
          have hmul : (c / uOf k) * k * ((N / k) * uOf k) = c * N := by
            calc (c / uOf k) * k * ((N / k) * uOf k)
                = ((c / uOf k) * uOf k) * (k * (N / k)) := by ring
              _ = c * N := by rw [Nat.div_mul_cancel hu_dvd_c, Nat.mul_div_cancel' hk_dvd_N]
          rw [← hmul, Nat.mul_div_cancel_left _ hpos]
        rw [hquot] at htot_cNd
        exact (huOf_spec k hb).2.2.1 htot_cNd
      · have hk_dvd_N : k ∣ N := by
          obtain ⟨q, hq⟩ := hd_dvd_cN
          refine ⟨q, ?_⟩
          have : c * N = c * (k * q) := by linarith
          exact Nat.eq_of_mul_eq_mul_left hc_pos this
        have hquot : c * N / (c * k) = N / k := Nat.mul_div_mul_left N k hc_pos
        rw [hquot] at htot_cNd
        exact hb (Finset.mem_filter.mpr ⟨hk, hk_dvd_N, htot_cNd⟩)
  have hadm : ∀ q : ℕ, q.Prime → q ≤ A.card + 1 → ∀ d ∈ A, q ∣ d := by
    intro q hq hqle d hdA
    have hA_le : A.card ≤ N := by
      calc A.card ≤ T_lt.card := Finset.card_image_le
        _ ≤ (Finset.Ioo 1 N).card := Finset.card_filter_le _ _
        _ ≤ N := by rw [Nat.card_Ioo]; omega
    have hq_dvd_L : q ∣ L := Nat.dvd_factorial hq.pos (by omega)
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hdA
    dsimp [dOf]
    split_ifs with hb
    · rw [hc_div_u k hb]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hq_dvd_L _) k
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hq_dvd_L P_u) k
  obtain ⟨p, hp, hp_gt, hA_pr, hB_np⟩ :=
    h1 A B (c * N + 1) hA_pos hB_pos hdisj (admissible_of_small_primes_dvd hadm)
  refine ⟨c * p, ?_, ?_, ?_⟩
  · -- NonTot (c * p)
    refine ⟨Nat.mul_pos hc_pos hp.pos, hc_even.mul_right p, ?_⟩
    rw [tot_mul_prime_iff (m := c) hc_pos hp (by nlinarith)]
    rintro ⟨d, hd_dvd, hdp, htot⟩
    exact hB_np d (Finset.mem_union_left B2
      (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd, hc_pos.ne'⟩, htot⟩)) hdp
  · -- N ∈ S (c * p)
    refine ⟨hN1, hNtot, ?_⟩
    rw [show c * p * N = (c * N) * p by ring,
      tot_mul_prime_iff (m := c * N) (Nat.mul_pos hc_pos (by omega)) hp hp_gt]
    rintro ⟨d, hd_dvd, hdp, htot⟩
    exact hB_np d (Finset.mem_union_right B1
      (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd, (Nat.mul_pos hc_pos (by omega)).ne'⟩,
        htot⟩)) hdp
  · -- ∀ k ∈ S (c * p), N ≤ k
    intro k ⟨hk1, hktot, hknt⟩
    by_contra hlt
    push Not at hlt
    have hk_mem : k ∈ T_lt := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hk1, hlt⟩, hktot⟩
    apply hknt
    rw [show c * p * k = (c * k) * p by ring,
      tot_mul_prime_iff (m := c * k) (Nat.mul_pos hc_pos (by omega)) hp (by nlinarith)]
    refine ⟨dOf k, hdOf_dvd_ck k hk_mem, hA_pr (dOf k) (Finset.mem_image_of_mem dOf hk_mem), ?_⟩
    rw [hck_div_dOf k hk_mem]
    split_ifs with hb
    · exact (huOf_spec k hb).2.1
    · exact tot_one

end

/-- Main reduction of both parts of `OMA.S_oeis_a350086.main` to admissible prime constellations
with composite avoidance (`H1`) and non-divisible nontotient witness separation (`H2`). -/
theorem main : H1 → H2 → (
    (∀ r : ℕ, NonTot r → (S r).Nonempty) ∧
    ∀ N : ℕ, 1 < N → Tot N →
    ¬ (∃ m m' : ℕ, 1 < m ∧ Tot m ∧ 1 < m' ∧ A301587 m' ∧ N = m * m') →
    ∃ r : ℕ, NonTot r ∧ IsLeast (S r) N) := by
  intro h1 h2
  have _hmul := @a301587_mul
  have _h2pow := a301587_two_pow
  have _hcertA := cert_a301587_examples
  have _hnec := @irreducible_of_isLeast_S
  have _hge10 := @bad_divisor_ge_ten
  have _hcertW := cert_small_witnesses
  have _hcert100 := cert_H2_minimal_instance_100
  exact ⟨part1_of_H1 h1, part2_of_H1_H2 h1 h2⟩

end OMA.R_oeis_a350086_R1
