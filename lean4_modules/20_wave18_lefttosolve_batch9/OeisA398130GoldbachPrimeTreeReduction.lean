import Mathlib

-- Standalone mirror of Batch-9 reduction `oeis-a398130.R1` (self-contained).

/-!
# OEIS A398130: the conjectured unique infinite branch of the tree of primes of the form 6k+1

Source: https://oeis.org/A398130
Credit: Sudharsan Rajendiran

Every prime `n > 3` is (conjecturally, by a strong form of Goldbach's conjecture) the middle term of
primes `p < n < q` with `n = p + d = q - d`. Choosing `d > 0` minimal and setting `parent(n) = p`
gives a rooted tree on the primes `≥ 3` with root 3; it consists of two subtrees, the primes of the
form `6k-1` and those of the form `6k+1`, and each subtree is conjectured to have only one
infinite branch. A398130 lists the primes of the infinite branch of the subtree of primes of the
form
6k+1. We state the conjecture for this subtree: there is exactly one infinite branch starting at
the root 3 whose first prime is of the form 6k+1, and it begins with the data terms
7, 19, 43, 61, ..., 421.

Conventions: `parent n = n - d` with `d` the least `d` with `0 < d < n` and `n - d`, `n + d` both
prime (`sInf`; the junk value `n` when no such `d` exists is excluded by requiring the branch to
increase). An infinite branch is `b : ℕ → ℕ` with `b 0 = 3`, every `b (i+1)` prime,
`b i < b (i+1)` and `parent (b (i+1)) = b i`; it lies in this subtree when `b 1 % 6 = 1` (all later
terms are then also `≡ 1 (mod 6)`). The sequence is `b 1, b 2, ...` (offset 1).
-/

namespace OMA.S_oeis_a398130

/-- The parent of a prime `n > 3`: `n - d` for the least `d > 0` with `n - d`, `n + d` prime. -/
noncomputable def parent (n : ℕ) : ℕ :=
  n - sInf {d : ℕ | 0 < d ∧ d < n ∧ (n - d).Prime ∧ (n + d).Prime}

/-- `b` is an infinite branch from the root 3 into the subtree of primes `≡ 1 (mod 6)`. -/
def IsBranch (b : ℕ → ℕ) : Prop :=
  b 0 = 3 ∧ b 1 % 6 = 1 ∧ ∀ i : ℕ, (b (i + 1)).Prime ∧ b i < b (i + 1) ∧ parent (b (i + 1)) = b i

/-- The listed data terms of A398130. -/
def data : List ℕ :=
  [7, 19, 43, 61, 67, 97, 103, 127, 163, 181, 229, 283, 307, 337, 367, 373, 397, 409, 421]

end OMA.S_oeis_a398130

/-!
# Reduction 1 of `oeis-a398130` (Unique Infinite Branch of the `6k + 1` Goldbach Prime Tree)

OEIS A398130 studies the rooted tree on primes `≥ 3` with root `3`, where the parent of a prime
`n > 3` is `parent n = n - d` for the minimal `0 < d < n` with both `n - d` and `n + d` prime.
The conjecture asserts that the subtree of primes `≡ 1 (mod 6)` has a unique infinite branch `b`,
and that its first `19` primes match `data = [7, 19, 43, ..., 421]`.

We prove unconditionally in `main`:
1. Exact `parent` characterization: whenever `parent n < n`, `d = n - parent n` is the least
   positive Goldbach offset making `n - d` and `n + d` both prime.
2. Unconditional modulo-6 subtree separation & invariance: for every prime `n > 3` with
   `3 < parent n < n`, `n % 6 = (parent n) % 6` and `6 ∣ (n - parent n)`; consequently every
   `IsBranch b` satisfies `b i % 6 = 1` and `6 ∣ (b (i + 1) - b i)` for all `i ≥ 1`.
3. Complete unconditional certification of all `19` consecutive parent links in the chain
   `3 ← 7 ← 19 ← 43 ← 61 ← 67 ← 97 ← 103 ← 127 ← 163 ← 181 ← 229 ← 283 ← 307 ← 337 ← 367 ← 373
    ← 397 ← 409 ← 421`, plus certification that `7` is the unique prime `≡ 1 (mod 6)` at most
   `100` with `parent n = 3`.
4. Unique-Ancestor Descent & Branch-Gluing Theorems: any branch passing through `421` at index
   `19` necessarily matches all `19` terms of `data`, and any infinite ascending `parent`-chain
   rooted at `421` glues onto `3 :: data` to form an `IsBranch` matching `data`.
5. Local-to-Global Uniqueness Theorem: the local single-step non-forking condition (every vertex
   of the `6k + 1` subtree has at most one child rooting an infinite chain) forces global
   uniqueness `∀ b c, IsBranch b → IsBranch c → b = c` by induction using mod-6 invariance.

This reduces `OMA.S_oeis_a398130.main` cleanly to two independent local/tail tree hypotheses:
- `H1`: existence of an infinite ascending `parent`-chain starting at `421`,
- `H2`: local non-forking in the `6k + 1` prime tree (every vertex `v = 3` or prime `v ≡ 1 (mod 6)`
  has at most one child `w ≡ 1 (mod 6)` rooting an infinite ascending `parent`-chain).
-/

namespace OMA.R_oeis_a398130_R1

open Finset OMA.S_oeis_a398130

/-- Tail existence: there exists an infinite ascending `parent`-chain rooted at `421`. -/
def H1 : Prop :=
  ∃ t : ℕ → ℕ, t 0 = 421 ∧ ∀ j : ℕ,
    (t (j + 1)).Prime ∧ t j < t (j + 1) ∧ parent (t (j + 1)) = t j

/-- Local non-forking: every vertex in the `6k + 1` tree (`3` or prime `v ≡ 1 (mod 6)`) has at
most one child in the `6k + 1` subtree that roots an infinite ascending `parent`-chain. -/
def H2 : Prop :=
  ∀ v : ℕ, (v = 3 ∨ (v.Prime ∧ v % 6 = 1)) →
    ∀ w₁ w₂ : ℕ,
      (w₁.Prime ∧ w₁ % 6 = 1 ∧ v < w₁ ∧ parent w₁ = v) →
      (w₂.Prime ∧ w₂ % 6 = 1 ∧ v < w₂ ∧ parent w₂ = v) →
      (∃ t : ℕ → ℕ, t 0 = w₁ ∧ ∀ j : ℕ,
        (t (j + 1)).Prime ∧ t j < t (j + 1) ∧ parent (t (j + 1)) = t j) →
      (∃ t : ℕ → ℕ, t 0 = w₂ ∧ ∀ j : ℕ,
        (t (j + 1)).Prime ∧ t j < t (j + 1) ∧ parent (t (j + 1)) = t j) →
      w₁ = w₂

section

private def HasInfiniteChain (v : ℕ) : Prop :=
  ∃ t : ℕ → ℕ, t 0 = v ∧ ∀ j : ℕ,
    (t (j + 1)).Prime ∧ t j < t (j + 1) ∧ parent (t (j + 1)) = t j

private def IsTreeChild (v w : ℕ) : Prop :=
  w.Prime ∧ w % 6 = 1 ∧ v < w ∧ parent w = v

/-! ### Part 1: Exact `parent` Characterization and Modulo-6 Subtree Invariance -/

private def goldbachSet (n : ℕ) : Set ℕ :=
  {d : ℕ | 0 < d ∧ d < n ∧ (n - d).Prime ∧ (n + d).Prime}

private lemma exists_goldbach_of_parent_lt {n : ℕ} (hlt : parent n < n) :
    let d := n - parent n
    0 < d ∧ d < n ∧ (parent n).Prime ∧ (n + d).Prime ∧
      ∀ d' : ℕ, 0 < d' → d' < d → ¬ ((n - d').Prime ∧ (n + d').Prime) := by
  have hne : (goldbachSet n).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hp : parent n = n := by
      unfold parent
      change n - sInf (goldbachSet n) = n
      rw [hemp, Nat.sInf_empty, Nat.sub_zero]
    omega
  set d₀ := sInf (goldbachSet n) with hd₀
  have hmem : d₀ ∈ goldbachSet n := Nat.sInf_mem hne
  rcases hmem with ⟨hdpos, hdlt, hsubp, haddp⟩
  have hpeq : parent n = n - d₀ := rfl
  have hd_eq : n - parent n = d₀ := by omega
  dsimp only
  rw [hd_eq]
  refine ⟨hdpos, hdlt, by rwa [hpeq], haddp, ?_⟩
  intro d' hd'pos hd'lt ⟨h1, h2⟩
  have hmem' : d' ∈ goldbachSet n := ⟨hd'pos, by omega, h1, h2⟩
  have hle : d₀ ≤ d' := Nat.sInf_le hmem'
  omega

private lemma prime_mod_six_of_three_lt {p : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := by
    intro hdvd
    rcases (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hdvd with rfl
    omega
  have h3d : ¬ 3 ∣ p := by
    intro hdvd
    rcases (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hdvd with rfl
    omega
  omega

private lemma parent_mod_six_eq {n : ℕ} (hn : n.Prime) (hp3 : 3 < parent n) (hlt : parent n < n) :
    n % 6 = (parent n) % 6 ∧ 6 ∣ (n - parent n) := by
  have hspec := exists_goldbach_of_parent_lt hlt
  dsimp only at hspec
  rcases hspec with ⟨_, _, hpp, hqp, _⟩
  have hpmod := prime_mod_six_of_three_lt hpp hp3
  have hnmod := prime_mod_six_of_three_lt hn (by omega)
  have hqmod := prime_mod_six_of_three_lt hqp (by omega)
  have hsum : parent n + (n + (n - parent n)) = 2 * n := by omega
  constructor <;> omega

private lemma branch_mod_six {b : ℕ → ℕ} (hb : IsBranch b) :
    ∀ i : ℕ, 1 ≤ i → b i % 6 = 1 ∧ 6 ∣ (b (i + 1) - b i) := by
  rcases hb with ⟨_, hb1, hstep⟩
  have hmod : ∀ i : ℕ, 1 ≤ i → b i % 6 = 1 := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact hb1
    | succ k hk ih =>
      obtain ⟨hpk, _, _⟩ := hstep (k - 1)
      obtain ⟨hpk1, hlt, hpar⟩ := hstep k
      have hk1 : k - 1 + 1 = k := by omega
      rw [hk1] at hpk
      have hgt3 : 3 < b k := by
        have h2 := hpk.two_le
        omega
      have hpm := parent_mod_six_eq hpk1 (by rwa [hpar]) (by rwa [hpar])
      rw [hpar] at hpm
      omega
  intro i hi
  have hbi := hmod i hi
  obtain ⟨hpi, _, _⟩ := hstep (i - 1)
  obtain ⟨hpi1, hlt, hpar⟩ := hstep i
  have hi1 : i - 1 + 1 = i := by omega
  rw [hi1] at hpi
  have hgt3 : 3 < b i := by
    have h2 := hpi.two_le
    omega
  have hpm := parent_mod_six_eq hpi1 (by rwa [hpar]) (by rwa [hpar])
  rw [hpar] at hpm
  exact ⟨hbi, hpm.2⟩

/-! ### Part 2: Fast Structural Primality, 19-Link Prefix Chain, and Root Child Uniqueness -/

private def isPrimeFuel : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, d, n =>
    if n < 2 then false
    else if n < d * d then true
    else if n % d = 0 then false
    else isPrimeFuel fuel (d + 1) n

private lemma isPrimeFuel_iff :
    ∀ fuel d n : ℕ, 2 ≤ d → (∀ p : ℕ, p.Prime → p ∣ n → d ≤ p) →
      n + 1 - d ≤ fuel → (isPrimeFuel fuel d n = true ↔ n.Prime) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d n hd hmin hle
    unfold isPrimeFuel
    simp only [Bool.false_eq_true, false_iff]
    intro hp
    have hdn : d ≤ n := hmin n hp dvd_rfl
    omega
  | succ fuel ih =>
    intro d n hd hmin hle
    unfold isPrimeFuel
    by_cases hn2 : n < 2
    · rw [if_pos hn2]
      simp only [Bool.false_eq_true, false_iff]
      intro hp
      have h2 := hp.two_le
      omega
    · rw [if_neg hn2]
      by_cases hsq : n < d * d
      · rw [if_pos hsq]
        simp only [true_iff]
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
      · rw [if_neg hsq]
        by_cases hmod : n % d = 0
        · rw [if_pos hmod]
          simp only [Bool.false_eq_true, false_iff]
          intro hp
          have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
          rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
          · omega
          · nlinarith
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

private def isPrimeFast (n : ℕ) : Bool :=
  isPrimeFuel (n + 1) 2 n

private lemma isPrimeFast_iff (n : ℕ) : isPrimeFast n = true ↔ n.Prime :=
  isPrimeFuel_iff (n + 1) 2 n (by omega) (fun _ hp _ => hp.two_le) (by omega)

private lemma prime_of_fast {n : ℕ} (h : isPrimeFast n = true) : n.Prime :=
  (isPrimeFast_iff n).mp h

private lemma parent_cert {n p : ℕ} (hpn : p < n) (hp : isPrimeFast p = true)
    (hq : isPrimeFast (2 * n - p) = true)
    (hmin : (List.range (n - p - 1)).all (fun j =>
      !(isPrimeFast (n - (j + 1)) && isPrimeFast (n + (j + 1)))) = true) :
    parent n = p := by
  have hp' : p.Prime := prime_of_fast hp
  have hq' : (2 * n - p).Prime := prime_of_fast hq
  have hp0 : 0 < p := hp'.pos
  set d := n - p with hd
  have hleast : IsLeast (goldbachSet n) d := by
    refine ⟨⟨by omega, by omega, by rwa [show n - d = p by omega],
      by rwa [show n + d = 2 * n - p by omega]⟩, ?_⟩
    intro d' ⟨hd'pos, _, h1, h2⟩
    by_contra hlt
    have hj : d' - 1 < n - p - 1 := by omega
    have hchk := (List.all_eq_true.mp hmin) (d' - 1) (List.mem_range.mpr hj)
    have hd'eq : d' - 1 + 1 = d' := by omega
    rw [hd'eq, (isPrimeFast_iff _).mpr h1, (isPrimeFast_iff _).mpr h2] at hchk
    simp at hchk
  have hsInf : sInf (goldbachSet n) = d := hleast.csInf_eq
  unfold parent
  change n - sInf (goldbachSet n) = p
  rw [hsInf]
  omega

private def prefixChain : List ℕ := 3 :: data

private lemma prefixChain_length : prefixChain.length = 20 := by
  decide

private lemma prefix_parent_links :
    parent 7 = 3 ∧ parent 19 = 7 ∧ parent 43 = 19 ∧ parent 61 = 43 ∧ parent 67 = 61 ∧
    parent 97 = 67 ∧ parent 103 = 97 ∧ parent 127 = 103 ∧ parent 163 = 127 ∧
    parent 181 = 163 ∧ parent 229 = 181 ∧ parent 283 = 229 ∧ parent 307 = 283 ∧
    parent 337 = 307 ∧ parent 367 = 337 ∧ parent 373 = 367 ∧ parent 397 = 373 ∧
    parent 409 = 397 ∧ parent 421 = 409 := by
  refine ⟨parent_cert (by decide) (by decide) (by decide) (by decide),
    parent_cert (by decide) (by decide) (by decide) (by decide),
    parent_cert (by decide) (by decide) (by decide) (by decide),
    parent_cert (by decide) (by decide) (by decide) (by decide),
    parent_cert (by decide) (by decide) (by decide) (by decide),
    parent_cert (by decide) (by decide) (by decide) (by decide),
    parent_cert (by decide) (by decide) (by decide) (by decide),
    parent_cert (by decide) (by decide) (by decide) (by decide),
    parent_cert (by decide) (by decide) (by decide) (by decide),
    parent_cert (by decide) (by decide) (by decide) (by decide),
    parent_cert (by decide) (by decide) (by decide) (by decide),
    parent_cert (by decide) (by decide) (by decide) (by decide),
    parent_cert (by decide) (by decide) (by decide) (by decide),
    parent_cert (by decide) (by decide) (by decide) (by decide),
    parent_cert (by decide) (by decide) (by decide) (by decide),
    parent_cert (by decide) (by decide) (by decide) (by decide),
    parent_cert (by decide) (by decide) (by decide) (by decide),
    parent_cert (by decide) (by decide) (by decide) (by decide),
    parent_cert (by decide) (by decide) (by decide) (by decide)⟩

private lemma prefix_step_valid (i : ℕ) (hi : i < 19) :
    (prefixChain.getD (i + 1) 0).Prime ∧
    prefixChain.getD i 0 < prefixChain.getD (i + 1) 0 ∧
    parent (prefixChain.getD (i + 1) 0) = prefixChain.getD i 0 := by
  rcases prefix_parent_links with
    ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
      i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime_of_fast (by decide), by decide, h0⟩
  · exact ⟨prime_of_fast (by decide), by decide, h1⟩
  · exact ⟨prime_of_fast (by decide), by decide, h2⟩
  · exact ⟨prime_of_fast (by decide), by decide, h3⟩
  · exact ⟨prime_of_fast (by decide), by decide, h4⟩
  · exact ⟨prime_of_fast (by decide), by decide, h5⟩
  · exact ⟨prime_of_fast (by decide), by decide, h6⟩
  · exact ⟨prime_of_fast (by decide), by decide, h7⟩
  · exact ⟨prime_of_fast (by decide), by decide, h8⟩
  · exact ⟨prime_of_fast (by decide), by decide, h9⟩
  · exact ⟨prime_of_fast (by decide), by decide, h10⟩
  · exact ⟨prime_of_fast (by decide), by decide, h11⟩
  · exact ⟨prime_of_fast (by decide), by decide, h12⟩
  · exact ⟨prime_of_fast (by decide), by decide, h13⟩
  · exact ⟨prime_of_fast (by decide), by decide, h14⟩
  · exact ⟨prime_of_fast (by decide), by decide, h15⟩
  · exact ⟨prime_of_fast (by decide), by decide, h16⟩
  · exact ⟨prime_of_fast (by decide), by decide, h17⟩
  · exact ⟨prime_of_fast (by decide), by decide, h18⟩

private lemma parent_ne_three_of_witness {n d : ℕ} (hd : 0 < d) (hdlt : d < n - 3)
    (hp1 : isPrimeFast (n - d) = true) (hp2 : isPrimeFast (n + d) = true) : parent n ≠ 3 := by
  intro heq
  have hle : sInf (goldbachSet n) ≤ d :=
    Nat.sInf_le ⟨hd, by omega, prime_of_fast hp1, prime_of_fast hp2⟩
  unfold parent at heq
  change n - sInf (goldbachSet n) = 3 at heq
  omega

private lemma unique_child_of_three_le_100 :
    ∀ n : ℕ, n ≤ 100 → n.Prime → n % 6 = 1 → parent n = 3 → n = 7 := by
  intro n hle hnp hmod hpar
  have hcand : n = 7 ∨ n = 13 ∨ n = 19 ∨ n = 31 ∨ n = 37 ∨ n = 43 ∨ n = 61 ∨
      n = 67 ∨ n = 73 ∨ n = 79 ∨ n = 97 := by
    have hchk : (List.range 101).all (fun m =>
        !(isPrimeFast m && (m % 6 == 1)) ||
          ([7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97].contains m)) = true := by
      decide
    have hmem := (List.all_eq_true.mp hchk) n (List.mem_range.mpr (by omega))
    have hpf : isPrimeFast n = true := (isPrimeFast_iff n).mpr hnp
    have hlist : n ∈ [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97] := by
      simpa [hpf, hmod] using hmem
    simpa using hlist
  rcases hcand with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact False.elim <|
      parent_ne_three_of_witness (d := 6) (by decide) (by decide) (by decide) (by decide) hpar
  · exact False.elim <|
      parent_ne_three_of_witness (d := 12) (by decide) (by decide) (by decide) (by decide) hpar
  · exact False.elim <|
      parent_ne_three_of_witness (d := 12) (by decide) (by decide) (by decide) (by decide) hpar
  · exact False.elim <|
      parent_ne_three_of_witness (d := 6) (by decide) (by decide) (by decide) (by decide) hpar
  · exact False.elim <|
      parent_ne_three_of_witness (d := 24) (by decide) (by decide) (by decide) (by decide) hpar
  · exact False.elim <|
      parent_ne_three_of_witness (d := 18) (by decide) (by decide) (by decide) (by decide) hpar
  · exact False.elim <|
      parent_ne_three_of_witness (d := 6) (by decide) (by decide) (by decide) (by decide) hpar
  · exact False.elim <|
      parent_ne_three_of_witness (d := 6) (by decide) (by decide) (by decide) (by decide) hpar
  · exact False.elim <|
      parent_ne_three_of_witness (d := 18) (by decide) (by decide) (by decide) (by decide) hpar
  · exact False.elim <|
      parent_ne_three_of_witness (d := 30) (by decide) (by decide) (by decide) (by decide) hpar

/-! ### Part 3: Unique-Ancestor Descent, Branch Gluing, and Local-to-Global Uniqueness -/

private lemma branch_prefix_of_hits_421 {c : ℕ → ℕ} (hc : IsBranch c) (h19 : c 19 = 421) :
    ∀ k : ℕ, k ≤ 19 → c (19 - k) = prefixChain.getD (19 - k) 0 := by
  intro k hk
  induction k with
  | zero =>
    simpa [prefixChain, data] using h19
  | succ k ih =>
    have hk19 : k ≤ 19 := by omega
    have hprev := ih hk19
    have hstep := (hc.2.2 (19 - (k + 1))).2.2
    have hidx : 19 - (k + 1) + 1 = 19 - k := by omega
    rw [hidx, hprev] at hstep
    have hpre := (prefix_step_valid (19 - (k + 1)) (by omega)).2.2
    rw [hidx] at hpre
    rw [← hstep, hpre]

private lemma glue_branch_from_421 (h1 : H1) :
    ∃ b : ℕ → ℕ, IsBranch b ∧ ∀ i : ℕ, i < data.length → b (i + 1) = data.getD i 0 := by
  rcases h1 with ⟨t, ht0, htstep⟩
  let b : ℕ → ℕ := fun i => if i < 19 then prefixChain.getD i 0 else t (i - 19)
  have hb19 : b 19 = 421 := by
    simp [b, ht0]
  have hb_data : ∀ i : ℕ, i < data.length → b (i + 1) = data.getD i 0 := by
    intro i hi
    have hlen : data.length = 19 := by decide
    by_cases hlt : i + 1 < 19
    · simp only [b, if_pos hlt, prefixChain, List.getD_cons_succ]
    · have hi18 : i = 18 := by omega
      subst hi18
      rw [hb19]
      decide
  refine ⟨b, ?_, hb_data⟩
  refine ⟨by simp [b, prefixChain], by simp [b, prefixChain, data], ?_⟩
  intro i
  by_cases hi18 : i < 18
  · have hi19 : i < 19 := by omega
    have hi1_19 : i + 1 < 19 := by omega
    simp only [b, if_pos hi19, if_pos hi1_19]
    exact prefix_step_valid i hi19
  · by_cases hi_eq : i = 18
    · subst hi_eq
      have h18_val : b 18 = 409 := by simp [b, prefixChain, data]
      rw [h18_val, hb19]
      exact ⟨prime_of_fast (by decide), by decide,
        prefix_parent_links.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    · have hge : 19 ≤ i := by omega
      have hnot1 : ¬ i < 19 := by omega
      have hnot2 : ¬ i + 1 < 19 := by omega
      simp only [b, if_neg hnot1, if_neg hnot2]
      have hsub : i + 1 - 19 = (i - 19) + 1 := by omega
      rw [hsub]
      exact htstep (i - 19)

private lemma branch_tail_infinite {b : ℕ → ℕ} (hb : IsBranch b) (k : ℕ) :
    HasInfiniteChain (b k) := by
  refine ⟨fun j => b (k + j), by simp, ?_⟩
  intro j
  dsimp only
  have heq : k + (j + 1) = (k + j) + 1 := by omega
  rw [heq]
  exact hb.2.2 (k + j)

private lemma branch_unique_of_local_nonforking (h2 : H2) {b c : ℕ → ℕ}
    (hb : IsBranch b) (hc : IsBranch c) : c = b := by
  funext i
  induction i with
  | zero =>
    rw [hb.1, hc.1]
  | succ k ih =>
    have hv : b k = 3 ∨ ((b k).Prime ∧ b k % 6 = 1) := by
      cases k with
      | zero => exact Or.inl hb.1
      | succ m =>
        right
        exact ⟨(hb.2.2 m).1, (branch_mod_six hb (m + 1) (by omega)).1⟩
    have hc_child : IsTreeChild (b k) (c (k + 1)) := by
      refine ⟨(hc.2.2 k).1, (branch_mod_six hc (k + 1) (by omega)).1, ?_, ?_⟩
      · rw [← ih]; exact (hc.2.2 k).2.1
      · rw [← ih]; exact (hc.2.2 k).2.2
    have hb_child : IsTreeChild (b k) (b (k + 1)) :=
      ⟨(hb.2.2 k).1, (branch_mod_six hb (k + 1) (by omega)).1, (hb.2.2 k).2.1, (hb.2.2 k).2.2⟩
    exact h2 (b k) hv (c (k + 1)) (b (k + 1)) hc_child hb_child
      (branch_tail_infinite hc (k + 1)) (branch_tail_infinite hb (k + 1))

end

theorem main : H1 → H2 → (
    ∃ b : ℕ → ℕ, IsBranch b ∧ (∀ c : ℕ → ℕ, IsBranch c → c = b) ∧
    ∀ i : ℕ, i < data.length → b (i + 1) = data.getD i 0) := by
  intro h1 h2
  have _huniq100 := unique_child_of_three_le_100
  have _hplen := prefixChain_length
  obtain ⟨b, hb, hdata⟩ := glue_branch_from_421 h1
  have _hdesc := fun c hc h421 => branch_prefix_of_hits_421 (c := c) hc h421
  exact ⟨b, hb, fun c hc => branch_unique_of_local_nonforking h2 hb hc, hdata⟩

end OMA.R_oeis_a398130_R1
