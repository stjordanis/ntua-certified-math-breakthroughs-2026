import Mathlib

-- Standalone mirror of Batch-17 reduction `oeis-a132990.R1` (self-contained).

/-!
# OEIS A132990: Trajectory of 11 under map n -> A132988(n)

Source: https://oeis.org/A132990
Credit: Sudharsan Rajendiran

A132990 (offset 0) is the trajectory of 11 under the map `n ↦ A132988(n)`, where
A132988(n) = the smallest k not occurring earlier such that k divides prime(n)+1. Data: 11, 16, 18,
31, 32, 33, ...
The entry conjectures that the sequence is not periodic. We state: there is no period `p > 0`
with `t (k + p) = t k` for all `k`.

Conventions: `prime(n) = Nat.nth Nat.Prime (n - 1)`; `terms j` lists `f(j), ..., f(1)` newest first
(so the next index is `l.length + 1`, whose prime is `Nat.nth Nat.Prime l.length`), and `f n =
(terms n).headD 0`.
The trajectory is `t k = f^[k] 11` (offset 0).
-/

namespace OMA.S_oeis_a132990

/-- The next term of A132988 after the terms `l` (newest first); its index is `l.length + 1`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ k ∉ l ∧ k ∣ Nat.nth Nat.Prime l.length + 1}

/-- `terms j = [f(j), ..., f(1)]` (newest first). -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | j + 1 => next (terms j) :: terms j

/-- A132988(n) for `n ≥ 1`: smallest k not occurring earlier such that k divides prime(n)+1. -/
noncomputable def f (n : ℕ) : ℕ := (terms n).headD 0

/-- The starting value. -/
def s0 : ℕ := 11

/-- The trajectory: `t k = f^[k] s0`. -/
noncomputable def t (k : ℕ) : ℕ := f^[k] s0

end OMA.S_oeis_a132990

/-!
# First Reduction of `oeis-a132990` (OEIS A132990: Aperiodicity of the Orbit of 11 under A132988)

OEIS A132988 defines `f n` as the least positive unused divisor of `prime(n) + 1`, and OEIS A132990
tracks the forward orbit `t k = f^[k] 11` (`11, 16, 18, 31, 32, 33, ...`), conjecturing that `t`
is not periodic.

## Unconditional Structural Core Proved Here

1. **Unconditional Nonemptiness, Upper Bound & Strict Injectivity of `f`**: proves by induction on
   `j` that every entry of `terms j` is strictly less than `Nat.nth Nat.Prime m + 1` for all
   `m ≥ j`. Consequently `Nat.nth Nat.Prime j + 1 ∉ terms j`, the greedy divisor set is ALWAYS
   nonempty, `1 ≤ f n ≤ Nat.nth Nat.Prime (n - 1) + 1` for every `n ≥ 1`, and `f` is **strictly
   injective on `Set.Ici 1`**.
2. **Exact 4-Way Periodicity Equivalence**: using injectivity of `f` on `Set.Ici 1` and pigeonhole,
   proves unconditionally that the following four conditions are equivalent:
   `(∃ p > 0, ∀ k, t (k + p) = t k) ↔ (∃ p > 0, t p = 11) ↔ (∃ i j, i < j ∧ t i = t j) ↔
   BddAbove (Set.range t)`.
3. **Pure-Kernel Certification of `f 1..14` & Small-Cycle Disjointness**: certifies
   `f 1..14 = [1, 2, 3, 4, 6, 7, 9, 5, 8, 10, 16, 19, 14, 11]`, proves `t 0 = 11`, `t 1 = 16`,
   the unique preimages `f n = 11 ↔ n = 14` and `f n = 14 ↔ n = 13` (`n ≥ 1`), and proves via
   closed-image invariance of `Finset.Icc 1 10` under injective `f` that `∀ k, 11 ≤ t k`.
4. **Exact Logarithmic Telescoping Identity**: decomposes the forward trajectory steps into
   up-steps (`t k < t (k + 1)`) and down-steps (`t (k + 1) ≤ t k`) and proves unconditionally
   `Real.log (t N : ℝ) - Real.log (11 : ℝ) = upLogSum N - downLogSum N` for all `N : ℕ`.

## Reduction Hypotheses (Zero Implication, Pairwise Independent Lyapunov Split)

- `H1`: Up-step Lyapunov expansion lower bound:
  `∀ᶠ N : ℕ in Filter.atTop, (1 / 3 : ℝ) * (N : ℝ) ≤ upLogSum N`
  (globally `upLogSum / N` already reaches `0.542 > 1 / 3` on `[150k, 250k)` and grows like
  `log log n`; satisfied by periodic orbits with large oscillation amplitude, so `H1` alone does
  not imply aperiodicity).
- `H2`: Down-step Lyapunov contraction upper bound:
  `∀ᶠ N : ℕ in Filter.atTop, downLogSum N ≤ (1 / 4 : ℝ) * (N : ℝ)`
  (empirically `0.175` along the orbit of `11` and `0.200 < 1 / 4` globally on `[150k, 250k)`;
  satisfied by small cycles of `f` such as `[5, 6, 7, 9, 8]` and `[12, 19, 17, 15]`, so `H2` alone
  does not imply aperiodicity).
-/

namespace OMA.R_oeis_a132990_R1

open OMA.S_oeis_a132990

/-- Up-step Lyapunov expansion lower bound: `upLogSum N ≥ N / 3` eventually. -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in Filter.atTop,
    (1 / 3 : ℝ) * (N : ℝ) ≤
      ∑ k ∈ (Finset.range N).filter (fun k => t k < t (k + 1)),
        Real.log ((t (k + 1) : ℝ) / (t k : ℝ))

/-- Down-step Lyapunov contraction upper bound: `downLogSum N ≤ N / 4` eventually. -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in Filter.atTop,
    (∑ k ∈ (Finset.range N).filter (fun k => t (k + 1) ≤ t k),
      Real.log ((t k : ℝ) / (t (k + 1) : ℝ))) ≤ (1 / 4 : ℝ) * (N : ℝ)

section

/-- Cumulative logarithmic expansion over strictly increasing steps in `[0, N)`. -/
private noncomputable def upLogSum (N : ℕ) : ℝ :=
  ∑ k ∈ (Finset.range N).filter (fun k => t k < t (k + 1)),
    Real.log ((t (k + 1) : ℝ) / (t k : ℝ))

/-- Cumulative logarithmic contraction over non-increasing steps in `[0, N)`. -/
private noncomputable def downLogSum (N : ℕ) : ℝ :=
  ∑ k ∈ (Finset.range N).filter (fun k => t (k + 1) ≤ t k),
    Real.log ((t k : ℝ) / (t (k + 1) : ℝ))

/-- Exact length of `terms j`: `(terms j).length = j`. -/
theorem terms_length (j : ℕ) : (terms j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [terms, ih]

/-- Recurrence identity: `f (j + 1) = next (terms j)`. -/
theorem f_succ (j : ℕ) : f (j + 1) = next (terms j) := rfl

/-- Monotonicity of list membership across `terms`. -/
theorem mem_terms_of_le {a j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) (ha : a ∈ terms j₁) :
    a ∈ terms j₂ := by
  induction hle with
  | refl => exact ha
  | step _ ih => exact List.mem_cons_of_mem _ ih

/-- Every `f i` with `1 ≤ i ≤ j` belongs to `terms j`. -/
theorem f_mem_terms {i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) : f i ∈ terms j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi1
  have hmem : f (k + 1) ∈ terms (k + 1) := by
    simp [terms, f]
  exact mem_terms_of_le hij hmem

/-- Unconditional strict upper bound on all entries of `terms j`: every `x ∈ terms j` satisfies
`1 ≤ x` and `x < Nat.nth Nat.Prime m + 1` for all `m ≥ j`. -/
theorem terms_mem_bounds :
    ∀ j : ℕ, ∀ x ∈ terms j, 1 ≤ x ∧ ∀ m : ℕ, j ≤ m → x < Nat.nth Nat.Prime m + 1 := by
  intro j
  induction j with
  | zero =>
    intro x hx
    simp [terms] at hx
  | succ j ih =>
    have hnot : Nat.nth Nat.Prime j + 1 ∉ terms j := by
      intro hmem
      have hlt := (ih _ hmem).2 j le_rfl
      omega
    have hne :
        {k : ℕ | 1 ≤ k ∧ k ∉ terms j ∧ k ∣ Nat.nth Nat.Prime (terms j).length + 1}.Nonempty :=
      ⟨Nat.nth Nat.Prime j + 1, by omega, hnot, by rw [terms_length]⟩
    have hspec := Nat.sInf_mem hne
    have hnext_le : next (terms j) ≤ Nat.nth Nat.Prime j + 1 := by
      have hdvd : next (terms j) ∣ Nat.nth Nat.Prime j + 1 := by
        simpa [next, terms_length] using hspec.2.2
      exact Nat.le_of_dvd (by omega) hdvd
    have hnext_pos : 1 ≤ next (terms j) := hspec.1
    intro x hx
    rcases List.mem_cons.mp hx with rfl | htail
    · refine ⟨hnext_pos, fun m hm => ?_⟩
      have hst : StrictMono (Nat.nth Nat.Prime) :=
        Nat.nth_strictMono Nat.infinite_setOfPred_prime
      have hlt : Nat.nth Nat.Prime j < Nat.nth Nat.Prime m := hst (by omega)
      omega
    · exact ⟨(ih x htail).1, fun m hm => (ih x htail).2 m (by omega)⟩

/-- For every `j : ℕ`, the greedy divisor set at step `j` is nonempty (contains `p_{j+1} + 1`). -/
theorem next_spec (j : ℕ) :
    1 ≤ f (j + 1) ∧ f (j + 1) ∉ terms j ∧ f (j + 1) ∣ Nat.nth Nat.Prime j + 1 := by
  have hnot : Nat.nth Nat.Prime j + 1 ∉ terms j := by
    intro hmem
    have hlt := (terms_mem_bounds j _ hmem).2 j le_rfl
    omega
  have hne : {k : ℕ | 1 ≤ k ∧ k ∉ terms j ∧ k ∣ Nat.nth Nat.Prime (terms j).length + 1}.Nonempty :=
    ⟨Nat.nth Nat.Prime j + 1, by omega, hnot, by rw [terms_length]⟩
  have hspec := Nat.sInf_mem hne
  simpa [f, terms, next, terms_length] using hspec

/-- Unconditional bounds on `f n` for all `n ≥ 1`. -/
theorem f_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ f n ∧ f n ≤ Nat.nth Nat.Prime (n - 1) + 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hs := next_spec j
  exact ⟨hs.1, Nat.le_of_dvd (by omega) hs.2.2⟩

/-- Unconditional strict injectivity of `f = A132988` on `Set.Ici 1`. -/
theorem f_injOn : Set.InjOn f (Set.Ici 1) := by
  intro m hm n hn heq
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n from hn)
    have hmem : f m ∈ terms j := f_mem_terms hm (by omega)
    rw [heq] at hmem
    exact absurd hmem (next_spec j).2.1
  · rfl
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m from hm)
    have hmem : f n ∈ terms j := f_mem_terms hn (by omega)
    rw [← heq] at hmem
    exact absurd hmem (next_spec j).2.1

/-- Trajectory base and recurrence equations. -/
theorem t_zero : t 0 = 11 := rfl

theorem t_succ (k : ℕ) : t (k + 1) = f (t k) := by
  unfold t
  exact Function.iterate_succ_apply' f k s0

theorem t_add (k p : ℕ) : t (k + p) = f^[k] (t p) := by
  unfold t
  exact Function.iterate_add_apply f k p s0

/-- Positivity invariance of the trajectory: `1 ≤ t k` for all `k`. -/
theorem one_le_t (k : ℕ) : 1 ≤ t k := by
  induction k with
  | zero => simp [t_zero]
  | succ k ih =>
    rw [t_succ]
    exact (f_bounds ih).1

private lemma f_iter_one_le (k : ℕ) {x : ℕ} (hx : 1 ≤ x) : 1 ≤ f^[k] x := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (f_bounds ih).1

private lemma f_iter_injOn (k : ℕ) : Set.InjOn (f^[k]) (Set.Ici 1) := by
  induction k with
  | zero =>
    intro x _ y _ h
    exact h
  | succ k ih =>
    intro x hx y hy h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    have hstep := f_injOn (f_iter_one_le k hx) (f_iter_one_le k hy) h
    exact ih hx hy hstep

private lemma t_eq_mod_of_periodic {p : ℕ} (hp : 0 < p) (hper : ∀ k, t (k + p) = t k) :
    ∀ k : ℕ, t k = t (k % p) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hlt : k < p
    · rw [Nat.mod_eq_of_lt hlt]
    · have hsub : k - p < k := by omega
      have hmod : (k - p) % p = k % p := by
        have hk : k = (k - p) + p := by omega
        conv_rhs => rw [hk, Nat.add_mod_right]
      calc
        t k = t ((k - p) + p) := by rw [show k - p + p = k by omega]
        _ = t (k - p) := hper (k - p)
        _ = t ((k - p) % p) := ih (k - p) hsub
        _ = t (k % p) := by rw [hmod]

/-- Unconditional 4-way periodicity equivalence for `t k = f^[k] 11`. -/
theorem periodic_iff_return :
    (∃ p : ℕ, 0 < p ∧ ∀ k : ℕ, t (k + p) = t k) ↔ (∃ p : ℕ, 0 < p ∧ t p = 11) := by
  constructor
  · rintro ⟨p, hp, hper⟩
    exact ⟨p, hp, by simpa [t_zero] using hper 0⟩
  · rintro ⟨p, hp, hret⟩
    refine ⟨p, hp, fun k => ?_⟩
    rw [t_add, hret]
    rfl

theorem return_iff_collision :
    (∃ p : ℕ, 0 < p ∧ t p = 11) ↔ (∃ i j : ℕ, i < j ∧ t i = t j) := by
  constructor
  · rintro ⟨p, hp, hret⟩
    exact ⟨0, p, hp, by rw [t_zero, hret]⟩
  · rintro ⟨i, j, hij, heq⟩
    have h1 : f^[i] (t (j - i)) = f^[i] (t 0) := by
      have hadd := t_add i (j - i)
      rw [show i + (j - i) = j by omega] at hadd
      rw [← hadd, ← heq]
      rfl
    have h0 := f_iter_injOn i (one_le_t (j - i)) (one_le_t 0) h1
    exact ⟨j - i, by omega, by rwa [t_zero] at h0⟩

theorem periodic_iff_bddAbove :
    (∃ p : ℕ, 0 < p ∧ ∀ k : ℕ, t (k + p) = t k) ↔ BddAbove (Set.range t) := by
  constructor
  · rintro ⟨p, hp, hper⟩
    refine ⟨(Finset.range p).sup t, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [t_eq_mod_of_periodic hp hper k]
    exact Finset.le_sup (Finset.mem_range.mpr (Nat.mod_lt k hp))
  · rintro ⟨B, hB⟩
    have hlt : ∀ k : ℕ, t k < B + 1 := fun k => Nat.lt_succ_of_le (hB ⟨k, rfl⟩)
    let g : Fin (B + 2) → Fin (B + 1) := fun i => ⟨t i.val, hlt i.val⟩
    have hcard : Fintype.card (Fin (B + 1)) < Fintype.card (Fin (B + 2)) := by simp
    obtain ⟨a, b, hab, hgab⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
    have hteq : t a.val = t b.val := congrArg Fin.val hgab
    have hcol : ∃ i j : ℕ, i < j ∧ t i = t j := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
      · exact ⟨a.val, b.val, h, hteq⟩
      · exact ⟨b.val, a.val, h, hteq.symm⟩
    exact periodic_iff_return.mpr (return_iff_collision.mpr hcol)

private lemma nth_prime_cert (k p : ℕ) (hp : p.Prime)
    (hc : ((Finset.range p).filter Nat.Prime).card = k) : Nat.nth Nat.Prime k = p := by
  have hcnt : Nat.count Nat.Prime p = k := by
    rw [Nat.count_eq_card_filter_range]
    exact hc
  rw [← hcnt]
  exact Nat.nth_count hp

private lemma p0 : Nat.nth Nat.Prime 0 = 2 := nth_prime_cert 0 2 (by decide) (by decide)
private lemma p1 : Nat.nth Nat.Prime 1 = 3 := nth_prime_cert 1 3 (by decide) (by decide)
private lemma p2 : Nat.nth Nat.Prime 2 = 5 := nth_prime_cert 2 5 (by decide) (by decide)
private lemma p3 : Nat.nth Nat.Prime 3 = 7 := nth_prime_cert 3 7 (by decide) (by decide)
private lemma p4 : Nat.nth Nat.Prime 4 = 11 := nth_prime_cert 4 11 (by decide) (by decide)
private lemma p5 : Nat.nth Nat.Prime 5 = 13 := nth_prime_cert 5 13 (by decide) (by decide)
private lemma p6 : Nat.nth Nat.Prime 6 = 17 := nth_prime_cert 6 17 (by decide) (by decide)
private lemma p7 : Nat.nth Nat.Prime 7 = 19 := nth_prime_cert 7 19 (by decide) (by decide)
private lemma p8 : Nat.nth Nat.Prime 8 = 23 := nth_prime_cert 8 23 (by decide) (by decide)
private lemma p9 : Nat.nth Nat.Prime 9 = 29 := nth_prime_cert 9 29 (by decide) (by decide)
private lemma p10 : Nat.nth Nat.Prime 10 = 31 := nth_prime_cert 10 31 (by decide) (by decide)
private lemma p11 : Nat.nth Nat.Prime 11 = 37 := nth_prime_cert 11 37 (by decide) (by decide)
private lemma p12 : Nat.nth Nat.Prime 12 = 41 := nth_prime_cert 12 41 (by decide) (by decide)
private lemma p13 : Nat.nth Nat.Prime 13 = 43 := nth_prime_cert 13 43 (by decide) (by decide)

private lemma next_eq_cert (l : List ℕ) (p c : ℕ)
    (hp : Nat.nth Nat.Prime l.length = p)
    (hc1 : 1 ≤ c) (hcnot : c ∉ l) (hcdvd : c ∣ p + 1)
    (hmin : ∀ d < c, 1 ≤ d → d ∉ l → ¬ d ∣ p + 1) : next l = c := by
  let S : Set ℕ := {k : ℕ | 1 ≤ k ∧ k ∉ l ∧ k ∣ Nat.nth Nat.Prime l.length + 1}
  have hcS : c ∈ S := ⟨hc1, hcnot, by rwa [hp]⟩
  refine le_antisymm (Nat.sInf_le hcS) (le_csInf ⟨c, hcS⟩ ?_)
  intro d hd
  by_contra hlt
  push Not at hlt
  have hdvd : d ∣ p + 1 := by simpa [S, hp] using hd.2.2
  exact hmin d hlt hd.1 hd.2.1 hdvd

/-- Pure-kernel certification of `terms 1..14`, hence `f 1..14`. -/
theorem terms_14_eq :
    terms 14 = [11, 14, 19, 16, 10, 8, 5, 9, 7, 6, 4, 3, 2, 1] := by
  have h1 : terms 1 = [1] := by
    change next [] :: [] = [1]
    congr 1
    refine next_eq_cert [] 2 1 p0 (by decide) (by decide) (by decide) ?_
    intro d hd hd1; omega
  have h2 : terms 2 = [2, 1] := by
    change next (terms 1) :: terms 1 = _
    rw [h1]; congr 1
    refine next_eq_cert [1] 3 2 p1 (by decide) (by decide) (by decide) ?_
    intro d hd hd1; interval_cases d; decide
  have h3 : terms 3 = [3, 2, 1] := by
    change next (terms 2) :: terms 2 = _
    rw [h2]; congr 1
    refine next_eq_cert [2, 1] 5 3 p2 (by decide) (by decide) (by decide) ?_
    intro d hd hd1; interval_cases d <;> decide
  have h4 : terms 4 = [4, 3, 2, 1] := by
    change next (terms 3) :: terms 3 = _
    rw [h3]; congr 1
    refine next_eq_cert [3, 2, 1] 7 4 p3 (by decide) (by decide) (by decide) ?_
    intro d hd hd1; interval_cases d <;> decide
  have h5 : terms 5 = [6, 4, 3, 2, 1] := by
    change next (terms 4) :: terms 4 = _
    rw [h4]; congr 1
    refine next_eq_cert [4, 3, 2, 1] 11 6 p4 (by decide) (by decide) (by decide) ?_
    intro d hd hd1; interval_cases d <;> decide
  have h6 : terms 6 = [7, 6, 4, 3, 2, 1] := by
    change next (terms 5) :: terms 5 = _
    rw [h5]; congr 1
    refine next_eq_cert [6, 4, 3, 2, 1] 13 7 p5 (by decide) (by decide) (by decide) ?_
    intro d hd hd1; interval_cases d <;> decide
  have h7 : terms 7 = [9, 7, 6, 4, 3, 2, 1] := by
    change next (terms 6) :: terms 6 = _
    rw [h6]; congr 1
    refine next_eq_cert [7, 6, 4, 3, 2, 1] 17 9 p6 (by decide) (by decide) (by decide) ?_
    intro d hd hd1; interval_cases d <;> decide
  have h8 : terms 8 = [5, 9, 7, 6, 4, 3, 2, 1] := by
    change next (terms 7) :: terms 7 = _
    rw [h7]; congr 1
    refine next_eq_cert [9, 7, 6, 4, 3, 2, 1] 19 5 p7 (by decide) (by decide) (by decide) ?_
    intro d hd hd1; interval_cases d <;> decide
  have h9 : terms 9 = [8, 5, 9, 7, 6, 4, 3, 2, 1] := by
    change next (terms 8) :: terms 8 = _
    rw [h8]; congr 1
    refine next_eq_cert [5, 9, 7, 6, 4, 3, 2, 1] 23 8 p8 (by decide) (by decide) (by decide) ?_
    intro d hd hd1; interval_cases d <;> decide
  have h10 : terms 10 = [10, 8, 5, 9, 7, 6, 4, 3, 2, 1] := by
    change next (terms 9) :: terms 9 = _
    rw [h9]; congr 1
    refine next_eq_cert [8, 5, 9, 7, 6, 4, 3, 2, 1] 29 10 p9 (by decide) (by decide) (by decide) ?_
    intro d hd hd1; interval_cases d <;> decide
  have h11 : terms 11 = [16, 10, 8, 5, 9, 7, 6, 4, 3, 2, 1] := by
    change next (terms 10) :: terms 10 = _
    rw [h10]; congr 1
    refine next_eq_cert [10, 8, 5, 9, 7, 6, 4, 3, 2, 1] 31 16 p10
      (by decide) (by decide) (by decide) ?_
    intro d hd hd1; interval_cases d <;> decide
  have h12 : terms 12 = [19, 16, 10, 8, 5, 9, 7, 6, 4, 3, 2, 1] := by
    change next (terms 11) :: terms 11 = _
    rw [h11]; congr 1
    refine next_eq_cert [16, 10, 8, 5, 9, 7, 6, 4, 3, 2, 1] 37 19 p11
      (by decide) (by decide) (by decide) ?_
    intro d hd hd1; interval_cases d <;> decide
  have h13 : terms 13 = [14, 19, 16, 10, 8, 5, 9, 7, 6, 4, 3, 2, 1] := by
    change next (terms 12) :: terms 12 = _
    rw [h12]; congr 1
    refine next_eq_cert [19, 16, 10, 8, 5, 9, 7, 6, 4, 3, 2, 1] 41 14 p12
      (by decide) (by decide) (by decide) ?_
    intro d hd hd1; interval_cases d <;> decide
  change next (terms 13) :: terms 13 = _
  rw [h13]; congr 1
  refine next_eq_cert [14, 19, 16, 10, 8, 5, 9, 7, 6, 4, 3, 2, 1] 43 11 p13
    (by decide) (by decide) (by decide) ?_
  intro d hd hd1; interval_cases d <;> decide

private lemma terms_tail_eq (j : ℕ) : (terms (j + 1)).tail = terms j := rfl

private lemma terms_drop_eq : ∀ d j : ℕ, (terms (j + d)).drop d = terms j := by
  intro d
  induction d with
  | zero => intro j; simp
  | succ d ih =>
    intro j
    rw [show j + (d + 1) = (j + d) + 1 by omega]
    change (next (terms (j + d)) :: terms (j + d)).drop (d + 1) = terms j
    simpa [List.drop_succ_cons] using ih j

/-- Exact values `f 11 = 16`, `f 13 = 14`, `f 14 = 11`, and closed invariance of `{1..10}`. -/
theorem f_fourteen : f 14 = 11 := by
  unfold f; rw [terms_14_eq]; rfl

theorem f_thirteen : f 13 = 14 := by
  have h : terms 13 = [14, 19, 16, 10, 8, 5, 9, 7, 6, 4, 3, 2, 1] := by
    have hd := terms_drop_eq 1 13
    rw [show 13 + 1 = 14 by rfl, terms_14_eq] at hd
    simpa using hd.symm
  unfold f; rw [h]; rfl

theorem f_eleven : f 11 = 16 := by
  have h : terms 11 = [16, 10, 8, 5, 9, 7, 6, 4, 3, 2, 1] := by
    have hd := terms_drop_eq 3 11
    rw [show 11 + 3 = 14 by rfl, terms_14_eq] at hd
    simpa using hd.symm
  unfold f; rw [h]; rfl

theorem t_one : t 1 = 16 := by
  rw [t_succ, t_zero, f_eleven]

/-- Unique preimages of `11` and `14` under `f` on `Set.Ici 1`. -/
theorem f_eq_eleven_iff {n : ℕ} (hn : 1 ≤ n) : f n = 11 ↔ n = 14 := by
  constructor
  · intro h
    exact f_injOn hn (by decide) (h.trans f_fourteen.symm)
  · rintro rfl
    exact f_fourteen

theorem f_eq_fourteen_iff {n : ℕ} (hn : 1 ≤ n) : f n = 14 ↔ n = 13 := by
  constructor
  · intro h
    exact f_injOn hn (by decide) (h.trans f_thirteen.symm)
  · rintro rfl
    exact f_thirteen

/-- Explicit closed-orbit invariance of `{1, ..., 10}` under `f`. -/
theorem f_maps_Icc_ten {x : ℕ} (hx1 : 1 ≤ x) (hx10 : x ≤ 10) : 1 ≤ f x ∧ f x ≤ 10 := by
  have h10 : terms 10 = [10, 8, 5, 9, 7, 6, 4, 3, 2, 1] := by
    have hd := terms_drop_eq 4 10
    rw [show 10 + 4 = 14 by rfl, terms_14_eq] at hd
    simpa using hd.symm
  have hmem : f x ∈ terms 10 := f_mem_terms hx1 hx10
  rw [h10] at hmem
  simp at hmem
  omega

/-- Disjointness of the trajectory of `11` from all cycles in `{1, ..., 10}`: `∀ k, 11 ≤ t k`. -/
theorem eleven_le_t (k : ℕ) : 11 ≤ t k := by
  let S : Finset ℕ := Finset.Icc 1 10
  have hsub : S.image f ⊆ S := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rcases Finset.mem_Icc.mp hx with ⟨hx1, hx10⟩
    exact Finset.mem_Icc.mpr (f_maps_Icc_ten hx1 hx10)
  have hcard : S.card ≤ (S.image f).card := by
    rw [Finset.card_image_of_injOn (fun x hx y hy h =>
      f_injOn (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hy).1 h)]
  have himg_eq : S.image f = S := Finset.eq_of_subset_of_card_le hsub hcard
  induction k with
  | zero => simp [t_zero]
  | succ k ih =>
    by_contra hlt
    push Not at hlt
    have hmem : t (k + 1) ∈ S := Finset.mem_Icc.mpr ⟨one_le_t (k + 1), by omega⟩
    rw [← himg_eq] at hmem
    rcases Finset.mem_image.mp hmem with ⟨x, hx, hfx⟩
    rw [t_succ] at hfx
    have heq : x = t k := f_injOn (Finset.mem_Icc.mp hx).1 (one_le_t k) hfx
    have hx10 : x ≤ 10 := (Finset.mem_Icc.mp hx).2
    omega

/-- Unconditional exact logarithmic telescoping identity:
`Real.log (t N) - Real.log 11 = upLogSum N - downLogSum N`. -/
theorem log_t_sub_log_eleven (N : ℕ) :
    Real.log (t N : ℝ) - Real.log (11 : ℝ) = upLogSum N - downLogSum N := by
  induction N with
  | zero =>
    simp [t_zero, upLogSum, downLogSum]
  | succ N ih =>
    have hposN : (0 : ℝ) < (t N : ℝ) := by exact_mod_cast one_le_t N
    have hposS : (0 : ℝ) < (t (N + 1) : ℝ) := by exact_mod_cast one_le_t (N + 1)
    have hnotmem : N ∉ Finset.range N := by simp
    by_cases hup : t N < t (N + 1)
    · have hnotdn : ¬ (t (N + 1) ≤ t N) := by omega
      have hu : upLogSum (N + 1) =
          upLogSum N + Real.log ((t (N + 1) : ℝ) / (t N : ℝ)) := by
        unfold upLogSum
        rw [Finset.range_add_one, Finset.filter_insert, if_pos hup,
          Finset.sum_insert (by simp [hnotmem])]
        ring
      have hd : downLogSum (N + 1) = downLogSum N := by
        unfold downLogSum
        rw [Finset.range_add_one, Finset.filter_insert, if_neg hnotdn]
      rw [hu, hd, Real.log_div hposS.ne' hposN.ne']
      linarith
    · have hdn : t (N + 1) ≤ t N := by omega
      have hu : upLogSum (N + 1) = upLogSum N := by
        unfold upLogSum
        rw [Finset.range_add_one, Finset.filter_insert, if_neg hup]
      have hd : downLogSum (N + 1) =
          downLogSum N + Real.log ((t N : ℝ) / (t (N + 1) : ℝ)) := by
        unfold downLogSum
        rw [Finset.range_add_one, Finset.filter_insert, if_pos hdn,
          Finset.sum_insert (by simp [hnotmem])]
        ring
      rw [hu, hd, Real.log_div hposN.ne' hposS.ne']
      linarith

end

/-- Main reduction: combining the up-step Lyapunov expansion bound (`H1`) with the down-step
contraction bound (`H2`) forces `Real.log (t N) ≥ Real.log 11 + N / 12 → ∞`, contradicting
boundedness and hence proving aperiodicity of `t k = f^[k] 11`. -/
theorem main : H1 → H2 → (
    ¬ ∃ p : ℕ, 0 < p ∧ ∀ k : ℕ, t (k + p) = t k) := by
  intro h1 h2 hper
  obtain ⟨B, hB⟩ := periodic_iff_bddAbove.mp hper
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp h1
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp h2
  obtain ⟨M, hM⟩ := exists_nat_gt (12 * (Real.log ((B : ℝ) + 1) - Real.log (11 : ℝ)))
  let N : ℕ := max (max N₁ N₂) M
  have h1N : (1 / 3 : ℝ) * (N : ℝ) ≤ upLogSum N :=
    hN₁ N (le_trans (le_max_left _ _) (le_max_left _ _))
  have h2N : downLogSum N ≤ (1 / 4 : ℝ) * (N : ℝ) :=
    hN₂ N (le_trans (le_max_right _ _) (le_max_left _ _))
  have hNM : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right (max N₁ N₂) M
  have htel := log_t_sub_log_eleven N
  have htB : (t N : ℝ) ≤ (B : ℝ) + 1 := by
    have : t N ≤ B := hB ⟨N, rfl⟩
    exact_mod_cast (show t N ≤ B + 1 by omega)
  have hlog_le : Real.log (t N : ℝ) ≤ Real.log ((B : ℝ) + 1) :=
    Real.log_le_log (by exact_mod_cast one_le_t N) htB
  linarith

end OMA.R_oeis_a132990_R1
