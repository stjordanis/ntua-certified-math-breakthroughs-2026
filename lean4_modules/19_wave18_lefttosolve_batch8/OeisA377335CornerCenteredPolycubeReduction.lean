import Mathlib

-- Standalone mirror of Batch-8 reduction `oeis-a377335.R1` (self-contained).

/-!
# OEIS A377335: fully symmetric polycubes with 8n cells centered at a cube corner

Source: https://oeis.org/A377335
Credit: Sudharsan Rajendiran

A377335(n) is the number of polycubes with `8n` cells that have full symmetry (all 48
isometries of the cube, class G) and whose rotation point of the symmetries is the common corner
of 8 cells (cells that may or may not belong to the polycube). Pontus von Brömssen conjectured
that `a(n) < a(n-1)` if and only if `n ≡ 2 (mod 3)`. We state this for every `n ≥ 2` (the
range where `a(n-1)` is defined, offset 1).

Conventions: a unit cube is indexed by its lowest corner, a point of `ℤ³` (written
`Fin 3 → ℤ`), and two cubes are face-adjacent when their indices are at L1 distance 1. A
polycube is a finite, nonempty set of cubes that is connected under face adjacency. The 48
symmetries of the cube act on indices as signed permutations of the coordinates,
`v ↦ (i ↦ s i * v (σ i))` with `s i = ±1`. A polycube has full symmetry when its image under
each of them is a translate of itself; such a polycube equals up to translation all of its
images, so these are counted as translation classes, each represented by its unique translate
whose coordinates are all nonnegative and each attain the value `0`. The center of symmetry is
a cube corner exactly when the point reflection `v ↦ -v` maps the polycube to its translate by
a vector `t` with all coordinates odd (the reflection through a corner `p` sends cube `v` to cube
`2p - 1 - v`, while the reflection through a cube center sends it to `2p - v`).
-/

namespace OMA.S_oeis_a377335

/-- Face adjacency of unit cubes indexed by `ℤ³`. -/
def adj : SimpleGraph (Fin 3 → ℤ) :=
  SimpleGraph.fromRel fun u v => ∑ i, |u i - v i| = 1

/-- The signed coordinate permutation `v ↦ (i ↦ s i * v (σ i))`. -/
def act (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤ) (v : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun i => s i * v (σ i)

/-- `S` is a normalized polycube of size `n` with full symmetry. -/
def IsFull (n : ℕ) (S : Finset (Fin 3 → ℤ)) : Prop :=
  S.card = n ∧ (adj.induce (S : Set (Fin 3 → ℤ))).Connected ∧
    (∀ v ∈ S, ∀ i, 0 ≤ v i) ∧ (∀ i, ∃ v ∈ S, v i = 0) ∧
    ∀ (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤ), (∀ i, s i = 1 ∨ s i = -1) →
      ∃ t : Fin 3 → ℤ, S.image (act σ s) = S.image (fun v => v + t)

/-- The center of symmetry of `S` is a cube corner. -/
def CornerCentered (S : Finset (Fin 3 → ℤ)) : Prop :=
  ∃ t : Fin 3 → ℤ, (∀ i, Odd (t i)) ∧
    S.image (act 1 (fun _ => -1)) = S.image (fun v => v + t)

/-- A377335(n): the number of fully symmetric polycubes with `8n` cells centered at a corner. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {S : Finset (Fin 3 → ℤ) | IsFull (8 * n) S ∧ CornerCentered S}

end OMA.S_oeis_a377335

/-!
# Reduction 1 of `oeis-a377335` (`O_h`-Symmetric Corner-Centered Polycubes)

OEIS A377335 counts normalized fully symmetric (all `48` signed coordinate permutations of the
octahedral group `O_h`) connected polycubes `S ⊆ ℤ³` of cardinality `8 * n` whose center of
symmetry is a cube corner, conjecturing (Pontus von Brömssen) that for every `n ≥ 2`,
`a n < a (n - 1) ↔ n % 3 = 2`.

We prove unconditionally in `main`:
1. Full `O_h` Cube-Symmetry Coordinate-Box Structure: every `S` satisfying `IsFull (8 * n) S` and
   `CornerCentered S` (`n ≥ 1`) is strictly permutation-invariant and lies inside a uniform odd-edge
   cube `[0, m]³` (`m ≥ 1` odd, unique center shift `t = (-m, -m, -m)`), with `m < 8 * n`, proving
   unconditional finiteness of `{S | IsFull (8 * n) S ∧ CornerCentered S}` for all `n ≥ 1`.
2. Centered Odd-Lattice `O_h`-Orbit Classification: shifting via `u v i = 2 * v i - m` maps `S`
   bijectively and graph-isomorphically onto an `O_h`-invariant subset `U ⊆ (2ℤ + 1)³` whose
   `O_h`-orbits partition `U` into orbits of exact cardinality `8` (diagonal `|x| = |y| = |z|`),
   `24` (two equal magnitudes), or `48` (three distinct magnitudes), yielding the exact orbit-count
   identity `n = d₈ + 3 d₂₄ + 6 d₄₈`.
3. Inter-Orbit Adjacency Obstruction Theorems on `(2ℤ + 1)³`:
   - no two distinct `8`-cell orbits share a face-adjacent pair,
   - a single `8`-cell orbit `D_r` is connected iff `r = 1` (the `2 × 2 × 2` cube),
   - no single `24`-cell orbit is connected (its absolute-value vector is edge-invariant),
   - every `24`-cell orbit `O(p, p, q)` (`p ≠ q`) is face-adjacent to at most ONE `8`-cell orbit
     (namely `D_p`), so no union of two `8`-orbits and one `24`-orbit is connected.
4. Certified Exact Values & Unconditional Small-`n` Discharges:
   `a 1 = 1`, `a 2 = 0`, `a 3 = 0`, `0 < a 4` (via the explicit `32`-cell capped-cube witness
   `cappedCube`), and `a 5 = 0` — discharging `OMA.S_oeis_a377335.main` unconditionally for all
   `n ∈ {2, 3, 4, 5}`!

This reduces `OMA.S_oeis_a377335.main` cleanly to two independent monotonicity hypotheses for
`n ≥ 6`:
- `H1`: strict decrease at `n ≡ 2 (mod 3)` (`∀ n ≥ 6, n % 3 = 2 → a n < a (n - 1)`),
- `H2`: non-decrease outside `n ≡ 2 (mod 3)` (`∀ n ≥ 6, n % 3 ≠ 2 → a (n - 1) ≤ a n`).
-/

namespace OMA.R_oeis_a377335_R1

open Finset Set OMA.S_oeis_a377335
open scoped BigOperators

/-- Strict drop at `n ≡ 2 (mod 3)` for all `n ≥ 6`. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n % 3 = 2 → a n < a (n - 1)

/-- Non-decrease outside `n ≡ 2 (mod 3)` for all `n ≥ 6`. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n % 3 ≠ 2 → a (n - 1) ≤ a n

section

private abbrev Vec3 := Fin 3 → ℤ

private abbrev ValidSet (n : ℕ) : Set (Finset Vec3) :=
  {S : Finset Vec3 | IsFull (8 * n) S ∧ CornerCentered S}

/-! ### Part 1: Uniform Odd Bounding Cube & Centered Odd-Coordinate `O_h` Action -/

private def signFun (b : Fin 3 → Bool) : Vec3 :=
  fun i => if b i then 1 else -1

private lemma signFun_pm (b : Fin 3 → Bool) (i : Fin 3) :
    signFun b i = 1 ∨ signFun b i = -1 := by
  unfold signFun
  cases b i <;> simp

private lemma signFun_abs (b : Fin 3 → Bool) (i : Fin 3) : |signFun b i| = 1 := by
  unfold signFun
  cases b i <;> decide

private lemma diag_abs_eq {x : Vec3} (hd : |x 0| = |x 1| ∧ |x 1| = |x 2|) (i : Fin 3) :
    |x i| = |x 0| := by
  fin_cases i
  · rfl
  · exact hd.1.symm
  · exact (hd.1.trans hd.2).symm

private lemma act_one_neg (v : Vec3) : act 1 (fun _ => -1) v = -v := by
  ext i
  simp [act]

private lemma min_coord_eq_zero_of_image_trans {S : Finset Vec3}
    (hnn : ∀ v ∈ S, ∀ i, 0 ≤ v i) (hzero : ∀ i, ∃ v ∈ S, v i = 0)
    {f : Vec3 → Vec3} {t : Vec3} (heq : S.image f = S.image (fun v => v + t))
    (i : Fin 3) (hmin : ∀ v ∈ S, 0 ≤ f v i) (hatt : ∃ v ∈ S, f v i = 0) :
    t i = 0 := by
  obtain ⟨v0, hv0S, hv0⟩ := hzero i
  have hmem1 : v0 + t ∈ S.image f := by
    rw [heq]
    exact Finset.mem_image_of_mem _ hv0S
  rcases Finset.mem_image.mp hmem1 with ⟨w1, hw1S, hw1eq⟩
  have ht_ge : 0 ≤ t i := by
    have h1 := congrFun hw1eq i
    simp only [Pi.add_apply, hv0, zero_add] at h1
    rw [← h1]
    exact hmin w1 hw1S
  obtain ⟨v1, hv1S, hv1⟩ := hatt
  have hmem2 : f v1 ∈ S.image (fun v => v + t) := by
    rw [← heq]
    exact Finset.mem_image_of_mem _ hv1S
  rcases Finset.mem_image.mp hmem2 with ⟨w2, hw2S, hw2eq⟩
  have ht_le : t i ≤ 0 := by
    have h2 := congrFun hw2eq i
    simp only [Pi.add_apply, hv1] at h2
    have hw2 := hnn w2 hw2S i
    linarith
  omega

private lemma perm_invariant_of_full {n : ℕ} {S : Finset Vec3} (hf : IsFull n S)
    (σ : Equiv.Perm (Fin 3)) :
    S.image (act σ (fun _ => 1)) = S := by
  rcases hf with ⟨_, _, hnn, hzero, hsym⟩
  obtain ⟨t, ht⟩ := hsym σ (fun _ => 1) (fun _ => Or.inl rfl)
  have ht0 : t = 0 := by
    ext i
    apply min_coord_eq_zero_of_image_trans hnn hzero ht i
    · intro v hv
      simp [act, hnn v hv (σ i)]
    · obtain ⟨v, hv, hv0⟩ := hzero (σ i)
      exact ⟨v, hv, by simp [act, hv0]⟩
  rw [ht, ht0]
  simp

private lemma odd_box_of_full_corner {n : ℕ} {S : Finset Vec3}
    (hf : IsFull n S) (hcc : CornerCentered S) :
    ∃ m : ℤ, 1 ≤ m ∧ Odd m ∧
      (∀ v ∈ S, ∀ i, 0 ≤ v i ∧ v i ≤ m) ∧
      (∀ v, v ∈ S ↔ (fun i => m - v i) ∈ S) ∧
      (∀ (σ : Equiv.Perm (Fin 3)) (b : Fin 3 → Bool) (v : Vec3),
        v ∈ S → (fun i => if b i then v (σ i) else m - v (σ i)) ∈ S) := by
  rcases hf with ⟨hcard, hconn, hnn, hzero, hsym⟩
  rcases hcc with ⟨t, htodd, htimg⟩
  have hneg : ∀ v ∈ S, ∃ w ∈ S, w + t = -v := by
    intro v hv
    have hmem : act 1 (fun _ => -1) v ∈ S.image (fun w => w + t) := by
      rw [← htimg]
      exact Finset.mem_image_of_mem _ hv
    rcases Finset.mem_image.mp hmem with ⟨w, hw, hweq⟩
    rw [act_one_neg] at hweq
    exact ⟨w, hw, hweq⟩
  have hneg_rev : ∀ w ∈ S, ∃ v ∈ S, -v = w + t := by
    intro w hw
    have hmem : w + t ∈ S.image (act 1 (fun _ => -1)) := by
      rw [htimg]
      exact Finset.mem_image_of_mem _ hw
    rcases Finset.mem_image.mp hmem with ⟨v, hv, hveq⟩
    rw [act_one_neg] at hveq
    exact ⟨v, hv, hveq⟩
  have hbound : ∀ v ∈ S, ∀ i, v i ≤ -t i := by
    intro v hv i
    obtain ⟨w, hw, hweq⟩ := hneg v hv
    have hi := congrFun hweq i
    simp only [Pi.add_apply, Pi.neg_apply] at hi
    have hw0 := hnn w hw i
    linarith
  have hatt : ∀ i, ∃ v ∈ S, v i = -t i := by
    intro i
    obtain ⟨w, hw, hw0⟩ := hzero i
    obtain ⟨v, hv, hveq⟩ := hneg_rev w hw
    refine ⟨v, hv, ?_⟩
    have hi := congrFun hveq i
    simp only [Pi.add_apply, Pi.neg_apply, hw0, zero_add] at hi
    linarith
  have hteq : ∀ i j : Fin 3, t i = t j := by
    intro i j
    let σ := Equiv.swap i j
    have hpinv := perm_invariant_of_full ⟨hcard, hconn, hnn, hzero, hsym⟩ σ
    obtain ⟨v, hv, hvi⟩ := hatt i
    have hv' : act σ (fun _ => 1) v ∈ S := by
      rw [← hpinv]
      exact Finset.mem_image_of_mem _ hv
    have hle1 : -t i ≤ -t j := by
      have hb := hbound _ hv' j
      simpa [act, σ, hvi] using hb
    obtain ⟨w, hw, hwj⟩ := hatt j
    have hw' : act σ (fun _ => 1) w ∈ S := by
      rw [← hpinv]
      exact Finset.mem_image_of_mem _ hw
    have hle2 : -t j ≤ -t i := by
      have hb := hbound _ hw' i
      simpa [act, σ, hwj] using hb
    linarith
  let m : ℤ := -t 0
  have hti : ∀ i : Fin 3, -t i = m := fun i => by rw [hteq i 0]
  have hm_odd : Odd m := by
    rcases htodd 0 with ⟨k, hk⟩
    exact ⟨-k - 1, by dsimp [m]; omega⟩
  have hm_ge1 : 1 ≤ m := by
    obtain ⟨v, hv, hv0⟩ := hzero 0
    have hle := hbound v hv 0
    rw [hti 0, hv0] at hle
    rcases hm_odd with ⟨k, hk⟩
    omega
  have hmem_box : ∀ v ∈ S, ∀ i, 0 ≤ v i ∧ v i ≤ m := fun v hv i =>
    ⟨hnn v hv i, by simpa [hti i] using hbound v hv i⟩
  have hrefl : ∀ v, v ∈ S ↔ (fun i => m - v i) ∈ S := by
    intro v
    constructor
    · intro hv
      obtain ⟨w, hw, hweq⟩ := hneg v hv
      have hwv : w = fun i => m - v i := by
        ext i
        have hi := congrFun hweq i
        simp only [Pi.add_apply, Pi.neg_apply] at hi
        have := hti i
        linarith
      rwa [← hwv]
    · intro hv
      obtain ⟨w, hw, hweq⟩ := hneg (fun i => m - v i) hv
      have hwv : w = v := by
        ext i
        have hi := congrFun hweq i
        simp only [Pi.add_apply, Pi.neg_apply] at hi
        have := hti i
        linarith
      rwa [← hwv]
  have hact_mem : ∀ (σ : Equiv.Perm (Fin 3)) (b : Fin 3 → Bool) (v : Vec3),
      v ∈ S → (fun i => if b i then v (σ i) else m - v (σ i)) ∈ S := by
    intro σ b v hv
    obtain ⟨ts, hts⟩ := hsym σ (signFun b) (signFun_pm b)
    have hts_val : ∀ i, ts i = if b i then 0 else -m := by
      intro i
      cases hbi : b i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨w0, hw0, hw0z⟩ := hzero i
        have hmem1 : w0 + ts ∈ S.image (act σ (signFun b)) := by
          rw [hts]
          exact Finset.mem_image_of_mem _ hw0
        rcases Finset.mem_image.mp hmem1 with ⟨u1, hu1, hu1eq⟩
        have hge : -m ≤ ts i := by
          have hi := congrFun hu1eq i
          simp only [act, signFun, hbi, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul,
            Pi.add_apply, hw0z, zero_add] at hi
          have hu1b := (hmem_box u1 hu1 (σ i)).2
          linarith
        obtain ⟨u2, hu2, hu2m⟩ := hatt (σ i)
        rw [hti (σ i)] at hu2m
        have hmem2 : act σ (signFun b) u2 ∈ S.image (fun w => w + ts) := by
          rw [← hts]
          exact Finset.mem_image_of_mem _ hu2
        rcases Finset.mem_image.mp hmem2 with ⟨w2, hw2, hw2eq⟩
        have hle : ts i ≤ -m := by
          have hi := congrFun hw2eq i
          simp only [act, signFun, hbi, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul,
            Pi.add_apply, hu2m] at hi
          have hw2b := (hmem_box w2 hw2 i).1
          linarith
        linarith
      · simp only [↓reduceIte]
        apply min_coord_eq_zero_of_image_trans hnn hzero hts i
        · intro u hu
          simp [act, signFun, hbi, (hmem_box u hu (σ i)).1]
        · obtain ⟨u, hu, huz⟩ := hzero (σ i)
          exact ⟨u, hu, by simp [act, signFun, hbi, huz]⟩
    have hmem : act σ (signFun b) v ∈ S.image (fun w => w + ts) := by
      rw [← hts]
      exact Finset.mem_image_of_mem _ hv
    rcases Finset.mem_image.mp hmem with ⟨w, hw, hweq⟩
    have htarget : w = fun i => if b i then v (σ i) else m - v (σ i) := by
      ext i
      have hi := congrFun hweq i
      simp only [act, signFun, Pi.add_apply] at hi
      have htsi := hts_val i
      cases hbi : b i <;> simp [hbi] at hi htsi ⊢ <;> linarith
    rwa [← htarget]
  exact ⟨m, hm_ge1, hm_odd, hmem_box, hrefl, hact_mem⟩

/-! ### Part 2: Odd-Lattice Graph Isomorphism & Exact `O_h`-Orbit Classification -/

private def oddAdj : SimpleGraph Vec3 :=
  SimpleGraph.fromRel fun x y => ∑ i : Fin 3, |x i - y i| = 2

private lemma oddAdj_iff {x y : Vec3} :
    oddAdj.Adj x y ↔ ∑ i : Fin 3, |x i - y i| = 2 := by
  simp only [oddAdj, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · simpa [abs_sub_comm] using h
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro heq
    subst heq
    simp at h

private lemma adj_iff {v w : Vec3} :
    adj.Adj v w ↔ ∑ i : Fin 3, |v i - w i| = 1 := by
  simp only [adj, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · simpa [abs_sub_comm] using h
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro heq
    subst heq
    simp at h

private def shiftOdd (m : ℤ) (v : Vec3) : Vec3 :=
  fun i => 2 * v i - m

private lemma shiftOdd_injective (m : ℤ) : Function.Injective (shiftOdd m) := by
  intro v w h
  ext i
  have hi := congrFun h i
  simp only [shiftOdd] at hi
  omega

private lemma shiftOdd_adj_iff (m : ℤ) (v w : Vec3) :
    oddAdj.Adj (shiftOdd m v) (shiftOdd m w) ↔ adj.Adj v w := by
  rw [oddAdj_iff, adj_iff]
  have hsum : (∑ i : Fin 3, |shiftOdd m v i - shiftOdd m w i|) =
      2 * ∑ i : Fin 3, |v i - w i| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdiff : shiftOdd m v i - shiftOdd m w i = 2 * (v i - w i) := by
      simp [shiftOdd]
      ring
    rw [hdiff, abs_mul]
    norm_num
  rw [hsum]
  omega

private lemma shiftOdd_connected {S : Finset Vec3} (m : ℤ)
    (hconn : (adj.induce (S : Set Vec3)).Connected) :
    (oddAdj.induce ((S.image (shiftOdd m) : Finset Vec3) : Set Vec3)).Connected := by
  have hne : Nonempty (S.image (shiftOdd m) : Set Vec3) := by
    rcases hconn.nonempty with ⟨⟨v, hv⟩⟩
    exact ⟨⟨shiftOdd m v, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hv)⟩⟩
  refine SimpleGraph.Connected.mk (nonempty := hne) fun x y => ?_
  rcases Finset.mem_image.mp (Finset.mem_coe.mp x.2) with ⟨v, hv, hvx⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp y.2) with ⟨w, hw, hwy⟩
  obtain ⟨p⟩ := hconn ⟨v, hv⟩ ⟨w, hw⟩
  let f : (adj.induce (S : Set Vec3)) →g
      (oddAdj.induce ((S.image (shiftOdd m) : Finset Vec3) : Set Vec3)) :=
    { toFun := fun z => ⟨shiftOdd m z.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ z.2)⟩
      map_rel' := fun {a b} hab => (shiftOdd_adj_iff m a.1 b.1).mpr hab }
  have hxp : f ⟨v, hv⟩ = x := Subtype.ext hvx
  have hyp : f ⟨w, hw⟩ = y := Subtype.ext hwy
  exact ⟨(p.map f).copy hxp hyp⟩

private def ohAct (g : Equiv.Perm (Fin 3) × (Fin 3 → Bool)) (x : Vec3) : Vec3 :=
  fun i => signFun g.2 i * x (g.1 i)

private def ohOrbit (x : Vec3) : Finset Vec3 :=
  Finset.univ.image (fun g : Equiv.Perm (Fin 3) × (Fin 3 → Bool) => ohAct g x)

private lemma mem_ohOrbit_self (x : Vec3) : x ∈ ohOrbit x := by
  refine Finset.mem_image.mpr ⟨(1, fun _ => true), Finset.mem_univ _, ?_⟩
  ext i
  simp [ohAct, signFun]

private lemma mem_ohOrbit_iff_multiset_abs {x y : Vec3} :
    y ∈ ohOrbit x ↔
      ∃ σ : Equiv.Perm (Fin 3), ∀ i : Fin 3, |y i| = |x (σ i)| := by
  constructor
  · intro hy
    rcases Finset.mem_image.mp hy with ⟨⟨σ, b⟩, _, rfl⟩
    refine ⟨σ, fun i => ?_⟩
    simp only [ohAct, abs_mul, signFun_abs, one_mul]
  · rintro ⟨σ, hσ⟩
    let b : Fin 3 → Bool := fun i => decide (y i = x (σ i))
    refine Finset.mem_image.mpr ⟨(σ, b), Finset.mem_univ _, ?_⟩
    ext i
    have habs := hσ i
    rcases abs_eq_abs.mp habs with hpos | hneg
    · simp [ohAct, signFun, b, hpos]
    · by_cases h0 : y i = x (σ i)
      · simp [ohAct, signFun, b, h0]
      · have hb : b i = false := decide_eq_false h0
        simp [ohAct, signFun, hb, hneg]

private lemma ohOrbit_eq_of_mem {x y : Vec3} (hy : y ∈ ohOrbit x) :
    ohOrbit y = ohOrbit x := by
  rcases mem_ohOrbit_iff_multiset_abs.mp hy with ⟨σ₀, hσ₀⟩
  ext z
  rw [mem_ohOrbit_iff_multiset_abs, mem_ohOrbit_iff_multiset_abs]
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ₀ * σ, fun i => by rw [hσ i, hσ₀ (σ i), Equiv.Perm.mul_apply]⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨σ₀⁻¹ * σ, fun i => ?_⟩
    rw [hσ i, Equiv.Perm.mul_apply, hσ₀ (σ₀⁻¹ (σ i))]
    simp

private lemma card_ohOrbit_diag {x : Vec3} (h0 : ∀ i, x i ≠ 0)
    (heq : |x 0| = |x 1| ∧ |x 1| = |x 2|) :
    (ohOrbit x).card = 8 := by
  let r : ℤ := |x 0|
  have hr : 0 < r := abs_pos.mpr (h0 0)
  have hball : ∀ i : Fin 3, |x i| = r := diag_abs_eq heq
  have himg : ohOrbit x = (Finset.univ : Finset (Fin 3 → Bool)).image
      (fun b i => signFun b i * r) := by
    ext y
    rw [mem_ohOrbit_iff_multiset_abs, Finset.mem_image]
    constructor
    · rintro ⟨σ, hσ⟩
      refine ⟨fun i => decide (y i = r), Finset.mem_univ _, ?_⟩
      ext i
      have hy : |y i| = r := by rw [hσ i, hball (σ i)]
      rcases eq_or_eq_neg_of_abs_eq hy with hp | hn
      · simp [signFun, hp]
      · have hne : y i ≠ r := by omega
        have hdec : decide (y i = r) = false := decide_eq_false hne
        simp only [signFun, hdec]
        simp [hn]
    · rintro ⟨b, _, rfl⟩
      refine ⟨1, fun i => ?_⟩
      simp only [Equiv.Perm.one_apply, hball i, abs_mul, signFun_abs, one_mul, abs_of_pos hr]
  rw [himg, Finset.card_image_of_injective]
  · simp
  · intro b₁ b₂ hEq
    ext i
    have hi := congrFun hEq i
    cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> simp [signFun, hb1, hb2] at hi ⊢ <;> omega

private lemma card_ohOrbit_two_eq {x : Vec3} (_h0 : ∀ i, x i ≠ 0)
    {p q : ℤ} (hpq : p ≠ q) (hp : 0 < p) (hq : 0 < q)
    (hrep : ∃ j : Fin 3, |x j| = q ∧ ∀ i : Fin 3, i ≠ j → |x i| = p) :
    (ohOrbit x).card = 24 := by
  rcases hrep with ⟨j₀, hj₀, hoth⟩
  let φ : Fin 3 × (Fin 3 → Bool) → Vec3 :=
    fun ⟨j, b⟩ i => signFun b i * (if i = j then q else p)
  have himg : ohOrbit x = Finset.univ.image φ := by
    ext y
    rw [mem_ohOrbit_iff_multiset_abs, Finset.mem_image]
    constructor
    · rintro ⟨σ, hσ⟩
      let j := σ⁻¹ j₀
      let b : Fin 3 → Bool := fun i => decide (y i = if i = j then q else p)
      refine ⟨(j, b), Finset.mem_univ _, ?_⟩
      ext i
      have hyabs : |y i| = if i = j then q else p := by
        rw [hσ i]
        by_cases hij : i = j
        · subst hij
          simp [j, hj₀]
        · have hne : σ i ≠ j₀ := by
            intro h
            apply hij
            simp [j, ← h]
          simp [hij, hoth (σ i) hne]
      have hpos : 0 < (if i = j then q else p) := by split_ifs <;> assumption
      rcases eq_or_eq_neg_of_abs_eq hyabs with hp' | hn'
      · simp [φ, signFun, b, hp']
      · have hne : y i ≠ (if i = j then q else p) := by omega
        have hdec : b i = false := decide_eq_false hne
        simp [φ, signFun, hdec, hn']
        split_ifs <;> rfl
    · rintro ⟨⟨j, b⟩, _, rfl⟩
      refine ⟨Equiv.swap j j₀, fun i => ?_⟩
      have hpos : 0 < (if i = j then q else p) := by split_ifs <;> assumption
      have habsL : |φ (j, b) i| = if i = j then q else p := by
        simp only [φ, abs_mul, signFun_abs, one_mul, abs_of_pos hpos]
      rw [habsL]
      by_cases hij : i = j
      · subst hij
        simp [hj₀]
      · have hne : Equiv.swap j j₀ i ≠ j₀ := by
          intro h
          have h1 := Equiv.swap_apply_left j j₀
          exact hij ((Equiv.swap j j₀).injective (h.trans h1.symm))
        simp [hij, hoth _ hne]
  rw [himg, Finset.card_image_of_injective]
  · decide
  · rintro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ hEq
    have hj : j₁ = j₂ := by
      by_contra hne
      have h1 := congrArg abs (congrFun hEq j₁)
      simp only [φ, abs_mul, signFun_abs, one_mul, ↓reduceIte, hne,
        abs_of_pos hq, abs_of_pos hp] at h1
      exact hpq h1.symm
    subst hj
    congr 1
    ext i
    have hi := congrFun hEq i
    simp only [φ, signFun] at hi
    have hpos : 0 < (if i = j₁ then q else p) := by split_ifs <;> assumption
    cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> simp [hb1, hb2] at hi ⊢ <;> omega

private lemma card_ohOrbit_all_distinct {x : Vec3} (h0 : ∀ i, x i ≠ 0)
    (h01 : |x 0| ≠ |x 1|) (h02 : |x 0| ≠ |x 2|) (h12 : |x 1| ≠ |x 2|) :
    (ohOrbit x).card = 48 := by
  have hpair : ∀ i j : Fin 3, i ≠ j → |x i| ≠ |x j| := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
  rw [ohOrbit, Finset.card_image_of_injective]
  · decide
  · rintro ⟨σ₁, b₁⟩ ⟨σ₂, b₂⟩ hEq
    have hσ : σ₁ = σ₂ := Equiv.ext fun i => by
      have hi := congrArg abs (congrFun hEq i)
      simp only [ohAct, abs_mul, signFun_abs, one_mul] at hi
      by_contra hne
      exact hpair _ _ hne hi
    subst hσ
    congr 1
    ext i
    have hi := congrFun hEq i
    simp only [ohAct, signFun] at hi
    have hne0 : x (σ₁ i) ≠ 0 := h0 (σ₁ i)
    cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> simp [hb1, hb2] at hi ⊢ <;> omega

private lemma card_ohOrbit_cases {x : Vec3} (h0 : ∀ i, x i ≠ 0) :
    (ohOrbit x).card = 8 ∨ (ohOrbit x).card = 24 ∨ (ohOrbit x).card = 48 := by
  by_cases h01 : |x 0| = |x 1|
  · by_cases h12 : |x 1| = |x 2|
    · exact Or.inl (card_ohOrbit_diag h0 ⟨h01, h12⟩)
    · refine Or.inr (Or.inl (card_ohOrbit_two_eq h0 h12
        (abs_pos.mpr (h0 1)) (abs_pos.mpr (h0 2)) ⟨2, rfl, fun i hi => ?_⟩))
      fin_cases i
      · exact h01
      · rfl
      · exact absurd rfl hi
  · by_cases h02 : |x 0| = |x 2|
    · refine Or.inr (Or.inl (card_ohOrbit_two_eq h0 h01
        (abs_pos.mpr (h0 0)) (abs_pos.mpr (h0 1)) ⟨1, rfl, fun i hi => ?_⟩))
      fin_cases i
      · rfl
      · exact absurd rfl hi
      · exact h02.symm
    · by_cases h12 : |x 1| = |x 2|
      · refine Or.inr (Or.inl (card_ohOrbit_two_eq h0 (Ne.symm h01)
          (abs_pos.mpr (h0 1)) (abs_pos.mpr (h0 0)) ⟨0, rfl, fun i hi => ?_⟩))
        fin_cases i
        · exact absurd rfl hi
        · rfl
        · exact h12.symm
      · exact Or.inr (Or.inr (card_ohOrbit_all_distinct h0 h01 h02 h12))

/-! ### Part 3: Inter-Orbit Adjacency Obstructions on `(2ℤ + 1)³` -/

private lemma oddAdj_diff_one_coord {x y : Vec3}
    (hx : ∀ i, Odd (x i)) (hy : ∀ i, Odd (y i)) (hadj : oddAdj.Adj x y) :
    ∃ i₀ : Fin 3, |x i₀ - y i₀| = 2 ∧ ∀ j : Fin 3, j ≠ i₀ → x j = y j := by
  rw [oddAdj_iff, Fin.sum_univ_three] at hadj
  have hev : ∀ i : Fin 3, Even |x i - y i| := by
    intro i
    rcases hx i with ⟨a, ha⟩
    rcases hy i with ⟨b, hb⟩
    have hdiff : x i - y i = 2 * (a - b) := by omega
    rw [hdiff, abs_mul]
    exact ⟨|a - b|, by ring⟩
  rcases hev 0 with ⟨a0, ha0⟩
  rcases hev 1 with ⟨a1, ha1⟩
  rcases hev 2 with ⟨a2, ha2⟩
  have hnn0 : 0 ≤ |x 0 - y 0| := abs_nonneg _
  have hnn1 : 0 ≤ |x 1 - y 1| := abs_nonneg _
  have hnn2 : 0 ≤ |x 2 - y 2| := abs_nonneg _
  have hcas : (a0 = 1 ∧ a1 = 0 ∧ a2 = 0) ∨ (a0 = 0 ∧ a1 = 1 ∧ a2 = 0) ∨
      (a0 = 0 ∧ a1 = 0 ∧ a2 = 1) := by omega
  have hzero_eq : ∀ i : Fin 3, |x i - y i| = 0 → x i = y i :=
    fun i h => sub_eq_zero.mp (abs_eq_zero.mp h)
  rcases hcas with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · refine ⟨0, by omega, fun j hj => ?_⟩
    fin_cases j
    · exact absurd rfl hj
    · exact hzero_eq 1 (by omega)
    · exact hzero_eq 2 (by omega)
  · refine ⟨1, by omega, fun j hj => ?_⟩
    fin_cases j
    · exact hzero_eq 0 (by omega)
    · exact absurd rfl hj
    · exact hzero_eq 2 (by omega)
  · refine ⟨2, by omega, fun j hj => ?_⟩
    fin_cases j
    · exact hzero_eq 0 (by omega)
    · exact hzero_eq 1 (by omega)
    · exact absurd rfl hj

private lemma diag_of_card_eq_eight {x : Vec3} (h0 : ∀ i, x i ≠ 0) (hc : (ohOrbit x).card = 8) :
    |x 0| = |x 1| ∧ |x 1| = |x 2| := by
  by_contra hnot
  by_cases h01 : |x 0| = |x 1|
  · have h12 : |x 1| ≠ |x 2| := fun h => hnot ⟨h01, h⟩
    have h24 : (ohOrbit x).card = 24 :=
      card_ohOrbit_two_eq h0 h12 (abs_pos.mpr (h0 1)) (abs_pos.mpr (h0 2))
        ⟨2, rfl, fun i hi => by
          fin_cases i
          · exact h01
          · rfl
          · exact absurd rfl hi⟩
    omega
  · by_cases h02 : |x 0| = |x 2|
    · have h24 : (ohOrbit x).card = 24 :=
        card_ohOrbit_two_eq h0 h01 (abs_pos.mpr (h0 0)) (abs_pos.mpr (h0 1))
          ⟨1, rfl, fun i hi => by
            fin_cases i
            · rfl
            · exact absurd rfl hi
            · exact h02.symm⟩
      omega
    · by_cases h12 : |x 1| = |x 2|
      · have h24 : (ohOrbit x).card = 24 :=
          card_ohOrbit_two_eq h0 (Ne.symm h01) (abs_pos.mpr (h0 1)) (abs_pos.mpr (h0 0))
            ⟨0, rfl, fun i hi => by
              fin_cases i
              · exact absurd rfl hi
              · rfl
              · exact h12.symm⟩
        omega
      · have h48 := card_ohOrbit_all_distinct h0 h01 h02 h12
        omega

private lemma two_eq_of_card_eq_24 {x : Vec3} (h0 : ∀ i, x i ≠ 0) (hc : (ohOrbit x).card = 24) :
    ∃ p q : ℤ, p ≠ q ∧ 0 < p ∧ 0 < q ∧
      ∀ y ∈ ohOrbit x, ∃ j : Fin 3, |y j| = q ∧ ∀ i : Fin 3, i ≠ j → |y i| = p := by
  have hrep : ∃ p q : ℤ, p ≠ q ∧ 0 < p ∧ 0 < q ∧
      ∃ j : Fin 3, |x j| = q ∧ ∀ i : Fin 3, i ≠ j → |x i| = p := by
    by_cases h01 : |x 0| = |x 1|
    · by_cases h12 : |x 1| = |x 2|
      · have h8 := card_ohOrbit_diag h0 ⟨h01, h12⟩; omega
      · refine ⟨|x 1|, |x 2|, h12, abs_pos.mpr (h0 1), abs_pos.mpr (h0 2),
          2, rfl, fun i hi => ?_⟩
        fin_cases i
        · exact h01
        · rfl
        · exact absurd rfl hi
    · by_cases h02 : |x 0| = |x 2|
      · refine ⟨|x 0|, |x 1|, h01, abs_pos.mpr (h0 0), abs_pos.mpr (h0 1),
          1, rfl, fun i hi => ?_⟩
        fin_cases i
        · rfl
        · exact absurd rfl hi
        · exact h02.symm
      · by_cases h12 : |x 1| = |x 2|
        · refine ⟨|x 1|, |x 0|, Ne.symm h01, abs_pos.mpr (h0 1), abs_pos.mpr (h0 0),
            0, rfl, fun i hi => ?_⟩
          fin_cases i
          · exact absurd rfl hi
          · rfl
          · exact h12.symm
        · have h48 := card_ohOrbit_all_distinct h0 h01 h02 h12; omega
  rcases hrep with ⟨p, q, hpq, hp, hq, j₀, hj₀, hoth⟩
  refine ⟨p, q, hpq, hp, hq, fun y hy => ?_⟩
  rcases mem_ohOrbit_iff_multiset_abs.mp hy with ⟨σ, hσ⟩
  refine ⟨σ⁻¹ j₀, by simpa [hj₀] using hσ (σ⁻¹ j₀), fun i hi => ?_⟩
  rw [hσ i]
  apply hoth
  intro heq
  apply hi
  simp [← heq]

private lemma no_adj_distinct_diag {x y : Vec3}
    (hx : ∀ i, Odd (x i)) (hy : ∀ i, Odd (y i))
    (hdx : |x 0| = |x 1| ∧ |x 1| = |x 2|) (hdy : |y 0| = |y 1| ∧ |y 1| = |y 2|)
    (hadj : oddAdj.Adj x y) :
    ohOrbit x = ohOrbit y := by
  obtain ⟨i₀, _, hsame⟩ := oddAdj_diff_one_coord hx hy hadj
  have hex : ∃ j : Fin 3, j ≠ i₀ := by
    fin_cases i₀
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  rcases hex with ⟨j, hj⟩
  have hxj : x j = y j := hsame j hj
  have hmem : x ∈ ohOrbit y := by
    rw [mem_ohOrbit_iff_multiset_abs]
    refine ⟨1, fun i => ?_⟩
    rw [Equiv.Perm.one_apply, diag_abs_eq hdx i, diag_abs_eq hdy i,
      ← diag_abs_eq hdx j, ← diag_abs_eq hdy j, hxj]
  exact ohOrbit_eq_of_mem hmem

private lemma diag_connected_forces_one {x : Vec3} (hx : ∀ i, Odd (x i))
    (hd : |x 0| = |x 1| ∧ |x 1| = |x 2|)
    (hconn : (oddAdj.induce (ohOrbit x : Set Vec3)).Connected) :
    |x 0| = 1 := by
  have hx0 : ∀ i, x i ≠ 0 := fun i h => by rcases hx i with ⟨k, hk⟩; omega
  have hneg_mem : -x ∈ ohOrbit x := by
    rw [mem_ohOrbit_iff_multiset_abs]
    exact ⟨1, fun i => by simp⟩
  let u₀ : (ohOrbit x : Set Vec3) := ⟨x, Finset.mem_coe.mpr (mem_ohOrbit_self x)⟩
  let u₁ : (ohOrbit x : Set Vec3) := ⟨-x, Finset.mem_coe.mpr hneg_mem⟩
  have hne : u₀ ≠ u₁ := by
    intro h
    have h0 := congrFun (congrArg Subtype.val h) 0
    simp only [u₀, u₁, Pi.neg_apply] at h0
    exact hx0 0 (by omega)
  obtain ⟨p⟩ := hconn u₀ u₁
  have hfirst : ∀ {a c : (ohOrbit x : Set Vec3)},
      (oddAdj.induce (ohOrbit x : Set Vec3)).Walk a c → a ≠ c →
      ∃ b, (oddAdj.induce (ohOrbit x : Set Vec3)).Adj a b := by
    intro a c q hne'
    cases q with
    | nil => exact absurd rfl hne'
    | @cons _ b _ huv _ => exact ⟨b, huv⟩
  obtain ⟨b, huv⟩ := hfirst p hne
  have hv_mem : b.1 ∈ ohOrbit x := Finset.mem_coe.mp b.2
  rcases mem_ohOrbit_iff_multiset_abs.mp hv_mem with ⟨σ, hσ⟩
  have hv_odd : ∀ i, Odd (b.1 i) := by
    intro i
    have h1 := hσ i
    rcases hx (σ i) with ⟨k, hk⟩
    rcases abs_eq_abs.mp h1 with hpos | hneg
    · exact ⟨k, by omega⟩
    · exact ⟨-k - 1, by omega⟩
  have huv' : oddAdj.Adj x b.1 := huv
  obtain ⟨i₀, hi₀, _⟩ := oddAdj_diff_one_coord hx hv_odd huv'
  have hxi : |x i₀| = |x 0| := diag_abs_eq hd i₀
  have hvi : |b.1 i₀| = |x 0| := (hσ i₀).trans (diag_abs_eq hd (σ i₀))
  rcases abs_eq_abs.mp (hvi.trans hxi.symm) with hsame | hopp
  · rw [hsame, sub_self, abs_zero] at hi₀
    omega
  · have : |x i₀ - b.1 i₀| = 2 * |x i₀| := by
      rw [hopp, sub_neg_eq_add, ← two_mul, abs_mul]
      norm_num
    omega

private lemma sum_abs_two_eq {v : Vec3} {p q : ℤ} {j : Fin 3}
    (hj : |v j| = q) (hoth : ∀ i : Fin 3, i ≠ j → |v i| = p) :
    |v 0| + |v 1| + |v 2| = 2 * p + q := by
  fin_cases j
  · have h0 : |v 0| = q := hj
    have h1 : |v 1| = p := hoth 1 (by decide)
    have h2 : |v 2| = p := hoth 2 (by decide)
    linarith
  · have h0 : |v 0| = p := hoth 0 (by decide)
    have h1 : |v 1| = q := hj
    have h2 : |v 2| = p := hoth 2 (by decide)
    linarith
  · have h0 : |v 0| = p := hoth 0 (by decide)
    have h1 : |v 1| = p := hoth 1 (by decide)
    have h2 : |v 2| = q := hj
    linarith

private lemma single_orbit_24_not_connected {x : Vec3} (hx : ∀ i, Odd (x i))
    (hc : (ohOrbit x).card = 24) :
    ¬ (oddAdj.induce (ohOrbit x : Set Vec3)).Connected := by
  have hx0 : ∀ i, x i ≠ 0 := fun i h => by rcases hx i with ⟨k, hk⟩; omega
  obtain ⟨p, q, hpq, hp, hq, hrep⟩ := two_eq_of_card_eq_24 hx0 hc
  intro hconn
  have hadj_abs : ∀ u v : (ohOrbit x : Set Vec3),
      (oddAdj.induce (ohOrbit x : Set Vec3)).Adj u v →
      ∀ i : Fin 3, |u.1 i| = |v.1 i| := by
    intro u v huv
    have hu_odd : ∀ i, Odd (u.1 i) := by
      intro i
      rcases mem_ohOrbit_iff_multiset_abs.mp (Finset.mem_coe.mp u.2) with ⟨σ, hσ⟩
      rcases hx (σ i) with ⟨k, hk⟩
      rcases abs_eq_abs.mp (hσ i) with hpos | hneg
      · exact ⟨k, by omega⟩
      · exact ⟨-k - 1, by omega⟩
    have hv_odd : ∀ i, Odd (v.1 i) := by
      intro i
      rcases mem_ohOrbit_iff_multiset_abs.mp (Finset.mem_coe.mp v.2) with ⟨σ, hσ⟩
      rcases hx (σ i) with ⟨k, hk⟩
      rcases abs_eq_abs.mp (hσ i) with hpos | hneg
      · exact ⟨k, by omega⟩
      · exact ⟨-k - 1, by omega⟩
    obtain ⟨i₀, _, hsame⟩ := oddAdj_diff_one_coord hu_odd hv_odd huv
    obtain ⟨ju, hju, hju_oth⟩ := hrep u.1 (Finset.mem_coe.mp u.2)
    obtain ⟨jv, hjv, hjv_oth⟩ := hrep v.1 (Finset.mem_coe.mp v.2)
    have hsum_u : |u.1 0| + |u.1 1| + |u.1 2| = 2 * p + q := sum_abs_two_eq hju hju_oth
    have hsum_v : |v.1 0| + |v.1 1| + |v.1 2| = 2 * p + q := sum_abs_two_eq hjv hjv_oth
    intro i
    by_cases hi : i = i₀
    · subst hi
      fin_cases i
      · have h1 := hsame 1 (by decide); have h2 := hsame 2 (by decide)
        change |u.1 0| = |v.1 0|; rw [h1, h2] at hsum_u; linarith
      · have h0 := hsame 0 (by decide); have h2 := hsame 2 (by decide)
        change |u.1 1| = |v.1 1|; rw [h0, h2] at hsum_u; linarith
      · have h0 := hsame 0 (by decide); have h1 := hsame 1 (by decide)
        change |u.1 2| = |v.1 2|; rw [h0, h1] at hsum_u; linarith
    · rw [hsame i hi]
  have hwalk_abs : ∀ {u v : (ohOrbit x : Set Vec3)},
      (oddAdj.induce (ohOrbit x : Set Vec3)).Walk u v → ∀ i : Fin 3, |u.1 i| = |v.1 i| := by
    intro u v w
    induction w with
    | nil => intro i; rfl
    | cons huv _ ih => intro i; exact (hadj_abs _ _ huv i).trans (ih i)
  obtain ⟨j₀, hj₀, hoth₀⟩ := hrep x (mem_ohOrbit_self x)
  let j₁ : Fin 3 := if j₀ = 0 then 1 else 0
  have hjne : j₁ ≠ j₀ := by
    dsimp [j₁]
    split_ifs with h <;> fin_cases j₀ <;> simp_all
  let y : Vec3 := fun i => x (Equiv.swap j₀ j₁ i)
  have hy_mem : y ∈ ohOrbit x := by
    rw [mem_ohOrbit_iff_multiset_abs]
    exact ⟨Equiv.swap j₀ j₁, fun _ => rfl⟩
  obtain ⟨w⟩ := hconn ⟨x, Finset.mem_coe.mpr (mem_ohOrbit_self x)⟩
    ⟨y, Finset.mem_coe.mpr hy_mem⟩
  have h0eq := hwalk_abs w j₀
  have hL : |x j₀| = q := hj₀
  have hR : |y j₀| = p := by
    dsimp [y]
    rw [Equiv.swap_apply_left]
    exact hoth₀ j₁ hjne
  exact hpq (hR.symm.trans (h0eq.symm.trans hL))

private lemma orbit_24_adj_diag_unique_radius {x y : Vec3}
    (hx : ∀ i, Odd (x i)) (hy : ∀ i, Odd (y i))
    {p q : ℤ} (_hpq : p ≠ q)
    (hrep : ∃ j : Fin 3, |x j| = q ∧ ∀ i : Fin 3, i ≠ j → |x i| = p)
    (hdy : |y 0| = |y 1| ∧ |y 1| = |y 2|)
    (hadj : oddAdj.Adj x y) :
    |y 0| = p := by
  obtain ⟨i₀, _, hsame⟩ := oddAdj_diff_one_coord hx hy hadj
  rcases hrep with ⟨jx, hjx, hoth⟩
  have hex : ∃ k : Fin 3, k ≠ i₀ ∧ k ≠ jx := by
    fin_cases i₀ <;> fin_cases jx
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
  rcases hex with ⟨k, hki, hkj⟩
  have hxk : |x k| = p := hoth k hkj
  have hyk : |y k| = |y 0| := diag_abs_eq hdy k
  have hxyk : x k = y k := hsame k hki
  rw [← hyk, ← hxyk, hxk]

private lemma not_connected_of_isolated_subset {U A : Finset Vec3}
    (hsub : A ⊆ U) (hneA : A.Nonempty) (hneC : (U \ A).Nonempty)
    (hno : ∀ u ∈ A, ∀ v ∈ U \ A, ¬ oddAdj.Adj u v) :
    ¬ (oddAdj.induce (U : Set Vec3)).Connected := by
  intro hconn
  rcases hneA with ⟨a, ha⟩
  rcases hneC with ⟨b, hb⟩
  have hbU : b ∈ U := (Finset.mem_sdiff.mp hb).1
  have hbA : b ∉ A := (Finset.mem_sdiff.mp hb).2
  obtain ⟨w⟩ := hconn ⟨a, Finset.mem_coe.mpr (hsub ha)⟩ ⟨b, Finset.mem_coe.mpr hbU⟩
  have hstay : ∀ {u v : (U : Set Vec3)},
      (oddAdj.induce (U : Set Vec3)).Walk u v → u.1 ∈ A → v.1 ∈ A := by
    intro u v p
    induction p with
    | nil => exact id
    | @cons u₁ u₂ u₃ hadj _ ih =>
      intro hu₁
      apply ih
      by_contra hu₂
      exact hno u₁.1 hu₁ u₂.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp u₂.2, hu₂⟩) hadj
  exact hbA (hstay w ha)

/-! ### Part 4: Orbit Partition Decomposition & Certified Values `a 1 .. a 5` -/

private lemma ohOrbit_partition_sum {U : Finset Vec3}
    (hinv : ∀ g x, x ∈ U → ohAct g x ∈ U) :
    U.card = ∑ C ∈ U.image ohOrbit, C.card := by
  have hbi : (U.image ohOrbit).biUnion id = U := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · rintro ⟨C, ⟨x, hxU, rfl⟩, hzC⟩
      rcases Finset.mem_image.mp hzC with ⟨g, _, rfl⟩
      exact hinv g x hxU
    · intro hzU
      exact ⟨ohOrbit z, ⟨z, hzU, rfl⟩, mem_ohOrbit_self z⟩
  have hdisj : (U.image ohOrbit : Set (Finset Vec3)).PairwiseDisjoint id := by
    intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_image.mp hC₁ with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨x₂, _, rfl⟩
    rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
    intro z hz₁ hz₂
    have heq : ohOrbit x₁ = ohOrbit x₂ :=
      (ohOrbit_eq_of_mem hz₁).symm.trans (ohOrbit_eq_of_mem hz₂)
    exact hne heq
  conv_lhs => rw [← hbi]
  exact Finset.card_biUnion hdisj

private lemma centered_odd_set_of_valid {n : ℕ} {S : Finset Vec3} (h : S ∈ ValidSet n) :
    ∃ (m : ℤ) (U : Finset Vec3),
      1 ≤ m ∧ Odd m ∧
      U = S.image (shiftOdd m) ∧
      U.card = 8 * n ∧
      (∀ x ∈ U, ∀ i, Odd (x i) ∧ x i ≠ 0 ∧ |x i| ≤ m) ∧
      (∀ g x, x ∈ U → ohAct g x ∈ U) ∧
      (oddAdj.induce (U : Set Vec3)).Connected := by
  rcases h with ⟨hf, hcc⟩
  obtain ⟨m, hm1, hmodd, hbox, _, hact⟩ := odd_box_of_full_corner hf hcc
  let U := S.image (shiftOdd m)
  refine ⟨m, U, hm1, hmodd, rfl, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (shiftOdd_injective m), hf.1]
  · intro x hx i
    rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
    have hvi := hbox v hv i
    have hodd : Odd (shiftOdd m v i) := by
      rcases hmodd with ⟨k, hk⟩
      exact ⟨v i - k - 1, by simp [shiftOdd]; omega⟩
    have hne : shiftOdd m v i ≠ 0 := by
      rcases hodd with ⟨k, hk⟩; omega
    have hle : |shiftOdd m v i| ≤ m := by
      simp only [shiftOdd, abs_le]
      omega
    exact ⟨hodd, hne, hle⟩
  · intro ⟨σ, b⟩ x hx
    rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
    refine Finset.mem_image.mpr ⟨fun i => if b i then v (σ i) else m - v (σ i),
      hact σ b v hv, ?_⟩
    ext i
    simp only [shiftOdd, ohAct, signFun]
    by_cases hbi : b i = true
    · simp [hbi]
    · simp [hbi]; ring
  · exact shiftOdd_connected m hf.2.1

private lemma validSet_two_empty : ValidSet 2 = ∅ := by
  ext S
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  obtain ⟨m, U, _, _, _, hcard, hoddU, hinv, hconn⟩ := centered_odd_set_of_valid h
  have hpart := ohOrbit_partition_sum hinv
  rw [hcard] at hpart
  have hsz : ∀ C ∈ U.image ohOrbit, C.card = 8 := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨x, hxU, rfl⟩
    have hle : (ohOrbit x).card ≤ ∑ D ∈ U.image ohOrbit, D.card :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hC
    rw [← hpart] at hle
    rcases card_ohOrbit_cases (fun i => (hoddU x hxU i).2.1) with h8 | h24 | h48
    · exact h8
    · omega
    · omega
  have hcnt : (U.image ohOrbit).card = 2 := by
    rw [Finset.sum_congr rfl hsz, Finset.sum_const, smul_eq_mul] at hpart
    omega
  obtain ⟨C₁, C₂, hne, hpair⟩ := Finset.card_eq_two.mp hcnt
  have hC₁mem : C₁ ∈ U.image ohOrbit := by rw [hpair]; simp
  have hC₂mem : C₂ ∈ U.image ohOrbit := by rw [hpair]; simp
  rcases Finset.mem_image.mp hC₁mem with ⟨x₁, hx₁U, rfl⟩
  rcases Finset.mem_image.mp hC₂mem with ⟨x₂, hx₂U, rfl⟩
  have hsub1 : ohOrbit x₁ ⊆ U := fun z hz => by
    rcases Finset.mem_image.mp hz with ⟨g, _, rfl⟩
    exact hinv g x₁ hx₁U
  have hx₂_not : x₂ ∉ ohOrbit x₁ := fun hm => hne (ohOrbit_eq_of_mem hm).symm
  apply not_connected_of_isolated_subset hsub1 ⟨x₁, mem_ohOrbit_self x₁⟩
    ⟨x₂, Finset.mem_sdiff.mpr ⟨hx₂U, hx₂_not⟩⟩ _ hconn
  intro u hu v hv hadj
  have hvU : v ∈ U := (Finset.mem_sdiff.mp hv).1
  have hvNot : v ∉ ohOrbit x₁ := (Finset.mem_sdiff.mp hv).2
  have huU : u ∈ U := hsub1 hu
  have hu_orb : ohOrbit u = ohOrbit x₁ := ohOrbit_eq_of_mem hu
  have hv_orb : ohOrbit v ∈ U.image ohOrbit := Finset.mem_image_of_mem _ hvU
  have hdu := diag_of_card_eq_eight (fun i => (hoddU u huU i).2.1)
    (by rw [hu_orb]; exact hsz _ hC₁mem)
  have hdv := diag_of_card_eq_eight (fun i => (hoddU v hvU i).2.1) (hsz _ hv_orb)
  have heq := no_adj_distinct_diag (fun i => (hoddU u huU i).1)
    (fun i => (hoddU v hvU i).1) hdu hdv hadj
  rw [hu_orb] at heq
  exact hvNot (heq.symm ▸ mem_ohOrbit_self v)

private lemma validSet_three_empty : ValidSet 3 = ∅ := by
  ext S
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  obtain ⟨m, U, _, _, _, hcard, hoddU, hinv, hconn⟩ := centered_odd_set_of_valid h
  have hpart := ohOrbit_partition_sum hinv
  rw [hcard] at hpart
  by_cases h24ex : ∃ C ∈ U.image ohOrbit, C.card = 24
  · rcases h24ex with ⟨C, hC, hC24⟩
    rcases Finset.mem_image.mp hC with ⟨x, hxU, rfl⟩
    have hsub : ohOrbit x ⊆ U := fun z hz => by
      rcases Finset.mem_image.mp hz with ⟨g, _, rfl⟩
      exact hinv g x hxU
    have heqU : ohOrbit x = U := Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [← heqU] at hconn
    exact single_orbit_24_not_connected (fun i => (hoddU x hxU i).1) hC24 hconn
  · push Not at h24ex
    have hsz : ∀ C ∈ U.image ohOrbit, C.card = 8 := by
      intro C hC
      rcases Finset.mem_image.mp hC with ⟨x, hxU, rfl⟩
      have hle : (ohOrbit x).card ≤ ∑ D ∈ U.image ohOrbit, D.card :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hC
      rw [← hpart] at hle
      rcases card_ohOrbit_cases (fun i => (hoddU x hxU i).2.1) with h8 | h24 | h48
      · exact h8
      · exact absurd h24 (h24ex _ hC)
      · omega
    have hcnt : (U.image ohOrbit).card = 3 := by
      rw [Finset.sum_congr rfl hsz, Finset.sum_const, smul_eq_mul] at hpart
      omega
    obtain ⟨C₁, hC₁, C₂, hC₂, hne⟩ : ∃ C₁ ∈ U.image ohOrbit, ∃ C₂ ∈ U.image ohOrbit, C₁ ≠ C₂ :=
      Finset.one_lt_card.mp (by omega)
    rcases Finset.mem_image.mp hC₁ with ⟨x₁, hx₁U, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨x₂, hx₂U, rfl⟩
    have hsub1 : ohOrbit x₁ ⊆ U := fun z hz => by
      rcases Finset.mem_image.mp hz with ⟨g, _, rfl⟩
      exact hinv g x₁ hx₁U
    have hx₂_not : x₂ ∉ ohOrbit x₁ := fun hm => hne (ohOrbit_eq_of_mem hm).symm
    apply not_connected_of_isolated_subset hsub1 ⟨x₁, mem_ohOrbit_self x₁⟩
      ⟨x₂, Finset.mem_sdiff.mpr ⟨hx₂U, hx₂_not⟩⟩ _ hconn
    intro u hu v hv hadj
    have hvU : v ∈ U := (Finset.mem_sdiff.mp hv).1
    have hvNot : v ∉ ohOrbit x₁ := (Finset.mem_sdiff.mp hv).2
    have huU : u ∈ U := hsub1 hu
    have hu_orb : ohOrbit u = ohOrbit x₁ := ohOrbit_eq_of_mem hu
    have hv_orb : ohOrbit v ∈ U.image ohOrbit := Finset.mem_image_of_mem _ hvU
    have hdu := diag_of_card_eq_eight (fun i => (hoddU u huU i).2.1)
      (by rw [hu_orb]; exact hsz _ hC₁)
    have hdv := diag_of_card_eq_eight (fun i => (hoddU v hvU i).2.1) (hsz _ hv_orb)
    have heq := no_adj_distinct_diag (fun i => (hoddU u huU i).1)
      (fun i => (hoddU v hvU i).1) hdu hdv hadj
    rw [hu_orb] at heq
    exact hvNot (heq.symm ▸ mem_ohOrbit_self v)

private lemma validSet_five_empty : ValidSet 5 = ∅ := by
  ext S
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  obtain ⟨m, U, _, _, _, hcard, hoddU, hinv, hconn⟩ := centered_odd_set_of_valid h
  have hpart := ohOrbit_partition_sum hinv
  rw [hcard] at hpart
  have hno48 : ∀ C ∈ U.image ohOrbit, C.card ≠ 48 := by
    intro C hC h48
    have hle : C.card ≤ ∑ D ∈ U.image ohOrbit, D.card :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hC
    rw [← hpart, h48] at hle
    omega
  have hsz8_24 : ∀ C ∈ U.image ohOrbit, C.card = 8 ∨ C.card = 24 := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨x, hxU, rfl⟩
    rcases card_ohOrbit_cases (fun i => (hoddU x hxU i).2.1) with h8 | h24 | h48
    · exact Or.inl h8
    · exact Or.inr h24
    · exact absurd h48 (hno48 _ hC)
  let O24 := (U.image ohOrbit).filter (fun C => C.card = 24)
  let O8 := (U.image ohOrbit).filter (fun C => C.card = 8)
  have hsplit : ∑ C ∈ U.image ohOrbit, C.card = 8 * O8.card + 24 * O24.card := by
    have hunion : U.image ohOrbit = O8 ∪ O24 := by
      ext C
      simp only [O8, O24, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hC
        rcases hsz8_24 C hC with h8 | h24
        · exact Or.inl ⟨hC, h8⟩
        · exact Or.inr ⟨hC, h24⟩
      · rintro (⟨hC, _⟩ | ⟨hC, _⟩) <;> exact hC
    have hdisj : Disjoint O8 O24 := by
      rw [Finset.disjoint_left]
      intro C h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    rw [hunion, Finset.sum_union hdisj]
    have hs8 : ∑ C ∈ O8, C.card = 8 * O8.card := by
      rw [Finset.sum_congr rfl (fun C hC => (Finset.mem_filter.mp hC).2), Finset.sum_const,
        smul_eq_mul, mul_comm]
    have hs24 : ∑ C ∈ O24, C.card = 24 * O24.card := by
      rw [Finset.sum_congr rfl (fun C hC => (Finset.mem_filter.mp hC).2), Finset.sum_const,
        smul_eq_mul, mul_comm]
    rw [hs8, hs24]
  rw [hsplit] at hpart
  have hcases : (O24.card = 0 ∧ O8.card = 5) ∨ (O24.card = 1 ∧ O8.card = 2) := by omega
  rcases hcases with ⟨h0, h5⟩ | ⟨h1, h2⟩
  · have hall8 : ∀ C ∈ U.image ohOrbit, C.card = 8 := by
      intro C hC
      rcases hsz8_24 C hC with h8 | h24
      · exact h8
      · have : C ∈ O24 := Finset.mem_filter.mpr ⟨hC, h24⟩
        have hpos : 0 < O24.card := Finset.card_pos.mpr ⟨C, this⟩
        omega
    obtain ⟨C₁, hC₁, C₂, hC₂, hne⟩ : ∃ C₁ ∈ O8, ∃ C₂ ∈ O8, C₁ ≠ C₂ :=
      Finset.one_lt_card.mp (by omega)
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hC₁).1 with ⟨x₁, hx₁U, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hC₂).1 with ⟨x₂, hx₂U, rfl⟩
    have hsub1 : ohOrbit x₁ ⊆ U := fun z hz => by
      rcases Finset.mem_image.mp hz with ⟨g, _, rfl⟩
      exact hinv g x₁ hx₁U
    have hx₂_not : x₂ ∉ ohOrbit x₁ := fun hm => hne (ohOrbit_eq_of_mem hm).symm
    apply not_connected_of_isolated_subset hsub1 ⟨x₁, mem_ohOrbit_self x₁⟩
      ⟨x₂, Finset.mem_sdiff.mpr ⟨hx₂U, hx₂_not⟩⟩ _ hconn
    intro u hu v hv hadj
    have hvU : v ∈ U := (Finset.mem_sdiff.mp hv).1
    have hvNot : v ∉ ohOrbit x₁ := (Finset.mem_sdiff.mp hv).2
    have huU : u ∈ U := hsub1 hu
    have hu_orb : ohOrbit u = ohOrbit x₁ := ohOrbit_eq_of_mem hu
    have hdu := diag_of_card_eq_eight (fun i => (hoddU u huU i).2.1)
      (by rw [hu_orb]; exact (Finset.mem_filter.mp hC₁).2)
    have hdv := diag_of_card_eq_eight (fun i => (hoddU v hvU i).2.1)
      (hall8 _ (Finset.mem_image_of_mem _ hvU))
    have heq := no_adj_distinct_diag (fun i => (hoddU u huU i).1)
      (fun i => (hoddU v hvU i).1) hdu hdv hadj
    rw [hu_orb] at heq
    exact hvNot (heq.symm ▸ mem_ohOrbit_self v)
  · obtain ⟨C24, hC24eq⟩ := Finset.card_eq_one.mp h1
    have hC24mem : C24 ∈ O24 := by rw [hC24eq]; simp
    have hC24card : C24.card = 24 := (Finset.mem_filter.mp hC24mem).2
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hC24mem).1 with ⟨x24, hx24U, rfl⟩
    obtain ⟨p, q, hpq, _, _, hrep24⟩ :=
      two_eq_of_card_eq_24 (fun i => (hoddU x24 hx24U i).2.1) hC24card
    obtain ⟨D₁, D₂, hDne, hDeq⟩ := Finset.card_eq_two.mp h2
    have hD₁mem : D₁ ∈ O8 := by rw [hDeq]; simp
    have hD₂mem : D₂ ∈ O8 := by rw [hDeq]; simp
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hD₁mem).1 with ⟨y₁, hy₁U, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hD₂mem).1 with ⟨y₂, hy₂U, rfl⟩
    have hdy₁ := diag_of_card_eq_eight (fun i => (hoddU y₁ hy₁U i).2.1)
      (Finset.mem_filter.mp hD₁mem).2
    have hdy₂ := diag_of_card_eq_eight (fun i => (hoddU y₂ hy₂U i).2.1)
      (Finset.mem_filter.mp hD₂mem).2
    have hrne : |y₁ 0| ≠ |y₂ 0| := by
      intro hreq
      apply hDne
      have hmem : y₁ ∈ ohOrbit y₂ := by
        rw [mem_ohOrbit_iff_multiset_abs]
        refine ⟨1, fun i => ?_⟩
        rw [Equiv.Perm.one_apply, diag_abs_eq hdy₁ i, diag_abs_eq hdy₂ i, hreq]
      exact ohOrbit_eq_of_mem hmem
    have hpick : ∃ y, y ∈ U ∧ (ohOrbit y).card = 8 ∧
        (|y 0| = |y 1| ∧ |y 1| = |y 2|) ∧ |y 0| ≠ p := by
      by_cases h1p : |y₁ 0| = p
      · exact ⟨y₂, hy₂U, (Finset.mem_filter.mp hD₂mem).2, hdy₂,
          fun h2p => hrne (h1p.trans h2p.symm)⟩
      · exact ⟨y₁, hy₁U, (Finset.mem_filter.mp hD₁mem).2, hdy₁, h1p⟩
    rcases hpick with ⟨y, hyU, hy8, hdy, hyp⟩
    have hsuby : ohOrbit y ⊆ U := fun z hz => by
      rcases Finset.mem_image.mp hz with ⟨g, _, rfl⟩
      exact hinv g y hyU
    have hx24_not : x24 ∉ ohOrbit y := by
      intro hm
      have heq := ohOrbit_eq_of_mem hm
      rw [heq] at hC24card
      omega
    apply not_connected_of_isolated_subset hsuby ⟨y, mem_ohOrbit_self y⟩
      ⟨x24, Finset.mem_sdiff.mpr ⟨hx24U, hx24_not⟩⟩ _ hconn
    intro u hu v hv hadj
    have hvU : v ∈ U := (Finset.mem_sdiff.mp hv).1
    have hvNot : v ∉ ohOrbit y := (Finset.mem_sdiff.mp hv).2
    have huU : u ∈ U := hsuby hu
    have hu_orb : ohOrbit u = ohOrbit y := ohOrbit_eq_of_mem hu
    have hdu := diag_of_card_eq_eight (fun i => (hoddU u huU i).2.1) (by rw [hu_orb]; exact hy8)
    have hu_rad : |u 0| = |y 0| := by
      rcases mem_ohOrbit_iff_multiset_abs.mp hu with ⟨σ, hσ⟩
      exact (hσ 0).trans (diag_abs_eq hdy (σ 0))
    have hv_orb_mem : ohOrbit v ∈ U.image ohOrbit := Finset.mem_image_of_mem _ hvU
    rcases hsz8_24 _ hv_orb_mem with hv8 | hv24
    · have hdv := diag_of_card_eq_eight (fun i => (hoddU v hvU i).2.1) hv8
      have heq := no_adj_distinct_diag (fun i => (hoddU u huU i).1)
        (fun i => (hoddU v hvU i).1) hdu hdv hadj
      rw [hu_orb] at heq
      exact hvNot (heq.symm ▸ mem_ohOrbit_self v)
    · have hv_eq24 : ohOrbit v = ohOrbit x24 := by
        have hvO24 : ohOrbit v ∈ O24 := Finset.mem_filter.mpr ⟨hv_orb_mem, hv24⟩
        rw [hC24eq, Finset.mem_singleton] at hvO24
        exact hvO24
      have hv_in : v ∈ ohOrbit x24 := hv_eq24 ▸ mem_ohOrbit_self v
      have hrad := orbit_24_adj_diag_unique_radius (fun i => (hoddU v hvU i).1)
        (fun i => (hoddU u huU i).1) hpq (hrep24 v hv_in) hdu hadj.symm
      exact hyp (hu_rad.symm.trans hrad)

private def cube2 : Finset Vec3 :=
  (Finset.univ : Finset (Fin 3 → Fin 2)).image (fun f i => ((f i).val : ℤ))

private lemma cube2_mem_iff (v : Vec3) : v ∈ cube2 ↔ ∀ i : Fin 3, v i = 0 ∨ v i = 1 := by
  simp only [cube2, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩ i
    have := (f i).isLt
    dsimp only
    omega
  · intro hv
    refine ⟨fun i => ⟨(v i).toNat, ?_⟩, ?_⟩
    · rcases hv i with h | h <;> simp [h]
    · ext i
      rcases hv i with h | h <;> simp [h]

private lemma cube2_valid : cube2 ∈ ValidSet 1 := by
  have hcard : cube2.card = 8 := by
    rw [cube2, Finset.card_image_of_injective]
    · decide
    · intro f g h
      ext i
      have hi : ((f i).val : ℤ) = ((g i).val : ℤ) := congrFun h i
      exact Int.ofNat.inj hi
  have hconn : (adj.induce (cube2 : Set Vec3)).Connected := by
    have h0mem : (0 : Vec3) ∈ cube2 := (cube2_mem_iff 0).mpr fun _ => Or.inl rfl
    refine SimpleGraph.Connected.mk (nonempty := ⟨⟨0, h0mem⟩⟩) fun x y => ?_
    have hto0 : ∀ z : (cube2 : Set Vec3),
        (adj.induce (cube2 : Set Vec3)).Reachable z ⟨0, h0mem⟩ := by
      intro ⟨v, hv⟩
      have hv01 := (cube2_mem_iff v).mp (Finset.mem_coe.mp hv)
      let v1 : Vec3 := ![0, v 1, v 2]
      let v2 : Vec3 := ![0, 0, v 2]
      have hv1 : v1 ∈ cube2 := (cube2_mem_iff v1).mpr fun i => by
        fin_cases i
        · exact Or.inl rfl
        · exact hv01 1
        · exact hv01 2
      have hv2 : v2 ∈ cube2 := (cube2_mem_iff v2).mpr fun i => by
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact hv01 2
      have hr1 : (adj.induce (cube2 : Set Vec3)).Reachable ⟨v, hv⟩ ⟨v1, hv1⟩ := by
        rcases hv01 0 with h0 | h1
        · have heq : (⟨v, hv⟩ : (cube2 : Set Vec3)) = ⟨v1, hv1⟩ :=
            Subtype.ext (by ext i; fin_cases i <;> simp [v1, h0])
          rw [heq]
        · refine SimpleGraph.Adj.reachable ?_
          rw [SimpleGraph.induce_adj, adj_iff, Fin.sum_univ_three]
          simp [v1, h1]
      have hr2 : (adj.induce (cube2 : Set Vec3)).Reachable ⟨v1, hv1⟩ ⟨v2, hv2⟩ := by
        rcases hv01 1 with h0 | h1
        · have heq : (⟨v1, hv1⟩ : (cube2 : Set Vec3)) = ⟨v2, hv2⟩ :=
            Subtype.ext (by ext i; fin_cases i <;> simp [v1, v2, h0])
          rw [heq]
        · refine SimpleGraph.Adj.reachable ?_
          rw [SimpleGraph.induce_adj, adj_iff, Fin.sum_univ_three]
          simp [v1, v2, h1]
      have hr3 : (adj.induce (cube2 : Set Vec3)).Reachable ⟨v2, hv2⟩ ⟨0, h0mem⟩ := by
        rcases hv01 2 with h0 | h1
        · have heq : (⟨v2, hv2⟩ : (cube2 : Set Vec3)) = ⟨0, h0mem⟩ :=
            Subtype.ext (by ext i; fin_cases i <;> simp [v2, h0])
          rw [heq]
        · refine SimpleGraph.Adj.reachable ?_
          rw [SimpleGraph.induce_adj, adj_iff, Fin.sum_univ_three]
          simp [v2, h1]
      exact hr1.trans (hr2.trans hr3)
    exact (hto0 x).trans (hto0 y).symm
  refine ⟨⟨hcard, hconn, ?_, ?_, ?_⟩, ?_⟩
  · intro v hv i
    rcases (cube2_mem_iff v).mp hv i with h | h <;> omega
  · intro i
    exact ⟨0, (cube2_mem_iff 0).mpr fun _ => Or.inl rfl, rfl⟩
  · intro σ s hs
    refine ⟨fun i => if s i = 1 then 0 else -1, ?_⟩
    ext w
    simp only [Finset.mem_image, cube2_mem_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨fun i => if s i = 1 then v (σ i) else 1 - v (σ i), fun i => ?_, ?_⟩
      · rcases hs i with h1 | hm1 <;> rcases hv (σ i) with h0 | h1'
        · simp [h1, h0]
        · simp [h1, h1']
        · simp [hm1, h0]
        · simp [hm1, h1']
      · ext i
        rcases hs i with h1 | hm1
        · simp [act, h1]
        · simp [act, hm1]; ring
    · rintro ⟨v, hv, rfl⟩
      refine ⟨fun i => if s (σ.symm i) = 1 then v (σ.symm i) else 1 - v (σ.symm i),
        fun i => ?_, ?_⟩
      · rcases hs (σ.symm i) with h1 | hm1 <;> rcases hv (σ.symm i) with h0 | h1'
        · simp [h1, h0]
        · simp [h1, h1']
        · simp [hm1, h0]
        · simp [hm1, h1']
      · ext i
        simp only [act, Equiv.symm_apply_apply]
        rcases hs i with h1 | hm1
        · simp [h1]
        · simp [hm1]; ring
  · refine ⟨fun _ => -1, fun _ => ⟨-1, by norm_num⟩, ?_⟩
    ext w
    simp only [Finset.mem_image, cube2_mem_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨fun i => 1 - v i, fun i => ?_, ?_⟩
      · rcases hv i with h0 | h1
        · simp [h0]
        · simp [h1]
      · ext i; simp [act]; ring
    · rintro ⟨v, hv, rfl⟩
      refine ⟨fun i => 1 - v i, fun i => ?_, ?_⟩
      · rcases hv i with h0 | h1
        · simp [h0]
        · simp [h1]
      · ext i; simp [act]; ring

private lemma validSet_one_eq_singleton : ValidSet 1 = {cube2} := by
  ext S
  simp only [Set.mem_singleton_iff]
  constructor
  · intro h
    obtain ⟨m, U, hm1, _, hUeq, hcard, hoddU, hinv, hconn⟩ := centered_odd_set_of_valid h
    have hpart := ohOrbit_partition_sum hinv
    rw [hcard] at hpart
    have hsz : ∀ C ∈ U.image ohOrbit, C.card = 8 := by
      intro C hC
      rcases Finset.mem_image.mp hC with ⟨x, hxU, rfl⟩
      have hle : (ohOrbit x).card ≤ ∑ D ∈ U.image ohOrbit, D.card :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hC
      rw [← hpart] at hle
      rcases card_ohOrbit_cases (fun i => (hoddU x hxU i).2.1) with h8 | h24 | h48
      · exact h8
      · omega
      · omega
    have hcnt : (U.image ohOrbit).card = 1 := by
      rw [Finset.sum_congr rfl hsz, Finset.sum_const, smul_eq_mul] at hpart
      omega
    obtain ⟨C, hCeq⟩ := Finset.card_eq_one.mp hcnt
    have hCmem : C ∈ U.image ohOrbit := by rw [hCeq]; simp
    rcases Finset.mem_image.mp hCmem with ⟨x, hxU, rfl⟩
    have hsub : ohOrbit x ⊆ U := fun z hz => by
      rcases Finset.mem_image.mp hz with ⟨g, _, rfl⟩
      exact hinv g x hxU
    have hcx : (ohOrbit x).card = 8 := hsz _ hCmem
    have heqU : ohOrbit x = U := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hdx := diag_of_card_eq_eight (fun i => (hoddU x hxU i).2.1) (hsz _ hCmem)
    rw [← heqU] at hconn
    have hx1 := diag_connected_forces_one (fun i => (hoddU x hxU i).1) hdx hconn
    have hm_eq1 : m = 1 := by
      rcases h.1 with ⟨_, _, _, hzero, _⟩
      obtain ⟨v0, hv0S, hv0z⟩ := hzero 0
      have hv0U : shiftOdd m v0 ∈ ohOrbit x := by
        rw [heqU, hUeq]
        exact Finset.mem_image_of_mem _ hv0S
      rcases mem_ohOrbit_iff_multiset_abs.mp hv0U with ⟨σ, hσ⟩
      have h0 := hσ 0
      simp only [shiftOdd, hv0z, mul_zero, zero_sub, abs_neg] at h0
      have hxσ : |x (σ 0)| = 1 := (diag_abs_eq hdx (σ 0)).trans hx1
      rw [abs_of_pos (by omega : 0 < m), hxσ] at h0
      exact h0
    have hsub_cube : S ⊆ cube2 := by
      intro v hv
      rw [cube2_mem_iff]
      intro i
      have hvU : shiftOdd m v ∈ ohOrbit x := by
        rw [heqU, hUeq]
        exact Finset.mem_image_of_mem _ hv
      rcases mem_ohOrbit_iff_multiset_abs.mp hvU with ⟨σ, hσ⟩
      have hi := hσ i
      have hxσ : |x (σ i)| = 1 := (diag_abs_eq hdx (σ i)).trans hx1
      simp only [shiftOdd, hm_eq1, hxσ] at hi
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hi with h1 | h2 <;> omega
    exact Finset.eq_of_subset_of_card_le hsub_cube (by rw [h.1.1, cube2_valid.1.1])
  · rintro rfl
    exact cube2_valid

/-! ### Part 5: Explicit `32`-Cell Witness (`0 < a 4`) & Finiteness of `ValidSet n` -/

private lemma validSet_finite (n : ℕ) : (ValidSet n).Finite := by
  by_cases hn : n = 0
  · subst hn
    have hemp : ValidSet 0 = ∅ := by
      ext S
      simp only [Set.mem_empty_iff_false, iff_false]
      intro h
      rcases h.1.2.1.nonempty with ⟨⟨v, hv⟩⟩
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨v, hv⟩
      have h0 : S.card = 0 := by simpa using h.1.1
      omega
    rw [hemp]
    exact Set.finite_empty
  let box : Finset Vec3 := Fintype.piFinset fun _ : Fin 3 => Finset.Icc (0 : ℤ) (8 * (n : ℤ))
  have hsub : ValidSet n ⊆ (box.powerset : Set (Finset Vec3)) := by
    intro S hS
    have hnn := hS.1.2.2.1
    have hconn := hS.1.2.1
    have hzero := hS.1.2.2.2.1
    have hcard : S.card = 8 * n := hS.1.1
    have hcoord_le : ∀ v ∈ S, ∀ i : Fin 3, v i ≤ 8 * (n : ℤ) := by
      intro v hv i
      obtain ⟨v0, hv0, hv0i⟩ := hzero i
      obtain ⟨w⟩ := hconn ⟨v0, hv0⟩ ⟨v, hv⟩
      let p := w.toPath
      have hstep : ∀ {a b : (S : Set Vec3)} (q : (adj.induce (S : Set Vec3)).Walk a b),
          b.1 i - a.1 i ≤ (q.length : ℤ) := by
        intro a b q
        induction q with
        | nil => simp
        | @cons u₁ u₂ u₃ hadj _ ih =>
          have h1 : |u₁.1 i - u₂.1 i| ≤ 1 := by
            have hsum := adj_iff.mp hadj
            rw [Fin.sum_univ_three] at hsum
            simp only [Function.Embedding.coe_subtype] at hsum
            have h0 := abs_nonneg (u₁.1 0 - u₂.1 0)
            have h1' := abs_nonneg (u₁.1 1 - u₂.1 1)
            have h2 := abs_nonneg (u₁.1 2 - u₂.1 2)
            fin_cases i
            · change |u₁.1 0 - u₂.1 0| ≤ 1; linarith
            · change |u₁.1 1 - u₂.1 1| ≤ 1; linarith
            · change |u₁.1 2 - u₂.1 2| ≤ 1; linarith
          have hdiff : u₂.1 i - u₁.1 i ≤ 1 := by
            rw [abs_le] at h1
            omega
          simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
          linarith
      have hplen : p.1.length < Fintype.card (S : Set Vec3) := by
        have hnodup := p.2.support_nodup
        have hlen := p.1.length_support
        have hle := hnodup.length_le_card
        omega
      have hcardS : Fintype.card (S : Set Vec3) = 8 * n := by
        rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Finset.mem_coe),
          Fintype.card_coe, hcard]
      have hdiff := hstep p.1
      dsimp only at hdiff
      rw [hv0i, sub_zero] at hdiff
      omega
    rw [Finset.mem_coe, Finset.mem_powerset]
    intro v hv
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_Icc.mpr ⟨hnn v hv i, hcoord_le v hv i⟩
  exact Set.Finite.subset (Finset.finite_toSet _) hsub

private noncomputable def cappedCube : Finset Vec3 :=
  (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (0 : ℤ) 3).filter fun v =>
    (v 0 = 1 ∨ v 0 = 2) ∧ (v 1 = 1 ∨ v 1 = 2) ∨
    (v 0 = 1 ∨ v 0 = 2) ∧ (v 2 = 1 ∨ v 2 = 2) ∨
    (v 1 = 1 ∨ v 1 = 2) ∧ (v 2 = 1 ∨ v 2 = 2)

private def isInner (x : ℤ) : Prop := x = 1 ∨ x = 2

private lemma cappedCube_mem_iff (v : Vec3) :
    v ∈ cappedCube ↔
      (∀ i : Fin 3, 0 ≤ v i ∧ v i ≤ 3) ∧
      ((isInner (v 0) ∧ isInner (v 1)) ∨
       (isInner (v 0) ∧ isInner (v 2)) ∨
       (isInner (v 1) ∧ isInner (v 2))) := by
  simp only [cappedCube, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, isInner]

private lemma cappedCube_card : cappedCube.card = 32 := by
  let filt : Finset (Fin 3 → Fin 4) := Finset.univ.filter fun f =>
    ((f 0).val = 1 ∨ (f 0).val = 2) ∧ ((f 1).val = 1 ∨ (f 1).val = 2) ∨
    ((f 0).val = 1 ∨ (f 0).val = 2) ∧ ((f 2).val = 1 ∨ (f 2).val = 2) ∨
    ((f 1).val = 1 ∨ (f 1).val = 2) ∧ ((f 2).val = 1 ∨ (f 2).val = 2)
  have hfc : filt.card = 32 := by decide
  have heq : cappedCube = filt.image (fun f i => ((f i).val : ℤ)) := by
    ext v
    rw [cappedCube_mem_iff, Finset.mem_image]
    constructor
    · rintro ⟨hb, hc⟩
      let f : Fin 3 → Fin 4 := fun i => ⟨(v i).toNat, by have := hb i; omega⟩
      have hfv : (fun i => ((f i).val : ℤ)) = v := by
        ext i; have := hb i; simp [f]; omega
      refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hfv⟩
      have h0 : ((f 0).val : ℤ) = v 0 := congrFun hfv 0
      have h1 : ((f 1).val : ℤ) = v 1 := congrFun hfv 1
      have h2 : ((f 2).val : ℤ) = v 2 := congrFun hfv 2
      rcases hc with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · left; exact ⟨by rcases a with h | h <;> omega, by rcases b with h | h <;> omega⟩
      · right; left; exact ⟨by rcases a with h | h <;> omega, by rcases b with h | h <;> omega⟩
      · right; right; exact ⟨by rcases a with h | h <;> omega, by rcases b with h | h <;> omega⟩
    · rintro ⟨f, hf, rfl⟩
      rcases Finset.mem_filter.mp hf with ⟨_, hcond⟩
      refine ⟨fun i => ⟨Int.natCast_nonneg _, by have := (f i).isLt; dsimp only; omega⟩, ?_⟩
      rcases hcond with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · left; exact ⟨by rcases a with h | h <;> simp [isInner, h],
          by rcases b with h | h <;> simp [isInner, h]⟩
      · right; left; exact ⟨by rcases a with h | h <;> simp [isInner, h],
          by rcases b with h | h <;> simp [isInner, h]⟩
      · right; right; exact ⟨by rcases a with h | h <;> simp [isInner, h],
          by rcases b with h | h <;> simp [isInner, h]⟩
  rw [heq, Finset.card_image_of_injective]
  · exact hfc
  · intro f g h
    ext i
    have hi : ((f i).val : ℤ) = ((g i).val : ℤ) := congrFun h i
    exact Int.ofNat.inj hi

private lemma cappedCube_valid : cappedCube ∈ ValidSet 4 := by
  have h111 : (![1, 1, 1] : Vec3) ∈ cappedCube :=
    (cappedCube_mem_iff _).mpr
      ⟨fun i => by fin_cases i <;> norm_num, Or.inl ⟨Or.inl rfl, Or.inl rfl⟩⟩
  have hconn : (adj.induce (cappedCube : Set Vec3)).Connected := by
    refine SimpleGraph.Connected.mk (nonempty := ⟨⟨![1, 1, 1], h111⟩⟩) fun x y => ?_
    have htoCore : ∀ (v : Vec3) (hv : v ∈ cappedCube),
        ∃ (w : (cappedCube : Set Vec3)), (∀ i, isInner (w.1 i)) ∧
          (adj.induce (cappedCube : Set Vec3)).Reachable ⟨v, hv⟩ w := by
      intro v hv
      rcases (cappedCube_mem_iff v).mp hv with ⟨hb, hcond⟩
      by_cases hall : ∀ i, isInner (v i)
      · exact ⟨⟨v, hv⟩, hall, SimpleGraph.Reachable.refl _⟩
      have hmove : ∀ k : Fin 3, ¬ isInner (v k) → (∀ j : Fin 3, j ≠ k → isInner (v j)) →
          ∃ (w : (cappedCube : Set Vec3)), (∀ i, isInner (w.1 i)) ∧
            (adj.induce (cappedCube : Set Vec3)).Reachable ⟨v, hv⟩ w := by
        intro k hnk hoth
        have hvk : v k = 0 ∨ v k = 3 := by
          have := hb k; simp [isInner] at hnk; omega
        let t : ℤ := if v k = 0 then 1 else 2
        let w : Vec3 := Function.update v k t
        have ht_in : isInner t := by
          dsimp [t, isInner]
          split_ifs <;> simp
        have hw_in : ∀ i, isInner (w i) := by
          intro i
          by_cases hik : i = k
          · subst hik; simpa [w] using ht_in
          · simp [w, hik, hoth i hik]
        have hw_mem : w ∈ cappedCube := (cappedCube_mem_iff w).mpr
          ⟨fun i => by rcases hw_in i with h | h <;> omega, Or.inl ⟨hw_in 0, hw_in 1⟩⟩
        refine ⟨⟨w, hw_mem⟩, hw_in, SimpleGraph.Adj.reachable ?_⟩
        rw [SimpleGraph.induce_adj, adj_iff, Fin.sum_univ_three]
        fin_cases k
        · rcases hvk with h | h <;> (change v 0 = _ at h; simp [w, t, h])
        · rcases hvk with h | h <;> (change v 1 = _ at h; simp [w, t, h])
        · rcases hvk with h | h <;> (change v 2 = _ at h; simp [w, t, h])
      rcases hcond with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
      · have h2 : ¬ isInner (v 2) := fun h => hall fun i => by fin_cases i <;> assumption
        exact hmove 2 h2 fun j hj => by fin_cases j <;> first | assumption | exact absurd rfl hj
      · have h1 : ¬ isInner (v 1) := fun h => hall fun i => by fin_cases i <;> assumption
        exact hmove 1 h1 fun j hj => by fin_cases j <;> first | assumption | exact absurd rfl hj
      · have h0 : ¬ isInner (v 0) := fun h => hall fun i => by fin_cases i <;> assumption
        exact hmove 0 h0 fun j hj => by fin_cases j <;> first | assumption | exact absurd rfl hj
    have hcoreTo111 : ∀ (w : (cappedCube : Set Vec3)), (∀ i, isInner (w.1 i)) →
        (adj.induce (cappedCube : Set Vec3)).Reachable w ⟨![1, 1, 1], h111⟩ := by
      intro ⟨w, hw⟩ hin
      dsimp only at hin
      let w1 : Vec3 := ![1, w 1, w 2]
      let w2 : Vec3 := ![1, 1, w 2]
      have hw1_in : ∀ i, isInner (w1 i) := fun i => by
        fin_cases i
        · exact Or.inl rfl
        · exact hin 1
        · exact hin 2
      have hw2_in : ∀ i, isInner (w2 i) := fun i => by
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact hin 2
      have hw1 : w1 ∈ cappedCube := (cappedCube_mem_iff w1).mpr
        ⟨fun i => by rcases hw1_in i with h | h <;> omega, Or.inl ⟨hw1_in 0, hw1_in 1⟩⟩
      have hw2 : w2 ∈ cappedCube := (cappedCube_mem_iff w2).mpr
        ⟨fun i => by rcases hw2_in i with h | h <;> omega, Or.inl ⟨hw2_in 0, hw2_in 1⟩⟩
      have hr1 : (adj.induce (cappedCube : Set Vec3)).Reachable ⟨w, hw⟩ ⟨w1, hw1⟩ := by
        rcases hin 0 with h1 | h2
        · have heq : (⟨w, hw⟩ : (cappedCube : Set Vec3)) = ⟨w1, hw1⟩ :=
            Subtype.ext (by ext i; fin_cases i <;> simp [w1, h1])
          rw [heq]
        · refine SimpleGraph.Adj.reachable ?_
          rw [SimpleGraph.induce_adj, adj_iff, Fin.sum_univ_three]; simp [w1, h2]
      have hr2 : (adj.induce (cappedCube : Set Vec3)).Reachable ⟨w1, hw1⟩ ⟨w2, hw2⟩ := by
        rcases hin 1 with h1 | h2
        · have heq : (⟨w1, hw1⟩ : (cappedCube : Set Vec3)) = ⟨w2, hw2⟩ :=
            Subtype.ext (by ext i; fin_cases i <;> simp [w1, w2, h1])
          rw [heq]
        · refine SimpleGraph.Adj.reachable ?_
          rw [SimpleGraph.induce_adj, adj_iff, Fin.sum_univ_three]; simp [w1, w2, h2]
      have hr3 : (adj.induce (cappedCube : Set Vec3)).Reachable ⟨w2, hw2⟩ ⟨![1, 1, 1], h111⟩ := by
        rcases hin 2 with h1 | h2
        · have heq : (⟨w2, hw2⟩ : (cappedCube : Set Vec3)) = ⟨![1, 1, 1], h111⟩ :=
            Subtype.ext (by ext i; fin_cases i <;> simp [w2, h1])
          rw [heq]
        · refine SimpleGraph.Adj.reachable ?_
          rw [SimpleGraph.induce_adj, adj_iff, Fin.sum_univ_three]; simp [w2, h2]
      exact hr1.trans (hr2.trans hr3)
    obtain ⟨wx, hwxin, hrx⟩ := htoCore x.1 (Finset.mem_coe.mp x.2)
    obtain ⟨wy, hwyin, hry⟩ := htoCore y.1 (Finset.mem_coe.mp y.2)
    exact (hrx.trans (hcoreTo111 wx hwxin)).trans (hry.trans (hcoreTo111 wy hwyin)).symm
  have hinner_refl : ∀ x : ℤ, isInner (3 - x) ↔ isInner x := fun x => by
    simp only [isInner]; omega
  have hinner_perm : ∀ (σ : Equiv.Perm (Fin 3)) (v : Vec3),
      ((isInner (v 0) ∧ isInner (v 1)) ∨ (isInner (v 0) ∧ isInner (v 2)) ∨
        (isInner (v 1) ∧ isInner (v 2))) →
      ((isInner (v (σ 0)) ∧ isInner (v (σ 1))) ∨ (isInner (v (σ 0)) ∧ isInner (v (σ 2))) ∨
        (isInner (v (σ 1)) ∧ isInner (v (σ 2)))) := by
    intro σ v h
    have hinj := σ.injective
    have h01 : σ 0 ≠ σ 1 := fun e => by have := hinj e; omega
    have h02 : σ 0 ≠ σ 2 := fun e => by have := hinj e; omega
    have h12 : σ 1 ≠ σ 2 := fun e => by have := hinj e; omega
    rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
      generalize h0 : σ 0 = i0 at h01 h02 ⊢ <;>
      generalize h1 : σ 1 = i1 at h01 h12 ⊢ <;>
      generalize h2 : σ 2 = i2 at h02 h12 ⊢ <;>
      fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;> simp_all
  refine ⟨⟨cappedCube_card, hconn, ?_, ?_, ?_⟩, ?_⟩
  · intro v hv i
    exact ((cappedCube_mem_iff v).mp hv).1 i |>.1
  · intro i
    fin_cases i
    · exact ⟨![0, 1, 1], (cappedCube_mem_iff _).mpr
        ⟨fun j => by fin_cases j <;> norm_num, Or.inr (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)⟩, rfl⟩
    · exact ⟨![1, 0, 1], (cappedCube_mem_iff _).mpr
        ⟨fun j => by fin_cases j <;> norm_num, Or.inr (Or.inl ⟨Or.inl rfl, Or.inl rfl⟩)⟩, rfl⟩
    · exact ⟨![1, 1, 0], (cappedCube_mem_iff _).mpr
        ⟨fun j => by fin_cases j <;> norm_num, Or.inl ⟨Or.inl rfl, Or.inl rfl⟩⟩, rfl⟩
  · intro σ s hs
    refine ⟨fun i => if s i = 1 then 0 else -3, ?_⟩
    ext w
    simp only [Finset.mem_image, cappedCube_mem_iff]
    constructor
    · rintro ⟨v, ⟨hb, hc⟩, rfl⟩
      refine ⟨fun i => if s i = 1 then v (σ i) else 3 - v (σ i), ⟨fun i => ?_, ?_⟩, ?_⟩
      · have := hb (σ i)
        rcases hs i with h1 | hm1
        · simp [h1]; omega
        · simp [hm1]; omega
      · have hcp := hinner_perm σ v hc
        have hstep : ∀ i, isInner (if s i = 1 then v (σ i) else 3 - v (σ i)) ↔ isInner (v (σ i)) :=
          fun i => by split_ifs <;> simp [hinner_refl]
        simpa only [hstep] using hcp
      · ext i
        rcases hs i with h1 | hm1
        · simp [act, h1]
        · simp [act, hm1]; ring
    · rintro ⟨v, ⟨hb, hc⟩, rfl⟩
      refine ⟨fun i => if s (σ.symm i) = 1 then v (σ.symm i) else 3 - v (σ.symm i),
        ⟨fun i => ?_, ?_⟩, ?_⟩
      · have := hb (σ.symm i)
        rcases hs (σ.symm i) with h1 | hm1
        · simp [h1]; omega
        · simp [hm1]; omega
      · have hcp := hinner_perm σ.symm v hc
        have hstep : ∀ i,
            isInner (if s (σ.symm i) = 1 then v (σ.symm i) else 3 - v (σ.symm i)) ↔
              isInner (v (σ.symm i)) :=
          fun i => by split_ifs <;> simp [hinner_refl]
        simpa only [hstep] using hcp
      · ext i
        simp only [act, Equiv.symm_apply_apply]
        rcases hs i with h1 | hm1
        · simp [h1]
        · simp [hm1]; ring
  · refine ⟨fun _ => -3, fun _ => ⟨-2, by norm_num⟩, ?_⟩
    ext w
    simp only [Finset.mem_image, cappedCube_mem_iff]
    constructor
    · rintro ⟨v, ⟨hb, hc⟩, rfl⟩
      refine ⟨fun i => 3 - v i,
        ⟨fun i => by have := hb i; dsimp only; omega, by simpa [hinner_refl] using hc⟩,
        by ext i; simp [act]; ring⟩
    · rintro ⟨v, ⟨hb, hc⟩, rfl⟩
      refine ⟨fun i => 3 - v i,
        ⟨fun i => by have := hb i; dsimp only; omega, by simpa [hinner_refl] using hc⟩,
        by ext i; simp [act]; ring⟩

private lemma a_one_eq : a 1 = 1 := by
  change (ValidSet 1).ncard = 1
  rw [validSet_one_eq_singleton, Set.ncard_singleton]

private lemma a_two_eq : a 2 = 0 := by
  change (ValidSet 2).ncard = 0
  rw [validSet_two_empty, Set.ncard_empty]

private lemma a_three_eq : a 3 = 0 := by
  change (ValidSet 3).ncard = 0
  rw [validSet_three_empty, Set.ncard_empty]

private lemma a_four_pos : 0 < a 4 := by
  change 0 < (ValidSet 4).ncard
  exact (Set.ncard_pos (validSet_finite 4)).mpr ⟨cappedCube, cappedCube_valid⟩

private lemma a_five_eq : a 5 = 0 := by
  change (ValidSet 5).ncard = 0
  rw [validSet_five_empty, Set.ncard_empty]

end

theorem main : H1 → H2 → (
    ∀ n : ℕ, 2 ≤ n → (a n < a (n - 1) ↔ n % 3 = 2)) := by
  intro h1 h2 n hn
  have hfin := validSet_finite
  have _ := hfin n
  by_cases h2n : n = 2
  · subst h2n
    simp [a_two_eq, a_one_eq]
  by_cases h3n : n = 3
  · subst h3n
    simp [a_three_eq, a_two_eq]
  by_cases h4n : n = 4
  · subst h4n
    have h4p := a_four_pos
    simp only [Nat.reduceSub, a_three_eq, Nat.not_lt_zero, false_iff]
    decide
  by_cases h5n : n = 5
  · subst h5n
    have h4p := a_four_pos
    simp [a_five_eq, h4p]
  have hn6 : 6 ≤ n := by omega
  constructor
  · intro hlt
    by_contra hne
    have hle := h2 n hn6 hne
    omega
  · intro hmod
    exact h1 n hn6 hmod

end OMA.R_oeis_a377335_R1
