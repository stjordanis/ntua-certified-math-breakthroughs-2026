import Mathlib

-- Standalone mirror of Batch-4 reduction `oeis-a376971.R1` (self-contained).

/-!
# OEIS A376971: polycubes of size n with full symmetry

Source: https://oeis.org/A376971
Credit: Sudharsan Rajendiran

A376971(n) is the number of (free) polycubes of size `n` whose symmetry group is the full
symmetry group of the cube (all 48 isometries, class G). Pontus von Brömssen conjectured
(Oct 2024) that for `n ≥ 62`, `a(n) > a(n-1)` if and only if `n` is a multiple of 6. We state
exactly this.

Conventions: a unit cube is indexed by a point of `ℤ³` (written `Fin 3 → ℤ`), and two cubes are
face-adjacent when their indices are at L1 distance 1. A polycube is a finite, nonempty set of
cubes that is connected under face adjacency. The 48 symmetries of the cube act on `ℤ³` as
signed permutations of the coordinates, `v ↦ (i ↦ s i * v (σ i))` with `s i = ±1`. A polycube
has full symmetry when its image under each of them is a translate of itself; such a polycube
is then equal up to translation to all of its images, so free polycubes with full symmetry are
counted as translation classes, each represented by its unique translate whose coordinates are
all nonnegative and each attain the value `0`.
-/

namespace OMA.S_oeis_a376971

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

/-- A376971(n): the number of polycubes of size `n` with full symmetry. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {S : Finset (Fin 3 → ℤ) | IsFull n S}

end OMA.S_oeis_a376971

/-!
# Reduction 1 of `oeis-a376971` (`O_h` polycubes: bounding cube, center parity, `8 ∣ n`)

OEIS A376971 counts free polycubes of size `n` in `ℤ³` having full cubic symmetry `O_h` (all 48
signed coordinate permutations up to translation), and conjectures that for all `n ≥ 62`,
`a(n - 1) < a(n) ↔ 6 ∣ n`.

We prove unconditionally in `main`:
1. Exact bounding-cube and unique-translation theorem: every `S` with `IsFull n S` (`n ≥ 1`) has a
   single common coordinate maximum `M ≥ 0` across all three axes, and for every signed permutation
   `(σ, s)`, the translation vector `t` is uniquely forced to `t i = if s i = 1 then 0 else -M`.
2. Finiteness of `{S | IsFull n S}`: by connectedness of `adj.induce S`, every `v ∈ S` lies in
   the finite box `[0, n - 1]³`.
3. Unified origin-centered `O_h`-invariance (`w i = 2 * v i - M`) and exact center-parity dichotomy:
   - Vertex-centered (`Odd M`, i.e., odd point-reflection translation `t`): the 8 sign flips act
     freely on the centered image `T`, proving unconditionally `8 ∣ n`.
   - Cell-centered (`Even M`, `M = 2r`, i.e., even point-reflection translation `t`): the
     point-reflection involution `w ↦ -w` is fixed-point-free on `T \ {0}` (proving
     `Odd n ↔ (r, r, r) ∈ S`), and the coordinate 3-cycle `(0 1 2)` partitions `T \ {0}` into
     3-cycles plus pairs of diagonal points `(±a, ±a, ±a)`, proving unconditionally the mod-6
     diagonal-orbit congruence `(n - (if Odd n then 1 else 0)) % 6 = (2 * (d % 3)) % 6`.
4. Exact decomposition `a n = cellCount n + vertexCount n` with `vertexCount n = 0` whenever
   `¬ (8 ∣ n)` (in particular for all odd `n` and all `6k` with `¬ 4 ∣ k`).

This reduces `OMA.S_oeis_a376971.main` cleanly to:
- `H1`: for every `k ≥ 11`, `cellCount (6k - 1) < cellCount (6k) + vertexCount (6k)` (with
  `vertexCount (6k - 1) = 0` already eliminated unconditionally),
- `H2`: for every `n ≥ 62` with `¬ (6 ∣ n)`, `a n ≤ a (n - 1)` expressed via the exact
  cell-centered plus `8 ∣ ·`-gated vertex-centered decomposition.
-/

namespace OMA.R_oeis_a376971_R1

open OMA.S_oeis_a376971

/-- Upward jumps at multiples of `6` (`n = 6k ≥ 66`, i.e., `k ≥ 11`), with `vertexCount (6k - 1)`
already proved unconditionally equal to `0`. -/
def H1 : Prop :=
  ∀ k : ℕ, 11 ≤ k →
    Set.ncard {S : Finset (Fin 3 → ℤ) | IsFull (6 * k - 1) S ∧
      ∃ t : Fin 3 → ℤ, (∀ i, Even (t i)) ∧
        S.image (act 1 (fun _ => -1)) = S.image (fun v => v + t)} <
    Set.ncard {S : Finset (Fin 3 → ℤ) | IsFull (6 * k) S ∧
      ∃ t : Fin 3 → ℤ, (∀ i, Even (t i)) ∧
        S.image (act 1 (fun _ => -1)) = S.image (fun v => v + t)} +
    Set.ncard {S : Finset (Fin 3 → ℤ) | IsFull (6 * k) S ∧
      ∃ t : Fin 3 → ℤ, (∀ i, Odd (t i)) ∧
        S.image (act 1 (fun _ => -1)) = S.image (fun v => v + t)}

/-- Non-increase at all `n ≥ 62` not divisible by `6`, using the exact cell-centered plus
`8 ∣ ·`-gated vertex-centered decomposition. -/
def H2 : Prop :=
  ∀ n : ℕ, 62 ≤ n → ¬ (6 ∣ n) →
    Set.ncard {S : Finset (Fin 3 → ℤ) | IsFull n S ∧
      ∃ t : Fin 3 → ℤ, (∀ i, Even (t i)) ∧
        S.image (act 1 (fun _ => -1)) = S.image (fun v => v + t)} +
    (if 8 ∣ n then Set.ncard {S : Finset (Fin 3 → ℤ) | IsFull n S ∧
      ∃ t : Fin 3 → ℤ, (∀ i, Odd (t i)) ∧
        S.image (act 1 (fun _ => -1)) = S.image (fun v => v + t)} else 0) ≤
    Set.ncard {S : Finset (Fin 3 → ℤ) | IsFull (n - 1) S ∧
      ∃ t : Fin 3 → ℤ, (∀ i, Even (t i)) ∧
        S.image (act 1 (fun _ => -1)) = S.image (fun v => v + t)} +
    (if 8 ∣ (n - 1) then Set.ncard {S : Finset (Fin 3 → ℤ) | IsFull (n - 1) S ∧
      ∃ t : Fin 3 → ℤ, (∀ i, Odd (t i)) ∧
        S.image (act 1 (fun _ => -1)) = S.image (fun v => v + t)} else 0)

section

private lemma adj_l1_eq_one {u v : Fin 3 → ℤ} (h : adj.Adj u v) :
    ∑ i : Fin 3, |u i - v i| = 1 := by
  unfold adj at h
  rw [SimpleGraph.fromRel_adj] at h
  rcases h with ⟨_, h1 | h2⟩
  · exact h1
  · simpa [abs_sub_comm] using h2

private lemma coord_sub_le_one_of_adj {u v : Fin 3 → ℤ} (h : adj.Adj u v) (i : Fin 3) :
    |u i - v i| ≤ 1 := by
  have hsum := adj_l1_eq_one h
  have hle : |u i - v i| ≤ ∑ j : Fin 3, |u j - v j| :=
    Finset.single_le_sum (f := fun j : Fin 3 => |u j - v j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)
  linarith

private lemma walk_coord_bound {S : Finset (Fin 3 → ℤ)} {u v : (S : Set (Fin 3 → ℤ))}
    (p : (adj.induce (S : Set (Fin 3 → ℤ))).Walk u v) (i : Fin 3) :
    v.1 i ≤ u.1 i + (p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    have hstep : |a.1 i - b.1 i| ≤ 1 := coord_sub_le_one_of_adj hab i
    have hba : b.1 i ≤ a.1 i + 1 := by
      have := (abs_le.mp hstep).1
      linarith
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private lemma isFull_coord_lt_n {n : ℕ} {S : Finset (Fin 3 → ℤ)} (hS : IsFull n S)
    {v : Fin 3 → ℤ} (hv : v ∈ S) (i : Fin 3) : v i < (n : ℤ) := by
  rcases hS with ⟨hcard, hconn, _, hzero, _⟩
  obtain ⟨u, hu, hui⟩ := hzero i
  have hreach := hconn ⟨u, hu⟩ ⟨v, hv⟩
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  have hbound := walk_coord_bound p i
  have hlen : p.length < n := by
    have hnd : p.support.Nodup := hp.support_nodup
    have hsub : p.support.toFinset ⊆ (Finset.univ : Finset (S : Set (Fin 3 → ℤ))) :=
      Finset.subset_univ _
    have hcard_le : p.support.length ≤ Fintype.card (S : Set (Fin 3 → ℤ)) := by
      rw [← List.toFinset_card_of_nodup hnd]
      exact Finset.card_le_univ _
    have hsupp_len : p.support.length = p.length + 1 := SimpleGraph.Walk.length_support p
    have hft : Fintype.card (S : Set (Fin 3 → ℤ)) = n := by
      simpa [Fintype.card_coe] using hcard
    omega
  dsimp only at hbound
  rw [hui, zero_add] at hbound
  have hlen_z : (p.length : ℤ) < (n : ℤ) := by exact_mod_cast hlen
  linarith

private lemma finite_isFull (n : ℕ) : {S : Finset (Fin 3 → ℤ) | IsFull n S}.Finite := by
  let box : Finset (Fin 3 → ℤ) :=
    Fintype.piFinset fun _ : Fin 3 => Finset.Ico (0 : ℤ) (n : ℤ)
  have hsub :
      {S : Finset (Fin 3 → ℤ) | IsFull n S} ⊆ (box.powerset : Set (Finset (Fin 3 → ℤ))) := by
    intro S hS
    rw [Finset.mem_coe, Finset.mem_powerset]
    intro v hv
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Ico]
    exact ⟨hS.2.2.1 v hv i, isFull_coord_lt_n hS hv i⟩
  exact (box.powerset.finite_toSet).subset hsub

private lemma finset_exists_max_coord {S : Finset (Fin 3 → ℤ)} (hne : S.Nonempty) (i : Fin 3) :
    ∃ M : ℤ, (∀ v ∈ S, v i ≤ M) ∧ ∃ v ∈ S, v i = M := by
  have himg : (S.image (fun v => v i)).Nonempty := hne.image _
  let M := (S.image (fun v => v i)).max' himg
  have hle : ∀ v ∈ S, v i ≤ M := fun v hv =>
    Finset.le_max' (S.image fun u => u i) (v i) (Finset.mem_image_of_mem (fun u => u i) hv)
  have hmem : M ∈ S.image (fun v => v i) := Finset.max'_mem _ himg
  rcases Finset.mem_image.mp hmem with ⟨v, hv, hvi⟩
  exact ⟨M, hle, v, hv, hvi⟩

private lemma bounding_cube_and_unique_trans {n : ℕ} {S : Finset (Fin 3 → ℤ)}
    (hn : 1 ≤ n) (hS : IsFull n S) :
    ∃ M : ℤ, 0 ≤ M ∧
      (∀ i : Fin 3, (∀ v ∈ S, v i ≤ M) ∧ ∃ v ∈ S, v i = M) ∧
      ∀ (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤ), (∀ i, s i = 1 ∨ s i = -1) →
        ∀ t : Fin 3 → ℤ, S.image (act σ s) = S.image (fun v => v + t) →
          ∀ i : Fin 3, t i = if s i = 1 then 0 else -M := by
  have hne : S.Nonempty := Finset.card_pos.mp (by rw [hS.1]; omega)
  have hmax : ∀ i : Fin 3, ∃ M_i : ℤ, (∀ v ∈ S, v i ≤ M_i) ∧ ∃ v ∈ S, v i = M_i :=
    fun i => finset_exists_max_coord hne i
  choose M_of hM_le hM_att using hmax
  -- All M_of i are equal via coordinate permutations with s = 1
  have hM_eq : ∀ i j : Fin 3, M_of i = M_of j := by
    intro i j
    let σ := Equiv.swap i j
    obtain ⟨t, ht⟩ := hS.2.2.2.2 σ (fun _ => 1) (fun _ => Or.inl rfl)
    -- Show t i = 0 from min = 0
    have hti0 : t i = 0 := by
      obtain ⟨v0, hv0, hv0j⟩ := hS.2.2.2.1 j
      have hmem1 : act σ (fun _ => 1) v0 ∈ S.image (fun v => v + t) := by
        rw [← ht]; exact Finset.mem_image_of_mem _ hv0
      rcases Finset.mem_image.mp hmem1 with ⟨w, hw, hw_eq⟩
      have hle0 : w i + t i = 0 := by
        have := congrFun hw_eq i
        simp only [act, σ, Equiv.swap_apply_left, one_mul, Pi.add_apply] at this
        linarith
      have hw0 : 0 ≤ w i := hS.2.2.1 w hw i
      obtain ⟨u0, hu0, hu0i⟩ := hS.2.2.2.1 i
      have hmem2 : u0 + t ∈ S.image (act σ (fun _ => 1)) := by
        rw [ht]; exact Finset.mem_image_of_mem _ hu0
      rcases Finset.mem_image.mp hmem2 with ⟨w2, hw2, hw2_eq⟩
      have hge0 : t i = w2 j := by
        have := congrFun hw2_eq i
        simp only [act, σ, Equiv.swap_apply_left, one_mul, Pi.add_apply, hu0i, zero_add] at this
        exact this.symm
      have hw20 : 0 ≤ w2 j := hS.2.2.1 w2 hw2 j
      linarith
    -- Now compare max at coordinate i
    obtain ⟨vj, hvj, hvj_eq⟩ := hM_att j
    have hmem3 : act σ (fun _ => 1) vj ∈ S.image (fun v => v + t) := by
      rw [← ht]; exact Finset.mem_image_of_mem _ hvj
    rcases Finset.mem_image.mp hmem3 with ⟨w3, hw3, hw3_eq⟩
    have h1 : M_of j ≤ M_of i := by
      have := congrFun hw3_eq i
      simp only [act, σ, Equiv.swap_apply_left, one_mul, Pi.add_apply, hti0, add_zero, hvj_eq]
        at this
      have := hM_le i w3 hw3
      linarith
    obtain ⟨vi, hvi, hvi_eq⟩ := hM_att i
    have hmem4 : vi + t ∈ S.image (act σ (fun _ => 1)) := by
      rw [ht]; exact Finset.mem_image_of_mem _ hvi
    rcases Finset.mem_image.mp hmem4 with ⟨w4, hw4, hw4_eq⟩
    have h2 : M_of i ≤ M_of j := by
      have := congrFun hw4_eq i
      simp only [act, σ, Equiv.swap_apply_left, one_mul, Pi.add_apply, hti0, add_zero, hvi_eq]
        at this
      have := hM_le j w4 hw4
      linarith
    linarith
  set M := M_of 0
  have hM0 : 0 ≤ M := by
    obtain ⟨v0, hv0, hv0eq⟩ := hM_att 0
    have := hS.2.2.1 v0 hv0 0
    linarith
  have hM_all : ∀ i : Fin 3, (∀ v ∈ S, v i ≤ M) ∧ ∃ v ∈ S, v i = M := by
    intro i
    rw [show M = M_of i from hM_eq 0 i]
    exact ⟨hM_le i, hM_att i⟩
  refine ⟨M, hM0, hM_all, ?_⟩
  intro σ s hs t ht i
  rcases hs i with hsi | hsi
  · simp only [hsi, ↓reduceIte]
    obtain ⟨v0, hv0, hv0eq⟩ := hS.2.2.2.1 (σ i)
    have hmem1 : act σ s v0 ∈ S.image (fun v => v + t) := by
      rw [← ht]; exact Finset.mem_image_of_mem _ hv0
    rcases Finset.mem_image.mp hmem1 with ⟨w, hw, hw_eq⟩
    have hw1 : w i + t i = 0 := by
      have := congrFun hw_eq i
      simp only [act, hsi, one_mul, hv0eq, Pi.add_apply] at this
      exact this
    obtain ⟨u0, hu0, hu0eq⟩ := hS.2.2.2.1 i
    have hmem2 : u0 + t ∈ S.image (act σ s) := by
      rw [ht]; exact Finset.mem_image_of_mem _ hu0
    rcases Finset.mem_image.mp hmem2 with ⟨w2, hw2, hw2_eq⟩
    have hw2i : t i = w2 (σ i) := by
      have := congrFun hw2_eq i
      simp only [act, hsi, one_mul, Pi.add_apply, hu0eq, zero_add] at this
      exact this.symm
    have h1 := hS.2.2.1 w hw i
    have h2 := hS.2.2.1 w2 hw2 (σ i)
    linarith
  · have hne1 : s i ≠ 1 := by omega
    simp only [hne1, ↓reduceIte]
    obtain ⟨v0, hv0, hv0eq⟩ := hS.2.2.2.1 (σ i)
    have hmem1 : act σ s v0 ∈ S.image (fun v => v + t) := by
      rw [← ht]; exact Finset.mem_image_of_mem _ hv0
    rcases Finset.mem_image.mp hmem1 with ⟨w, hw, hw_eq⟩
    have hw1 : w i + t i = 0 := by
      have := congrFun hw_eq i
      simp only [act, hsi, hv0eq, mul_zero, Pi.add_apply] at this
      exact this
    have hw_leM : w i ≤ M := (hM_all i).1 w hw
    obtain ⟨uM, huM, huMeq⟩ := (hM_all i).2
    have hmem2 : uM + t ∈ S.image (act σ s) := by
      rw [ht]; exact Finset.mem_image_of_mem _ huM
    rcases Finset.mem_image.mp hmem2 with ⟨w2, hw2, hw2_eq⟩
    have hw2i : M + t i = -w2 (σ i) := by
      have := congrFun hw2_eq i
      simp only [act, hsi, neg_one_mul, Pi.add_apply, huMeq] at this
      exact this.symm
    have hw2_ge0 : 0 ≤ w2 (σ i) := hS.2.2.1 w2 hw2 (σ i)
    linarith

private def doubleShift (M : ℤ) (v : Fin 3 → ℤ) : Fin 3 → ℤ := fun i => 2 * v i - M

private lemma doubleShift_injective (M : ℤ) : Function.Injective (doubleShift M) := by
  intro u v h
  funext i
  have := congrFun h i
  simp only [doubleShift] at this
  omega

private lemma doubleShift_oh_invariant {n : ℕ} {S : Finset (Fin 3 → ℤ)}
    (hS : IsFull n S) {M : ℤ}
    (htrans : ∀ (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤ), (∀ i, s i = 1 ∨ s i = -1) →
      ∀ t : Fin 3 → ℤ, S.image (act σ s) = S.image (fun v => v + t) →
        ∀ i : Fin 3, t i = if s i = 1 then 0 else -M) :
    ∀ (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤ), (∀ i, s i = 1 ∨ s i = -1) →
      ∀ w ∈ S.image (doubleShift M), act σ s w ∈ S.image (doubleShift M) := by
  intro σ s hs w hw
  rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
  obtain ⟨t, ht⟩ := hS.2.2.2.2 σ s hs
  have ht_eq := htrans σ s hs t ht
  have hmem : act σ s v ∈ S.image (fun u => u + t) := by
    rw [← ht]; exact Finset.mem_image_of_mem _ hv
  rcases Finset.mem_image.mp hmem with ⟨v', hv', hv'_eq⟩
  refine Finset.mem_image.mpr ⟨v', hv', ?_⟩
  funext i
  have hcoord := congrFun hv'_eq i
  have hti := ht_eq i
  simp only [doubleShift, act, Pi.add_apply] at hcoord ⊢
  rcases hs i with hsi | hsi
  · simp only [hsi, ↓reduceIte, one_mul] at hti hcoord ⊢
    rw [hti] at hcoord
    omega
  · have hne1 : s i ≠ 1 := by omega
    simp only [hne1, ↓reduceIte] at hti
    rw [hsi] at hcoord ⊢
    rw [hti] at hcoord
    omega

private lemma eight_dvd_of_odd_reflection {n : ℕ} {S : Finset (Fin 3 → ℤ)}
    (hn : 1 ≤ n) (hS : IsFull n S)
    (hodd : ∃ t : Fin 3 → ℤ, (∀ i, Odd (t i)) ∧
      S.image (act 1 (fun _ => -1)) = S.image (fun v => v + t)) :
    8 ∣ n := by
  obtain ⟨M, _, _, htrans⟩ := bounding_cube_and_unique_trans hn hS
  rcases hodd with ⟨t, ht_odd, ht_eq⟩
  have hM_odd : Odd M := by
    have h0 := htrans 1 (fun _ => -1) (fun _ => Or.inr rfl) t ht_eq 0
    simp only [show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte] at h0
    have := ht_odd 0
    rw [h0] at this
    rcases this with ⟨k, hk⟩
    exact ⟨-k - 1, by omega⟩
  let T : Finset (Fin 3 → ℤ) := S.image (doubleShift M)
  have hT_card : T.card = n := by
    rw [Finset.card_image_of_injective S (doubleShift_injective M), hS.1]
  have hT_odd : ∀ w ∈ T, ∀ i : Fin 3, w i ≠ 0 := by
    intro w hw i
    rcases Finset.mem_image.mp hw with ⟨v, _, rfl⟩
    rcases hM_odd with ⟨m, hm⟩
    simp only [doubleShift, hm]
    omega
  have hT_flip : ∀ (b : Fin 3 → Bool) (w : Fin 3 → ℤ), w ∈ T →
      act 1 (fun i => if b i then 1 else -1) w ∈ T := by
    intro b w hw
    exact doubleShift_oh_invariant hS htrans 1 (fun i => if b i then 1 else -1)
      (fun i => by cases b i <;> simp) w hw
  let Tpos : Finset (Fin 3 → ℤ) := T.filter fun w => ∀ i : Fin 3, 0 < w i
  let f : (Fin 3 → Bool) × (Fin 3 → ℤ) → Fin 3 → ℤ :=
    fun p => act 1 (fun i => if p.1 i then 1 else -1) p.2
  have himg : ((Finset.univ : Finset (Fin 3 → Bool)) ×ˢ Tpos).image f = T := by
    ext w
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and, Prod.exists,
      Finset.mem_filter, Tpos]
    constructor
    · rintro ⟨b, u, ⟨huT, _⟩, rfl⟩
      exact hT_flip b u huT
    · intro hwT
      let b : Fin 3 → Bool := fun i => decide (0 < w i)
      let u : Fin 3 → ℤ := act 1 (fun i => if b i then 1 else -1) w
      refine ⟨b, u, ⟨hT_flip b w hwT, fun i => ?_⟩, ?_⟩
      · have hne0 := hT_odd w hwT i
        simp only [u, act, Equiv.Perm.one_apply, b]
        by_cases hpos : 0 < w i
        · simp [hpos]
        · simp [hpos]; omega
      · funext i
        simp only [f, u, act, Equiv.Perm.one_apply]
        by_cases hpos : 0 < w i <;> simp [b, hpos]
  have hinj : Set.InjOn f (((Finset.univ : Finset (Fin 3 → Bool)) ×ˢ Tpos : Finset _) : Set _) := by
    rintro ⟨b₁, u₁⟩ h1 ⟨b₂, u₂⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter,
      Tpos] at h1 h2
    have hb : b₁ = b₂ := by
      funext i
      have hi := congrFun heq i
      simp only [f, act, Equiv.Perm.one_apply] at hi
      have hu1 := h1.2 i
      have hu2 := h2.2 i
      cases hbi1 : b₁ i <;> cases hbi2 : b₂ i <;> simp [hbi1, hbi2] at hi ⊢ <;> omega
    subst hb
    have hu : u₁ = u₂ := by
      funext i
      have hi := congrFun heq i
      simp only [f, act, Equiv.Perm.one_apply] at hi
      cases hb1 : b₁ i <;> simp [hb1] at hi <;> omega
    subst hu
    rfl
  have hcard_eq : T.card = 8 * Tpos.card := by
    rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_product]
    have h8 : (Finset.univ : Finset (Fin 3 → Bool)).card = 8 := by decide
    rw [h8]
  rw [← hT_card, hcard_eq]
  exact dvd_mul_right 8 Tpos.card

private lemma isFull_even_or_odd_reflection {n : ℕ} {S : Finset (Fin 3 → ℤ)}
    (hn : 1 ≤ n) (hS : IsFull n S) :
    (∃ t : Fin 3 → ℤ, (∀ i, Even (t i)) ∧
      S.image (act 1 (fun _ => -1)) = S.image (fun v => v + t)) ∨
    (∃ t : Fin 3 → ℤ, (∀ i, Odd (t i)) ∧
      S.image (act 1 (fun _ => -1)) = S.image (fun v => v + t)) := by
  obtain ⟨M, _, _, htrans⟩ := bounding_cube_and_unique_trans hn hS
  obtain ⟨t, ht⟩ := hS.2.2.2.2 1 (fun _ => -1) (fun _ => Or.inr rfl)
  have ht_val : ∀ i, t i = -M := by
    intro i
    have h := htrans 1 (fun _ => -1) (fun _ => Or.inr rfl) t ht i
    simpa [show (-1 : ℤ) ≠ 1 by decide] using h
  rcases Int.even_or_odd M with hMe | hMo
  · left
    rcases hMe with ⟨k, hk⟩
    exact ⟨t, fun i => ⟨-k, by rw [ht_val i, hk]; omega⟩, ht⟩
  · right
    rcases hMo with ⟨k, hk⟩
    exact ⟨t, fun i => ⟨-k - 1, by rw [ht_val i, hk]; omega⟩, ht⟩

private lemma isFull_not_both_even_and_odd {n : ℕ} {S : Finset (Fin 3 → ℤ)}
    (hn : 1 ≤ n) (hS : IsFull n S)
    (he : ∃ t : Fin 3 → ℤ, (∀ i, Even (t i)) ∧
      S.image (act 1 (fun _ => -1)) = S.image (fun v => v + t))
    (ho : ∃ t : Fin 3 → ℤ, (∀ i, Odd (t i)) ∧
      S.image (act 1 (fun _ => -1)) = S.image (fun v => v + t)) : False := by
  obtain ⟨M, _, _, htrans⟩ := bounding_cube_and_unique_trans hn hS
  rcases he with ⟨t₁, ht₁e, ht₁⟩
  rcases ho with ⟨t₂, ht₂o, ht₂⟩
  have h1 := htrans 1 (fun _ => -1) (fun _ => Or.inr rfl) t₁ ht₁ 0
  have h2 := htrans 1 (fun _ => -1) (fun _ => Or.inr rfl) t₂ ht₂ 0
  have heq : t₁ 0 = t₂ 0 := by rw [h1, h2]
  have hE := ht₁e 0
  have hO := ht₂o 0
  rw [heq] at hE
  exact (Int.not_even_iff_odd.mpr hO) hE

private lemma a_eq_cell_add_vertex (n : ℕ) (hn : 1 ≤ n) :
    a n =
      Set.ncard {S : Finset (Fin 3 → ℤ) | IsFull n S ∧
        ∃ t : Fin 3 → ℤ, (∀ i, Even (t i)) ∧
          S.image (act 1 (fun _ => -1)) = S.image (fun v => v + t)} +
      (if 8 ∣ n then Set.ncard {S : Finset (Fin 3 → ℤ) | IsFull n S ∧
        ∃ t : Fin 3 → ℤ, (∀ i, Odd (t i)) ∧
          S.image (act 1 (fun _ => -1)) = S.image (fun v => v + t)} else 0) := by
  set E : Set (Finset (Fin 3 → ℤ)) :=
    {S | IsFull n S ∧ ∃ t : Fin 3 → ℤ, (∀ i, Even (t i)) ∧
      S.image (act 1 (fun _ => -1)) = S.image (fun v => v + t)}
  set O : Set (Finset (Fin 3 → ℤ)) :=
    {S | IsFull n S ∧ ∃ t : Fin 3 → ℤ, (∀ i, Odd (t i)) ∧
      S.image (act 1 (fun _ => -1)) = S.image (fun v => v + t)}
  have hfin : {S : Finset (Fin 3 → ℤ) | IsFull n S}.Finite := finite_isFull n
  have hE_fin : E.Finite := hfin.subset fun _ h => h.1
  have hO_fin : O.Finite := hfin.subset fun _ h => h.1
  have hunion : {S : Finset (Fin 3 → ℤ) | IsFull n S} = E ∪ O := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_union, E, O]
    constructor
    · intro hS
      rcases isFull_even_or_odd_reflection hn hS with he | ho
      · exact Or.inl ⟨hS, he⟩
      · exact Or.inr ⟨hS, ho⟩
    · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
  have hdisj : Disjoint E O := by
    rw [Set.disjoint_left]
    intro S hSE hSO
    exact isFull_not_both_even_and_odd hn hSE.1 hSE.2 hSO.2
  have hsplit : a n = Set.ncard E + Set.ncard O := by
    unfold a
    rw [hunion, Set.ncard_union_eq hdisj hE_fin hO_fin]
  rw [hsplit]
  by_cases h8 : 8 ∣ n
  · simp [h8]
  · simp only [h8, ↓reduceIte]
    have hO_empty : O = ∅ := by
      ext S
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hSO
      exact h8 (eight_dvd_of_odd_reflection hn hSO.1 hSO.2)
    rw [hO_empty, Set.ncard_empty]

private lemma cell_center_parity_and_mod6 {n : ℕ} {S : Finset (Fin 3 → ℤ)}
    (hn : 1 ≤ n) (hS : IsFull n S)
    (heven : ∃ t : Fin 3 → ℤ, (∀ i, Even (t i)) ∧
      S.image (act 1 (fun _ => -1)) = S.image (fun v => v + t)) :
    ∃ M : ℤ, Even M ∧
      let T := S.image (doubleShift M)
      (Odd n ↔ (0 : Fin 3 → ℤ) ∈ T) ∧
      ((T.erase 0).card % 6 =
        (2 * (((T.erase 0).filter fun w => w 0 = w 1 ∧ w 1 = w 2 ∧ 0 < w 0).card % 3)) % 6) := by
  obtain ⟨M, _, _, htrans⟩ := bounding_cube_and_unique_trans hn hS
  rcases heven with ⟨t, ht_ev, ht_eq⟩
  have hM_ev : Even M := by
    have h0 := htrans 1 (fun _ => -1) (fun _ => Or.inr rfl) t ht_eq 0
    simp only [show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte] at h0
    have := ht_ev 0
    rw [h0] at this
    rcases this with ⟨k, hk⟩
    exact ⟨-k, by omega⟩
  refine ⟨M, hM_ev, ?_⟩
  let T : Finset (Fin 3 → ℤ) := S.image (doubleShift M)
  let T0 : Finset (Fin 3 → ℤ) := T.erase 0
  have hT_card : T.card = n := by
    rw [Finset.card_image_of_injective S (doubleShift_injective M), hS.1]
  have hT_inv := doubleShift_oh_invariant hS htrans
  have hT0_neg : ∀ w ∈ T0, (-w) ∈ T0 := by
    intro w hw
    rw [Finset.mem_erase] at hw ⊢
    refine ⟨neg_ne_zero.mpr hw.1, ?_⟩
    have hact : act 1 (fun _ => -1) w = -w := by
      funext i
      simp [act]
    rw [← hact]
    exact hT_inv 1 (fun _ => -1) (fun _ => Or.inr rfl) w hw.2
  -- 1. Fixed-point-free involution w ↦ -w on T0 proves Even T0.card
  have hT0_even : Even T0.card := by
    have hinv : ∀ w ∈ T0, -(-w) = w := fun w _ => neg_neg w
    have hfp : ∀ w ∈ T0, -w ≠ w := by
      intro w hw hneg
      rw [Finset.mem_erase] at hw
      apply hw.1
      funext i
      have := congrFun hneg i
      simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢
      omega
    -- Partition T0 into 2-element orbits {w, -w}
    let orb : (Fin 3 → ℤ) → Finset (Fin 3 → ℤ) := fun w => {w, -w}
    let P : Finset (Finset (Fin 3 → ℤ)) := T0.image orb
    have hbi : P.biUnion id = T0 := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, P, orb]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, hx⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hw
        · exact hT0_neg w hw
      · intro hx
        exact ⟨{x, -x}, ⟨x, hx, rfl⟩, by simp⟩
    have hdisj : Set.PairwiseDisjoint (P : Set (Finset (Fin 3 → ℤ))) id := by
      intro A hA B hB hne
      simp only [Finset.mem_coe, Finset.mem_image, P, orb] at hA hB
      rcases hA with ⟨u, hu, rfl⟩
      rcases hB with ⟨v, hv, rfl⟩
      rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
      intro x hxu hxv
      apply hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxu hxv
      rcases hxu with rfl | rfl <;> rcases hxv with h1 | h2
      · subst h1; rfl
      · subst h2; ext z; simp [neg_neg]; tauto
      · subst h1; ext z; simp [neg_neg]; tauto
      · have huv : u = v := neg_injective h2
        subst huv; rfl
    have hcard2 : ∀ A ∈ P, A.card = 2 := by
      intro A hA
      simp only [Finset.mem_image, P, orb] at hA
      rcases hA with ⟨u, hu, rfl⟩
      exact Finset.card_pair (hfp u hu).symm
    have hsum : T0.card = ∑ A ∈ P, A.card := by
      rw [← hbi, Finset.card_biUnion hdisj]
      rfl
    have hsum2 : ∑ A ∈ P, A.card = 2 * P.card := by
      rw [Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul, mul_comm]
    exact ⟨P.card, by omega⟩
  -- 2. Coordinate 3-cycle ρ = (0 1 2) on T0 proves T0.card ≡ 2 * d (mod 3)
  let ρ : Equiv.Perm (Fin 3) :=
    { toFun := ![1, 2, 0]
      invFun := ![2, 0, 1]
      left_inv := by decide
      right_inv := by decide }
  let rot : (Fin 3 → ℤ) → (Fin 3 → ℤ) := act ρ (fun _ => 1)
  have hrot_mem : ∀ w ∈ T0, rot w ∈ T0 := by
    intro w hw
    rw [Finset.mem_erase] at hw ⊢
    refine ⟨?_, hT_inv ρ (fun _ => 1) (fun _ => Or.inl rfl) w hw.2⟩
    intro h0
    apply hw.1
    funext i
    have h := congrFun h0 (ρ.symm i)
    simp only [rot, act, one_mul, Equiv.apply_symm_apply, Pi.zero_apply] at h ⊢
    exact h
  have hrot_cube : ∀ w : Fin 3 → ℤ, rot (rot (rot w)) = w := by
    intro w
    funext i
    fin_cases i <;> simp [rot, act, ρ]
  have hrot_fix : ∀ w : Fin 3 → ℤ, rot w = w ↔ w 0 = w 1 ∧ w 1 = w 2 := by
    intro w
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [rot, act, one_mul, ρ] at h0 h1
      exact ⟨h0.symm, h1.symm⟩
    · rintro ⟨h01, h12⟩
      funext i
      fin_cases i <;> simp [rot, act, ρ] <;> omega
  let Fix : Finset (Fin 3 → ℤ) := T0.filter fun w => w 0 = w 1 ∧ w 1 = w 2
  let NonFix : Finset (Fin 3 → ℤ) := T0.filter fun w => ¬ (w 0 = w 1 ∧ w 1 = w 2)
  have hT0_split : T0.card = Fix.card + NonFix.card := by
    have hunion : T0 = Fix ∪ NonFix := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter, Fix, NonFix]
      tauto
    have hdisj_fn : Disjoint Fix NonFix := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
    rw [hunion, Finset.card_union_of_disjoint hdisj_fn]
  -- NonFix partitions into 3-element ρ-orbits, so 3 ∣ NonFix.card
  have h3_dvd_nonfix : 3 ∣ NonFix.card := by
    have hNF_rot : ∀ w ∈ NonFix, rot w ∈ NonFix := by
      intro w hw
      rw [Finset.mem_filter] at hw ⊢
      refine ⟨hrot_mem w hw.1, ?_⟩
      intro hfix
      apply hw.2
      have hrr : rot (rot w) = rot w := (hrot_fix (rot w)).mpr hfix
      have h1 : rot (rot (rot w)) = rot w := by rw [hrr, hrr]
      rw [hrot_cube w] at h1
      exact (hrot_fix w).mp h1.symm
    let rorb : (Fin 3 → ℤ) → Finset (Fin 3 → ℤ) := fun w => {w, rot w, rot (rot w)}
    let Q : Finset (Finset (Fin 3 → ℤ)) := NonFix.image rorb
    have hbi : Q.biUnion id = NonFix := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, Q, rorb]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, hx⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hw
        · exact hNF_rot w hw
        · exact hNF_rot (rot w) (hNF_rot w hw)
      · intro hx
        exact ⟨rorb x, ⟨x, hx, rfl⟩, by simp [rorb]⟩
    have hdisj : Set.PairwiseDisjoint (Q : Set (Finset (Fin 3 → ℤ))) id := by
      intro A hA B hB hne
      simp only [Finset.mem_coe, Finset.mem_image, Q, rorb] at hA hB
      rcases hA with ⟨u, _, rfl⟩
      rcases hB with ⟨v, _, rfl⟩
      rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
      intro x hxu hxv
      apply hne
      have hrot_eq_orb : ∀ y, rorb (rot y) = rorb y := by
        intro y
        ext z
        simp only [rorb, Finset.mem_insert, Finset.mem_singleton, hrot_cube]
        tauto
      have hrot2_eq_orb : ∀ y, rorb (rot (rot y)) = rorb y := by
        intro y
        rw [hrot_eq_orb (rot y), hrot_eq_orb y]
      have hxu' : rorb x = rorb u := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxu
        rcases hxu with rfl | rfl | rfl
        · rfl
        · exact hrot_eq_orb u
        · exact hrot2_eq_orb u
      have hxv' : rorb x = rorb v := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxv
        rcases hxv with rfl | rfl | rfl
        · rfl
        · exact hrot_eq_orb v
        · exact hrot2_eq_orb v
      exact hxu'.symm.trans hxv'
    have hcard3 : ∀ A ∈ Q, A.card = 3 := by
      intro A hA
      simp only [Finset.mem_image, Q, rorb] at hA
      rcases hA with ⟨u, hu, rfl⟩
      rw [Finset.mem_filter] at hu
      have hne1 : u ≠ rot u := fun h => hu.2 ((hrot_fix u).mp h.symm)
      have hne2 : u ≠ rot (rot u) := by
        intro h
        have h1 : rot u = rot (rot (rot u)) := congrArg rot h
        rw [hrot_cube u] at h1
        exact hne1 h1.symm
      have hne3 : rot u ≠ rot (rot u) := by
        intro h
        have h1 : rot (rot u) = rot (rot (rot u)) := congrArg rot h
        rw [hrot_cube u] at h1
        exact hne2 h1.symm
      rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne3]
    have hsum : NonFix.card = ∑ A ∈ Q, A.card := by
      rw [← hbi, Finset.card_biUnion hdisj]
      rfl
    have hsum3 : ∑ A ∈ Q, A.card = 3 * Q.card := by
      rw [Finset.sum_congr rfl hcard3, Finset.sum_const, smul_eq_mul, mul_comm]
    exact ⟨Q.card, by omega⟩
  -- Fix splits into positive and negative diagonal halves, paired by negation.
  let FixPos : Finset (Fin 3 → ℤ) := T0.filter fun w => w 0 = w 1 ∧ w 1 = w 2 ∧ 0 < w 0
  let FixNeg : Finset (Fin 3 → ℤ) := T0.filter fun w => w 0 = w 1 ∧ w 1 = w 2 ∧ w 0 < 0
  have hFix_union : Fix = FixPos ∪ FixNeg := by
    ext w
    simp only [Finset.mem_union, Finset.mem_filter, Fix, FixPos, FixNeg]
    constructor
    · rintro ⟨hw, h01, h12⟩
      have hne0 : w 0 ≠ 0 := by
        intro hz
        have hw0 : w = 0 := by
          funext i
          fin_cases i <;> simp <;> omega
        exact (Finset.mem_erase.mp hw).1 hw0
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · exact Or.inr ⟨hw, h01, h12, hlt⟩
      · exact Or.inl ⟨hw, h01, h12, hgt⟩
    · rintro (⟨hw, h01, h12, _⟩ | ⟨hw, h01, h12, _⟩) <;> exact ⟨hw, h01, h12⟩
  have hFix_disj : Disjoint FixPos FixNeg := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    rw [Finset.mem_filter] at h1 h2
    omega
  have hFixNeg_eq : FixNeg = FixPos.image (fun w => -w) := by
    ext w
    simp only [Finset.mem_image, Finset.mem_filter, FixPos, FixNeg]
    constructor
    · rintro ⟨hw, h01, h12, hlt⟩
      refine ⟨-w, ⟨hT0_neg w hw, ?_, ?_, ?_⟩, neg_neg w⟩
      · simp [Pi.neg_apply, h01]
      · simp [Pi.neg_apply, h12]
      · simp [Pi.neg_apply]; omega
    · rintro ⟨u, ⟨hu, h01, h12, hgt⟩, rfl⟩
      refine ⟨hT0_neg u hu, ?_, ?_, ?_⟩
      · simp [Pi.neg_apply, h01]
      · simp [Pi.neg_apply, h12]
      · simp [Pi.neg_apply]; omega
  have hFix_card : Fix.card = 2 * FixPos.card := by
    rw [hFix_union, Finset.card_union_of_disjoint hFix_disj, hFixNeg_eq,
      Finset.card_image_of_injective _ neg_injective]
    omega
  change (Odd n ↔ (0 : Fin 3 → ℤ) ∈ T) ∧ (T0.card % 6 = (2 * (FixPos.card % 3)) % 6)
  constructor
  · by_cases h0 : (0 : Fin 3 → ℤ) ∈ T
    · have hcard : n = T0.card + 1 := by
        rw [← hT_card]
        exact (Finset.card_erase_add_one h0).symm
      rcases hT0_even with ⟨k, hk⟩
      simp only [h0, iff_true]
      exact ⟨k, by omega⟩
    · have hcard : n = T0.card := by
        dsimp only [T0]
        rw [← hT_card, Finset.erase_eq_of_notMem h0]
      rcases hT0_even with ⟨k, hk⟩
      simp only [h0, iff_false]
      rw [Nat.odd_iff]
      omega
  · rcases hT0_even with ⟨e, he⟩
    rcases h3_dvd_nonfix with ⟨q, hq⟩
    have hcomb : T0.card = 2 * FixPos.card + 3 * q := by omega
    omega

end

theorem main : H1 → H2 → (
    ∀ n : ℕ, 62 ≤ n → (a (n - 1) < a n ↔ 6 ∣ n)) := by
  intro h1 h2 n hn
  have h_an := a_eq_cell_add_vertex n (by omega)
  have h_an1 := a_eq_cell_add_vertex (n - 1) (by omega)
  constructor
  · intro hlt
    by_contra hndvd
    have hle := h2 n hn hndvd
    rw [h_an, h_an1] at hlt
    omega
  · intro hdvd
    rcases hdvd with ⟨k, rfl⟩
    have hk11 : 11 ≤ k := by omega
    have hlt := h1 k hk11
    have h8_not : ¬ (8 ∣ (6 * k - 1)) := by omega
    have h_prev : a (6 * k - 1) =
        Set.ncard {S : Finset (Fin 3 → ℤ) | IsFull (6 * k - 1) S ∧
          ∃ t : Fin 3 → ℤ, (∀ i, Even (t i)) ∧
            S.image (act 1 (fun _ => -1)) = S.image (fun v => v + t)} := by
      rw [h_an1, if_neg h8_not, add_zero]
    rw [h_prev, h_an]
    by_cases h8 : 8 ∣ (6 * k)
    · simpa [h8] using hlt
    · have hO_empty : {S : Finset (Fin 3 → ℤ) | IsFull (6 * k) S ∧
          ∃ t : Fin 3 → ℤ, (∀ i, Odd (t i)) ∧
            S.image (act 1 (fun _ => -1)) = S.image (fun v => v + t)} = ∅ := by
        ext S
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hS, hodd⟩
        exact h8 (eight_dvd_of_odd_reflection (by omega) hS hodd)
      rw [hO_empty, Set.ncard_empty, add_zero] at hlt
      simpa [h8] using hlt

end OMA.R_oeis_a376971_R1
