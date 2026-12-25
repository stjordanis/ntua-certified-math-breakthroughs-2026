import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation

/-!
# Independent Dual-Kernel Disproof of DeVos's Rainbow Directed Cycle Question

Upstream target (`google-deepmind/formal-conjectures` live `main` `b8e02458`, `2026-12-25`):
`FormalConjectures/Other/SandsSauerWoodrow.lean`,
`SandsSauerWoodrow.sands_sauer_woodrow.variants.rainbow_cycle`
(`@[category research open, question, AMS 5]`).

Matt DeVos (Open Problem Garden, July 15, 2008) noted that the Galeana-Sánchez–Rojas-Monroy (2004)
6-vertex 4-coloured tournament has no rainbow directed triangle (though it does contain a
rainbow directed 4-cycle) and asked whether forbidding rainbow directed cycles of *all* lengths
guarantees a vertex reaching every other vertex by a monochromatic directed path.

## Prior-Art & Independent Attribution
No claim of priority is made for the refutation itself: prior public Lean 4 refutations of the
same statement exist in **Jose Antonio Ponce Cerón** (`jose-ponce-1/ssw-rainbow-cycle-lean`,
2026-12-24 15:47 UTC — earliest public Lean 4 refutation) and **`AccelerateHumanity/open-math-swarm`**
(2026-12-25 07:06 UTC). The underlying 6-vertex, 4-coloured tournament isomorphism class also
appeared earlier (without remark on longer rainbow cycles) in
`vibemathing/problem-opg-1808-monochromatic-reachability#8` (2026-09-06) and
**K. Buehler** (`kbuehler17/ssw-four-colours-lean`, `PALOMAR-2026-12-21-000079`, 2026-12-20).
This module provides an independent bitmask-closed pure-kernel Lean 4.33.1 refutation certified
independently by both Lean 4.33.1 and the zero-shared-code Rust kernel `nanoda_bin v0.4.33`.

We refute the statement verbatim with an explicit 6-vertex 4-coloured tournament (`15` arcs, `4` colours):
- `0 →₀ 1`, `0 →₁ 3`, `0 →₁ 5`
- `1 →₃ 4`, `1 →₂ 5`
- `2 →₂ 0`, `2 →₁ 1`, `2 →₀ 3`
- `3 →₃ 1`, `3 →₀ 5`
- `4 →₀ 0`, `4 →₃ 2`, `4 →₁ 3`
- `5 →₂ 2`, `5 →₁ 4`

It has:
- no rainbow directed 3-cycle,
- no rainbow directed 4-cycle,
- no rainbow directed cycle of length `≥ 5` (by pigeonhole on 4 colours), and
- for every vertex `v : Fin 6`, an explicit vertex `miss v : Fin 6` unreachable from `v`
  by any monochromatic directed path (certified via closed reachability bitmasks).

Pure-kernel proof using only standard foundational logic and kernel reduction.
-/

namespace Digraph

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.Digraph.Tournament`. -/
def IsTournament {V : Type*} (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))

end Digraph

namespace SandsSauerWoodrow

variable {V C : Type*}

/-- Verbatim from `FormalConjectures.Other.SandsSauerWoodrow`.
`w` is reachable from `v` by a monochromatic directed path for the arc colouring `c`. -/
def MonoReachable (G : Digraph V) (c : V → V → C) (v w : V) : Prop :=
  ∃ i, Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ c a b = i) v w

namespace RainbowCycleCounterexample

/-- Outgoing adjacency bitmask of each vertex `a ∈ {0..5}`. -/
def adjMask : Fin 6 → Nat
  | ⟨0, _⟩ => 42
  | ⟨1, _⟩ => 48
  | ⟨2, _⟩ => 11
  | ⟨3, _⟩ => 34
  | ⟨4, _⟩ => 13
  | ⟨5, _⟩ => 20

/-- Boolean adjacency predicate. -/
def adjBool (a b : Fin 6) : Bool := (adjMask a).testBit b.1

/-- Colour of the edge between `a` and `b` (2-bit packed rows matching the 15 arcs). -/
def colRow : Fin 6 → Nat
  | ⟨0, _⟩ => 1120
  | ⟨1, _⟩ => 3024
  | ⟨2, _⟩ => 2822
  | ⟨3, _⟩ => 269
  | ⟨4, _⟩ => 1148
  | ⟨5, _⟩ => 297

def colNat (a b : Fin 6) : Nat := ((colRow a) >>> (2 * b.1)) &&& 3

def col (a b : Fin 6) : Fin 4 :=
  ⟨colNat a b, by
    have h : colNat a b < 4 := by
      unfold colNat
      exact Nat.and_lt_two_pow _ (n := 2) (by decide)
    exact h⟩

/-- The 6-vertex witness tournament. -/
def G : Digraph (Fin 6) where
  Adj a b := adjBool a b = true

/-- For each vertex `v`, a vertex unreachable from `v` by any monochromatic directed path. -/
def miss : Fin 6 → Fin 6
  | ⟨0, _⟩ => ⟨2, by decide⟩
  | ⟨1, _⟩ => ⟨3, by decide⟩
  | ⟨2, _⟩ => ⟨4, by decide⟩
  | ⟨3, _⟩ => ⟨0, by decide⟩
  | ⟨4, _⟩ => ⟨5, by decide⟩
  | ⟨5, _⟩ => ⟨1, by decide⟩

/-- Bit `w` of `reach v i` indicates that `w` is reachable from `v` via arcs of colour `i`. -/
def reach : Fin 6 → Fin 4 → Nat
  | ⟨0, _⟩, ⟨0, _⟩ => 3
  | ⟨0, _⟩, ⟨1, _⟩ => 57
  | ⟨0, _⟩, ⟨2, _⟩ => 1
  | ⟨0, _⟩, ⟨3, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 2
  | ⟨1, _⟩, ⟨1, _⟩ => 2
  | ⟨1, _⟩, ⟨2, _⟩ => 39
  | ⟨1, _⟩, ⟨3, _⟩ => 22
  | ⟨2, _⟩, ⟨0, _⟩ => 44
  | ⟨2, _⟩, ⟨1, _⟩ => 6
  | ⟨2, _⟩, ⟨2, _⟩ => 5
  | ⟨2, _⟩, ⟨3, _⟩ => 4
  | ⟨3, _⟩, ⟨0, _⟩ => 40
  | ⟨3, _⟩, ⟨1, _⟩ => 8
  | ⟨3, _⟩, ⟨2, _⟩ => 8
  | ⟨3, _⟩, ⟨3, _⟩ => 30
  | ⟨4, _⟩, ⟨0, _⟩ => 19
  | ⟨4, _⟩, ⟨1, _⟩ => 24
  | ⟨4, _⟩, ⟨2, _⟩ => 16
  | ⟨4, _⟩, ⟨3, _⟩ => 20
  | ⟨5, _⟩, ⟨0, _⟩ => 32
  | ⟨5, _⟩, ⟨1, _⟩ => 56
  | ⟨5, _⟩, ⟨2, _⟩ => 37
  | ⟨5, _⟩, ⟨3, _⟩ => 32

private def allFin6 (f : Fin 6 → Bool) : Bool :=
  f ⟨0, by decide⟩ && f ⟨1, by decide⟩ && f ⟨2, by decide⟩ &&
  f ⟨3, by decide⟩ && f ⟨4, by decide⟩ && f ⟨5, by decide⟩

private theorem allFin6_spec {f : Fin 6 → Bool} (h : allFin6 f = true) (x : Fin 6) :
    f x = true := by
  simp only [allFin6, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5

private def allFin4 (f : Fin 4 → Bool) : Bool :=
  f ⟨0, by decide⟩ && f ⟨1, by decide⟩ && f ⟨2, by decide⟩ && f ⟨3, by decide⟩

private theorem allFin4_spec {f : Fin 4 → Bool} (h : allFin4 f = true) (x : Fin 4) :
    f x = true := by
  simp only [allFin4, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3

theorem isTournament : G.IsTournament := by
  refine ⟨?_, ?_⟩
  · intro v
    have h : allFin6 (fun x => !(adjBool x x)) = true := rfl
    have hv := allFin6_spec h v
    simp only [Bool.not_eq_true'] at hv
    change adjBool v v = true → False
    rw [hv]
    exact Bool.false_ne_true
  · intro u v huv
    have h : allFin6 (fun x => allFin6 (fun y =>
        (x == y) || (adjBool x y != adjBool y x))) = true := rfl
    have hxy := allFin6_spec (allFin6_spec h u) v
    have hne : (u == v) = false := beq_eq_false_iff_ne.mpr huv
    simp only [hne, Bool.false_or, bne_iff_ne] at hxy
    change adjBool u v = true ↔ ¬ adjBool v u = true
    cases h1 : adjBool u v <;> cases h2 : adjBool v u <;> simp_all

private def check3 : Bool :=
  allFin6 fun a => allFin6 fun b => allFin6 fun c =>
    !(adjBool a b && adjBool b c && adjBool c a) ||
      (colNat a b == colNat b c) || (colNat b c == colNat c a) || (colNat c a == colNat a b)

private theorem check3_ok : check3 = true := rfl

theorem no_rainbow_3cycle (a b c : Fin 6)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    col a b = col b c ∨ col b c = col c a ∨ col c a = col a b := by
  have h := allFin6_spec (allFin6_spec (allFin6_spec check3_ok a) b) c
  change adjBool a b = true at hab
  change adjBool b c = true at hbc
  change adjBool c a = true at hca
  simp only [hab, hbc, hca, Bool.and_self, Bool.not_true, Bool.false_or,
    Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h1 | h2) | h3
  · exact Or.inl (Fin.ext h1)
  · exact Or.inr (Or.inl (Fin.ext h2))
  · exact Or.inr (Or.inr (Fin.ext h3))

private def check4 : Bool :=
  allFin6 fun a => allFin6 fun b => allFin6 fun c => allFin6 fun d =>
    !(adjBool a b && adjBool b c && adjBool c d && adjBool d a) ||
      (colNat a b == colNat b c) || (colNat a b == colNat c d) || (colNat a b == colNat d a) ||
      (colNat b c == colNat c d) || (colNat b c == colNat d a) || (colNat c d == colNat d a)

private theorem check4_ok : check4 = true := rfl

theorem no_rainbow_4cycle (a b c d : Fin 6)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a) :
    col a b = col b c ∨ col a b = col c d ∨ col a b = col d a ∨
    col b c = col c d ∨ col b c = col d a ∨ col c d = col d a := by
  have h := allFin6_spec (allFin6_spec (allFin6_spec (allFin6_spec check4_ok a) b) c) d
  change adjBool a b = true at hab
  change adjBool b c = true at hbc
  change adjBool c d = true at hcd
  change adjBool d a = true at hda
  simp only [hab, hbc, hcd, hda, Bool.and_self, Bool.not_true, Bool.false_or,
    Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((((h1 | h2) | h3) | h4) | h5) | h6
  · exact Or.inl (Fin.ext h1)
  · exact Or.inr (Or.inl (Fin.ext h2))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h3)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h4))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h5)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h6)))))

theorem no_rainbow_cycle :
    ¬ ∃ (n : ℕ) (p : Fin (n + 3) → Fin 6), Function.Injective p ∧
      (∀ i, G.Adj (p i) (p (i + 1))) ∧ Function.Injective fun i ↦ col (p i) (p (i + 1)) := by
  rintro ⟨n, p, -, hp_adj, hc_inj⟩
  match n with
  | 0 =>
    have h01 : G.Adj (p 0) (p 1) := hp_adj 0
    have h12 : G.Adj (p 1) (p 2) := hp_adj 1
    have h20 : G.Adj (p 2) (p 0) := hp_adj 2
    rcases no_rainbow_3cycle (p 0) (p 1) (p 2) h01 h12 h20 with h | h | h
    · exact absurd (hc_inj (a₁ := (0 : Fin 3)) (a₂ := (1 : Fin 3)) h) (by decide)
    · exact absurd (hc_inj (a₁ := (1 : Fin 3)) (a₂ := (2 : Fin 3)) h) (by decide)
    · exact absurd (hc_inj (a₁ := (2 : Fin 3)) (a₂ := (0 : Fin 3)) h) (by decide)
  | 1 =>
    have h01 : G.Adj (p 0) (p 1) := hp_adj 0
    have h12 : G.Adj (p 1) (p 2) := hp_adj 1
    have h23 : G.Adj (p 2) (p 3) := hp_adj 2
    have h30 : G.Adj (p 3) (p 0) := hp_adj 3
    rcases no_rainbow_4cycle (p 0) (p 1) (p 2) (p 3) h01 h12 h23 h30 with
      h | h | h | h | h | h
    · exact absurd (hc_inj (a₁ := (0 : Fin 4)) (a₂ := (1 : Fin 4)) h) (by decide)
    · exact absurd (hc_inj (a₁ := (0 : Fin 4)) (a₂ := (2 : Fin 4)) h) (by decide)
    · exact absurd (hc_inj (a₁ := (0 : Fin 4)) (a₂ := (3 : Fin 4)) h) (by decide)
    · exact absurd (hc_inj (a₁ := (1 : Fin 4)) (a₂ := (2 : Fin 4)) h) (by decide)
    · exact absurd (hc_inj (a₁ := (1 : Fin 4)) (a₂ := (3 : Fin 4)) h) (by decide)
    · exact absurd (hc_inj (a₁ := (2 : Fin 4)) (a₂ := (3 : Fin 4)) h) (by decide)
  | k + 2 =>
    have hle : Fintype.card (Fin (k + 2 + 3)) ≤ Fintype.card (Fin 4) :=
      Fintype.card_le_of_injective _ hc_inj
    simp only [Fintype.card_fin] at hle
    omega

private theorem check_self_ok :
    allFin6 (fun v => allFin4 (fun i => (reach v i).testBit v.1)) = true := rfl

private theorem check_miss_ok :
    allFin6 (fun v => allFin4 (fun i => !((reach v i).testBit (miss v).1))) = true := rfl

private theorem check_closed_ok :
    allFin6 (fun v => allFin4 (fun i => allFin6 (fun a => allFin6 (fun b =>
      !((reach v i).testBit a.1 && adjBool a b && (colNat a b == i.1)) ||
        (reach v i).testBit b.1)))) = true := rfl

theorem not_monoReachable_miss (v : Fin 6) : ¬ MonoReachable G col v (miss v) := by
  rintro ⟨i, h⟩
  have hself : (reach v i).testBit v.1 = true :=
    allFin4_spec (allFin6_spec check_self_ok v) i
  have hmiss : (reach v i).testBit (miss v).1 = false := by
    have hm := allFin4_spec (allFin6_spec check_miss_ok v) i
    simpa [Bool.not_eq_true'] using hm
  have hclosed : ∀ a b : Fin 6, (reach v i).testBit a.1 = true → G.Adj a b → col a b = i →
      (reach v i).testBit b.1 = true := by
    intro a b ha hab hcol
    have hc := allFin6_spec (allFin6_spec (allFin4_spec (allFin6_spec check_closed_ok v) i) a) b
    change adjBool a b = true at hab
    have hcn : colNat a b = i.1 := congrArg Fin.val hcol
    simp only [ha, hab, hcn, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or] at hc
    exact hc
  have hinv : ∀ w, Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ col a b = i) v w →
      (reach v i).testBit w.1 = true := by
    intro w hw
    induction hw with
    | refl => exact hself
    | tail _ hab ih => exact hclosed _ _ ih hab.1 hab.2
  have ht := hinv (miss v) h
  rw [hmiss] at ht
  exact Bool.false_ne_true ht

end RainbowCycleCounterexample

/--
**Tier-1 Disproof of `SandsSauerWoodrow.sands_sauer_woodrow.variants.rainbow_cycle`**
(DeVos's Open Problem Garden question):
There exists a finite tournament (on 6 vertices) with 4 arc colours having no rainbow directed
cycle of any length, yet no vertex reaches every other vertex by a monochromatic directed path.
-/
theorem sands_sauer_woodrow_rainbow_cycle_false :
    ¬ (∀ {V C : Type} [Fintype V] [Nonempty V] (G : Digraph V) (c : V → V → C),
        G.IsTournament →
        (¬ ∃ (n : ℕ) (p : Fin (n + 3) → V), Function.Injective p ∧
          (∀ i, G.Adj (p i) (p (i + 1))) ∧ Function.Injective fun i ↦ c (p i) (p (i + 1))) →
        ∃ v, ∀ w, MonoReachable G c v w) := by
  intro h
  obtain ⟨v, hv⟩ := h RainbowCycleCounterexample.G RainbowCycleCounterexample.col
    RainbowCycleCounterexample.isTournament RainbowCycleCounterexample.no_rainbow_cycle
  exact RainbowCycleCounterexample.not_monoReachable_miss v
    (hv (RainbowCycleCounterexample.miss v))

end SandsSauerWoodrow
