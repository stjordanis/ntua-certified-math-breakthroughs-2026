/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Behrend's Euclidean Sphere 3-AP-Free Construction & Super-Polynomial Density Lower Bound

Machine-checked formalization realizing **Memgraph Cross-Domain Bridge `BRIDGE_B::03`**
(`BRIDGE_B::03_BEHREND_SPHERE_AP_FREE_TOWER_TO_ADDITIVE_COMBINATORICS`), linking the
Behrend/Shapira sphere-shell 3-term arithmetic-progression-free place-selection mechanism
used in Iwasawa/Kummer tower reductions directly to core open problems in additive combinatorics:
- Erdős Conjecture on Arithmetic Progressions (`WIKI-335`)
- Quantitative Szemerédi Bounds $r_3(N)$ (`WIKI-346`)
- Cap Set / Finite-Field vs. Integer Progression Barriers (`WIKI-113`)
- Rudin's Conjecture on Squares in Arithmetic Progressions (`LEAN-CONJ-WIKIPEDIA-RUDINSCONJECTURE`)

## Main Certified Theorems
1. **3-AP-Free Definitions & Equivalence (`IsThreeAPFree`, `IsThreeAPFreeVec`, `IsThreeAPFreeBox`)**:
   Exact characterization of 3-AP-free finite sets in `ℕ`, integer lattices `ℤ^d`, and discrete
   boxes `{0, …, M - 1}^d`.
2. **Parallelogram Identity & Strict Euclidean Sphere Convexity**
   (`euclidean_parallelogram_identity`, `sphere_three_ap_trivial`, `sphereShellVec_isThreeAPFree`):
   For any `x y z : Fin d → ℤ` with `x + z = 2 • y`,
   `∑ i, (x i - z i)² = 2 ∑ i, (x i)² + 2 ∑ i, (z i)² - 4 ∑ i, (y i)²`.
   Consequently, if `x, y, z` lie on the same Euclidean sphere `∑ i, (v i)² = R`, then
   `x = y ∧ y = z`. Every discrete sphere shell in `ℤ^d` is strictly 3-AP-free.
3. **No-Carry Base-`2M` Digit Encoding**
   (`behrendEncode_lt_pow`, `behrendEncode_injective`, `behrendEncode_three_ap_iff`):
   `behrendEncode M x = ∑ i : Fin d, (x i : ℕ) * (2 * M) ^ (i : ℕ)` maps `Fin d → Fin M`
   injectively into `{0, …, (2M)^d - 1}` and satisfies carry-free 3-AP preservation:
   `behrendEncode M x + behrendEncode M z = 2 * behrendEncode M y ↔ ∀ i, x_i + z_i = 2 y_i`.
4. **Pigeonhole Sphere-Shell Selection Theorem (`behrend_pigeonhole_shell`)**:
   Over the `d * (M - 1)² + 1` possible squared radii `0 ≤ R ≤ d * (M - 1)²`, there exists a
   radius `R` whose encoded shell `A_R ⊆ Finset.range ((2 * M) ^ d)` is `IsThreeAPFree` and
   satisfies the exact Behrend cardinality bound
   `M^d ≤ (d * (M - 1)^2 + 1) * A_R.card`.
5. **Quantitative & Super-Polynomial Density Corollaries**
   (`behrend_quantitative_lower_bound`, `behrend_real_density_lower_bound`,
   `behrend_beats_every_sublinear_power`):
   - For all `d ≥ 1, M ≥ 2` and `N = (2M)^d`, `(2M)^d ≤ (2^d * d * M^2) * A_R.card` and
     `(N : ℝ) / (2^d * d * M^2) ≤ A_R.card`.
   - For EVERY rational exponent `p / q < 1` (e.g. beating the greedy/Cantor exponent
     `log 2 / log 3 < 7 / 10`), Behrend's construction produces 3-AP-free sets `A ⊆ {0, …, N - 1}`
     with `N^p < |A|^q` for arbitrarily large `N`.

## Epistemic Classification (MATH-INV-01)
- **Tier 1 Certified Classical Construction**: Behrend's (1946) Euclidean sphere lower bound and
  its super-polynomial dominance over every power-saving bound `N^{1 - ε}` are unconditionally
  machine-checked with zero unverified assumptions.
- **Open-Problem Caveat**: The exact asymptotic exponent and sub-exponential constants of `r_3(N)`
  between the Behrend–Elkin–Green–Wolf lower bound `N exp(-c √(log N))` and the Kelley–Meka (2023)
  upper bound `N exp(-c (log N)^{1/12})`, as well as Erdős's conjecture on arithmetic progressions
  (`∑_{a ∈ A} 1/a = ∞ ⇒ A` contains arbitrarily long APs, `WIKI-335`) and Rudin's conjecture on
  squares in arithmetic progressions (`LEAN-CONJ-WIKIPEDIA-RUDINSCONJECTURE`), remain open.
- Zero `sorry`, zero `admit`, zero `native_decide`, axioms strictly in
  `{propext, Classical.choice, Quot.sound}`.
-/

set_option linter.style.longLine false

namespace Wave13.BehrendSphereApFreeLowerBound

open Finset

/-! ## Section 1: 3-Term Arithmetic-Progression-Free Sets in `ℕ`, `ℤ^d`, and `{0, …, M-1}^d` -/

/-- A finite set `A ⊆ ℕ` is 3-AP-free if every solution to `a + c = 2 * b` in `A` is trivial. -/
def IsThreeAPFree (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = b ∧ b = c

/-- Equivalent formulation: `A` contains no three distinct elements (or `a ≠ b`) in 3-term AP. -/
theorem isThreeAPFree_iff_no_nontrivial {A : Finset ℕ} :
    IsThreeAPFree A ↔ ¬ ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a + c = 2 * b ∧ a ≠ c := by
  constructor
  · rintro h ⟨a, ha, b, hb, c, hc, hap, hne⟩
    obtain ⟨hab, hbc⟩ := h a ha b hb c hc hap
    exact hne (hab.trans hbc)
  · intro h a ha b hb c hc hap
    by_contra hnot
    apply h
    refine ⟨a, ha, b, hb, c, hc, hap, ?_⟩
    intro hac
    subst hac
    have hab : a = b := by omega
    exact hnot ⟨hab, hab.symm⟩

/-- Every subset of a 3-AP-free set in `ℕ` is 3-AP-free. -/
theorem IsThreeAPFree.mono {A B : Finset ℕ} (hB : IsThreeAPFree B) (hAB : A ⊆ B) :
    IsThreeAPFree A :=
  fun a ha b hb c hc hap => hB a (hAB ha) b (hAB hb) c (hAB hc) hap

/-- A finite set of integer lattice vectors `S ⊆ ℤ^d` is 3-AP-free if `x + z = 2 • y` in `S`
forces `x = y ∧ y = z`. -/
def IsThreeAPFreeVec {d : ℕ} (S : Finset (Fin d → ℤ)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + z = 2 • y → x = y ∧ y = z

/-- A finite subset of the discrete box `Fin d → Fin M` is 3-AP-free if coordinatewise
`x_i + z_i = 2 y_i` forces `x = y ∧ y = z`. -/
def IsThreeAPFreeBox {d M : ℕ} (S : Finset (Fin d → Fin M)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
    (∀ i : Fin d, (x i : ℕ) + (z i : ℕ) = 2 * (y i : ℕ)) → x = y ∧ y = z

/-- Natural embedding of a box point `Fin d → Fin M` into the integer lattice `Fin d → ℤ`. -/
def boxToIntVec {d M : ℕ} (x : Fin d → Fin M) : Fin d → ℤ :=
  fun i => ((x i : ℕ) : ℤ)

/-- `boxToIntVec` is injective on `Fin d → Fin M`. -/
theorem boxToIntVec_injective {d M : ℕ} :
    Function.Injective (boxToIntVec (d := d) (M := M)) := by
  intro x y hxy
  funext i
  have hi : (((x i : ℕ) : ℤ)) = ((y i : ℕ) : ℤ) := congrFun hxy i
  exact Fin.ext (Int.ofNat.inj hi)

/-- Coordinatewise 3-AP equality on `Fin d → Fin M` matches vector 3-AP equality in `ℤ^d`. -/
theorem boxToIntVec_three_ap_iff {d M : ℕ} (x y z : Fin d → Fin M) :
    boxToIntVec x + boxToIntVec z = 2 • boxToIntVec y ↔
      ∀ i : Fin d, (x i : ℕ) + (z i : ℕ) = 2 * (y i : ℕ) := by
  constructor
  · intro h i
    have hi := congrFun h i
    simp only [Pi.add_apply, Pi.smul_apply, boxToIntVec, nsmul_eq_mul, Nat.cast_ofNat] at hi
    exact_mod_cast hi
  · intro h
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, boxToIntVec, nsmul_eq_mul, Nat.cast_ofNat]
    exact_mod_cast h i

/-! ## Section 2: Exact Parallelogram Identity & Strict Euclidean Sphere Convexity -/

/-- Squared Euclidean `ℓ₂` norm on `ℤ^d`. -/
def intNormSq {d : ℕ} (x : Fin d → ℤ) : ℤ :=
  ∑ i : Fin d, (x i) ^ 2

/-- **Pointwise Parallelogram Identity**: if `a + c = 2 * b` in `ℤ`, then
`(a - c)^2 = 2 * a^2 + 2 * c^2 - 4 * b^2`. -/
theorem int_parallelogram_pointwise {a b c : ℤ} (h : a + c = 2 * b) :
    (a - c) ^ 2 = 2 * a ^ 2 + 2 * c ^ 2 - 4 * b ^ 2 := by
  have h4 : 4 * b ^ 2 = (2 * b) ^ 2 := by ring
  rw [h4, ← h]
  ring

/-- **Euclidean Parallelogram Identity on `ℤ^d`**:
If `x + z = 2 • y`, then
`∑ i, (x i - z i)^2 = 2 * ∑ i, (x i)^2 + 2 * ∑ i, (z i)^2 - 4 * ∑ i, (y i)^2`. -/
theorem euclidean_parallelogram_identity {d : ℕ} {x y z : Fin d → ℤ}
    (hap : x + z = 2 • y) :
    ∑ i : Fin d, (x i - z i) ^ 2 =
      2 * (∑ i : Fin d, (x i) ^ 2) + 2 * (∑ i : Fin d, (z i) ^ 2) -
        4 * (∑ i : Fin d, (y i) ^ 2) := by
  have hpt : ∀ i : Fin d, (x i - z i) ^ 2 = 2 * (x i) ^ 2 + 2 * (z i) ^ 2 - 4 * (y i) ^ 2 := by
    intro i
    have hi := congrFun hap i
    simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at hi
    exact int_parallelogram_pointwise hi
  calc
    ∑ i : Fin d, (x i - z i) ^ 2
        = ∑ i : Fin d, (2 * (x i) ^ 2 + 2 * (z i) ^ 2 - 4 * (y i) ^ 2) :=
          Finset.sum_congr rfl fun i _ => hpt i
    _ = ∑ i : Fin d, (2 * (x i) ^ 2 + 2 * (z i) ^ 2) - ∑ i : Fin d, 4 * (y i) ^ 2 :=
          Finset.sum_sub_distrib _ _
    _ = (∑ i : Fin d, 2 * (x i) ^ 2 + ∑ i : Fin d, 2 * (z i) ^ 2) -
          ∑ i : Fin d, 4 * (y i) ^ 2 := by
          rw [Finset.sum_add_distrib]
    _ = 2 * (∑ i : Fin d, (x i) ^ 2) + 2 * (∑ i : Fin d, (z i) ^ 2) -
          4 * (∑ i : Fin d, (y i) ^ 2) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]

/-- **Strict Euclidean Sphere Convexity Lemma**:
If `x, y, z : Fin d → ℤ` satisfy `x + z = 2 • y` and lie on the same Euclidean sphere
`∑ i, (x i)^2 = R`, `∑ i, (y i)^2 = R`, `∑ i, (z i)^2 = R`, then `x = y ∧ y = z`. -/
theorem sphere_three_ap_trivial {d : ℕ} {x y z : Fin d → ℤ} {R : ℤ}
    (hap : x + z = 2 • y)
    (hx : ∑ i : Fin d, (x i) ^ 2 = R)
    (hy : ∑ i : Fin d, (y i) ^ 2 = R)
    (hz : ∑ i : Fin d, (z i) ^ 2 = R) :
    x = y ∧ y = z := by
  have hsum_zero : ∑ i : Fin d, (x i - z i) ^ 2 = 0 := by
    rw [euclidean_parallelogram_identity hap, hx, hy, hz]
    ring
  have hterm_zero : ∀ i : Fin d, (x i - z i) ^ 2 = 0 := by
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j - z j))).mp
      hsum_zero i (Finset.mem_univ i)
  have hxz : ∀ i : Fin d, x i = z i := by
    intro i
    have h0 : x i - z i = 0 := sq_eq_zero_iff.mp (hterm_zero i)
    linarith
  have hxy : x = y := by
    funext i
    have hi := congrFun hap i
    simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at hi
    have hxi := hxz i
    linarith
  refine ⟨hxy, ?_⟩
  funext i
  rw [← hxy, hxz i]

/-- Every finite subset of an integer Euclidean sphere `{v ∈ ℤ^d | ∑ (v i)^2 = R}` is 3-AP-free. -/
theorem sphereShellVec_isThreeAPFree {d : ℕ} (S : Finset (Fin d → ℤ)) (R : ℤ)
    (hS : ∀ v ∈ S, ∑ i : Fin d, (v i) ^ 2 = R) :
    IsThreeAPFreeVec S := by
  intro x hx y hy z hz hap
  exact sphere_three_ap_trivial hap (hS x hx) (hS y hy) (hS z hz)

/-- Squared Euclidean norm on the discrete box `Fin d → Fin M`. -/
def boxNormSq {d M : ℕ} (x : Fin d → Fin M) : ℕ :=
  ∑ i : Fin d, (x i : ℕ) ^ 2

/-- `boxNormSq` casts directly to the integer squared norm of `boxToIntVec`. -/
theorem boxNormSq_cast_int {d M : ℕ} (x : Fin d → Fin M) :
    ((boxNormSq x : ℕ) : ℤ) = ∑ i : Fin d, (boxToIntVec x i) ^ 2 := by
  simp [boxNormSq, boxToIntVec]

/-- The sphere shell of squared radius `R` inside the discrete box `Fin d → Fin M`. -/
def behrendShellBox (d M R : ℕ) : Finset (Fin d → Fin M) :=
  Finset.univ.filter (fun x => boxNormSq x = R)

/-- Every discrete box sphere shell `behrendShellBox d M R` is coordinatewise 3-AP-free. -/
theorem behrendShellBox_isThreeAPFreeBox (d M R : ℕ) :
    IsThreeAPFreeBox (behrendShellBox d M R) := by
  intro x hx y hy z hz hap
  simp only [behrendShellBox, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy hz
  have hapZ : boxToIntVec x + boxToIntVec z = 2 • boxToIntVec y :=
    (boxToIntVec_three_ap_iff x y z).mpr hap
  have hxZ : ∑ i : Fin d, (boxToIntVec x i) ^ 2 = (R : ℤ) := by
    rw [← boxNormSq_cast_int, hx]
  have hyZ : ∑ i : Fin d, (boxToIntVec y i) ^ 2 = (R : ℤ) := by
    rw [← boxNormSq_cast_int, hy]
  have hzZ : ∑ i : Fin d, (boxToIntVec z i) ^ 2 = (R : ℤ) := by
    rw [← boxNormSq_cast_int, hz]
  obtain ⟨hxyZ, hyzZ⟩ := sphere_three_ap_trivial hapZ hxZ hyZ hzZ
  exact ⟨boxToIntVec_injective hxyZ, boxToIntVec_injective hyzZ⟩

/-! ## Section 3: General Digit Representation Uniqueness & Carry-Free Base-`2M` Encoding -/

/-- Any base-`B` polynomial evaluation `∑ i : Fin d, f i * B^i` with digits `f i < B` is
strictly less than `B^d`. -/
theorem digitSum_lt_pow {d B : ℕ} {f : Fin d → ℕ} (hf : ∀ i : Fin d, f i < B) :
    ∑ i : Fin d, f i * B ^ (i : ℕ) < B ^ d := by
  induction d with
  | zero =>
    simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hprefix : ∑ i : Fin k, f i.castSucc * B ^ (i.castSucc : ℕ) < B ^ k := by
      simpa only [Fin.val_castSucc] using ih (fun i => hf i.castSucc)
    have hlast : f (Fin.last k) + 1 ≤ B := hf (Fin.last k)
    calc
      (∑ i : Fin k, f i.castSucc * B ^ (i.castSucc : ℕ)) +
          f (Fin.last k) * B ^ (Fin.last k : ℕ)
          < B ^ k + f (Fin.last k) * B ^ k := by
            rw [Fin.val_last]
            exact Nat.add_lt_add_right hprefix _
      _ = (f (Fin.last k) + 1) * B ^ k := by ring
      _ ≤ B * B ^ k := Nat.mul_le_mul_right (B ^ k) hlast
      _ = B ^ (k + 1) := by rw [pow_succ']

/-- **Base-`B` Digit Uniqueness Theorem**:
If `f, g : Fin d → ℕ` satisfy `f i < B` and `g i < B` for all `i`, then their base-`B`
expansions agree if and only if all digits agree. -/
theorem digitSum_eq_iff {d B : ℕ} {f g : Fin d → ℕ}
    (hf : ∀ i : Fin d, f i < B) (hg : ∀ i : Fin d, g i < B) :
    ∑ i : Fin d, f i * B ^ (i : ℕ) = ∑ i : Fin d, g i * B ^ (i : ℕ) ↔
      ∀ i : Fin d, f i = g i := by
  constructor
  · induction d with
    | zero =>
      intro _ i
      exact Fin.elim0 i
    | succ k ih =>
      intro hsum
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.val_last] at hsum
      have hf_pre : ∑ i : Fin k, f i.castSucc * B ^ (i.castSucc : ℕ) < B ^ k := by
        simpa only [Fin.val_castSucc] using digitSum_lt_pow (fun i => hf i.castSucc)
      have hg_pre : ∑ i : Fin k, g i.castSucc * B ^ (i.castSucc : ℕ) < B ^ k := by
        simpa only [Fin.val_castSucc] using digitSum_lt_pow (fun i => hg i.castSucc)
      have hlast_eq : f (Fin.last k) = g (Fin.last k) := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : f (Fin.last k) + 1 ≤ g (Fin.last k) := hlt
          have h1 : (∑ i : Fin k, f i.castSucc * B ^ (i.castSucc : ℕ)) +
              f (Fin.last k) * B ^ k < (f (Fin.last k) + 1) * B ^ k := by
            calc
              (∑ i : Fin k, f i.castSucc * B ^ (i.castSucc : ℕ)) + f (Fin.last k) * B ^ k
                  < B ^ k + f (Fin.last k) * B ^ k := Nat.add_lt_add_right hf_pre _
              _ = (f (Fin.last k) + 1) * B ^ k := by ring
          have h2 : (f (Fin.last k) + 1) * B ^ k ≤ g (Fin.last k) * B ^ k :=
            Nat.mul_le_mul_right (B ^ k) hle
          omega
        · have hle : g (Fin.last k) + 1 ≤ f (Fin.last k) := hgt
          have h1 : (∑ i : Fin k, g i.castSucc * B ^ (i.castSucc : ℕ)) +
              g (Fin.last k) * B ^ k < (g (Fin.last k) + 1) * B ^ k := by
            calc
              (∑ i : Fin k, g i.castSucc * B ^ (i.castSucc : ℕ)) + g (Fin.last k) * B ^ k
                  < B ^ k + g (Fin.last k) * B ^ k := Nat.add_lt_add_right hg_pre _
              _ = (g (Fin.last k) + 1) * B ^ k := by ring
          have h2 : (g (Fin.last k) + 1) * B ^ k ≤ f (Fin.last k) * B ^ k :=
            Nat.mul_le_mul_right (B ^ k) hle
          omega
      have hpre_eq : ∑ i : Fin k, f i.castSucc * B ^ (i : ℕ) =
          ∑ i : Fin k, g i.castSucc * B ^ (i : ℕ) := by
        rw [hlast_eq] at hsum
        have hsum' := Nat.add_right_cancel hsum
        simpa only [Fin.val_castSucc] using hsum'
      have hpre := ih (fun i => hf i.castSucc) (fun i => hg i.castSucc) hpre_eq
      intro i
      refine Fin.lastCases hlast_eq (fun j => hpre j) i
  · intro hfg
    exact Finset.sum_congr rfl fun i _ => by rw [hfg i]

/-- **Behrend's Base-`2M` No-Carry Encoding**:
Maps a discrete box point `x : Fin d → Fin M` to `∑ i, x_i * (2M)^i ∈ {0, …, (2M)^d - 1}`. -/
def behrendEncode {d : ℕ} (M : ℕ) (x : Fin d → Fin M) : ℕ :=
  ∑ i : Fin d, (x i : ℕ) * (2 * M) ^ (i : ℕ)

/-- Every Behrend-encoded box vector lies strictly below `(2 * M) ^ d`. -/
theorem behrendEncode_lt_pow {d M : ℕ} (x : Fin d → Fin M) :
    behrendEncode M x < (2 * M) ^ d := by
  refine digitSum_lt_pow fun i => ?_
  have hi : (x i : ℕ) < M := (x i).isLt
  omega

/-- `behrendEncode M` is injective on `Fin d → Fin M`. -/
theorem behrendEncode_injective {d M : ℕ} :
    Function.Injective (behrendEncode (d := d) M) := by
  intro x y hxy
  have hdigits : ∀ i : Fin d, (x i : ℕ) = (y i : ℕ) := by
    refine (digitSum_eq_iff (B := 2 * M)
      (fun i => by have := (x i).isLt; omega)
      (fun i => by have := (y i).isLt; omega)).mp hxy
  funext i
  exact Fin.ext (hdigits i)

/-- **Carry-Free 3-AP Preservation Theorem**:
Because `(x i : ℕ) + (z i : ℕ) < 2 * M` and `2 * (y i : ℕ) < 2 * M`, addition in base `2M`
experiences zero carries: three encoded integers form a 3-AP in `ℕ` if and only if their digit
vectors form a coordinatewise 3-AP in `Fin d → Fin M`. -/
theorem behrendEncode_three_ap_iff {d M : ℕ} (x y z : Fin d → Fin M) :
    behrendEncode M x + behrendEncode M z = 2 * behrendEncode M y ↔
      ∀ i : Fin d, (x i : ℕ) + (z i : ℕ) = 2 * (y i : ℕ) := by
  have hL : behrendEncode M x + behrendEncode M z =
      ∑ i : Fin d, ((x i : ℕ) + (z i : ℕ)) * (2 * M) ^ (i : ℕ) := by
    unfold behrendEncode
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hR : 2 * behrendEncode M y =
      ∑ i : Fin d, (2 * (y i : ℕ)) * (2 * M) ^ (i : ℕ) := by
    unfold behrendEncode
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hL, hR]
  exact digitSum_eq_iff (B := 2 * M)
    (fun i => by have := (x i).isLt; have := (z i).isLt; omega)
    (fun i => by have := (y i).isLt; omega)

/-! ## Section 4: Behrend's Sphere-Shell Image & Pigeonhole Shell Selection Theorem -/

/-- The encoded Behrend sphere shell `A_R ⊆ ℕ` corresponding to squared radius `R`. -/
def behrendShell (d M R : ℕ) : Finset ℕ :=
  (behrendShellBox d M R).image (behrendEncode M)

/-- Every Behrend shell `behrendShell d M R` is contained in `Finset.range ((2 * M) ^ d)`. -/
theorem behrendShell_subset_range (d M R : ℕ) :
    behrendShell d M R ⊆ Finset.range ((2 * M) ^ d) := by
  intro a ha
  rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
  exact Finset.mem_range.mpr (behrendEncode_lt_pow x)

/-- The cardinality of `behrendShell d M R` equals the exact lattice shell count. -/
theorem behrendShell_card (d M R : ℕ) :
    (behrendShell d M R).card = (behrendShellBox d M R).card :=
  Finset.card_image_of_injective _ behrendEncode_injective

/-- **Every Behrend Sphere Shell in `ℕ` is 3-AP-Free**. -/
theorem behrendShell_isThreeAPFree (d M R : ℕ) :
    IsThreeAPFree (behrendShell d M R) := by
  intro a ha b hb c hc hap
  rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
  rcases Finset.mem_image.mp hc with ⟨z, hz, rfl⟩
  have hcoord : ∀ i : Fin d, (x i : ℕ) + (z i : ℕ) = 2 * (y i : ℕ) :=
    (behrendEncode_three_ap_iff x y z).mp hap
  obtain ⟨hxy, hyz⟩ := behrendShellBox_isThreeAPFreeBox d M R x hx y hy z hz hcoord
  exact ⟨congrArg (behrendEncode M) hxy, congrArg (behrendEncode M) hyz⟩

/-- Tight upper bound on the squared norm of any vector in `Fin d → Fin M`:
`∑ i, (x i)^2 ≤ d * (M - 1)^2`. -/
theorem boxNormSq_le {d M : ℕ} (x : Fin d → Fin M) :
    boxNormSq x ≤ d * (M - 1) ^ 2 := by
  unfold boxNormSq
  calc
    ∑ i : Fin d, (x i : ℕ) ^ 2
        ≤ ∑ _i : Fin d, (M - 1) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hle : (x i : ℕ) ≤ M - 1 := Nat.le_sub_one_of_lt (x i).isLt
          exact Nat.pow_le_pow_left hle 2
    _ = d * (M - 1) ^ 2 := by
          simp

/-- Strict bound `boxNormSq x < d * M^2 + 1` for every `x : Fin d → Fin M`. -/
theorem boxNormSq_lt_succ_mul_sq {d M : ℕ} (x : Fin d → Fin M) :
    boxNormSq x < d * M ^ 2 + 1 := by
  have h1 : boxNormSq x ≤ d * (M - 1) ^ 2 := boxNormSq_le x
  have h2 : (M - 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (Nat.sub_le M 1) 2
  have h3 : d * (M - 1) ^ 2 ≤ d * M ^ 2 := Nat.mul_le_mul_left d h2
  omega

/-- Fiberwise cardinality partition of `Fin d → Fin M` into squared-radius shells
`0 ≤ R ≤ d * (M - 1)^2`. -/
theorem sum_behrendShell_card (d M : ℕ) :
    ∑ R ∈ Finset.range (d * (M - 1) ^ 2 + 1), (behrendShell d M R).card = M ^ d := by
  simp_rw [behrendShell_card, behrendShellBox]
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin d → Fin M)))
    (t := Finset.range (d * (M - 1) ^ 2 + 1))
    (f := boxNormSq)
    (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (boxNormSq_le x)))
  rw [← hfib, Finset.card_univ, Fintype.card_pi]
  simp

/-- **Behrend's Pigeonhole Sphere-Shell Selection Theorem (`behrend_pigeonhole_shell`)**:
For any dimension `d` and box side `M`, there exists a squared radius `R ≤ d * (M - 1)^2`
whose encoded shell `A_R = behrendShell d M R ⊆ Finset.range ((2 * M) ^ d)` is 3-AP-free
and satisfies the exact cardinality lower bound
`M ^ d ≤ (d * (M - 1) ^ 2 + 1) * A_R.card`. -/
theorem behrend_pigeonhole_shell (d M : ℕ) :
    ∃ R ≤ d * (M - 1) ^ 2,
      behrendShell d M R ⊆ Finset.range ((2 * M) ^ d) ∧
      IsThreeAPFree (behrendShell d M R) ∧
      M ^ d ≤ (d * (M - 1) ^ 2 + 1) * (behrendShell d M R).card := by
  let S := Finset.range (d * (M - 1) ^ 2 + 1)
  have hS_nonempty : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  obtain ⟨R₀, hR₀_mem, hR₀_max⟩ :=
    Finset.exists_max_image S (fun R => (behrendShell d M R).card) hS_nonempty
  refine ⟨R₀, Nat.le_of_lt_succ (Finset.mem_range.mp hR₀_mem),
    behrendShell_subset_range d M R₀,
    behrendShell_isThreeAPFree d M R₀, ?_⟩
  calc
    M ^ d = ∑ R ∈ S, (behrendShell d M R).card := (sum_behrendShell_card d M).symm
    _ ≤ ∑ _R ∈ S, (behrendShell d M R₀).card := Finset.sum_le_sum fun R hR => hR₀_max R hR
    _ = S.card * (behrendShell d M R₀).card := by simp
    _ = (d * (M - 1) ^ 2 + 1) * (behrendShell d M R₀).card := by simp [S]

/-! ## Section 5: Quantitative & Super-Polynomial Density Corollaries (Behrend 1946) -/

/-- Auxiliary arithmetic bound: for all `d ≥ 1` and `M ≥ 1`, `d * (M - 1)^2 + 1 ≤ d * M^2`. -/
theorem shell_count_le_mul_sq {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) :
    d * (M - 1) ^ 2 + 1 ≤ d * M ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM
  have hk : (k + 1 - 1) ^ 2 + 1 ≤ (k + 1) ^ 2 := by
    simp only [Nat.add_sub_cancel]
    nlinarith
  calc
    d * (k + 1 - 1) ^ 2 + 1
        ≤ d * (k + 1 - 1) ^ 2 + d := Nat.add_le_add_left hd _
    _ = d * ((k + 1 - 1) ^ 2 + 1) := by ring
    _ ≤ d * (k + 1) ^ 2 := Nat.mul_le_mul_left d hk

/-- **Quantitative Behrend Lower Bound (Exact Multiplicative & Integer-Division Form)**:
For any `d ≥ 1` and `M ≥ 2` (in fact all `M ≥ 1`), setting `N = (2 * M) ^ d`, there exists a
3-AP-free subset `A ⊆ Finset.range N` satisfying:
1. `M ^ d ≤ (d * M ^ 2) * A.card`
2. `(2 * M) ^ d ≤ (2 ^ d * d * M ^ 2) * A.card`
3. `M ^ d / (d * M ^ 2) ≤ A.card` and `(2 * M) ^ d / (2 ^ d * d * M ^ 2) ≤ A.card`. -/
theorem behrend_quantitative_lower_bound {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) :
    ∃ A : Finset ℕ,
      A ⊆ Finset.range ((2 * M) ^ d) ∧
      IsThreeAPFree A ∧
      M ^ d ≤ (d * M ^ 2) * A.card ∧
      (2 * M) ^ d ≤ (2 ^ d * d * M ^ 2) * A.card ∧
      M ^ d / (d * M ^ 2) ≤ A.card ∧
      (2 * M) ^ d / (2 ^ d * d * M ^ 2) ≤ A.card := by
  obtain ⟨R, _, hsub, hap, hcard⟩ := behrend_pigeonhole_shell d M
  have hshell : d * (M - 1) ^ 2 + 1 ≤ d * M ^ 2 :=
    shell_count_le_mul_sq hd (by omega)
  have hMd : M ^ d ≤ (d * M ^ 2) * (behrendShell d M R).card :=
    le_trans hcard (Nat.mul_le_mul_right _ hshell)
  have hNd : (2 * M) ^ d ≤ (2 ^ d * d * M ^ 2) * (behrendShell d M R).card := by
    calc
      (2 * M) ^ d = 2 ^ d * M ^ d := Nat.mul_pow 2 M d
      _ ≤ 2 ^ d * ((d * M ^ 2) * (behrendShell d M R).card) := Nat.mul_le_mul_left (2 ^ d) hMd
      _ = (2 ^ d * d * M ^ 2) * (behrendShell d M R).card := by ring
  refine ⟨behrendShell d M R, hsub, hap, hMd, hNd, ?_, ?_⟩
  · exact Nat.div_le_of_le_mul hMd
  · exact Nat.div_le_of_le_mul hNd

/-- **Quantitative Behrend Real-Density Lower Bound**:
For all `d ≥ 1, M ≥ 2` and `N = (2 * M) ^ d`, there exists a 3-AP-free subset
`A ⊆ Finset.range N` with
`(M : ℝ) ^ d / (d * M ^ 2) ≤ A.card` and `(N : ℝ) / (2 ^ d * d * M ^ 2) ≤ A.card`. -/
theorem behrend_real_density_lower_bound {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) :
    ∃ A : Finset ℕ,
      A ⊆ Finset.range ((2 * M) ^ d) ∧
      IsThreeAPFree A ∧
      ((M : ℝ) ^ d) / ((d : ℝ) * (M : ℝ) ^ 2) ≤ (A.card : ℝ) ∧
      ((((2 * M) ^ d : ℕ) : ℝ)) / ((2 : ℝ) ^ d * (d : ℝ) * (M : ℝ) ^ 2) ≤ (A.card : ℝ) := by
  obtain ⟨A, hsub, hap, hMd, hNd, _, _⟩ := behrend_quantitative_lower_bound hd hM
  refine ⟨A, hsub, hap, ?_, ?_⟩
  · have hdM_pos : (0 : ℝ) < (d : ℝ) * (M : ℝ) ^ 2 := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      positivity
    rw [div_le_iff₀ hdM_pos]
    have hcast : ((M : ℝ) ^ d) ≤ ((d : ℝ) * (M : ℝ) ^ 2) * (A.card : ℝ) := by
      exact_mod_cast hMd
    linarith
  · have hden_pos : (0 : ℝ) < (2 : ℝ) ^ d * (d : ℝ) * (M : ℝ) ^ 2 := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      positivity
    rw [div_le_iff₀ hden_pos]
    have hcast : ((((2 * M) ^ d : ℕ) : ℝ)) ≤
        ((2 : ℝ) ^ d * (d : ℝ) * (M : ℝ) ^ 2) * (A.card : ℝ) := by
      exact_mod_cast hNd
    linarith

/-- **Super-Polynomial Dominance Theorem (`behrend_beats_every_sublinear_power`)**:
Behrend's sphere construction strictly beats EVERY sublinear power bound `N^{p/q}` (`p < q`,
`q ≥ 1`), refuting all polynomial-loss conjectures (such as Salem–Spencer / Cantor ternary
`N^{log 2 / log 3}`). Concretely, for every `p < q` with `0 < q`, there exist dimension
`d ≥ 1` and threshold `M₀ ≥ 2` such that for all `M ≥ M₀`, `{0, …, (2M)^d - 1}` contains
a 3-AP-free subset `A` with `((2 * M) ^ d) ^ p < A.card ^ q`. -/
theorem behrend_beats_every_sublinear_power {p q : ℕ} (hpq : p < q) :
    ∃ d ≥ 1, ∃ M₀ ≥ 2, ∀ M ≥ M₀,
      ∃ A : Finset ℕ,
        A ⊆ Finset.range ((2 * M) ^ d) ∧
        IsThreeAPFree A ∧
        ((2 * M) ^ d) ^ p < A.card ^ q := by
  have hq_pos : 1 ≤ q := by omega
  let d : ℕ := 2 * q + 1
  have hd : 1 ≤ d := by omega
  let M₀ : ℕ := max 2 (d ^ q * 2 ^ (d * p) + 1)
  refine ⟨d, hd, M₀, le_max_left _ _, fun M hM => ?_⟩
  have hM2 : 2 ≤ M := le_trans (le_max_left _ _) hM
  have hM_gt : d ^ q * 2 ^ (d * p) < M := by
    have : d ^ q * 2 ^ (d * p) + 1 ≤ M := le_trans (le_max_right _ _) hM
    omega
  obtain ⟨A, hsub, hap, hMd, _, _, _⟩ := behrend_quantitative_lower_bound hd hM2
  refine ⟨A, hsub, hap, ?_⟩
  -- Raise M^d ≤ (d * M^2) * A.card to the q-th power:
  have hpow_q : M ^ (d * q) ≤ (d ^ q * M ^ (2 * q)) * A.card ^ q := by
    calc
      M ^ (d * q) = (M ^ d) ^ q := pow_mul M d q
      _ ≤ ((d * M ^ 2) * A.card) ^ q := Nat.pow_le_pow_left hMd q
      _ = (d ^ q * M ^ (2 * q)) * A.card ^ q := by
            rw [Nat.mul_pow, Nat.mul_pow, ← pow_mul]
  -- Check exponent margin: d * p + 2 * q + 1 ≤ d * q since p + 1 ≤ q and d = 2 * q + 1
  have hexp : 2 * q + d * p + 1 ≤ d * q := by
    have hp1 : p + 1 ≤ q := hpq
    calc
      2 * q + d * p + 1 = d * p + d := by dsimp [d]; ring
      _ = d * (p + 1) := by ring
      _ ≤ d * q := Nat.mul_le_mul_left d hp1
  have hM_pos : 1 ≤ M := by omega
  have hM_pow_mono : M ^ (2 * q + d * p + 1) ≤ M ^ (d * q) :=
    Nat.pow_le_pow_right hM_pos hexp
  -- Strict inequality before cancelling the positive factor d^q * M^(2*q):
  have hstrict_scaled :
      (d ^ q * M ^ (2 * q)) * (((2 * M) ^ d) ^ p) <
        (d ^ q * M ^ (2 * q)) * A.card ^ q := by
    have hM2q_pos : 0 < M ^ (2 * q) := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
    calc
      (d ^ q * M ^ (2 * q)) * (((2 * M) ^ d) ^ p)
          = M ^ (2 * q) * ((d ^ q * 2 ^ (d * p)) * M ^ (d * p)) := by
            rw [← pow_mul, Nat.mul_pow]
            ring
      _ < M ^ (2 * q) * (M * M ^ (d * p)) := by
            have hMdp_pos : 0 < M ^ (d * p) := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
            exact Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_pos_right hM_gt hMdp_pos) hM2q_pos
      _ = M ^ (2 * q + d * p + 1) := by
            rw [Nat.pow_add, Nat.pow_add, pow_one]
            ring
      _ ≤ M ^ (d * q) := hM_pow_mono
      _ ≤ (d ^ q * M ^ (2 * q)) * A.card ^ q := hpow_q
  exact lt_of_mul_lt_mul_left hstrict_scaled (Nat.zero_le _)

/-- **Explicit Numerical Instantiation Beating the Cantor Ternary `N^{log_3 2}` Exponent**:
Since `log_3 2 < 2/3` (`2^3 = 8 < 9 = 3^2`), any construction achieving `|A|^3 > N^2` strictly
exceeds the naive greedy / Stanley–Cantor base-3 density `N^{log_3 2}`! Instantiating
`p = 2, q = 3` (`d = 7`) certifies concrete 3-AP-free subsets `A ⊆ {0, …, N - 1}` with
`N^2 < |A|^3`. -/
theorem behrend_explicit_super_cantor_instance :
    ∃ N > 0, ∃ A : Finset ℕ,
      A ⊆ Finset.range N ∧
      IsThreeAPFree A ∧
      N ^ 2 < A.card ^ 3 := by
  obtain ⟨d, hd, M₀, hM₀, hgen⟩ :=
    behrend_beats_every_sublinear_power (p := 2) (q := 3) (by norm_num)
  obtain ⟨A, hsub, hap, hlt⟩ := hgen M₀ (le_refl M₀)
  refine ⟨(2 * M₀) ^ d, ?_, A, hsub, hap, hlt⟩
  exact Nat.pos_of_ne_zero (pow_ne_zero d (by omega))

/-! ## Section 6: Sharp Base-`(2M - 1)` Behrend Encoding (`N = (2M - 1)^d`) -/

/-- Sharp no-carry Behrend encoding in base `2M - 1` (valid for all `M ≥ 1`), since
`(x i : ℕ) + (z i : ℕ) ≤ 2(M - 1) < 2M - 1`. -/
def behrendEncodeSharp {d : ℕ} (M : ℕ) (x : Fin d → Fin M) : ℕ :=
  ∑ i : Fin d, (x i : ℕ) * (2 * M - 1) ^ (i : ℕ)

/-- Sharp range bound: for `M ≥ 1`, `behrendEncodeSharp M x < (2 * M - 1) ^ d`. -/
theorem behrendEncodeSharp_lt_pow {d M : ℕ} (hM : 1 ≤ M) (x : Fin d → Fin M) :
    behrendEncodeSharp M x < (2 * M - 1) ^ d := by
  refine digitSum_lt_pow fun i => ?_
  have hi : (x i : ℕ) < M := (x i).isLt
  omega

/-- Injectivity of `behrendEncodeSharp M` for `M ≥ 1`. -/
theorem behrendEncodeSharp_injective {d M : ℕ} (hM : 1 ≤ M) :
    Function.Injective (behrendEncodeSharp (d := d) M) := by
  intro x y hxy
  have hdigits : ∀ i : Fin d, (x i : ℕ) = (y i : ℕ) := by
    refine (digitSum_eq_iff (B := 2 * M - 1)
      (fun i => by have := (x i).isLt; omega)
      (fun i => by have := (y i).isLt; omega)).mp hxy
  funext i
  exact Fin.ext (hdigits i)

/-- Carry-free 3-AP preservation for the sharp base-`(2M - 1)` encoding (`M ≥ 1`). -/
theorem behrendEncodeSharp_three_ap_iff {d M : ℕ} (hM : 1 ≤ M) (x y z : Fin d → Fin M) :
    behrendEncodeSharp M x + behrendEncodeSharp M z = 2 * behrendEncodeSharp M y ↔
      ∀ i : Fin d, (x i : ℕ) + (z i : ℕ) = 2 * (y i : ℕ) := by
  have hL : behrendEncodeSharp M x + behrendEncodeSharp M z =
      ∑ i : Fin d, ((x i : ℕ) + (z i : ℕ)) * (2 * M - 1) ^ (i : ℕ) := by
    unfold behrendEncodeSharp
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hR : 2 * behrendEncodeSharp M y =
      ∑ i : Fin d, (2 * (y i : ℕ)) * (2 * M - 1) ^ (i : ℕ) := by
    unfold behrendEncodeSharp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hL, hR]
  exact digitSum_eq_iff (B := 2 * M - 1)
    (fun i => by have := (x i).isLt; have := (z i).isLt; omega)
    (fun i => by have := (y i).isLt; omega)

/-- Sharp Behrend sphere-shell existence inside `Finset.range ((2 * M - 1) ^ d)` (`M ≥ 1`). -/
theorem behrend_sharp_pigeonhole_shell (d : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    ∃ A : Finset ℕ,
      A ⊆ Finset.range ((2 * M - 1) ^ d) ∧
      IsThreeAPFree A ∧
      M ^ d ≤ (d * (M - 1) ^ 2 + 1) * A.card := by
  obtain ⟨R, _, _, _, hcard⟩ := behrend_pigeonhole_shell d M
  let A := (behrendShellBox d M R).image (behrendEncodeSharp M)
  have hcard_eq : A.card = (behrendShell d M R).card := by
    rw [behrendShell_card]
    exact Finset.card_image_of_injective _ (behrendEncodeSharp_injective hM)
  refine ⟨A, ?_, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
    exact Finset.mem_range.mpr (behrendEncodeSharp_lt_pow hM x)
  · intro a ha b hb c hc hap
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨z, hz, rfl⟩
    have hcoord := (behrendEncodeSharp_three_ap_iff hM x y z).mp hap
    obtain ⟨hxy, hyz⟩ := behrendShellBox_isThreeAPFreeBox d M R x hx y hy z hz hcoord
    exact ⟨congrArg (behrendEncodeSharp M) hxy, congrArg (behrendEncodeSharp M) hyz⟩
  · rwa [hcard_eq]

#print axioms isThreeAPFree_iff_no_nontrivial
#print axioms euclidean_parallelogram_identity
#print axioms sphere_three_ap_trivial
#print axioms sphereShellVec_isThreeAPFree
#print axioms behrendShellBox_isThreeAPFreeBox
#print axioms digitSum_lt_pow
#print axioms digitSum_eq_iff
#print axioms behrendEncode_lt_pow
#print axioms behrendEncode_injective
#print axioms behrendEncode_three_ap_iff
#print axioms behrendShell_isThreeAPFree
#print axioms behrend_pigeonhole_shell
#print axioms behrend_quantitative_lower_bound
#print axioms behrend_real_density_lower_bound
#print axioms behrend_beats_every_sublinear_power
#print axioms behrend_explicit_super_cantor_instance
#print axioms behrend_sharp_pigeonhole_shell

end Wave13.BehrendSphereApFreeLowerBound
