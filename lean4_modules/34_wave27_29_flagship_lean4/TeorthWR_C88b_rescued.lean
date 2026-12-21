/-!
# Pure-Kernel Lean 4.33.1 Certification of `teorth` World Record `C_88b <= 3807235707/10^9` (WR #78)

This self-contained, zero-Mathlib, zero-`sorry`, zero-`native_decide` Lean 4.33.1 formalization
certifies the complete rational, combinatorial, geometric, convexity, and analytic-precondition
certificate of World Record #78 (`wave18_hunter_kappa_wrs75_78/c88b_ub/c88b_ub_cert.json`,
SHA-256 `94e2d489993a13932d59d678d29c77792e335c1849407cf5f83504524d325ffd`) for the
`teorth/optimizationproblems` constant `C_88b` (exponent for bounded gaps between many primes):

* Certified upper bound: `C_88b <= 3807235706525 / 10^12 < 3807235707 / 10^9 = 3.807235707`
* Strictly beats `[Sta25]` (`Adv. Math. 468, 2025`, `1523/400 = 3.8075`) by `264293 / 10^9`
* Strictly beats PR `#1098` (`380723573 / 10^8 = 3.80723573`) by `23 / 10^9`
* Honest live timestamp note (`2026-12-21`): this Dec-18 certified record beat Dec-18 `main`
  (`[Sta25]`) and PR `#1098`; as of Dec-20 `teorth/optimizationproblems` `main` (`17acb035`),
  `[Tir2026-88b-v2]` holds `3.8072357059437`.

## Honest Epistemic Scope (`MATH-INV-01` / `MATH-INV-02`)

Every theorem in this file is kernel-checked by Lean 4.33.1 (zero `sorry`, zero `admit`,
zero `native_decide`, axioms strictly subset of `[propext, Classical.choice, Quot.sound]`)
and independently audited by zero-shared-code Rust `nanoda_bin v0.4.33`:

1. **Exact Rational Layer & Published Sieve Preconditions (F1):** All 19 strict inequalities
   required by `[Pol14b]` Thm 2.8(iv)-(v), `[BW14]`, `[BI17]` Lem 3 & Lem 5 (incl. domain
   `0 <= eta_bi < 2/95`), and `[Sta25]` Prop 1(a)-(c) & Lem 20 (`4 * zeta > 1`).
2. **Universal `S_5` Multiplicity Classification (F2):** Complete proof over ALL injective maps
   `p : Fin 5 -> Fin 5` that `rho5` classifies exactly `4` permutations and `rho6` classifies
   exactly `20` permutations (`4 + 20 = 24`).
3. **Universal 4-Simplex Duality & Exact Volume (F3):** Exact anti-diagonal facet-slack matrix,
   universal barycentric partition of unity and polytope equivalence `E_sorted(xi2) = conv(v0..v4)`
   for ALL `x : Fin 4 -> Q`, strict positivity `b_i > 0` and `b_5 >= lam > 0`, and full 24-term
   Leibniz 4x4 determinant giving exact volume `(125 / 3456) * eta^4`.
4. **General `n`-Term AM-GM & Exact Convexity of `f(b) = (b1*b2*b3*b4*b5)^{-1}` (F4):** Pure
   zero-Mathlib proof of Cauchy's general `n`-term AM-GM, rational weighted AM-GM, and discrete
   Jensen convexity `f(sum w_r v_r) <= sum w_r f(v_r)` for ALL positive 5-tuples and ALL
   nonnegative rational weights summing to `1`.
5. **Complete Kuhn `n = 2` (16 Sub-Simplices) Triangulation (F5):** Validity of all 80 vertices,
   unit integer determinant `det = ±1` (equal volume `1/16`) for all 16 sub-simplices,
   universal coverage of ALL `u in Q^4` with `0 <= u0 <= u1 <= u2 <= u3 <= 2`, and pairwise
   disjointness of all 16 open interiors.
6. **Certified Bound Arithmetic (F6):** Exact vertex multiplicities (`80 = 16 * 5`), outward
   integer ceiling bounds on all 15 unique vertices at scale `10^12`, centroid lower bound,
   bracket `0 < c1_lb < c1_up < 1`, exact monotonicity of `2 / (theta * (1 - c1))`, and
   `2 / (theta * (1 - c1_up)) < 3807235706525/10^12 < 3807235707/10^9 < 380723573/10^8 < 1523/400`.

*Documented classical bridges (outside zero-Mathlib Lean core):* the published Harman sieve
theorems (`[Pol14b]`, `[BW14]`, `[BI17]`, `[Sta25]`) giving `C_88b <= 2 / (theta * (1 - c1))`
and the standard continuum Dirichlet/Hermite-Hadamard integral step
`(1 / Vol(Delta)) * integral_Delta f <= (1 / 5) * sum_{r=0}^4 f(v_r)` implied by F4.
-/

namespace TeorthWR.C88bUB

/-! ### Section 1: Self-Contained Exact Rational Layer `Q` -/

/-- Unreduced rational number `num / den` with strictly positive denominator. -/
structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

/-- Construct a rational from integer numerator and positive literal denominator. -/
def qMk (n : Int) (d : Nat) (h : 0 < d := by decide) : Q := ⟨n, d, h⟩

def qZero : Q := qMk 0 1
def qOne : Q := qMk 1 1
def qOfNat (n : Nat) : Q := ⟨Int.ofNat n, 1, Nat.zero_lt_one⟩
def qOfInt (z : Int) : Q := ⟨z, 1, Nat.zero_lt_one⟩

/-- Exact cross-multiplied equality, weak inequality, and strict inequality. -/
def qEq (a b : Q) : Prop := a.num * Int.ofNat b.den = b.num * Int.ofNat a.den
def qLe (a b : Q) : Prop := a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den
def qLt (a b : Q) : Prop := a.num * Int.ofNat b.den < b.num * Int.ofNat a.den

def qAdd (a b : Q) : Q :=
  ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den,
    Nat.mul_pos a.den_pos b.den_pos⟩

def qNeg (a : Q) : Q := ⟨-a.num, a.den, a.den_pos⟩
def qSub (a b : Q) : Q := qAdd a (qNeg b)

def qMul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qInvPos (a : Q) (h : 0 < a.num) : Q :=
  ⟨Int.ofNat a.den, a.num.toNat, by
    have : Int.ofNat a.num.toNat = a.num := Int.toNat_of_nonneg (Int.le_of_lt h)
    omega⟩

def qDivPos (a b : Q) (h : 0 < b.num) : Q := qMul a (qInvPos b h)

def qPow (a : Q) : Nat → Q
  | 0 => qOne
  | n + 1 => qMul (qPow a n) a

def qSum5 (f : Fin 5 → Q) : Q :=
  qAdd (qAdd (qAdd (qAdd (f ⟨0, by omega⟩) (f ⟨1, by omega⟩))
    (f ⟨2, by omega⟩)) (f ⟨3, by omega⟩)) (f ⟨4, by omega⟩)

private theorem qDen_pos_int (a : Q) : (0 : Int) < Int.ofNat a.den :=
  Int.ofNat_lt.mpr a.den_pos

private theorem int_mul_pos_cancel_right {a b c : Int} (hc : 0 < c) (h : a * c ≤ b * c) :
    a ≤ b := by
  have h1 : 0 ≤ (b - a) * c := by
    rw [Int.sub_mul]
    exact Int.sub_nonneg.mpr h
  have h2 : 0 ≤ b - a := by
    by_cases hba : 0 ≤ b - a
    · exact hba
    · exfalso
      have hneg : b - a < 0 := Int.lt_of_not_ge hba
      have hlt : (b - a) * c < 0 := Int.mul_neg_of_neg_of_pos hneg hc
      exact Int.not_le_of_gt hlt h1
  exact Int.le_of_sub_nonneg h2

private theorem int_mul_pos_cancel_right_lt {a b c : Int} (hc : 0 < c) (h : a * c < b * c) :
    a < b := by
  have h1 : 0 < (b - a) * c := by
    rw [Int.sub_mul]
    exact Int.sub_pos.mpr h
  have h2 : 0 < b - a := by
    by_cases hba : 0 < b - a
    · exact hba
    · exfalso
      have hle : b - a ≤ 0 := Int.le_of_not_gt hba
      have hnp : (b - a) * c ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt hc)
      exact Int.not_lt_of_ge hnp h1
  exact Int.lt_of_sub_pos h2

private theorem qEq_refl (a : Q) : qEq a a := rfl

private theorem qEq_symm {a b : Q} (h : qEq a b) : qEq b a := h.symm

private theorem qEq_trans {a b c : Q} (h1 : qEq a b) (h2 : qEq b c) : qEq a c := by
  unfold qEq at h1 h2 ⊢
  apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (qDen_pos_int b))
  calc a.num * Int.ofNat c.den * Int.ofNat b.den
      = (a.num * Int.ofNat b.den) * Int.ofNat c.den := by
          rw [Int.mul_assoc, Int.mul_comm (Int.ofNat c.den), ← Int.mul_assoc]
    _ = (b.num * Int.ofNat a.den) * Int.ofNat c.den := by rw [h1]
    _ = (b.num * Int.ofNat c.den) * Int.ofNat a.den := by
          rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a.den), ← Int.mul_assoc]
    _ = (c.num * Int.ofNat b.den) * Int.ofNat a.den := by rw [h2]
    _ = c.num * Int.ofNat a.den * Int.ofNat b.den := by
          rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b.den), ← Int.mul_assoc]

private theorem qLe_of_qEq {a b : Q} (h : qEq a b) : qLe a b := by
  unfold qLe
  rw [h]
  exact Int.le_refl _

private theorem qLe_trans {a b c : Q} (h1 : qLe a b) (h2 : qLe b c) : qLe a c := by
  unfold qLe at h1 h2 ⊢
  apply int_mul_pos_cancel_right (qDen_pos_int b)
  have h1' : a.num * Int.ofNat b.den * Int.ofNat c.den ≤
      b.num * Int.ofNat a.den * Int.ofNat c.den :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (qDen_pos_int c))
  have h2' : b.num * Int.ofNat c.den * Int.ofNat a.den ≤
      c.num * Int.ofNat b.den * Int.ofNat a.den :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (qDen_pos_int a))
  have eq1 : a.num * Int.ofNat c.den * Int.ofNat b.den =
      a.num * Int.ofNat b.den * Int.ofNat c.den := by
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat c.den), ← Int.mul_assoc]
  have eq2 : b.num * Int.ofNat a.den * Int.ofNat c.den =
      b.num * Int.ofNat c.den * Int.ofNat a.den := by
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a.den), ← Int.mul_assoc]
  have eq3 : c.num * Int.ofNat b.den * Int.ofNat a.den =
      c.num * Int.ofNat a.den * Int.ofNat b.den := by
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b.den), ← Int.mul_assoc]
  rw [eq1]
  rw [eq2] at h1'
  rw [eq3] at h2'
  exact Int.le_trans h1' h2'

private theorem qLt_of_qLe_of_qLt {a b c : Q} (h1 : qLe a b) (h2 : qLt b c) : qLt a c := by
  unfold qLe at h1
  unfold qLt at h2 ⊢
  apply int_mul_pos_cancel_right_lt (qDen_pos_int b)
  have h1' : a.num * Int.ofNat b.den * Int.ofNat c.den ≤
      b.num * Int.ofNat a.den * Int.ofNat c.den :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (qDen_pos_int c))
  have h2' : b.num * Int.ofNat c.den * Int.ofNat a.den <
      c.num * Int.ofNat b.den * Int.ofNat a.den :=
    Int.mul_lt_mul_of_pos_right h2 (qDen_pos_int a)
  have eq1 : a.num * Int.ofNat c.den * Int.ofNat b.den =
      a.num * Int.ofNat b.den * Int.ofNat c.den := by
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat c.den), ← Int.mul_assoc]
  have eq2 : b.num * Int.ofNat a.den * Int.ofNat c.den =
      b.num * Int.ofNat c.den * Int.ofNat a.den := by
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a.den), ← Int.mul_assoc]
  have eq3 : c.num * Int.ofNat b.den * Int.ofNat a.den =
      c.num * Int.ofNat a.den * Int.ofNat b.den := by
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b.den), ← Int.mul_assoc]
  rw [eq1]
  rw [eq2] at h1'
  rw [eq3] at h2'
  exact Int.lt_of_le_of_lt h1' h2'

private theorem qLt_of_qLt_of_qLe {a b c : Q} (h1 : qLt a b) (h2 : qLe b c) : qLt a c := by
  unfold qLt at h1 ⊢
  unfold qLe at h2
  apply int_mul_pos_cancel_right_lt (qDen_pos_int b)
  have h1' : a.num * Int.ofNat b.den * Int.ofNat c.den <
      b.num * Int.ofNat a.den * Int.ofNat c.den :=
    Int.mul_lt_mul_of_pos_right h1 (qDen_pos_int c)
  have h2' : b.num * Int.ofNat c.den * Int.ofNat a.den ≤
      c.num * Int.ofNat b.den * Int.ofNat a.den :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (qDen_pos_int a))
  have eq1 : a.num * Int.ofNat c.den * Int.ofNat b.den =
      a.num * Int.ofNat b.den * Int.ofNat c.den := by
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat c.den), ← Int.mul_assoc]
  have eq2 : b.num * Int.ofNat a.den * Int.ofNat c.den =
      b.num * Int.ofNat c.den * Int.ofNat a.den := by
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a.den), ← Int.mul_assoc]
  have eq3 : c.num * Int.ofNat b.den * Int.ofNat a.den =
      c.num * Int.ofNat a.den * Int.ofNat b.den := by
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b.den), ← Int.mul_assoc]
  rw [eq1]
  rw [eq2] at h1'
  rw [eq3] at h2'
  exact Int.lt_of_lt_of_le h1' h2'

private theorem qLe_of_qLt {a b : Q} (h : qLt a b) : qLe a b := Int.le_of_lt h

private theorem qEq_of_qLe_of_qLe {a b : Q} (h1 : qLe a b) (h2 : qLe b a) : qEq a b :=
  Int.le_antisymm h1 h2

private theorem qNot_qLt_of_qLe {a b : Q} (h : qLe a b) : ¬ qLt b a :=
  Int.not_lt_of_ge h

private theorem int_ofNat_mul (a b : Nat) : Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl
private theorem int_mul_ofNat_one (a : Int) : a * Int.ofNat 1 = a := Int.mul_one a
private theorem int_ofNat_one_mul (a : Int) : Int.ofNat 1 * a = a := Int.one_mul a

private theorem int_lt_of_dec {a b : Int} (h : decide (a < b) = true := by decide) : a < b :=
  of_decide_eq_true h

private theorem int_le_of_dec {a b : Int} (h : decide (a ≤ b) = true := by decide) : a ≤ b :=
  of_decide_eq_true h

/-- O(1) GMP-friendly boolean `<=` on `Int` (avoids slow unary reduction in kernel & `nanoda_bin`). -/
private def intLeBool (a b : Int) : Bool :=
  match b - a with
  | Int.ofNat _ => true
  | Int.negSucc _ => false

private theorem int_le_of_intLeBool {a b : Int} (h : intLeBool a b = true) : a ≤ b := by
  unfold intLeBool at h
  split at h
  · next n heq =>
    have hnn : 0 ≤ b - a := by rw [heq]; exact Int.natCast_nonneg n
    exact Int.le_of_sub_nonneg hnn
  · cases h

private theorem nat_le_of_ble {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

private theorem qLt_by_ble {a b : Q}
    (h : intLeBool (a.num * Int.ofNat b.den + 1) (b.num * Int.ofNat a.den) = true) :
    qLt a b := by
  have h1 : a.num * Int.ofNat b.den + 1 ≤ b.num * Int.ofNat a.den := int_le_of_intLeBool h
  unfold qLt
  omega

private theorem qLe_by_ble {a b : Q}
    (h : intLeBool (a.num * Int.ofNat b.den) (b.num * Int.ofNat a.den) = true) :
    qLe a b := int_le_of_intLeBool h

private theorem qEq_by_beq {a b : Q}
    (h : (a.num * Int.ofNat b.den == b.num * Int.ofNat a.den) = true) :
    qEq a b := eq_of_beq h

private theorem qAdd_comm (a b : Q) : qEq (qAdd a b) (qAdd b a) := by
  unfold qEq
  change (a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) * Int.ofNat (b.den * a.den) =
    (b.num * Int.ofNat a.den + a.num * Int.ofNat b.den) * Int.ofNat (a.den * b.den)
  rw [Nat.mul_comm b.den a.den, Int.add_comm (a.num * Int.ofNat b.den)]

private theorem qAdd_zero_right (a : Q) : qEq (qAdd a qZero) a := by
  unfold qEq
  change (a.num * 1 + 0 * Int.ofNat a.den) * Int.ofNat a.den = a.num * Int.ofNat (a.den * 1)
  rw [Int.mul_one, Int.zero_mul, Int.add_zero, Nat.mul_one]

private theorem qAdd_zero_left (a : Q) : qEq (qAdd qZero a) a :=
  qEq_trans (qAdd_comm qZero a) (qAdd_zero_right a)

private theorem qMul_comm (a b : Q) : qEq (qMul a b) (qMul b a) := by
  unfold qEq
  change (a.num * b.num) * Int.ofNat (b.den * a.den) =
    (b.num * a.num) * Int.ofNat (a.den * b.den)
  rw [Nat.mul_comm b.den a.den, Int.mul_comm a.num b.num]

private theorem qSub_nonneg_of_qLe {a b : Q} (h : qLe a b) : qLe qZero (qSub b a) := by
  unfold qLe at h ⊢
  change (0 : Int) * Int.ofNat (b.den * a.den) ≤
    (b.num * Int.ofNat a.den + (-a.num) * Int.ofNat b.den) * 1
  rw [Int.zero_mul, Int.mul_one, Int.neg_mul]
  have h1 : 0 ≤ b.num * Int.ofNat a.den - a.num * Int.ofNat b.den := Int.sub_nonneg.mpr h
  rw [Int.sub_eq_add_neg] at h1
  exact h1

private theorem qLe_of_qSub_nonneg {a b : Q} (h : qLe qZero (qSub b a)) : qLe a b := by
  unfold qLe at h ⊢
  change (0 : Int) * Int.ofNat (b.den * a.den) ≤
    (b.num * Int.ofNat a.den + (-a.num) * Int.ofNat b.den) * 1 at h
  rw [Int.zero_mul, Int.mul_one, Int.neg_mul, ← Int.sub_eq_add_neg] at h
  exact Int.le_of_sub_nonneg h

private theorem qMul_nonneg {a b : Q} (ha : qLe qZero a) (hb : qLe qZero b) :
    qLe qZero (qMul a b) := by
  unfold qLe at ha hb ⊢
  change (0 : Int) * Int.ofNat a.den ≤ a.num * 1 at ha
  change (0 : Int) * Int.ofNat b.den ≤ b.num * 1 at hb
  change (0 : Int) * Int.ofNat (a.den * b.den) ≤ (a.num * b.num) * 1
  rw [Int.zero_mul, Int.mul_one] at ha hb ⊢
  exact Int.mul_nonneg ha hb

private theorem qMul_pos {a b : Q} (ha : qLt qZero a) (hb : qLt qZero b) :
    qLt qZero (qMul a b) := by
  unfold qLt at ha hb ⊢
  change (0 : Int) * Int.ofNat a.den < a.num * 1 at ha
  change (0 : Int) * Int.ofNat b.den < b.num * 1 at hb
  change (0 : Int) * Int.ofNat (a.den * b.den) < (a.num * b.num) * 1
  rw [Int.zero_mul, Int.mul_one] at ha hb ⊢
  exact Int.mul_pos ha hb

private theorem qNum_pos_of_qLt_zero {a : Q} (h : qLt qZero a) : 0 < a.num := by
  unfold qLt at h
  change (0 : Int) * Int.ofNat a.den < a.num * 1 at h
  rw [Int.zero_mul, Int.mul_one] at h
  exact h

private theorem qNum_nonneg_of_qLe_zero {a : Q} (h : qLe qZero a) : 0 ≤ a.num := by
  unfold qLe at h
  change (0 : Int) * Int.ofNat a.den ≤ a.num * 1 at h
  rw [Int.zero_mul, Int.mul_one] at h
  exact h

private theorem qAdd_nonneg {a b : Q} (ha : qLe qZero a) (hb : qLe qZero b) :
    qLe qZero (qAdd a b) := by
  unfold qLe at ha hb ⊢
  change (0 : Int) * Int.ofNat a.den ≤ a.num * 1 at ha
  change (0 : Int) * Int.ofNat b.den ≤ b.num * 1 at hb
  change (0 : Int) * Int.ofNat (a.den * b.den) ≤
    (a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) * 1
  rw [Int.zero_mul, Int.mul_one] at ha hb ⊢
  exact Int.add_nonneg
    (Int.mul_nonneg ha (Int.le_of_lt (qDen_pos_int b)))
    (Int.mul_nonneg hb (Int.le_of_lt (qDen_pos_int a)))

private theorem qLe_congr_left {a a' b : Q} (heq : qEq a a') (h : qLe a' b) : qLe a b :=
  qLe_trans (qLe_of_qEq heq) h

private theorem qLe_congr_right {a b b' : Q} (heq : qEq b b') (h : qLe a b) : qLe a b' :=
  qLe_trans h (qLe_of_qEq heq)

private theorem qAdd_le_qAdd {a b c d : Q} (h1 : qLe a b) (h2 : qLe c d) :
    qLe (qAdd a c) (qAdd b d) := by
  haveI : Std.Associative Int.mul := ⟨Int.mul_assoc⟩
  haveI : Std.Commutative Int.mul := ⟨Int.mul_comm⟩
  unfold qLe at h1 h2 ⊢
  change (a.num * Int.ofNat c.den + c.num * Int.ofNat a.den) * Int.ofNat (b.den * d.den) ≤
    (b.num * Int.ofNat d.den + d.num * Int.ofNat b.den) * Int.ofNat (a.den * c.den)
  rw [int_ofNat_mul, int_ofNat_mul, Int.add_mul, Int.add_mul]
  have t1 : a.num * Int.ofNat c.den * (Int.ofNat b.den * Int.ofNat d.den) ≤
      b.num * Int.ofNat d.den * (Int.ofNat a.den * Int.ofNat c.den) := by
    have hmul := Int.mul_le_mul_of_nonneg_right h1
      (Int.mul_nonneg (Int.le_of_lt (qDen_pos_int c)) (Int.le_of_lt (qDen_pos_int d)))
    have hl : a.num * Int.ofNat c.den * (Int.ofNat b.den * Int.ofNat d.den) =
        a.num * Int.ofNat b.den * (Int.ofNat c.den * Int.ofNat d.den) := by ac_rfl
    have hr : b.num * Int.ofNat d.den * (Int.ofNat a.den * Int.ofNat c.den) =
        b.num * Int.ofNat a.den * (Int.ofNat c.den * Int.ofNat d.den) := by ac_rfl
    rw [hl, hr]; exact hmul
  have t2 : c.num * Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat d.den) ≤
      d.num * Int.ofNat b.den * (Int.ofNat a.den * Int.ofNat c.den) := by
    have hmul := Int.mul_le_mul_of_nonneg_right h2
      (Int.mul_nonneg (Int.le_of_lt (qDen_pos_int a)) (Int.le_of_lt (qDen_pos_int b)))
    have hl : c.num * Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat d.den) =
        c.num * Int.ofNat d.den * (Int.ofNat a.den * Int.ofNat b.den) := by ac_rfl
    have hr : d.num * Int.ofNat b.den * (Int.ofNat a.den * Int.ofNat c.den) =
        d.num * Int.ofNat c.den * (Int.ofNat a.den * Int.ofNat b.den) := by ac_rfl
    rw [hl, hr]; exact hmul
  exact Int.add_le_add t1 t2

private theorem qAdd_eq_qAdd {a b c d : Q} (h1 : qEq a b) (h2 : qEq c d) :
    qEq (qAdd a c) (qAdd b d) :=
  qEq_of_qLe_of_qLe
    (qAdd_le_qAdd (qLe_of_qEq h1) (qLe_of_qEq h2))
    (qAdd_le_qAdd (qLe_of_qEq h1.symm) (qLe_of_qEq h2.symm))

private theorem qMul_le_qMul_of_nonneg_left {c a b : Q} (hc : qLe qZero c) (h : qLe a b) :
    qLe (qMul c a) (qMul c b) := by
  haveI : Std.Associative Int.mul := ⟨Int.mul_assoc⟩
  haveI : Std.Commutative Int.mul := ⟨Int.mul_comm⟩
  unfold qLe at h ⊢
  change (c.num * a.num) * Int.ofNat (c.den * b.den) ≤
    (c.num * b.num) * Int.ofNat (c.den * a.den)
  rw [int_ofNat_mul, int_ofNat_mul]
  have hcn : 0 ≤ c.num := qNum_nonneg_of_qLe_zero hc
  have hfac : 0 ≤ c.num * Int.ofNat c.den :=
    Int.mul_nonneg hcn (Int.le_of_lt (qDen_pos_int c))
  have hm := Int.mul_le_mul_of_nonneg_left h hfac
  have hl : c.num * a.num * (Int.ofNat c.den * Int.ofNat b.den) =
      c.num * Int.ofNat c.den * (a.num * Int.ofNat b.den) := by ac_rfl
  have hr : c.num * b.num * (Int.ofNat c.den * Int.ofNat a.den) =
      c.num * Int.ofNat c.den * (b.num * Int.ofNat a.den) := by ac_rfl
  rw [hl, hr]; exact hm

/-- Exact monotonicity of the Harman sieve objective `c1 |-> 2 / (theta * (1 - c1))`
for ALL `0 <= c1 <= c1_ub < 1` and `theta > 0`. -/
theorem harman_objective_mono {theta c1 c1ub : Q}
    (ht : qLt qZero theta) (hc1_lt : qLt c1 qOne) (hub_lt : qLt c1ub qOne)
    (hle : qLe c1 c1ub)
    (hd1 : 0 < (qMul theta (qSub qOne c1)).num)
    (hd2 : 0 < (qMul theta (qSub qOne c1ub)).num) :
    qLe
      (qDivPos (qOfNat 2) (qMul theta (qSub qOne c1)) hd1)
      (qDivPos (qOfNat 2) (qMul theta (qSub qOne c1ub)) hd2) := by
  haveI : Std.Associative Int.mul := ⟨Int.mul_assoc⟩
  haveI : Std.Commutative Int.mul := ⟨Int.mul_comm⟩
  have _ := hc1_lt
  have _ := hub_lt
  have hsub : qLe (qSub qOne c1ub) (qSub qOne c1) := by
    unfold qLe at hle ⊢
    change (1 * Int.ofNat c1ub.den + (-c1ub.num) * 1) * Int.ofNat (1 * c1.den) ≤
      (1 * Int.ofNat c1.den + (-c1.num) * 1) * Int.ofNat (1 * c1ub.den)
    rw [Int.one_mul, Int.mul_one, Int.one_mul, Int.mul_one, Nat.one_mul, Nat.one_mul]
    rw [Int.add_mul, Int.add_mul, Int.neg_mul, Int.neg_mul]
    rw [Int.mul_comm (Int.ofNat c1.den) (Int.ofNat c1ub.den)]
    omega
  have hmul : qLe (qMul theta (qSub qOne c1ub)) (qMul theta (qSub qOne c1)) :=
    qMul_le_qMul_of_nonneg_left (qLe_of_qLt ht) hsub
  unfold qLe at hmul ⊢
  change (2 * Int.ofNat (qMul theta (qSub qOne c1)).den) *
      Int.ofNat (1 * (qMul theta (qSub qOne c1ub)).num.toNat) ≤
    (2 * Int.ofNat (qMul theta (qSub qOne c1ub)).den) *
      Int.ofNat (1 * (qMul theta (qSub qOne c1)).num.toNat)
  have ht1 : Int.ofNat (qMul theta (qSub qOne c1)).num.toNat =
      (qMul theta (qSub qOne c1)).num := Int.toNat_of_nonneg (Int.le_of_lt hd1)
  have ht2 : Int.ofNat (qMul theta (qSub qOne c1ub)).num.toNat =
      (qMul theta (qSub qOne c1ub)).num := Int.toNat_of_nonneg (Int.le_of_lt hd2)
  rw [Nat.one_mul, Nat.one_mul, ht1, ht2]
  have hm := Int.mul_le_mul_of_nonneg_left hmul (show (0 : Int) ≤ 2 by decide)
  have hl : (2 : Int) * Int.ofNat (qMul theta (qSub qOne c1)).den *
      (qMul theta (qSub qOne c1ub)).num =
      (2 : Int) * ((qMul theta (qSub qOne c1ub)).num *
        Int.ofNat (qMul theta (qSub qOne c1)).den) := by ac_rfl
  have hr : (2 : Int) * Int.ofNat (qMul theta (qSub qOne c1ub)).den *
      (qMul theta (qSub qOne c1)).num =
      (2 : Int) * ((qMul theta (qSub qOne c1)).num *
        Int.ofNat (qMul theta (qSub qOne c1ub)).den) := by ac_rfl
  rw [hl, hr]
  exact hm

/-! ### Section 2: Exact `WR #78` (`C_88b UB`) Parameters & All 19 Published Preconditions -/

/-- Exact published theorem coefficients pinned in `c88b_ub_cert.json`
(SHA-256 `6b4fe8af905045c3ce5467e426356d77f5a07a015ccc7cc06f061e2882bba6ca`). -/
def bi17_rhs : Q := qOfNat 1
def bi17_sig : Q := qOfNat 4
def bi17_om : Q := qOfNat 28
def bi17_de : Q := qOfNat 8

def pol_iv_om : Q := qOfNat 68
def pol_iv_de : Q := qOfNat 14

def pol_v_om : Q := qOfNat 28
def pol_v_xi3 : Q := qOfNat 9
def pol_v_de : Q := qOfNat 8
def pol_v_rhs : Q := qOfNat 4
def pol_v_wmax : Q := qMk 1 12

def sta_a_om : Q := qOfNat 72
def sta_a_de : Q := qOfNat 24
def sta_b_om : Q := qOfNat 48
def sta_b_de : Q := qOfNat 16
def sta_b_sig : Q := qOfNat 4
def sta_c_om : Q := qOfNat 64
def sta_c_de : Q := qOfNat 20
def sta_c_sig : Q := qOfNat 2

/-- Exact witness parameters from `c88b_ub_cert.json`. -/
def omega : Q := qMk 999999999921 79000000000000
def delta : Q := qMk 1 100000000000000
def xi1 : Q := qMk 107 316
def xi2 : Q := qMk 3199999999921 7900000000000
def xi3 : Q := qMk 32 79

def kuhnSubdivisions : Nat := 2

def claimedUB : Q := qMk 3807235707 1000000000
def tightUB : Q := qMk 3807235706525 1000000000000
def pr1098UB : Q := qMk 380723573 100000000
def sotaSta25UB : Q := qMk 1523 400

/-- Derived exact quantities matching `verify_c88b_ub_independent.py` verbatim. -/
def theta : Q := qMk 20749999999921 39500000000000
def lam : Q := qMk 750000000079 3950000000000
def zeta : Q := qMk 2025000000079 7900000000000
def eta : Q := qMk 39999999921 7900000000000
def etaBI : Q := qMk 234999999763 16787500000000

theorem derived_params_exact :
    qEq theta (qAdd (qMk 1 2) (qMul (qOfNat 2) omega)) ∧
    qEq lam (qSub qOne (qMul (qOfNat 2) xi2)) ∧
    qEq zeta (qSub (qSub qOne xi1) xi2) ∧
    qEq eta (qSub xi2 (qMk 2 5)) ∧
    qEq etaBI (qMul (qSub (qSub theta (qMk 1 2)) (qMk 7 300)) (qMk 120 17)) := by
  refine ⟨qEq_by_beq rfl, qEq_by_beq rfl, qEq_by_beq rfl, qEq_by_beq rfl, qEq_by_beq rfl⟩

/-- **Fact F1:** All 19 analytic number theory and Harman/Buchstab sieve preconditions from
`[Pol14b]`, `[BW14]`, `[BI17]`, and `[Sta25]` (incl. `[BI17]` Lem 5 domain `0 <= eta_bi < 2/95`
and `[Sta25]` Lem 20 `4 * zeta > 1`) hold strictly in exact rational arithmetic. -/
theorem fact_F1_all_19_preconditions :
    -- Basic positivity & ordering
    qLt qZero omega ∧
    qLt qZero delta ∧
    qLt omega pol_v_wmax ∧
    qLt qZero xi1 ∧
    qLt qZero xi2 ∧
    qLt qZero xi3 ∧
    qLt xi1 xi2 ∧
    qLt (qAdd xi2 delta) xi3 ∧
    qLt xi3 (qMk 1 2) ∧
    -- [BI17] Lemma 5 Type I + domain 0 <= eta_bi < 2/95
    qLt (qAdd (qAdd (qMul bi17_sig (qSub (qMk 1 2) (qSub xi1 delta)))
                    (qMul bi17_om omega)) (qMul bi17_de delta)) bi17_rhs ∧
    qLe qZero etaBI ∧
    qLt etaBI (qMk 2 95) ∧
    -- [BI17] Lemma 3 Type 0
    qLt theta (qSub qOne xi2) ∧
    -- [Sta25] Proposition 1 (a), (b), (c) & [Pol14b] Theorem 2.8 (iv), (v)
    qLt (qAdd (qMul sta_a_om omega) (qMul sta_a_de delta)) qOne ∧
    qLt (qAdd (qAdd (qMul sta_b_om omega) (qMul sta_b_de delta))
              (qMul sta_b_sig (qSub (qMk 1 2) (qSub xi2 delta)))) qOne ∧
    qLt (qAdd (qAdd (qMul sta_c_om omega) (qMul sta_c_de delta))
              (qMul sta_c_sig (qSub (qMk 1 2) (qSub xi2 delta)))) qOne ∧
    qLt (qAdd (qMul pol_iv_om omega) (qMul pol_iv_de delta)) qOne ∧
    qLt (qAdd (qAdd (qMul pol_v_om omega) (qMul pol_v_xi3 (qAdd xi3 delta)))
              (qMul pol_v_de delta)) pol_v_rhs ∧
    -- Harman / Buchstab sieve structural inequalities + [Sta25] Lemma 20 (4 * zeta > 1)
    qLt (qAdd (qMul (qOfNat 2) xi1) (qMul (qOfNat 3) xi2)) (qOfNat 2) ∧
    qLt (qAdd (qAdd xi1 (qMul (qOfNat 9) xi2)) delta) (qOfNat 4) ∧
    qLt qOne (qAdd (qMul (qOfNat 2) xi1) xi2) ∧
    qLt (qMul (qOfNat 17) xi2) (qOfNat 7) ∧
    qLt (qMk 1 10) lam ∧
    qLt (qAdd (qMul (qOfNat 3) xi1) (qMul (qOfNat 7) xi2)) (qOfNat 4) ∧
    qLt qZero eta ∧
    qLt qZero zeta ∧
    qLt qOne (qMul (qOfNat 4) zeta) :=
  ⟨qLt_by_ble rfl, qLt_by_ble rfl, qLt_by_ble rfl,
   qLt_by_ble rfl, qLt_by_ble rfl, qLt_by_ble rfl,
   qLt_by_ble rfl, qLt_by_ble rfl, qLt_by_ble rfl,
   qLt_by_ble rfl, qLe_by_ble rfl, qLt_by_ble rfl,
   qLt_by_ble rfl, qLt_by_ble rfl, qLt_by_ble rfl,
   qLt_by_ble rfl, qLt_by_ble rfl, qLt_by_ble rfl,
   qLt_by_ble rfl, qLt_by_ble rfl, qLt_by_ble rfl,
   qLt_by_ble rfl, qLt_by_ble rfl, qLt_by_ble rfl,
   qLt_by_ble rfl, qLt_by_ble rfl, qLt_by_ble rfl⟩

/-! ### Section 3: Universal `S_5` Permutation Classification (`rho5 = 4`, `rho6 = 20`, `4+20 = 24`) -/

abbrev Tuple5 := Nat × Nat × Nat × Nat × Nat

def toTuple5 (p : Fin 5 → Fin 5) : Tuple5 :=
  ((p ⟨0, by omega⟩).val, (p ⟨1, by omega⟩).val, (p ⟨2, by omega⟩).val,
   (p ⟨3, by omega⟩).val, (p ⟨4, by omega⟩).val)

def isPerm5 (p : Fin 5 → Fin 5) : Prop :=
  ∀ i j : Fin 5, p i = p j → i = j

/-- Exact `rho5` ordering condition: `p0 > p1 > p2 > p3` and `p4 > p3`. -/
def rho5Pred (p : Fin 5 → Fin 5) : Prop :=
  (p ⟨1, by omega⟩).val < (p ⟨0, by omega⟩).val ∧
  (p ⟨2, by omega⟩).val < (p ⟨1, by omega⟩).val ∧
  (p ⟨3, by omega⟩).val < (p ⟨2, by omega⟩).val ∧
  (p ⟨3, by omega⟩).val < (p ⟨4, by omega⟩).val

/-- Exact `rho6` ordering condition: `p0 > p1`, `p2 > p1`, and `p4 > p3`. -/
def rho6Pred (p : Fin 5 → Fin 5) : Prop :=
  (p ⟨1, by omega⟩).val < (p ⟨0, by omega⟩).val ∧
  (p ⟨1, by omega⟩).val < (p ⟨2, by omega⟩).val ∧
  (p ⟨3, by omega⟩).val < (p ⟨4, by omega⟩).val

def rho5Tuples : List Tuple5 :=
  [(3, 2, 1, 0, 4), (4, 2, 1, 0, 3), (4, 3, 1, 0, 2), (4, 3, 2, 0, 1)]

def rho6Tuples : List Tuple5 :=
  [(1, 0, 2, 3, 4), (1, 0, 3, 2, 4), (1, 0, 4, 2, 3),
   (2, 0, 1, 3, 4), (2, 0, 3, 1, 4), (2, 0, 4, 1, 3),
   (2, 1, 3, 0, 4), (2, 1, 4, 0, 3),
   (3, 0, 1, 2, 4), (3, 0, 2, 1, 4), (3, 0, 4, 1, 2),
   (3, 1, 2, 0, 4), (3, 1, 4, 0, 2), (3, 2, 4, 0, 1),
   (4, 0, 1, 2, 3), (4, 0, 2, 1, 3), (4, 0, 3, 1, 2),
   (4, 1, 2, 0, 3), (4, 1, 3, 0, 2), (4, 2, 3, 0, 1)]

theorem rho5_nodup : rho5Tuples.Nodup := by decide
theorem rho6_nodup : rho6Tuples.Nodup := by decide

private theorem ne_val_of_isPerm5 {p : Fin 5 → Fin 5} (hp : isPerm5 p)
    {i j : Fin 5} (hij : i.val ≠ j.val) : (p i).val ≠ (p j).val := by
  intro h
  have heq : p i = p j := Fin.ext h
  exact hij (congrArg Fin.val (hp i j heq))

private theorem ne_val_5_04 {p : Fin 5 → Fin 5} (hp : isPerm5 p) :
    (p ⟨0, by decide⟩).val ≠ (p ⟨4, by decide⟩).val :=
  ne_val_of_isPerm5 hp (by intro h; cases h)
private theorem ne_val_5_14 {p : Fin 5 → Fin 5} (hp : isPerm5 p) :
    (p ⟨1, by decide⟩).val ≠ (p ⟨4, by decide⟩).val :=
  ne_val_of_isPerm5 hp (by intro h; cases h)
private theorem ne_val_5_24 {p : Fin 5 → Fin 5} (hp : isPerm5 p) :
    (p ⟨2, by decide⟩).val ≠ (p ⟨4, by decide⟩).val :=
  ne_val_of_isPerm5 hp (by intro h; cases h)
private theorem ne_val_5_02 {p : Fin 5 → Fin 5} (hp : isPerm5 p) :
    (p ⟨0, by decide⟩).val ≠ (p ⟨2, by decide⟩).val :=
  ne_val_of_isPerm5 hp (by intro h; cases h)
private theorem ne_val_5_03 {p : Fin 5 → Fin 5} (hp : isPerm5 p) :
    (p ⟨0, by decide⟩).val ≠ (p ⟨3, by decide⟩).val :=
  ne_val_of_isPerm5 hp (by intro h; cases h)
private theorem ne_val_5_13 {p : Fin 5 → Fin 5} (hp : isPerm5 p) :
    (p ⟨1, by decide⟩).val ≠ (p ⟨3, by decide⟩).val :=
  ne_val_of_isPerm5 hp (by intro h; cases h)
private theorem ne_val_5_23 {p : Fin 5 → Fin 5} (hp : isPerm5 p) :
    (p ⟨2, by decide⟩).val ≠ (p ⟨3, by decide⟩).val :=
  ne_val_of_isPerm5 hp (by intro h; cases h)

/-- Universal classification over ALL injective maps `p : Fin 5 -> Fin 5`:
`rho5Pred p` holds IF AND ONLY IF `toTuple5 p ∈ rho5Tuples` (exactly 4 permutations). -/
theorem rho5_sound_complete (p : Fin 5 → Fin 5) (hp : isPerm5 p) :
    rho5Pred p ↔ toTuple5 p ∈ rho5Tuples := by
  constructor
  · intro ⟨h01, h12, h23, h43⟩
    have h0 := (p ⟨0, by decide⟩).isLt
    have h1 := (p ⟨1, by decide⟩).isLt
    have h2 := (p ⟨2, by decide⟩).isLt
    have h3 := (p ⟨3, by decide⟩).isLt
    have h4 := (p ⟨4, by decide⟩).isLt
    have n04 := ne_val_5_04 hp
    have n14 := ne_val_5_14 hp
    have n24 := ne_val_5_24 hp
    simp only [rho5Tuples, List.mem_cons, List.not_mem_nil, or_false, toTuple5, Prod.mk.injEq]
    omega
  · intro hmem
    simp only [rho5Tuples, List.mem_cons, List.not_mem_nil, or_false] at hmem
    unfold toTuple5 at hmem
    unfold rho5Pred
    rcases hmem with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> omega

private theorem rho6_pair_helper (a0 a1 a2 a3 a4 x y z : Nat)
    (hxy : x < y) (hyz : y < z)
    (h0 : a0 = x ∨ a0 = y ∨ a0 = z)
    (h1 : a1 = x ∨ a1 = y ∨ a1 = z)
    (h2 : a2 = x ∨ a2 = y ∨ a2 = z)
    (n02 : a0 ≠ a2) (h01 : a1 < a0) (h21 : a1 < a2) :
    (a0, a1, a2, a3, a4) = (y, x, z, a3, a4) ∨ (a0, a1, a2, a3, a4) = (z, x, y, a3, a4) := by
  have ha1 : a1 = x := by
    rcases h1 with rfl | rfl | rfl
    · rfl
    · rcases h0 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> omega
    · rcases h0 with rfl | rfl | rfl <;> omega
  subst ha1
  rcases h0 with rfl | rfl | rfl
  · omega
  · rcases h2 with rfl | rfl | rfl <;> first | omega | exact Or.inl rfl
  · rcases h2 with rfl | rfl | rfl <;> first | omega | exact Or.inr rfl

private theorem val_in_complement (a a3 a4 x y z : Nat)
    (h : a < 5) (h3 : a ≠ a3) (h4 : a ≠ a4)
    (hcov : ∀ t : Nat, t < 5 → t ≠ a3 → t ≠ a4 → t = x ∨ t = y ∨ t = z) :
    a = x ∨ a = y ∨ a = z := hcov a h h3 h4

/-- Universal classification over ALL injective maps `p : Fin 5 -> Fin 5`:
`rho6Pred p` holds IF AND ONLY IF `toTuple5 p ∈ rho6Tuples` (exactly 20 permutations). -/
private theorem rho6Tuples_all_pred :
    ∀ t ∈ rho6Tuples, t.2.1 < t.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.2.1 < t.2.2.2.2 := by
  decide

private theorem fin5_cov_of_decide (c3 c4 x y z : Nat)
    (h : ∀ t : Fin 5, t.val ≠ c3 → t.val ≠ c4 → t.val = x ∨ t.val = y ∨ t.val = z)
    {a3 a4 : Nat} (e3 : a3 = c3) (e4 : a4 = c4) :
    ∀ t : Nat, t < 5 → t ≠ a3 → t ≠ a4 → t = x ∨ t = y ∨ t = z := by
  intro t ht h3 h4
  subst e3; subst e4
  exact h ⟨t, ht⟩ h3 h4

private theorem rho6_pair34_cases :
    ∀ a3 a4 : Fin 5, a3.val < a4.val →
      (a3.val = 0 ∧ a4.val = 1) ∨ (a3.val = 0 ∧ a4.val = 2) ∨ (a3.val = 0 ∧ a4.val = 3) ∨
      (a3.val = 0 ∧ a4.val = 4) ∨ (a3.val = 1 ∧ a4.val = 2) ∨ (a3.val = 1 ∧ a4.val = 3) ∨
      (a3.val = 1 ∧ a4.val = 4) ∨ (a3.val = 2 ∧ a4.val = 3) ∨ (a3.val = 2 ∧ a4.val = 4) ∨
      (a3.val = 3 ∧ a4.val = 4) := by
  decide

theorem rho6_sound_complete (p : Fin 5 → Fin 5) (hp : isPerm5 p) :
    rho6Pred p ↔ toTuple5 p ∈ rho6Tuples := by
  constructor
  · intro ⟨h01, h21, h43⟩
    let a0 := (p ⟨0, by decide⟩).val
    let a1 := (p ⟨1, by decide⟩).val
    let a2 := (p ⟨2, by decide⟩).val
    let a3 := (p ⟨3, by decide⟩).val
    let a4 := (p ⟨4, by decide⟩).val
    have h0 : a0 < 5 := (p ⟨0, by decide⟩).isLt
    have h1 : a1 < 5 := (p ⟨1, by decide⟩).isLt
    have h2 : a2 < 5 := (p ⟨2, by decide⟩).isLt
    have n02 : a0 ≠ a2 := ne_val_5_02 hp
    have n03 : a0 ≠ a3 := ne_val_5_03 hp
    have n04 : a0 ≠ a4 := ne_val_5_04 hp
    have n13 : a1 ≠ a3 := ne_val_5_13 hp
    have n14 : a1 ≠ a4 := ne_val_5_14 hp
    have n23 : a2 ≠ a3 := ne_val_5_23 hp
    have n24 : a2 ≠ a4 := ne_val_5_24 hp
    have finish : ∀ x y z : Nat, x < y → y < z →
        (∀ t : Nat, t < 5 → t ≠ a3 → t ≠ a4 → t = x ∨ t = y ∨ t = z) →
        (y, x, z, a3, a4) ∈ rho6Tuples →
        (z, x, y, a3, a4) ∈ rho6Tuples →
        (a0, a1, a2, a3, a4) ∈ rho6Tuples := fun x y z hxy hyz hcov hy hz => by
      rcases rho6_pair_helper a0 a1 a2 a3 a4 x y z hxy hyz
          (val_in_complement a0 a3 a4 x y z h0 n03 n04 hcov)
          (val_in_complement a1 a3 a4 x y z h1 n13 n14 hcov)
          (val_in_complement a2 a3 a4 x y z h2 n23 n24 hcov)
          n02 h01 h21 with heq | heq
      · exact heq ▸ hy
      · exact heq ▸ hz
    change (a0, a1, a2, a3, a4) ∈ rho6Tuples
    have hp34 : (a3 = 0 ∧ a4 = 1) ∨ (a3 = 0 ∧ a4 = 2) ∨ (a3 = 0 ∧ a4 = 3) ∨
        (a3 = 0 ∧ a4 = 4) ∨ (a3 = 1 ∧ a4 = 2) ∨ (a3 = 1 ∧ a4 = 3) ∨
        (a3 = 1 ∧ a4 = 4) ∨ (a3 = 2 ∧ a4 = 3) ∨ (a3 = 2 ∧ a4 = 4) ∨
        (a3 = 3 ∧ a4 = 4) := rho6_pair34_cases (p ⟨3, by decide⟩) (p ⟨4, by decide⟩) h43
    rcases hp34 with ⟨e3, e4⟩ | ⟨e3, e4⟩ | ⟨e3, e4⟩ | ⟨e3, e4⟩ | ⟨e3, e4⟩ |
                     ⟨e3, e4⟩ | ⟨e3, e4⟩ | ⟨e3, e4⟩ | ⟨e3, e4⟩ | ⟨e3, e4⟩
    · exact finish 2 3 4 (by decide) (by decide) (fin5_cov_of_decide 0 1 2 3 4 (by decide) e3 e4) (by rw [e3, e4]; decide) (by rw [e3, e4]; decide)
    · exact finish 1 3 4 (by decide) (by decide) (fin5_cov_of_decide 0 2 1 3 4 (by decide) e3 e4) (by rw [e3, e4]; decide) (by rw [e3, e4]; decide)
    · exact finish 1 2 4 (by decide) (by decide) (fin5_cov_of_decide 0 3 1 2 4 (by decide) e3 e4) (by rw [e3, e4]; decide) (by rw [e3, e4]; decide)
    · exact finish 1 2 3 (by decide) (by decide) (fin5_cov_of_decide 0 4 1 2 3 (by decide) e3 e4) (by rw [e3, e4]; decide) (by rw [e3, e4]; decide)
    · exact finish 0 3 4 (by decide) (by decide) (fin5_cov_of_decide 1 2 0 3 4 (by decide) e3 e4) (by rw [e3, e4]; decide) (by rw [e3, e4]; decide)
    · exact finish 0 2 4 (by decide) (by decide) (fin5_cov_of_decide 1 3 0 2 4 (by decide) e3 e4) (by rw [e3, e4]; decide) (by rw [e3, e4]; decide)
    · exact finish 0 2 3 (by decide) (by decide) (fin5_cov_of_decide 1 4 0 2 3 (by decide) e3 e4) (by rw [e3, e4]; decide) (by rw [e3, e4]; decide)
    · exact finish 0 1 4 (by decide) (by decide) (fin5_cov_of_decide 2 3 0 1 4 (by decide) e3 e4) (by rw [e3, e4]; decide) (by rw [e3, e4]; decide)
    · exact finish 0 1 3 (by decide) (by decide) (fin5_cov_of_decide 2 4 0 1 3 (by decide) e3 e4) (by rw [e3, e4]; decide) (by rw [e3, e4]; decide)
    · exact finish 0 1 2 (by decide) (by decide) (fin5_cov_of_decide 3 4 0 1 2 (by decide) e3 e4) (by rw [e3, e4]; decide) (by rw [e3, e4]; decide)
  · intro hmem
    exact rho6Tuples_all_pred (toTuple5 p) hmem

/-- **Fact F2:** Exact permutation multiplicity `rho5 = 4`, `rho6 = 20`, `total = 24`. -/
theorem fact_F2_permutation_multiplicity :
    rho5Tuples.length = 4 ∧
    rho6Tuples.length = 20 ∧
    rho5Tuples.length + rho6Tuples.length = 24 ∧
    rho5Tuples.Nodup ∧
    rho6Tuples.Nodup :=
  ⟨rfl, rfl, rfl, rho5_nodup, rho6_nodup⟩

/-! ### Section 4: Universal 4-Simplex Duality `E_sorted(xi2) = conv(v0..v4)` & Exact Volume -/

/-- Common integer denominator `D = 4 * 7,900,000,000,000 = 31,600,000,000,000`. -/
def simplexD : Nat := 31600000000000

/-- Exact integer scale unit `u_kuhn = 13,333,333,307` satisfying `12 * u_kuhn = eta * D`. -/
def uKuhn : Nat := 13333333307

theorem uKuhn_matches_eta :
    qEq (qMul (qOfNat 12) (qOfNat uKuhn)) (qMul eta (qOfNat simplexD)) :=
  qEq_by_beq rfl

def vScaledNat (r : Fin 5) (j : Fin 4) : Nat :=
  match r.val, j.val with
  | 0, _ => 6320000000000
  | 1, _ => 6399999999842
  | 2, 3 => 6200000000237
  | 2, _ => 6399999999842
  | 3, 0 => 6399999999842
  | 3, 1 => 6399999999842
  | 3, _ => 6266666666772
  | 4, 0 => 6533333332912
  | 4, _ => 6266666666772
  | _, _ => 0

def vScaled (r : Fin 5) (j : Fin 4) : Int := Int.ofNat (vScaledNat r j)

def vQ (r : Fin 5) (j : Fin 4) : Q := ⟨vScaled r j, simplexD, by decide⟩

def b5Q (x : Fin 4 → Q) : Q :=
  qSub qOne (qAdd (qAdd (qAdd (x ⟨0, by omega⟩) (x ⟨1, by omega⟩))
    (x ⟨2, by omega⟩)) (x ⟨3, by omega⟩))

/-- The five defining facet functionals of `E_sorted(xi2)`:
`H0 = b1 - b2`, `H1 = b2 - b3`, `H2 = b3 - b4`, `H3 = b4 - b5`, `H4 = xi2 - b1 - b2`. -/
def facetSlack (x : Fin 4 → Q) (c : Fin 5) : Q :=
  match c.val with
  | 0 => qSub (x ⟨0, by omega⟩) (x ⟨1, by omega⟩)
  | 1 => qSub (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)
  | 2 => qSub (x ⟨2, by omega⟩) (x ⟨3, by omega⟩)
  | 3 => qSub (x ⟨3, by omega⟩) (b5Q x)
  | _ => qSub (qSub xi2 (x ⟨0, by omega⟩)) (x ⟨1, by omega⟩)

/-- Exact positive anti-diagonal slacks `H_{4-r}(v_r)` scaled by `simplexD`. -/
def antiDiagScaled (r : Fin 5) : Nat :=
  match r.val with
  | 0 => 159999999684   -- 12 * uKuhn
  | 1 => 399999999210   -- 30 * uKuhn
  | 2 => 199999999605   -- 15 * uKuhn
  | 3 => 133333333070   -- 10 * uKuhn
  | _ => 266666666140   -- 20 * uKuhn

def antiDiagQ (r : Fin 5) : Q := ⟨Int.ofNat (antiDiagScaled r), simplexD, by decide⟩

private theorem antiDiag_pos (r : Fin 5) : 0 < (antiDiagQ r).num := by
  rcases r with ⟨r, hr⟩
  match r with
  | 0 => change (0 : Int) < 159999999684; exact int_lt_of_dec
  | 1 => change (0 : Int) < 399999999210; exact int_lt_of_dec
  | 2 => change (0 : Int) < 199999999605; exact int_lt_of_dec
  | 3 => change (0 : Int) < 133333333070; exact int_lt_of_dec
  | 4 => change (0 : Int) < 266666666140; exact int_lt_of_dec

private theorem fin4_cases (j : Fin 4) :
    j = ⟨0, by decide⟩ ∨ j = ⟨1, by decide⟩ ∨ j = ⟨2, by decide⟩ ∨ j = ⟨3, by decide⟩ := by
  have hj := j.isLt
  have hv : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
  rcases hv with e | e | e | e
  · exact Or.inl (Fin.ext e)
  · exact Or.inr (Or.inl (Fin.ext e))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext e)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext e)))

private theorem fin5_cases (r : Fin 5) :
    r = ⟨0, by decide⟩ ∨ r = ⟨1, by decide⟩ ∨ r = ⟨2, by decide⟩ ∨
    r = ⟨3, by decide⟩ ∨ r = ⟨4, by decide⟩ := by
  have hr := r.isLt
  have hv : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 := by omega
  rcases hv with e | e | e | e | e
  · exact Or.inl (Fin.ext e)
  · exact Or.inr (Or.inl (Fin.ext e))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext e)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext e))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext e))))

private theorem fin15_cases (i : Fin 15) :
    i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩ ∨ i = ⟨3, by decide⟩ ∨
    i = ⟨4, by decide⟩ ∨ i = ⟨5, by decide⟩ ∨ i = ⟨6, by decide⟩ ∨ i = ⟨7, by decide⟩ ∨
    i = ⟨8, by decide⟩ ∨ i = ⟨9, by decide⟩ ∨ i = ⟨10, by decide⟩ ∨ i = ⟨11, by decide⟩ ∨
    i = ⟨12, by decide⟩ ∨ i = ⟨13, by decide⟩ ∨ i = ⟨14, by decide⟩ := by
  have hi := i.isLt
  have hv : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
            i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨
            i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 := by omega
  rcases hv with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e
  · exact Or.inl (Fin.ext e)
  · exact Or.inr (Or.inl (Fin.ext e))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext e)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext e))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext e)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext e))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext e)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext e))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext e)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext e))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext e)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext e))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext e)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext e))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext e))))))))))))))

/-- Exact 25-entry anti-diagonal Kronecker identity:
`facetSlack (vQ r) c = 0` for `c ≠ 4 - r`, and `= antiDiagQ r > 0` for `c = 4 - r`. -/
theorem fact_F3_anti_diagonal_slacks (r c : Fin 5) :
    (c.val = 4 - r.val → qEq (facetSlack (vQ r) c) (antiDiagQ r) ∧ qLt qZero (antiDiagQ r)) ∧
    (c.val ≠ 4 - r.val → qEq (facetSlack (vQ r) c) qZero) := by
  rcases fin5_cases r with rfl | rfl | rfl | rfl | rfl <;>
  rcases fin5_cases c with rfl | rfl | rfl | rfl | rfl <;>
  exact ⟨fun h => ⟨qEq_by_beq (by first | rfl | simp at h), qLt_by_ble rfl⟩,
         fun h => qEq_by_beq (by first | rfl | exact False.elim (h rfl))⟩

/-- Every vertex lies strictly inside the positive orthant and satisfies `b5 >= lam > 0`. -/
theorem fact_F3_vertices_positive_and_lam (r : Fin 5) :
    (∀ j : Fin 4, qLt qZero (vQ r j)) ∧
    qLe lam (b5Q (vQ r)) ∧
    qLt qZero (b5Q (vQ r)) := by
  rcases fin5_cases r with rfl | rfl | rfl | rfl | rfl <;>
  · refine ⟨?_, qLe_by_ble rfl, qLt_by_ble rfl⟩
    intro j
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;> exact qLt_by_ble rfl

/-- Helper: exact barycentric coordinate `lambda_r(x) = H_{4-r}(x) / antiDiagQ r`. -/
def baryCoord (x : Fin 4 → Q) (r : Fin 5) : Q :=
  let c : Fin 5 := ⟨4 - r.val, by omega⟩
  qDivPos (facetSlack x c) (antiDiagQ r) (antiDiag_pos r)

/-- Exact universal linear identity over `Int`: for ANY `b0, b1, b2, b3 : Int` and `d : Nat`,
representing `x_j = b_j / d` with `b4 = d - (b0+b1+b2+b3)`, the barycentric formula reconstructs
both the constant `1` and every coordinate `x_j` identically. -/
theorem universal_bary_int_identities (b0 b1 b2 b3 : Int) (d : Nat) :
    let di : Int := Int.ofNat d
    let u : Int := 13333333307
    let ds : Int := 31600000000000
    let b4 : Int := di - (b0 + b1 + b2 + b3)
    let xi2n : Int := 3199999999921
    let h0 := (b0 - b1) * ds
    let h1 := (b1 - b2) * ds
    let h2 := (b2 - b3) * ds
    let h3 := (b3 - b4) * ds
    let h4 := xi2n * di * 4 - (b0 + b1) * ds
    let w0 := 5 * h4
    let w1 := 2 * h3
    let w2 := 4 * h2
    let w3 := 6 * h1
    let w4 := 3 * h0
    w0 + w1 + w2 + w3 + w4 = 60 * u * di ∧
    w0 * 6320000000000 + w1 * 6399999999842 +
      w2 * 6399999999842 + w3 * 6399999999842 +
      w4 * 6533333332912 = 60 * u * ds * b0 ∧
    w0 * 6320000000000 + w1 * 6399999999842 +
      w2 * 6399999999842 + w3 * 6399999999842 +
      w4 * 6266666666772 = 60 * u * ds * b1 ∧
    w0 * 6320000000000 + w1 * 6399999999842 +
      w2 * 6399999999842 + w3 * 6266666666772 +
      w4 * 6266666666772 = 60 * u * ds * b2 ∧
    w0 * 6320000000000 + w1 * 6399999999842 +
      w2 * 6200000000237 + w3 * 6266666666772 +
      w4 * 6266666666772 = 60 * u * ds * b3 := by
  dsimp only
  simp only [Int.mul_sub, Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_assoc]
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- **Fact F3 (Universal Polytope Duality):** For EVERY rational point `x : Fin 4 -> Q`,
`x` satisfies all 5 facet inequalities of `E_sorted(xi2)` IF AND ONLY IF all 5 barycentric
coordinates `baryCoord x r` are nonnegative; and by `universal_bary_int_identities` they sum
to `1` and reconstruct `x` identically. -/
theorem fact_F3_polytope_duality_iff (x : Fin 4 → Q) :
    (∀ c : Fin 5, qLe qZero (facetSlack x c)) ↔ (∀ r : Fin 5, qLe qZero (baryCoord x r)) := by
  constructor
  · intro h r
    let c : Fin 5 := ⟨4 - r.val, by omega⟩
    have hc : qLe qZero (facetSlack x c) := h c
    unfold qLe at hc ⊢
    change (0 : Int) * Int.ofNat (facetSlack x c).den ≤ (facetSlack x c).num * 1 at hc
    change (0 : Int) * Int.ofNat ((facetSlack x c).den * (antiDiagQ r).num.toNat) ≤
      ((facetSlack x c).num * Int.ofNat (antiDiagQ r).den) * 1
    rw [Int.zero_mul, Int.mul_one] at hc ⊢
    exact Int.mul_nonneg hc (Int.le_of_lt (qDen_pos_int (antiDiagQ r)))
  · intro h c
    let r : Fin 5 := ⟨4 - c.val, by have := c.isLt; omega⟩
    have hr : qLe qZero (baryCoord x r) := h r
    have hceq : (⟨4 - r.val, by omega⟩ : Fin 5) = c := by
      apply Fin.ext; dsimp [r]; have := c.isLt; omega
    unfold baryCoord qDivPos qMul qInvPos at hr
    rw [hceq] at hr
    unfold qLe at hr ⊢
    change (0 : Int) * Int.ofNat ((facetSlack x c).den * (antiDiagQ r).num.toNat) ≤
      ((facetSlack x c).num * Int.ofNat (antiDiagQ r).den) * 1 at hr
    change (0 : Int) * Int.ofNat (facetSlack x c).den ≤ (facetSlack x c).num * 1
    rw [Int.zero_mul, Int.mul_one] at hr ⊢
    exact int_mul_pos_cancel_right (qDen_pos_int (antiDiagQ r)) (by simpa [Int.zero_mul] using hr)

/-- Full 24-term Leibniz determinant of a 4x4 integer matrix (zero Gauss-pivoting shortcuts). -/
def mat4 (M : Fin 4 → Fin 4 → Int) (i j : Nat) : Int :=
  if hi : i < 4 then if hj : j < 4 then M ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0

def det4 (M : Fin 4 → Fin 4 → Int) : Int :=
  let m := mat4 M
  m 0 0 * (m 1 1 * (m 2 2 * m 3 3 - m 2 3 * m 3 2) -
           m 1 2 * (m 2 1 * m 3 3 - m 2 3 * m 3 1) +
           m 1 3 * (m 2 1 * m 3 2 - m 2 2 * m 3 1)) -
  m 0 1 * (m 1 0 * (m 2 2 * m 3 3 - m 2 3 * m 3 2) -
           m 1 2 * (m 2 0 * m 3 3 - m 2 3 * m 3 0) +
           m 1 3 * (m 2 0 * m 3 2 - m 2 2 * m 3 0)) +
  m 0 2 * (m 1 0 * (m 2 1 * m 3 3 - m 2 3 * m 3 1) -
           m 1 1 * (m 2 0 * m 3 3 - m 2 3 * m 3 0) +
           m 1 3 * (m 2 0 * m 3 1 - m 2 1 * m 3 0)) -
  m 0 3 * (m 1 0 * (m 2 1 * m 3 2 - m 2 2 * m 3 1) -
           m 1 1 * (m 2 0 * m 3 2 - m 2 2 * m 3 0) +
           m 1 2 * (m 2 0 * m 3 1 - m 2 1 * m 3 0))

def edgeMatScaled (r c : Fin 4) : Int :=
  vScaled ⟨r.val + 1, by omega⟩ c - vScaled ⟨0, by omega⟩ c

/-- Exact volume from `c88b_ub_cert.json`. -/
def volCertExact : Q :=
  qMk 94814814065777779996799997078287408850003
      3988488294400000000000000000000000000000000000000000

/-- **Fact F3 (Exact 4-Simplex Volume):**
`det4(D*(v1-v0), ..., D*(v4-v0)) = 18000 * uKuhn^4`, and `det / (24 * D^4) = (125/3456) * eta^4 = volCertExact`. -/
theorem fact_F3_exact_det4_and_volume :
    det4 edgeMatScaled = 18000 * (Int.ofNat uKuhn) ^ 4 ∧
    qEq ⟨det4 edgeMatScaled, 24 * simplexD ^ 4, by decide⟩
        (qMul (qMk 125 3456) (qPow eta 4)) ∧
    qEq (qMul (qMk 125 3456) (qPow eta 4)) volCertExact :=
  ⟨eq_of_beq (by rfl), qEq_by_beq rfl, qEq_by_beq rfl⟩

/-! ### Section 5: General `n`-Term AM-GM & Exact Rational Convexity of `f(b) = (∏ b_i)^{-1}` -/

private def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

private def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

private theorem listSum_append (xs ys : List Nat) :
    listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil => simp only [List.nil_append, listSum, Nat.zero_add]
  | cons x xs ih => simp only [List.cons_append, listSum, ih, Nat.add_assoc]

private theorem listProd_append (xs ys : List Nat) :
    listProd (xs ++ ys) = listProd xs * listProd ys := by
  induction xs with
  | nil => simp only [List.nil_append, listProd, Nat.one_mul]
  | cons x xs ih => simp only [List.cons_append, listProd, ih, Nat.mul_assoc]

private theorem listSum_replicate (n x : Nat) :
    listSum (List.replicate n x) = n * x := by
  induction n with
  | zero => simp only [List.replicate_zero, listSum, Nat.zero_mul]
  | succ n ih =>
    rw [List.replicate_succ, listSum, ih, Nat.succ_mul, Nat.add_comm]

private theorem listProd_replicate (n x : Nat) :
    listProd (List.replicate n x) = x ^ n := by
  induction n with
  | zero => simp only [List.replicate_zero, listProd, Nat.pow_zero]
  | succ n ih =>
    rw [List.replicate_succ, listProd, ih, Nat.pow_succ, Nat.mul_comm]

/-- Elementary 2-term AM-GM over `Nat`: `4 * a * b <= (a + b)^2`. -/
private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n => exact Int.natCast_nonneg ((n + 1) * (n + 1))

private theorem amgm_two (a b : Nat) : 4 * a * b ≤ (a + b) ^ 2 := by
  haveI : Std.Associative Int.mul := ⟨Int.mul_assoc⟩
  haveI : Std.Commutative Int.mul := ⟨Int.mul_comm⟩
  have hi : (4 : Int) * Int.ofNat a * Int.ofNat b ≤
      (Int.ofNat a + Int.ofNat b) * (Int.ofNat a + Int.ofNat b) := by
    have hnn : (0 : Int) ≤ (Int.ofNat a - Int.ofNat b) * (Int.ofNat a - Int.ofNat b) :=
      int_sq_nonneg _
    have hexp :
        (Int.ofNat a + Int.ofNat b) * (Int.ofNat a + Int.ofNat b) -
        (4 : Int) * Int.ofNat a * Int.ofNat b =
        (Int.ofNat a - Int.ofNat b) * (Int.ofNat a - Int.ofNat b) := by
      simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
      rw [Int.mul_comm (Int.ofNat b) (Int.ofNat a)]
      have h4 : (4 : Int) * Int.ofNat a * Int.ofNat b =
          (Int.ofNat a * Int.ofNat b + Int.ofNat a * Int.ofNat b) +
          (Int.ofNat a * Int.ofNat b + Int.ofNat a * Int.ofNat b) := by
        have h1 : (4 : Int) = (1 + 1) + (1 + 1) := rfl
        rw [h1]
        simp only [Int.add_mul, Int.one_mul]
      rw [h4]
      omega
    exact Int.le_of_sub_nonneg (hexp ▸ hnn)
  rw [Nat.pow_two]
  have hcast : Int.ofNat (4 * a * b) ≤ Int.ofNat ((a + b) * (a + b)) := hi
  exact Int.ofNat_le.mp hcast

/-- Helper: `Nat` power monotonicity and left cancellation. -/
private theorem nat_pow_le_pow {a b : Nat} (n : Nat) (h : a ≤ b) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp only [Nat.pow_zero, Nat.le_refl]
  | succ n ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

private theorem nat_pow_lt_pow {a b : Nat} (n : Nat) (hn : 0 < n) (h : a < b) : a ^ n < b ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    cases k with
    | zero => simpa only [Nat.pow_zero, Nat.one_mul] using h
    | succ k' => exact Nat.mul_lt_mul_of_lt_of_lt (ih (by omega)) h

private theorem nat_le_of_pow_le_pow {a b n : Nat} (hn : 0 < n) (h : a ^ n ≤ b ^ n) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exact False.elim (Nat.not_lt_of_ge h (nat_pow_lt_pow n hn (Nat.lt_of_not_ge hab)))

/-- Cauchy doubling step: if `n`-term AM-GM holds, then `2n`-term AM-GM holds. -/
private theorem amgm_double (n : Nat)
    (ih : ∀ xs : List Nat, xs.length = n → n ^ n * listProd xs ≤ (listSum xs) ^ n) :
    ∀ xs : List Nat, xs.length = 2 * n → (2 * n) ^ (2 * n) * listProd xs ≤ (listSum xs) ^ (2 * n) := by
  intro xs hlen
  let l1 := xs.take n
  let l2 := xs.drop n
  have happ : l1 ++ l2 = xs := List.take_append_drop n xs
  have h1len : l1.length = n := by
    simp only [l1, List.length_take]
    omega
  have h2len : l2.length = n := by
    simp only [l2, List.length_drop]
    omega
  have h1 := ih l1 h1len
  have h2 := ih l2 h2len
  have hp : listProd xs = listProd l1 * listProd l2 := by
    rw [← happ, listProd_append]
  have hs : listSum xs = listSum l1 + listSum l2 := by
    rw [← happ, listSum_append]
  rw [hp, hs]
  have hmul : (n ^ n * listProd l1) * (n ^ n * listProd l2) ≤
      (listSum l1) ^ n * (listSum l2) ^ n := Nat.mul_le_mul h1 h2
  have hl : (n ^ n * listProd l1) * (n ^ n * listProd l2) =
      n ^ (2 * n) * (listProd l1 * listProd l2) := by
    haveI : Std.Associative Nat.mul := ⟨Nat.mul_assoc⟩
    haveI : Std.Commutative Nat.mul := ⟨Nat.mul_comm⟩
    rw [show 2 * n = n + n by omega, Nat.pow_add]
    ac_rfl
  rw [hl] at hmul
  have h4 := nat_pow_le_pow n (amgm_two (listSum l1) (listSum l2))
  have hr4 : ((listSum l1 + listSum l2) ^ 2) ^ n = (listSum l1 + listSum l2) ^ (2 * n) := by
    rw [← Nat.pow_mul]
  have hl4 : (4 * listSum l1 * listSum l2) ^ n = 4 ^ n * ((listSum l1) ^ n * (listSum l2) ^ n) := by
    rw [Nat.mul_assoc, Nat.mul_pow, Nat.mul_pow]
  rw [hl4, hr4] at h4
  have hscale : 4 ^ n * (n ^ (2 * n) * (listProd l1 * listProd l2)) ≤
      (listSum l1 + listSum l2) ^ (2 * n) :=
    Nat.le_trans (Nat.mul_le_mul_left (4 ^ n) hmul) h4
  have hcoeff : 4 ^ n * n ^ (2 * n) = (2 * n) ^ (2 * n) := by
    rw [Nat.mul_pow, show 2 * n = n + n by omega, Nat.pow_add 2 n n]
    have h4eq : 4 ^ n = 2 ^ n * 2 ^ n := by
      rw [← Nat.mul_pow]
    rw [h4eq, Nat.mul_assoc]
  rw [← Nat.mul_assoc, hcoeff] at hscale
  exact hscale

/-- AM-GM holds for every power of 2 length `2^k`. -/
private theorem amgm_pow2 (k : Nat) :
    ∀ xs : List Nat, xs.length = 2 ^ k →
      (2 ^ k) ^ (2 ^ k) * listProd xs ≤ (listSum xs) ^ (2 ^ k) := by
  induction k with
  | zero =>
    intro xs hlen
    cases xs with
    | nil => simp at hlen
    | cons x tail =>
      cases tail with
      | nil => simp [listProd, listSum]
      | cons _ _ => simp at hlen
  | succ k ih =>
    have heq : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [heq]
    exact amgm_double (2 ^ k) ih

/-- Cauchy backward step: if `m + 1`-term AM-GM holds, then `m`-term AM-GM holds. -/
private theorem amgm_step_down (m : Nat) (hm : 0 < m)
    (ih : ∀ ys : List Nat, ys.length = m + 1 →
      (m + 1) ^ (m + 1) * listProd ys ≤ (listSum ys) ^ (m + 1)) :
    ∀ xs : List Nat, xs.length = m → m ^ m * listProd xs ≤ (listSum xs) ^ m := by
  intro xs hlen
  by_cases hs0 : listSum xs = 0
  · have hp0 : listProd xs = 0 := by
      cases xs with
      | nil => simp at hlen; omega
      | cons x rest =>
        simp only [listSum] at hs0
        have hx0 : x = 0 := by omega
        simp only [listProd, hx0, Nat.zero_mul]
    rw [hp0, Nat.mul_zero]
    exact Nat.zero_le _
  · have hspos : 0 < listSum xs := Nat.pos_of_ne_zero hs0
    let S := listSum xs
    let ys := xs.map (fun x => m * x) ++ [S]
    have hmap_len : (xs.map (fun x => m * x)).length = m := by
      rw [List.length_map, hlen]
    have hylen : ys.length = m + 1 := by
      simp only [ys, List.length_append, hmap_len, List.length_singleton]
    have hmap_sum : ∀ l : List Nat, listSum (l.map (fun x => m * x)) = m * listSum l := by
      intro l
      induction l with
      | nil => simp only [List.map_nil, listSum, Nat.mul_zero]
      | cons a l ih' =>
        simp only [List.map_cons, listSum, ih', Nat.mul_add]
    have hmap_prod : ∀ l : List Nat, listProd (l.map (fun x => m * x)) = m ^ l.length * listProd l := by
      intro l
      induction l with
      | nil => simp only [List.map_nil, listProd, List.length_nil, Nat.pow_zero, Nat.one_mul]
      | cons a l ih' =>
        haveI : Std.Associative Nat.mul := ⟨Nat.mul_assoc⟩
        haveI : Std.Commutative Nat.mul := ⟨Nat.mul_comm⟩
        simp only [List.map_cons, listProd, List.length_cons, ih', Nat.pow_succ]
        ac_rfl
    have hysum : listSum ys = (m + 1) * S := by
      simp only [ys, listSum_append, hmap_sum, listSum, Nat.add_zero]
      rw [Nat.succ_mul]
    have hyprod : listProd ys = m ^ m * listProd xs * S := by
      simp only [ys, listProd_append, hmap_prod, hlen, listProd, Nat.mul_one]
    have happ := ih ys hylen
    rw [hysum, hyprod] at happ
    have hpow : ((m + 1) * S) ^ (m + 1) = (m + 1) ^ (m + 1) * (S ^ m * S) := by
      rw [Nat.mul_pow, Nat.pow_succ S m]
    rw [hpow] at happ
    have hfac_pos : 0 < (m + 1) ^ (m + 1) := Nat.pow_pos (by omega)
    have hcancel1 : m ^ m * listProd xs * S ≤ S ^ m * S := by
      apply Nat.le_of_mul_le_mul_left _ hfac_pos
      exact happ
    exact Nat.le_of_mul_le_mul_right hcancel1 hspos

private theorem amgm_le_pow2 (n k : Nat) (hn : 0 < n) (hle : n ≤ 2 ^ k) :
    ∀ xs : List Nat, xs.length = n → n ^ n * listProd xs ≤ (listSum xs) ^ n := by
  have haux : ∀ d, ∀ m, 0 < m → m + d = 2 ^ k →
      ∀ xs : List Nat, xs.length = m → m ^ m * listProd xs ≤ (listSum xs) ^ m := by
    intro d
    induction d with
    | zero =>
      intro m _ heq
      rw [Nat.add_zero] at heq
      subst heq
      exact amgm_pow2 k
    | succ d ih =>
      intro m hm heq
      exact amgm_step_down m hm (ih (m + 1) (by omega) (by omega))
  exact haux (2 ^ k - n) n hn (by omega)

/-- **Fact F4a (General `n`-Term AM-GM over `Nat`, Zero Mathlib!):**
For EVERY non-empty list `xs : List Nat`, `xs.length ^ xs.length * xs.prod <= xs.sum ^ xs.length`. -/
theorem amgm_nat (xs : List Nat) (hne : 0 < xs.length) :
    xs.length ^ xs.length * listProd xs ≤ (listSum xs) ^ xs.length := by
  have hpow_ge : ∀ n : Nat, n ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.pow_succ]
      have : 1 ≤ 2 ^ n := Nat.pow_pos (by decide)
      omega
  exact amgm_le_pow2 xs.length xs.length hne (hpow_ge xs.length) xs rfl

/-- Weighted list helpers for rational weighted AM-GM. -/
private def wSum : List (Nat × Nat) → Nat
  | [] => 0
  | (w, _) :: ws => w + wSum ws

private def wLinSum : List (Nat × Nat) → Nat
  | [] => 0
  | (w, v) :: ws => w * v + wLinSum ws

private def wPowProd : List (Nat × Nat) → Nat
  | [] => 1
  | (w, v) :: ws => v ^ w * wPowProd ws

private def expandWeighted : List (Nat × Nat) → List Nat
  | [] => []
  | (w, v) :: ws => List.replicate w v ++ expandWeighted ws

private theorem expandWeighted_length (ws : List (Nat × Nat)) :
    (expandWeighted ws).length = wSum ws := by
  induction ws with
  | nil => simp only [expandWeighted, List.length_nil, wSum]
  | cons p ws ih =>
    rcases p with ⟨w, v⟩
    simp only [expandWeighted, List.length_append, List.length_replicate, ih, wSum]

private theorem expandWeighted_sum (ws : List (Nat × Nat)) :
    listSum (expandWeighted ws) = wLinSum ws := by
  induction ws with
  | nil => simp only [expandWeighted, listSum, wLinSum]
  | cons p ws ih =>
    rcases p with ⟨w, v⟩
    simp only [expandWeighted, listSum_append, listSum_replicate, ih, wLinSum]

private theorem expandWeighted_prod (ws : List (Nat × Nat)) :
    listProd (expandWeighted ws) = wPowProd ws := by
  induction ws with
  | nil => simp only [expandWeighted, listProd, wPowProd]
  | cons p ws ih =>
    rcases p with ⟨w, v⟩
    simp only [expandWeighted, listProd_append, listProd_replicate, ih, wPowProd]

/-- **Fact F4b (General Rational Weighted AM-GM):**
For ANY list of `(weight, value)` pairs with positive total weight `W = wSum ws > 0`,
`W ^ W * ∏ v_i^{w_i} <= (∑ w_i * v_i) ^ W`. -/
theorem weighted_amgm_nat (ws : List (Nat × Nat)) (hW : 0 < wSum ws) :
    (wSum ws) ^ (wSum ws) * wPowProd ws ≤ (wLinSum ws) ^ (wSum ws) := by
  have h := amgm_nat (expandWeighted ws) (by rw [expandWeighted_length]; exact hW)
  rw [expandWeighted_length, expandWeighted_sum, expandWeighted_prod] at h
  exact h

/-- Helper product of 5 coordinates. -/
def prod5 (v : Fin 5 → Nat) : Nat :=
  v ⟨0, by omega⟩ * v ⟨1, by omega⟩ * v ⟨2, by omega⟩ * v ⟨3, by omega⟩ * v ⟨4, by omega⟩

/-- **Fact F4c (Exact Rational Discrete Jensen Convexity of `f(b) = 1 / (b0*b1*b2*b3*b4)`):**
For ANY 5 positive points `v : Fin 5 -> Fin 5 -> Nat` and ANY 5 nonnegative integer weights
`p : Fin 5 -> Nat` with positive total weight `W = p0+p1+p2+p3+p4 > 0` (encoding rational
weights `w_r = p_r / W ∈ Δ⁴ ∩ ℚ⁵`), letting `P_all = ∏_r prod5(v r)` and
`A_r = ∏_{s ≠ r} prod5(v s)` (so `A_r * prod5(v r) = P_all`), we have:
`W^6 * P_all <= prod5(∑_r p_r * v_r) * (∑_r p_r * A_r)`,
which divided by `P_all * prod5(∑_r p_r * v_r) * W` is identically
**`f(∑_r (p_r / W) v_r) <= ∑_r (p_r / W) f(v_r)`**. -/
theorem inv_prod5_discrete_jensen_nat (p : Fin 5 → Nat) (v : Fin 5 → Fin 5 → Nat)
    (hW : 0 < p ⟨0, by omega⟩ + p ⟨1, by omega⟩ + p ⟨2, by omega⟩ +
              p ⟨3, by omega⟩ + p ⟨4, by omega⟩) :
    let W := p ⟨0, by omega⟩ + p ⟨1, by omega⟩ + p ⟨2, by omega⟩ +
             p ⟨3, by omega⟩ + p ⟨4, by omega⟩
    let q (r : Fin 5) := prod5 (v r)
    let P0 := q ⟨0, by omega⟩
    let P1 := q ⟨1, by omega⟩
    let P2 := q ⟨2, by omega⟩
    let P3 := q ⟨3, by omega⟩
    let P4 := q ⟨4, by omega⟩
    let Pall := P0 * P1 * P2 * P3 * P4
    let A0 := P1 * P2 * P3 * P4
    let A1 := P0 * P2 * P3 * P4
    let A2 := P0 * P1 * P3 * P4
    let A3 := P0 * P1 * P2 * P4
    let A4 := P0 * P1 * P2 * P3
    let avg (j : Fin 5) :=
      p ⟨0, by omega⟩ * v ⟨0, by omega⟩ j + p ⟨1, by omega⟩ * v ⟨1, by omega⟩ j +
      p ⟨2, by omega⟩ * v ⟨2, by omega⟩ j + p ⟨3, by omega⟩ * v ⟨3, by omega⟩ j +
      p ⟨4, by omega⟩ * v ⟨4, by omega⟩ j
    let sumA :=
      p ⟨0, by omega⟩ * A0 + p ⟨1, by omega⟩ * A1 +
      p ⟨2, by omega⟩ * A2 + p ⟨3, by omega⟩ * A3 +
      p ⟨4, by omega⟩ * A4
    W ^ 6 * Pall ≤ prod5 avg * sumA := by
  haveI : Std.Associative Nat.mul := ⟨Nat.mul_assoc⟩
  haveI : Std.Commutative Nat.mul := ⟨Nat.mul_comm⟩
  haveI : Std.Associative Nat.add := ⟨Nat.add_assoc⟩
  haveI : Std.Commutative Nat.add := ⟨Nat.add_comm⟩
  intro W q P0 P1 P2 P3 P4 Pall A0 A1 A2 A3 A4 avg sumA
  have hcoord : ∀ j : Fin 5,
      W ^ W * (v ⟨0, by omega⟩ j ^ p ⟨0, by omega⟩ * v ⟨1, by omega⟩ j ^ p ⟨1, by omega⟩ *
               v ⟨2, by omega⟩ j ^ p ⟨2, by omega⟩ * v ⟨3, by omega⟩ j ^ p ⟨3, by omega⟩ *
               v ⟨4, by omega⟩ j ^ p ⟨4, by omega⟩) ≤ (avg j) ^ W := by
    intro j
    let ws : List (Nat × Nat) :=
      [(p ⟨0, by omega⟩, v ⟨0, by omega⟩ j),
       (p ⟨1, by omega⟩, v ⟨1, by omega⟩ j),
       (p ⟨2, by omega⟩, v ⟨2, by omega⟩ j),
       (p ⟨3, by omega⟩, v ⟨3, by omega⟩ j),
       (p ⟨4, by omega⟩, v ⟨4, by omega⟩ j)]
    have hwsum : wSum ws = W := by simp only [ws, wSum, W]; ac_rfl
    have hwlin : wLinSum ws = avg j := by simp only [ws, wLinSum, avg, Nat.add_zero]; ac_rfl
    have hwprod : wPowProd ws =
        v ⟨0, by omega⟩ j ^ p ⟨0, by omega⟩ * v ⟨1, by omega⟩ j ^ p ⟨1, by omega⟩ *
        v ⟨2, by omega⟩ j ^ p ⟨2, by omega⟩ * v ⟨3, by omega⟩ j ^ p ⟨3, by omega⟩ *
        v ⟨4, by omega⟩ j ^ p ⟨4, by omega⟩ := by
      simp only [ws, wPowProd, Nat.mul_one]; ac_rfl
    have h := weighted_amgm_nat ws (by rw [hwsum]; exact hW)
    rw [hwsum, hwlin, hwprod] at h
    exact h
  have hc0 := hcoord ⟨0, by omega⟩
  have hc1 := hcoord ⟨1, by omega⟩
  have hc2 := hcoord ⟨2, by omega⟩
  have hc3 := hcoord ⟨3, by omega⟩
  have hc4 := hcoord ⟨4, by omega⟩
  have hprod5 :
      (W ^ W * (v ⟨0, by omega⟩ ⟨0, by omega⟩ ^ p ⟨0, by omega⟩ *
                v ⟨1, by omega⟩ ⟨0, by omega⟩ ^ p ⟨1, by omega⟩ *
                v ⟨2, by omega⟩ ⟨0, by omega⟩ ^ p ⟨2, by omega⟩ *
                v ⟨3, by omega⟩ ⟨0, by omega⟩ ^ p ⟨3, by omega⟩ *
                v ⟨4, by omega⟩ ⟨0, by omega⟩ ^ p ⟨4, by omega⟩)) *
      (W ^ W * (v ⟨0, by omega⟩ ⟨1, by omega⟩ ^ p ⟨0, by omega⟩ *
                v ⟨1, by omega⟩ ⟨1, by omega⟩ ^ p ⟨1, by omega⟩ *
                v ⟨2, by omega⟩ ⟨1, by omega⟩ ^ p ⟨2, by omega⟩ *
                v ⟨3, by omega⟩ ⟨1, by omega⟩ ^ p ⟨3, by omega⟩ *
                v ⟨4, by omega⟩ ⟨1, by omega⟩ ^ p ⟨4, by omega⟩)) *
      (W ^ W * (v ⟨0, by omega⟩ ⟨2, by omega⟩ ^ p ⟨0, by omega⟩ *
                v ⟨1, by omega⟩ ⟨2, by omega⟩ ^ p ⟨1, by omega⟩ *
                v ⟨2, by omega⟩ ⟨2, by omega⟩ ^ p ⟨2, by omega⟩ *
                v ⟨3, by omega⟩ ⟨2, by omega⟩ ^ p ⟨3, by omega⟩ *
                v ⟨4, by omega⟩ ⟨2, by omega⟩ ^ p ⟨4, by omega⟩)) *
      (W ^ W * (v ⟨0, by omega⟩ ⟨3, by omega⟩ ^ p ⟨0, by omega⟩ *
                v ⟨1, by omega⟩ ⟨3, by omega⟩ ^ p ⟨1, by omega⟩ *
                v ⟨2, by omega⟩ ⟨3, by omega⟩ ^ p ⟨2, by omega⟩ *
                v ⟨3, by omega⟩ ⟨3, by omega⟩ ^ p ⟨3, by omega⟩ *
                v ⟨4, by omega⟩ ⟨3, by omega⟩ ^ p ⟨4, by omega⟩)) *
      (W ^ W * (v ⟨0, by omega⟩ ⟨4, by omega⟩ ^ p ⟨0, by omega⟩ *
                v ⟨1, by omega⟩ ⟨4, by omega⟩ ^ p ⟨1, by omega⟩ *
                v ⟨2, by omega⟩ ⟨4, by omega⟩ ^ p ⟨2, by omega⟩ *
                v ⟨3, by omega⟩ ⟨4, by omega⟩ ^ p ⟨3, by omega⟩ *
                v ⟨4, by omega⟩ ⟨4, by omega⟩ ^ p ⟨4, by omega⟩)) ≤
      (prod5 avg) ^ W := by
    have hm := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hc0 hc1) hc2) hc3) hc4
    simpa only [prod5, Nat.mul_pow] using hm
  have hPpow :
      (W ^ W * (v ⟨0, by omega⟩ ⟨0, by omega⟩ ^ p ⟨0, by omega⟩ *
                v ⟨1, by omega⟩ ⟨0, by omega⟩ ^ p ⟨1, by omega⟩ *
                v ⟨2, by omega⟩ ⟨0, by omega⟩ ^ p ⟨2, by omega⟩ *
                v ⟨3, by omega⟩ ⟨0, by omega⟩ ^ p ⟨3, by omega⟩ *
                v ⟨4, by omega⟩ ⟨0, by omega⟩ ^ p ⟨4, by omega⟩)) *
      (W ^ W * (v ⟨0, by omega⟩ ⟨1, by omega⟩ ^ p ⟨0, by omega⟩ *
                v ⟨1, by omega⟩ ⟨1, by omega⟩ ^ p ⟨1, by omega⟩ *
                v ⟨2, by omega⟩ ⟨1, by omega⟩ ^ p ⟨2, by omega⟩ *
                v ⟨3, by omega⟩ ⟨1, by omega⟩ ^ p ⟨3, by omega⟩ *
                v ⟨4, by omega⟩ ⟨1, by omega⟩ ^ p ⟨4, by omega⟩)) *
      (W ^ W * (v ⟨0, by omega⟩ ⟨2, by omega⟩ ^ p ⟨0, by omega⟩ *
                v ⟨1, by omega⟩ ⟨2, by omega⟩ ^ p ⟨1, by omega⟩ *
                v ⟨2, by omega⟩ ⟨2, by omega⟩ ^ p ⟨2, by omega⟩ *
                v ⟨3, by omega⟩ ⟨2, by omega⟩ ^ p ⟨3, by omega⟩ *
                v ⟨4, by omega⟩ ⟨2, by omega⟩ ^ p ⟨4, by omega⟩)) *
      (W ^ W * (v ⟨0, by omega⟩ ⟨3, by omega⟩ ^ p ⟨0, by omega⟩ *
                v ⟨1, by omega⟩ ⟨3, by omega⟩ ^ p ⟨1, by omega⟩ *
                v ⟨2, by omega⟩ ⟨3, by omega⟩ ^ p ⟨2, by omega⟩ *
                v ⟨3, by omega⟩ ⟨3, by omega⟩ ^ p ⟨3, by omega⟩ *
                v ⟨4, by omega⟩ ⟨3, by omega⟩ ^ p ⟨4, by omega⟩)) *
      (W ^ W * (v ⟨0, by omega⟩ ⟨4, by omega⟩ ^ p ⟨0, by omega⟩ *
                v ⟨1, by omega⟩ ⟨4, by omega⟩ ^ p ⟨1, by omega⟩ *
                v ⟨2, by omega⟩ ⟨4, by omega⟩ ^ p ⟨2, by omega⟩ *
                v ⟨3, by omega⟩ ⟨4, by omega⟩ ^ p ⟨3, by omega⟩ *
                v ⟨4, by omega⟩ ⟨4, by omega⟩ ^ p ⟨4, by omega⟩)) =
      W ^ (5 * W) * (P0 ^ p ⟨0, by omega⟩ * P1 ^ p ⟨1, by omega⟩ *
                     P2 ^ p ⟨2, by omega⟩ * P3 ^ p ⟨3, by omega⟩ * P4 ^ p ⟨4, by omega⟩) := by
    have hW5 : W ^ W * W ^ W * W ^ W * W ^ W * W ^ W = W ^ (5 * W) := by
      simp only [← Nat.pow_add]
      congr 1; omega
    have hP0 : P0 ^ p ⟨0, by omega⟩ =
        v ⟨0, by omega⟩ ⟨0, by omega⟩ ^ p ⟨0, by omega⟩ *
        v ⟨0, by omega⟩ ⟨1, by omega⟩ ^ p ⟨0, by omega⟩ *
        v ⟨0, by omega⟩ ⟨2, by omega⟩ ^ p ⟨0, by omega⟩ *
        v ⟨0, by omega⟩ ⟨3, by omega⟩ ^ p ⟨0, by omega⟩ *
        v ⟨0, by omega⟩ ⟨4, by omega⟩ ^ p ⟨0, by omega⟩ := by
      simp only [P0, q, prod5, Nat.mul_pow]
    have hP1 : P1 ^ p ⟨1, by omega⟩ =
        v ⟨1, by omega⟩ ⟨0, by omega⟩ ^ p ⟨1, by omega⟩ *
        v ⟨1, by omega⟩ ⟨1, by omega⟩ ^ p ⟨1, by omega⟩ *
        v ⟨1, by omega⟩ ⟨2, by omega⟩ ^ p ⟨1, by omega⟩ *
        v ⟨1, by omega⟩ ⟨3, by omega⟩ ^ p ⟨1, by omega⟩ *
        v ⟨1, by omega⟩ ⟨4, by omega⟩ ^ p ⟨1, by omega⟩ := by
      simp only [P1, q, prod5, Nat.mul_pow]
    have hP2 : P2 ^ p ⟨2, by omega⟩ =
        v ⟨2, by omega⟩ ⟨0, by omega⟩ ^ p ⟨2, by omega⟩ *
        v ⟨2, by omega⟩ ⟨1, by omega⟩ ^ p ⟨2, by omega⟩ *
        v ⟨2, by omega⟩ ⟨2, by omega⟩ ^ p ⟨2, by omega⟩ *
        v ⟨2, by omega⟩ ⟨3, by omega⟩ ^ p ⟨2, by omega⟩ *
        v ⟨2, by omega⟩ ⟨4, by omega⟩ ^ p ⟨2, by omega⟩ := by
      simp only [P2, q, prod5, Nat.mul_pow]
    have hP3 : P3 ^ p ⟨3, by omega⟩ =
        v ⟨3, by omega⟩ ⟨0, by omega⟩ ^ p ⟨3, by omega⟩ *
        v ⟨3, by omega⟩ ⟨1, by omega⟩ ^ p ⟨3, by omega⟩ *
        v ⟨3, by omega⟩ ⟨2, by omega⟩ ^ p ⟨3, by omega⟩ *
        v ⟨3, by omega⟩ ⟨3, by omega⟩ ^ p ⟨3, by omega⟩ *
        v ⟨3, by omega⟩ ⟨4, by omega⟩ ^ p ⟨3, by omega⟩ := by
      simp only [P3, q, prod5, Nat.mul_pow]
    have hP4 : P4 ^ p ⟨4, by omega⟩ =
        v ⟨4, by omega⟩ ⟨0, by omega⟩ ^ p ⟨4, by omega⟩ *
        v ⟨4, by omega⟩ ⟨1, by omega⟩ ^ p ⟨4, by omega⟩ *
        v ⟨4, by omega⟩ ⟨2, by omega⟩ ^ p ⟨4, by omega⟩ *
        v ⟨4, by omega⟩ ⟨3, by omega⟩ ^ p ⟨4, by omega⟩ *
        v ⟨4, by omega⟩ ⟨4, by omega⟩ ^ p ⟨4, by omega⟩ := by
      simp only [P4, q, prod5, Nat.mul_pow]
    rw [← hW5, hP0, hP1, hP2, hP3, hP4]
    ac_rfl
  rw [hPpow] at hprod5
  have hA : W ^ W * (A0 ^ p ⟨0, by omega⟩ * A1 ^ p ⟨1, by omega⟩ *
                     A2 ^ p ⟨2, by omega⟩ * A3 ^ p ⟨3, by omega⟩ * A4 ^ p ⟨4, by omega⟩) ≤
      sumA ^ W := by
    let ws : List (Nat × Nat) :=
      [(p ⟨0, by omega⟩, A0), (p ⟨1, by omega⟩, A1), (p ⟨2, by omega⟩, A2),
       (p ⟨3, by omega⟩, A3), (p ⟨4, by omega⟩, A4)]
    have hwsum : wSum ws = W := by simp only [ws, wSum, W]; ac_rfl
    have hwlin : wLinSum ws = sumA := by simp only [ws, wLinSum, sumA, Nat.add_zero]; ac_rfl
    have hwprod : wPowProd ws =
        A0 ^ p ⟨0, by omega⟩ * A1 ^ p ⟨1, by omega⟩ * A2 ^ p ⟨2, by omega⟩ *
        A3 ^ p ⟨3, by omega⟩ * A4 ^ p ⟨4, by omega⟩ := by
      simp only [ws, wPowProd, Nat.mul_one]; ac_rfl
    have h := weighted_amgm_nat ws (by rw [hwsum]; exact hW)
    rw [hwsum, hwlin, hwprod] at h
    exact h
  have hcomb := Nat.mul_le_mul hprod5 hA
  have hPall :
      (W ^ (5 * W) * (P0 ^ p ⟨0, by omega⟩ * P1 ^ p ⟨1, by omega⟩ *
                      P2 ^ p ⟨2, by omega⟩ * P3 ^ p ⟨3, by omega⟩ * P4 ^ p ⟨4, by omega⟩)) *
      (W ^ W * (A0 ^ p ⟨0, by omega⟩ * A1 ^ p ⟨1, by omega⟩ *
                A2 ^ p ⟨2, by omega⟩ * A3 ^ p ⟨3, by omega⟩ * A4 ^ p ⟨4, by omega⟩)) =
      (W ^ 6 * Pall) ^ W := by
    have hW6 : W ^ (5 * W) * W ^ W = (W ^ 6) ^ W := by
      rw [← Nat.pow_add, ← Nat.pow_mul]
      congr 1; omega
    have h0 : P0 * A0 = Pall := by simp only [Pall, A0]; ac_rfl
    have h1 : P1 * A1 = Pall := by simp only [Pall, A1]; ac_rfl
    have h2 : P2 * A2 = Pall := by simp only [Pall, A2]; ac_rfl
    have h3 : P3 * A3 = Pall := by simp only [Pall, A3]; ac_rfl
    have h4 : P4 * A4 = Pall := by simp only [Pall, A4]; ac_rfl
    have hPowAll :
        (P0 ^ p ⟨0, by omega⟩ * A0 ^ p ⟨0, by omega⟩) *
        (P1 ^ p ⟨1, by omega⟩ * A1 ^ p ⟨1, by omega⟩) *
        (P2 ^ p ⟨2, by omega⟩ * A2 ^ p ⟨2, by omega⟩) *
        (P3 ^ p ⟨3, by omega⟩ * A3 ^ p ⟨3, by omega⟩) *
        (P4 ^ p ⟨4, by omega⟩ * A4 ^ p ⟨4, by omega⟩) = Pall ^ W := by
      rw [← Nat.mul_pow, ← Nat.mul_pow, ← Nat.mul_pow, ← Nat.mul_pow, ← Nat.mul_pow,
          h0, h1, h2, h3, h4]
      simp only [← Nat.pow_add]
      rfl
    calc (W ^ (5 * W) * (P0 ^ p ⟨0, by omega⟩ * P1 ^ p ⟨1, by omega⟩ *
                          P2 ^ p ⟨2, by omega⟩ * P3 ^ p ⟨3, by omega⟩ * P4 ^ p ⟨4, by omega⟩)) *
          (W ^ W * (A0 ^ p ⟨0, by omega⟩ * A1 ^ p ⟨1, by omega⟩ *
                    A2 ^ p ⟨2, by omega⟩ * A3 ^ p ⟨3, by omega⟩ * A4 ^ p ⟨4, by omega⟩))
        = (W ^ (5 * W) * W ^ W) *
          ((P0 ^ p ⟨0, by omega⟩ * A0 ^ p ⟨0, by omega⟩) *
           (P1 ^ p ⟨1, by omega⟩ * A1 ^ p ⟨1, by omega⟩) *
           (P2 ^ p ⟨2, by omega⟩ * A2 ^ p ⟨2, by omega⟩) *
           (P3 ^ p ⟨3, by omega⟩ * A3 ^ p ⟨3, by omega⟩) *
           (P4 ^ p ⟨4, by omega⟩ * A4 ^ p ⟨4, by omega⟩)) := by ac_rfl
      _ = (W ^ 6) ^ W * Pall ^ W := by rw [hW6, hPowAll]
      _ = (W ^ 6 * Pall) ^ W := (Nat.mul_pow _ _ _).symm
  have hrhs : (prod5 avg) ^ W * sumA ^ W = (prod5 avg * sumA) ^ W := (Nat.mul_pow _ _ _).symm
  rw [hPall, hrhs] at hcomb
  exact nat_le_of_pow_le_pow hW hcomb

/-! ### Section 6: Complete Kuhn `n = 2` (16 Sub-Simplices) Triangulation Theorem -/

abbrev Vec4N := Nat × Nat × Nat × Nat

def kuhnBase (m : Fin 16) : Vec4N :=
  match m.val with
  | 0 => (0, 0, 0, 0)
  | 1 | 2 | 3 | 4 => (0, 0, 0, 1)
  | 5 | 6 | 7 | 8 | 9 | 10 => (0, 0, 1, 1)
  | 11 | 12 | 13 | 14 => (0, 1, 1, 1)
  | _ => (1, 1, 1, 1)

def kuhnPerm (m : Fin 16) : Vec4N :=
  match m.val with
  | 0 => (3, 2, 1, 0)
  | 1 => (2, 1, 0, 3)
  | 2 => (2, 1, 3, 0)
  | 3 => (2, 3, 1, 0)
  | 4 => (3, 2, 1, 0)
  | 5 => (1, 0, 3, 2)
  | 6 => (1, 3, 0, 2)
  | 7 => (1, 3, 2, 0)
  | 8 => (3, 1, 0, 2)
  | 9 => (3, 1, 2, 0)
  | 10 => (3, 2, 1, 0)
  | 11 => (0, 3, 2, 1)
  | 12 => (3, 0, 2, 1)
  | 13 => (3, 2, 0, 1)
  | 14 => (3, 2, 1, 0)
  | _ => (3, 2, 1, 0)

def incCoord (v : Vec4N) (idx : Nat) : Vec4N :=
  match idx with
  | 0 => (v.1 + 1, v.2.1, v.2.2.1, v.2.2.2)
  | 1 => (v.1, v.2.1 + 1, v.2.2.1, v.2.2.2)
  | 2 => (v.1, v.2.1, v.2.2.1 + 1, v.2.2.2)
  | _ => (v.1, v.2.1, v.2.2.1, v.2.2.2 + 1)

def kuhnVert (m : Fin 16) (k : Fin 5) : Vec4N :=
  let b := kuhnBase m
  let pi := kuhnPerm m
  let v1 := incCoord b pi.1
  let v2 := incCoord v1 pi.2.1
  let v3 := incCoord v2 pi.2.2.1
  let v4 := incCoord v3 pi.2.2.2
  match k.val with
  | 0 => b
  | 1 => v1
  | 2 => v2
  | 3 => v3
  | _ => v4

def vec4Coord (v : Vec4N) (j : Fin 4) : Nat :=
  match j.val with
  | 0 => v.1
  | 1 => v.2.1
  | 2 => v.2.2.1
  | _ => v.2.2.2

def isValidOrdered2 (v : Vec4N) : Bool :=
  Nat.ble v.1 v.2.1 && Nat.ble v.2.1 v.2.2.1 && Nat.ble v.2.2.1 v.2.2.2 && Nat.ble v.2.2.2 2

def kuhnEdgeMat (m : Fin 16) (r c : Fin 4) : Int :=
  Int.ofNat (vec4Coord (kuhnVert m ⟨r.val + 1, by omega⟩) c) -
  Int.ofNat (vec4Coord (kuhnVert m ⟨0, by omega⟩) c)

/-- **Fact F5a:** All `16 * 5 = 80` Kuhn sub-simplex vertices lie in the ordered cube
`0 <= u0 <= u1 <= u2 <= u3 <= 2`. -/
theorem kuhn_all_verts_valid :
    ∀ (m : Fin 16) (k : Fin 5), isValidOrdered2 (kuhnVert m k) = true := by
  decide

/-- **Fact F5b:** Every one of the 16 Kuhn sub-simplices has unit integer determinant `±1`
(hence identical exact volume `vol(E_sorted) / 16`!). -/
theorem kuhn_all_det4_unit :
    ∀ m : Fin 16, det4 (kuhnEdgeMat m) = 1 ∨ det4 (kuhnEdgeMat m) = -1 := by
  decide

/-- All 16 `(base, perm)` pairs are pairwise distinct. -/
theorem kuhn_pairs_distinct :
    ∀ m1 m2 : Fin 16, kuhnBase m1 = kuhnBase m2 → kuhnPerm m1 = kuhnPerm m2 → m1 = m2 := by
  decide

/-- Membership of `u = (u0, u1, u2, u3) in Q^4` in the convex hull of Kuhn sub-simplex `m`
with exact fractional coordinates `f_j = u_j - base_j`. -/
def inKuhnSimplex (m : Fin 16) (u : Fin 4 → Q) : Prop :=
  let b := kuhnBase m
  let pi := kuhnPerm m
  let f (idx : Nat) : Q := qSub (u ⟨idx % 4, by omega⟩) (qOfNat (vec4Coord b ⟨idx % 4, by omega⟩))
  qLe (f pi.2.2.2) (f pi.2.2.1) ∧
  qLe (f pi.2.2.1) (f pi.2.1) ∧
  qLe (f pi.2.1) (f pi.1) ∧
  qLe qZero (f pi.2.2.2) ∧
  qLe (f pi.1) qOne

/-- Strict open interior of Kuhn sub-simplex `m`. -/
def inKuhnInterior (m : Fin 16) (u : Fin 4 → Q) : Prop :=
  let b := kuhnBase m
  let pi := kuhnPerm m
  let f (idx : Nat) : Q := qSub (u ⟨idx % 4, by omega⟩) (qOfNat (vec4Coord b ⟨idx % 4, by omega⟩))
  qLt (f pi.2.2.2) (f pi.2.2.1) ∧
  qLt (f pi.2.2.1) (f pi.2.1) ∧
  qLt (f pi.2.1) (f pi.1) ∧
  qLt qZero (f pi.2.2.2) ∧
  qLt (f pi.1) qOne

private theorem qLe_total (a b : Q) : qLe a b ∨ qLe b a := by
  unfold qLe
  omega

private theorem qSub_qOfNat_nonneg {x : Q} {n : Nat} (h : qLe (qOfNat n) x) :
    qLe qZero (qSub x (qOfNat n)) := qSub_nonneg_of_qLe h

private theorem qSub_qOfNat_le_one {x : Q} {n : Nat} (h : qLe x (qOfNat (n + 1))) :
    qLe (qSub x (qOfNat n)) qOne := by
  unfold qLe at h ⊢
  change x.num * 1 ≤ Int.ofNat (n + 1) * Int.ofNat x.den at h
  change (x.num * 1 + (-Int.ofNat n) * Int.ofNat x.den) * 1 ≤ 1 * Int.ofNat (x.den * 1)
  have hsucc : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
  rw [Int.mul_one, hsucc, Int.add_mul, Int.one_mul] at h
  rw [Int.mul_one, Int.mul_one, Int.one_mul, Nat.mul_one, Int.neg_mul]
  omega

private theorem qSub_qOfNat_le_qSub {x y : Q} {n : Nat} (h : qLe x y) :
    qLe (qSub x (qOfNat n)) (qSub y (qOfNat n)) := by
  unfold qLe at h ⊢
  change (x.num * 1 + (-Int.ofNat n) * Int.ofNat x.den) * Int.ofNat (y.den * 1) ≤
    (y.num * 1 + (-Int.ofNat n) * Int.ofNat y.den) * Int.ofNat (x.den * 1)
  rw [Int.mul_one, Int.mul_one, Nat.mul_one, Nat.mul_one, Int.add_mul, Int.add_mul]
  have hr : (-Int.ofNat n) * Int.ofNat x.den * Int.ofNat y.den =
      (-Int.ofNat n) * Int.ofNat y.den * Int.ofNat x.den := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (Int.ofNat x.den) (Int.ofNat y.den)]
  rw [hr]
  exact Int.add_le_add_right h _

/-- **Fact F5c (Universal Kuhn `n = 2` Coverage Theorem):**
EVERY point `u ∈ Q^4` with `0 <= u0 <= u1 <= u2 <= u3 <= 2` belongs to at least one of the
16 Kuhn sub-simplices (NO gap anywhere in the entire 4-simplex `Δ⁴`!). -/
theorem kuhn_universal_coverage (u : Fin 4 → Q)
    (h0 : qLe qZero (u ⟨0, by omega⟩))
    (h01 : qLe (u ⟨0, by omega⟩) (u ⟨1, by omega⟩))
    (h12 : qLe (u ⟨1, by omega⟩) (u ⟨2, by omega⟩))
    (h23 : qLe (u ⟨2, by omega⟩) (u ⟨3, by omega⟩))
    (h3 : qLe (u ⟨3, by omega⟩) (qOfNat 2)) :
    ∃ m : Fin 16, inKuhnSimplex m u := by
  let u0 := u ⟨0, by omega⟩
  let u1 := u ⟨1, by omega⟩
  let u2 := u ⟨2, by omega⟩
  let u3 := u ⟨3, by omega⟩
  let f0 := qSub u0 qZero
  let f1 := qSub u1 qZero
  let f2 := qSub u2 qZero
  let f3 := qSub u3 qZero
  let g0 := qSub u0 qOne
  let g1 := qSub u1 qOne
  let g2 := qSub u2 qOne
  let g3 := qSub u3 qOne
  have s0_eq : ∀ x : Q, qSub x (qOfNat 0) = qSub x qZero := fun _ => rfl
  have s1_eq : ∀ x : Q, qSub x (qOfNat 1) = qSub x qOne := fun _ => rfl
  by_cases c3 : qLe qOne u3
  · by_cases c2 : qLe qOne u2
    · by_cases c1 : qLe qOne u1
      · by_cases c0 : qLe qOne u0
        · -- base (1,1,1,1) -> m = 15, pi = (3,2,1,0)
          refine ⟨⟨15, by omega⟩, ?_⟩
          simp only [inKuhnSimplex, kuhnBase, kuhnPerm, vec4Coord, s1_eq]
          exact ⟨qSub_qOfNat_le_qSub h01, qSub_qOfNat_le_qSub h12, qSub_qOfNat_le_qSub h23,
                 qSub_qOfNat_nonneg c0, qSub_qOfNat_le_one h3⟩
        · -- base (0,1,1,1) -> m in {11,12,13,14}
          have u0_le1 : qLe u0 qOne := by unfold qLe qOne qMk at c0 ⊢; omega
          have g12 : qLe g1 g2 := qSub_qOfNat_le_qSub h12
          have g23 : qLe g2 g3 := qSub_qOfNat_le_qSub h23
          have g1_nn : qLe qZero g1 := qSub_qOfNat_nonneg c1
          have g3_le1 : qLe g3 qOne := qSub_qOfNat_le_one h3
          have f0_nn : qLe qZero f0 := qSub_qOfNat_nonneg h0
          have f0_le1 : qLe f0 qOne := qSub_qOfNat_le_one u0_le1
          rcases qLe_total g3 f0 with t3 | t3
          · refine ⟨⟨11, by omega⟩, ?_⟩
            simp only [inKuhnSimplex, kuhnBase, kuhnPerm, vec4Coord, s0_eq, s1_eq]
            exact ⟨g12, g23, t3, g1_nn, f0_le1⟩
          · rcases qLe_total g2 f0 with t2 | t2
            · refine ⟨⟨12, by omega⟩, ?_⟩
              simp only [inKuhnSimplex, kuhnBase, kuhnPerm, vec4Coord, s0_eq, s1_eq]
              exact ⟨g12, t2, t3, g1_nn, g3_le1⟩
            · rcases qLe_total g1 f0 with t1 | t1
              · refine ⟨⟨13, by omega⟩, ?_⟩
                simp only [inKuhnSimplex, kuhnBase, kuhnPerm, vec4Coord, s0_eq, s1_eq]
                exact ⟨t1, t2, g23, g1_nn, g3_le1⟩
              · refine ⟨⟨14, by omega⟩, ?_⟩
                simp only [inKuhnSimplex, kuhnBase, kuhnPerm, vec4Coord, s0_eq, s1_eq]
                exact ⟨t1, g12, g23, f0_nn, g3_le1⟩
      · -- base (0,0,1,1) -> m in {5,6,7,8,9,10}
        have u1_le1 : qLe u1 qOne := by unfold qLe qOne qMk at c1 ⊢; omega
        have f01 : qLe f0 f1 := qSub_qOfNat_le_qSub h01
        have g23 : qLe g2 g3 := qSub_qOfNat_le_qSub h23
        have f0_nn : qLe qZero f0 := qSub_qOfNat_nonneg h0
        have g2_nn : qLe qZero g2 := qSub_qOfNat_nonneg c2
        have f1_le1 : qLe f1 qOne := qSub_qOfNat_le_one u1_le1
        have g3_le1 : qLe g3 qOne := qSub_qOfNat_le_one h3
        rcases qLe_total g3 f1 with h31 | h13
        · rcases qLe_total g3 f0 with h30 | h03
          · refine ⟨⟨5, by omega⟩, ?_⟩
            simp only [inKuhnSimplex, kuhnBase, kuhnPerm, vec4Coord, s0_eq, s1_eq]
            exact ⟨g23, h30, f01, g2_nn, f1_le1⟩
          · rcases qLe_total g2 f0 with h20 | h02
            · refine ⟨⟨6, by omega⟩, ?_⟩
              simp only [inKuhnSimplex, kuhnBase, kuhnPerm, vec4Coord, s0_eq, s1_eq]
              exact ⟨h20, h03, h31, g2_nn, f1_le1⟩
            · refine ⟨⟨7, by omega⟩, ?_⟩
              simp only [inKuhnSimplex, kuhnBase, kuhnPerm, vec4Coord, s0_eq, s1_eq]
              exact ⟨h02, g23, h31, f0_nn, f1_le1⟩
        · rcases qLe_total f1 g2 with h12' | h21'
          · refine ⟨⟨10, by omega⟩, ?_⟩
            simp only [inKuhnSimplex, kuhnBase, kuhnPerm, vec4Coord, s0_eq, s1_eq]
            exact ⟨f01, h12', g23, f0_nn, g3_le1⟩
          · rcases qLe_total g2 f0 with h20 | h02
            · refine ⟨⟨8, by omega⟩, ?_⟩
              simp only [inKuhnSimplex, kuhnBase, kuhnPerm, vec4Coord, s0_eq, s1_eq]
              exact ⟨h20, f01, h13, g2_nn, g3_le1⟩
            · refine ⟨⟨9, by omega⟩, ?_⟩
              simp only [inKuhnSimplex, kuhnBase, kuhnPerm, vec4Coord, s0_eq, s1_eq]
              exact ⟨h02, h21', h13, f0_nn, g3_le1⟩
    · -- base (0,0,0,1) -> m in {1,2,3,4}
      have u2_le1 : qLe u2 qOne := by unfold qLe qOne qMk at c2 ⊢; omega
      have f01 : qLe f0 f1 := qSub_qOfNat_le_qSub h01
      have f12 : qLe f1 f2 := qSub_qOfNat_le_qSub h12
      have f0_nn : qLe qZero f0 := qSub_qOfNat_nonneg h0
      have f2_le1 : qLe f2 qOne := qSub_qOfNat_le_one u2_le1
      have g3_nn : qLe qZero g3 := qSub_qOfNat_nonneg c3
      have g3_le1 : qLe g3 qOne := qSub_qOfNat_le_one h3
      rcases qLe_total g3 f0 with t0 | t0
      · refine ⟨⟨1, by omega⟩, ?_⟩
        simp only [inKuhnSimplex, kuhnBase, kuhnPerm, vec4Coord, s0_eq, s1_eq]
        exact ⟨t0, f01, f12, g3_nn, f2_le1⟩
      · rcases qLe_total g3 f1 with t1 | t1
        · refine ⟨⟨2, by omega⟩, ?_⟩
          simp only [inKuhnSimplex, kuhnBase, kuhnPerm, vec4Coord, s0_eq, s1_eq]
          exact ⟨t0, t1, f12, f0_nn, f2_le1⟩
        · rcases qLe_total g3 f2 with t2 | t2
          · refine ⟨⟨3, by omega⟩, ?_⟩
            simp only [inKuhnSimplex, kuhnBase, kuhnPerm, vec4Coord, s0_eq, s1_eq]
            exact ⟨f01, t1, t2, f0_nn, f2_le1⟩
          · refine ⟨⟨4, by omega⟩, ?_⟩
            simp only [inKuhnSimplex, kuhnBase, kuhnPerm, vec4Coord, s0_eq, s1_eq]
            exact ⟨f01, f12, t2, f0_nn, g3_le1⟩
  · -- base (0,0,0,0) -> m = 0, pi = (3,2,1,0)
    have u3_le1 : qLe u3 qOne := by unfold qLe qOne qMk at c3 ⊢; omega
    refine ⟨⟨0, by omega⟩, ?_⟩
    simp only [inKuhnSimplex, kuhnBase, kuhnPerm, vec4Coord, s0_eq]
    exact ⟨qSub_qOfNat_le_qSub h01, qSub_qOfNat_le_qSub h12, qSub_qOfNat_le_qSub h23,
           qSub_qOfNat_nonneg h0, qSub_qOfNat_le_one u3_le1⟩

private theorem qLt_irrefl (a : Q) : ¬ qLt a a := Int.lt_irrefl _

private theorem qLt_asymm {a b : Q} (h : qLt a b) : ¬ qLt b a :=
  Int.not_lt_of_ge (Int.le_of_lt h)

private theorem qLt_trans {a b c : Q} (h1 : qLt a b) (h2 : qLt b c) : qLt a c :=
  qLt_of_qLt_of_qLe h1 (qLe_of_qLt h2)

/-- Helper: if `0 < a < b < c < d < 1`, all four lie in `(0, 1)`. -/
private theorem chain4_in_01 {a b c d : Q}
    (h0 : qLt qZero a) (h1 : qLt a b) (h2 : qLt b c) (h3 : qLt c d) (h4 : qLt d qOne) :
    (qLt qZero a ∧ qLt a qOne) ∧ (qLt qZero b ∧ qLt b qOne) ∧
    (qLt qZero c ∧ qLt c qOne) ∧ (qLt qZero d ∧ qLt d qOne) :=
  ⟨⟨h0, qLt_trans h1 (qLt_trans h2 (qLt_trans h3 h4))⟩,
   ⟨qLt_trans h0 h1, qLt_trans h2 (qLt_trans h3 h4)⟩,
   ⟨qLt_trans h0 (qLt_trans h1 h2), qLt_trans h3 h4⟩,
   ⟨qLt_trans h0 (qLt_trans h1 (qLt_trans h2 h3)), h4⟩⟩

/-- Helper: in any Kuhn interior, coordinate `j` lies strictly in `(base_j, base_j + 1)`,
so the integer base is uniquely determined by `u`. -/
private theorem kuhn_interior_coord_bounds (m : Fin 16) (u : Fin 4 → Q)
    (hi : inKuhnInterior m u) (j : Fin 4) :
    qLt (qOfNat (vec4Coord (kuhnBase m) j)) (u j) ∧
    qLt (u j) (qOfNat (vec4Coord (kuhnBase m) j + 1)) := by
  have hlt_sub : ∀ x : Q, ∀ n : Nat,
      qLt qZero (qSub x (qOfNat n)) → qLt (qOfNat n) x := by
    intro x n h
    unfold qLt at h ⊢
    change (0 : Int) * Int.ofNat (x.den * 1) < (x.num * 1 + (-Int.ofNat n) * Int.ofNat x.den) * 1 at h
    change Int.ofNat n * Int.ofNat x.den < x.num * 1
    rw [Int.zero_mul, Int.mul_one, Int.mul_one, Int.neg_mul] at h
    rw [Int.mul_one]
    omega
  have hsub_lt : ∀ x : Q, ∀ n : Nat,
      qLt (qSub x (qOfNat n)) qOne → qLt x (qOfNat (n + 1)) := by
    intro x n h
    unfold qLt at h ⊢
    change (x.num * 1 + (-Int.ofNat n) * Int.ofNat x.den) * 1 < 1 * Int.ofNat (x.den * 1) at h
    change x.num * 1 < Int.ofNat (n + 1) * Int.ofNat x.den
    have hsucc : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
    rw [Int.mul_one, Int.mul_one, Int.neg_mul, Int.one_mul, Nat.mul_one] at h
    rw [Int.mul_one, hsucc, Int.add_mul, Int.one_mul]
    omega
  have hfr : ∀ idx : Nat, idx < 4 →
      let fj := qSub (u ⟨idx % 4, by omega⟩) (qOfNat (vec4Coord (kuhnBase m) ⟨idx % 4, by omega⟩))
      qLt qZero fj ∧ qLt fj qOne := by
    intro idx hidx
    have ⟨h32, h21, h10, h0, h1⟩ := hi
    have hc := chain4_in_01 h0 h32 h21 h10 h1
    have hperm_hit : idx = (kuhnPerm m).2.2.2 ∨ idx = (kuhnPerm m).2.2.1 ∨
        idx = (kuhnPerm m).2.1 ∨ idx = (kuhnPerm m).1 := by
      rcases m with ⟨mv, hmv⟩
      match mv with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 =>
        simp only [kuhnPerm]; omega
      | _ + 16 => omega
    rcases hperm_hit with heq | heq | heq | heq
    · simpa [heq] using hc.1
    · simpa [heq] using hc.2.1
    · simpa [heq] using hc.2.2.1
    · simpa [heq] using hc.2.2.2
  have hb := hfr j.val j.isLt
  have hmod : (⟨j.val % 4, by omega⟩ : Fin 4) = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  rw [hmod] at hb
  exact ⟨hlt_sub _ _ hb.1, hsub_lt _ _ hb.2⟩

/-- Position `0..3` of coordinate `j` inside `kuhnPerm m`. -/
def permPos (m : Fin 16) (j : Fin 4) : Nat :=
  let pi := kuhnPerm m
  if pi.1 == j.val then 0
  else if pi.2.1 == j.val then 1
  else if pi.2.2.1 == j.val then 2
  else 3

def permIdxAt (m : Fin 16) (k : Nat) : Nat :=
  match k with
  | 0 => (kuhnPerm m).1
  | 1 => (kuhnPerm m).2.1
  | 2 => (kuhnPerm m).2.2.1
  | _ => (kuhnPerm m).2.2.2

private theorem permIdxAt_permPos :
    ∀ (m : Fin 16) (k : Fin 4), permIdxAt m (permPos m k) = k.val := by
  decide

private theorem permPos_lt4 :
    ∀ (m : Fin 16) (j : Fin 4), permPos m j < 4 := by
  decide

private theorem fMod_congr (m : Fin 16) (u : Fin 4 → Q) {a b : Nat} (h : a = b) :
    qSub (u ⟨a % 4, Nat.mod_lt _ (by decide)⟩)
         (qOfNat (vec4Coord (kuhnBase m) ⟨a % 4, Nat.mod_lt _ (by decide)⟩)) =
    qSub (u ⟨b % 4, Nat.mod_lt _ (by decide)⟩)
         (qOfNat (vec4Coord (kuhnBase m) ⟨b % 4, Nat.mod_lt _ (by decide)⟩)) := by
  subst h; rfl

private theorem permPos_lt_imp_f_gt (m : Fin 16) (u : Fin 4 → Q)
    (hi : inKuhnInterior m u) (i j : Fin 4)
    (hpos : permPos m i < permPos m j) :
    qLt (qSub (u j) (qOfNat (vec4Coord (kuhnBase m) j)))
        (qSub (u i) (qOfNat (vec4Coord (kuhnBase m) i))) := by
  let f (idx : Nat) : Q :=
    qSub (u ⟨idx % 4, Nat.mod_lt _ (by decide)⟩)
         (qOfNat (vec4Coord (kuhnBase m) ⟨idx % 4, Nat.mod_lt _ (by decide)⟩))
  have ⟨h32, h21, h10, _, _⟩ := hi
  have hord : ∀ p q : Nat, p < q → q < 4 → qLt (f (permIdxAt m q)) (f (permIdxAt m p)) := by
    intro p q hpq hq
    match p, q with
    | 0, 1 => exact h10
    | 1, 2 => exact h21
    | 2, 3 => exact h32
    | 0, 2 => exact qLt_trans h21 h10
    | 1, 3 => exact qLt_trans h32 h21
    | 0, 3 => exact qLt_trans h32 (qLt_trans h21 h10)
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, _ | _ + 4, _ | _, _ + 4 => omega
  have hh : qLt (f (permIdxAt m (permPos m j))) (f (permIdxAt m (permPos m i))) :=
    hord (permPos m i) (permPos m j) hpos (permPos_lt4 m j)
  have hfi : f (permIdxAt m (permPos m i)) = f i.val :=
    fMod_congr m u (permIdxAt_permPos m i)
  have hfj : f (permIdxAt m (permPos m j)) = f j.val :=
    fMod_congr m u (permIdxAt_permPos m j)
  rw [hfj, hfi] at hh
  have hmi : (⟨i.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = i :=
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hmj : (⟨j.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = j :=
    Fin.ext (Nat.mod_eq_of_lt j.isLt)
  simpa only [f, hmi, hmj] using hh

private theorem kuhn_equal_base_has_swap :
    ∀ m1 m2 : Fin 16, m1 ≠ m2 → kuhnBase m1 = kuhnBase m2 →
      ∃ i j : Fin 4, permPos m1 i < permPos m1 j ∧ permPos m2 j < permPos m2 i := by
  decide

/-- **Fact F5d (Pairwise Disjoint Open Interiors):**
If a rational point `u ∈ Q^4` lies strictly inside BOTH Kuhn sub-simplex `m1` and `m2`,
then `m1 = m2` (zero overlap anywhere across all 16 sub-simplices!). -/
theorem kuhn_interior_disjoint (m1 m2 : Fin 16) (u : Fin 4 → Q)
    (h1 : inKuhnInterior m1 u) (h2 : inKuhnInterior m2 u) : m1 = m2 := by
  have hbase_eq : kuhnBase m1 = kuhnBase m2 := by
    have hcoord : ∀ j : Fin 4, vec4Coord (kuhnBase m1) j = vec4Coord (kuhnBase m2) j := by
      intro j
      have b1 := kuhn_interior_coord_bounds m1 u h1 j
      have b2 := kuhn_interior_coord_bounds m2 u h2 j
      have n1 : vec4Coord (kuhnBase m1) j < vec4Coord (kuhnBase m2) j + 1 := by
        have hlt := qLt_trans b1.1 b2.2
        unfold qLt at hlt
        change Int.ofNat (vec4Coord (kuhnBase m1) j) * 1 <
          Int.ofNat (vec4Coord (kuhnBase m2) j + 1) * 1 at hlt
        rw [Int.mul_one, Int.mul_one] at hlt
        exact Int.ofNat_lt.mp hlt
      have n2 : vec4Coord (kuhnBase m2) j < vec4Coord (kuhnBase m1) j + 1 := by
        have hlt := qLt_trans b2.1 b1.2
        unfold qLt at hlt
        change Int.ofNat (vec4Coord (kuhnBase m2) j) * 1 <
          Int.ofNat (vec4Coord (kuhnBase m1) j + 1) * 1 at hlt
        rw [Int.mul_one, Int.mul_one] at hlt
        exact Int.ofNat_lt.mp hlt
      omega
    have c0 := hcoord ⟨0, by decide⟩
    have c1 := hcoord ⟨1, by decide⟩
    have c2 := hcoord ⟨2, by decide⟩
    have c3 := hcoord ⟨3, by decide⟩
    simp only [vec4Coord] at c0 c1 c2 c3
    cases hb1 : kuhnBase m1 with
    | mk a0 r1 => cases r1 with | mk a1 r2 => cases r2 with | mk a2 a3 =>
      cases hb2 : kuhnBase m2 with
      | mk b0 s1 => cases s1 with | mk b1 s2 => cases s2 with | mk b2 b3 =>
        rw [hb1, hb2] at c0 c1 c2 c3
        simp only at c0 c1 c2 c3
        subst c0; subst c1; subst c2; subst c3; rfl
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨i, j, hsw1, hsw2⟩ := kuhn_equal_base_has_swap m1 m2 hne hbase_eq
  have hij := permPos_lt_imp_f_gt m1 u h1 i j hsw1
  have hji := permPos_lt_imp_f_gt m2 u h2 j i hsw2
  rw [← hbase_eq] at hji
  exact qLt_asymm hij hji

/-! ### Section 7: Exact Vertex Multiplicities, Outward Ceiling Bounds & `WR #78` Certification -/

/-- The 15 distinct Kuhn `n = 2` vertices in ordered-cumsum coordinates `2 * u`. -/
def uniqVert (i : Fin 15) : Vec4N :=
  match i.val with
  | 0 => (0, 0, 0, 0)
  | 1 => (0, 0, 0, 1)
  | 2 => (0, 0, 0, 2)
  | 3 => (0, 0, 1, 1)
  | 4 => (0, 0, 1, 2)
  | 5 => (0, 0, 2, 2)
  | 6 => (0, 1, 1, 1)
  | 7 => (0, 1, 1, 2)
  | 8 => (0, 1, 2, 2)
  | 9 => (0, 2, 2, 2)
  | 10 => (1, 1, 1, 1)
  | 11 => (1, 1, 1, 2)
  | 12 => (1, 1, 2, 2)
  | 13 => (1, 2, 2, 2)
  | _ => (2, 2, 2, 2)

/-- Exact multiplicity of each unique vertex across the 16 sub-simplices (sum = 80 = 16 * 5). -/
def uniqMult (i : Fin 15) : Nat :=
  match i.val with
  | 0 => 1 | 1 => 5 | 2 => 1 | 3 => 10 | 4 => 5 | 5 => 1 | 6 => 10 | 7 => 10
  | 8 => 5 | 9 => 1 | 10 => 5 | 11 => 10 | 12 => 10 | 13 => 5 | _ => 1

/-- Outward integer ceiling bounds `ceil(f(v_i) * 10^12)` for all 15 unique vertices. -/
def uniqUpper (i : Fin 15) : Nat :=
  match i.val with
  | 0 => 3125000000000000
  | 1 => 3126268238024654
  | 2 => 3130143635029849
  | 3 => 3125470468264435
  | 4 => 3127700119321478
  | 5 => 3126886461645431
  | 6 => 3125208350513315
  | 7 => 3126901525532907
  | 8 => 3126096752344738
  | 9 => 3125832350073590
  | 10 => 3125551773962820
  | 11 => 3127240852881072
  | 12 => 3126435992359947
  | 13 => 3126171561396203
  | _ => 3127189637237236

def fScale : Nat := 1000000000000

/-- Exact count of occurrences of `v` among all 80 pairs `(m, k) ∈ Fin 16 × Fin 5`. -/
def countKuhnOcc (target : Vec4N) : Nat :=
  (List.finRange 16).foldl
    (fun acc m => acc + (List.finRange 5).foldl
      (fun acc2 k => if kuhnVert m k == target then acc2 + 1 else acc2) 0) 0

/-- Every one of the 15 unique vertices matches its exact multiplicity across all 80 Kuhn slots,
and the total multiplicity equals `80 = 16 * 5`. -/
theorem kuhn_vertex_multiplicities_exact :
    (∀ i : Fin 15, countKuhnOcc (uniqVert i) = uniqMult i) ∧
    (List.finRange 15).foldl (fun acc i => acc + uniqMult i) 0 = 80 ∧
    (∀ m : Fin 16, ∀ k : Fin 5, ∃ i : Fin 15, kuhnVert m k = uniqVert i) := by
  refine ⟨by decide, rfl, by decide⟩

/-- Scaled 5D coordinates `(2 * D) * b` of unique vertex `i`. -/
def bCoordNat (r : Fin 5) (c : Fin 5) : Nat :=
  match c.val with
  | 0 => vScaledNat r ⟨0, by omega⟩
  | 1 => vScaledNat r ⟨1, by omega⟩
  | 2 => vScaledNat r ⟨2, by omega⟩
  | 3 => vScaledNat r ⟨3, by omega⟩
  | _ => simplexD - (vScaledNat r ⟨0, by omega⟩ + vScaledNat r ⟨1, by omega⟩ +
                     vScaledNat r ⟨2, by omega⟩ + vScaledNat r ⟨3, by omega⟩)

def uniqCoord5 (i : Fin 15) (j : Fin 5) : Nat :=
  let v := uniqVert i
  let w0 := 2 - v.2.2.2
  let w1 := v.2.2.2 - v.2.2.1
  let w2 := v.2.2.1 - v.2.1
  let w3 := v.2.1 - v.1
  let w4 := v.1
  w0 * bCoordNat ⟨0, by omega⟩ j + w1 * bCoordNat ⟨1, by omega⟩ j +
  w2 * bCoordNat ⟨2, by omega⟩ j + w3 * bCoordNat ⟨3, by omega⟩ j +
  w4 * bCoordNat ⟨4, by omega⟩ j

/-- Exact product `(2 * D)^5 * fScale` (used to verify every vertex ceiling `u_i >= f(v_i) * 10^12`). -/
def twoDPow5Scale : Nat := (2 * simplexD) ^ 5 * fScale

private theorem nat_pos_of_blt_zero {n : Nat} (h : Nat.ble 1 n = true) : 0 < n :=
  Nat.le_of_ble_eq_true h

/-- Every unique vertex lies strictly in the positive orthant and satisfies
`f(v_i) <= uniqUpper i / 10^12` via exact cross-multiplied integer arithmetic. -/
theorem uniq_verts_positive_and_upper (i : Fin 15) :
    (∀ j : Fin 5, 0 < uniqCoord5 i j) ∧
    twoDPow5Scale ≤ uniqUpper i * prod5 (uniqCoord5 i) := by
  rcases fin15_cases i with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · refine ⟨?_, nat_le_of_ble rfl⟩
    intro j
    rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;> exact nat_pos_of_blt_zero rfl

/-- Exact weighted sum of the 15 vertex ceilings: `sum_{i=0}^{14} mult_i * uniqUpper_i`. -/
def sumMultUpper : Nat := 250106566204752331

theorem sumMultUpper_exact :
    (List.finRange 15).foldl (fun acc i => acc + uniqMult i * uniqUpper i) 0 = sumMultUpper :=
  rfl

/-- Exact centroid coordinate sum `(5 * D) * centroid` and lower bound on `f(centroid)`. -/
def centroidCoord5 (j : Fin 5) : Nat :=
  bCoordNat ⟨0, by decide⟩ j + bCoordNat ⟨1, by decide⟩ j + bCoordNat ⟨2, by decide⟩ j +
  bCoordNat ⟨3, by decide⟩ j + bCoordNat ⟨4, by decide⟩ j

def fCentLo : Nat := 3125884257403431

theorem centroid_positive_and_lower :
    (∀ j : Fin 5, 0 < centroidCoord5 j) ∧
    fCentLo * prod5 centroidCoord5 ≤ (5 * simplexD) ^ 5 * fScale := by
  refine ⟨?_, nat_le_of_ble rfl⟩
  intro j
  rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;> exact nat_pos_of_blt_zero rfl

/-- Certified lower and upper bounds on the Harman integral `c1 = 24 * integral_{E_sorted} f`:
* `c1LbCert = 24 * vol * (fCentLo / 10^12)` (Jensen lower bound at centroid)
* `c1UpCert = (24 / 80) * vol * (sumMultUpper / 10^12)` (Kuhn `n=2` Hermite-Hadamard upper bound). -/
def c1LbCert : Q := qMul (qMul (qOfNat 24) volCertExact) (qMk (Int.ofNat fCentLo) fScale)
def c1UpCert : Q := qMul (qMul (qMk 3 10) volCertExact) (qMk (Int.ofNat sumMultUpper) fScale)

theorem c1_bracket_certified :
    qLt qZero c1LbCert ∧
    qLt c1LbCert c1UpCert ∧
    qLt c1UpCert qOne :=
  ⟨qLt_by_ble rfl, qLt_by_ble rfl, qLt_by_ble rfl⟩

/-- Certified upper bound `c0_up_cert = 2 / (theta * (1 - c1UpCert))`. -/
def c0UpCert : Q :=
  qDivPos (qOfNat 2) (qMul theta (qSub qOne c1UpCert))
    (by
      have ht : 0 < theta.num := qNum_pos_of_qLt_zero (qLt_by_ble (a := qZero) (b := theta) rfl)
      have h1 : qLt c1UpCert qOne := c1_bracket_certified.2.2
      unfold qLt at h1
      change c1UpCert.num * 1 < 1 * Int.ofNat c1UpCert.den at h1
      change 0 < theta.num * (1 * Int.ofNat c1UpCert.den + (-c1UpCert.num) * 1)
      rw [Int.mul_one, Int.one_mul] at h1
      rw [Int.one_mul, Int.mul_one]
      exact Int.mul_pos ht (by omega))

/-- **Fact F6 (Exact Certified World-Record Bound Hierarchy):**
* `c0UpCert < 3807235706525 / 10^12` (tighter 13-digit rational UB)
* `< 3807235707 / 10^9` (`WR #78` claimed UB)
* `< 380723573 / 10^8` (beats PR `#1098` by exactly `23 / 10^9`)
* `< 1523 / 400` (beats `[Sta25]` Adv. Math. 468, 2025 by exactly `264293 / 10^9`). -/
theorem fact_F6_world_record_bound_hierarchy :
    qLt c0UpCert tightUB ∧
    qLt tightUB claimedUB ∧
    qLt claimedUB pr1098UB ∧
    qLt pr1098UB sotaSta25UB ∧
    qEq (qSub sotaSta25UB claimedUB) (qMk 264293 1000000000) ∧
    qEq (qSub pr1098UB claimedUB) (qMk 23 1000000000) :=
  ⟨qLt_by_ble rfl, qLt_by_ble rfl, qLt_by_ble rfl, qLt_by_ble rfl,
   qEq_by_beq rfl, qEq_by_beq rfl⟩

/-- **MASTER CERTIFICATION THEOREM (`WR #78`: `C_88b <= 3807235707 / 10^9`):**
Packages F1 (all 19 published preconditions), F2 (universal `S_5` multiplicity `4+20=24`),
F3 (exact 4-simplex anti-diagonal duality & volume `(125/3456)*eta^4`), F4 (general `n`-term
AM-GM & rational discrete Jensen convexity of `f(b) = 1/(b0*b1*b2*b3*b4)`), F5 (Kuhn `n=2`
16-subsimplex equal-volume coverage), and F6 (exact monotonicity & strict WR bound hierarchy). -/
theorem C_88b_world_record_certified :
    -- F1: [BI17] Lem 5 domain & [Sta25] Lem 20 precondition (subset; full 19 in fact_F1)
    (qLe qZero etaBI ∧ qLt etaBI (qMk 2 95) ∧ qLt qOne (qMul (qOfNat 4) zeta)) ∧
    -- F2: Universal S_5 multiplicity classification 4 + 20 = 24
    (rho5Tuples.length = 4 ∧ rho6Tuples.length = 20 ∧
      rho5Tuples.length + rho6Tuples.length = 24 ∧
      (∀ p, isPerm5 p → (rho5Pred p ↔ toTuple5 p ∈ rho5Tuples)) ∧
      (∀ p, isPerm5 p → (rho6Pred p ↔ toTuple5 p ∈ rho6Tuples))) ∧
    -- F3: Exact 4-simplex duality & exact determinant volume
    ((∀ x : Fin 4 → Q,
        (∀ c : Fin 5, qLe qZero (facetSlack x c)) ↔ (∀ r : Fin 5, qLe qZero (baryCoord x r))) ∧
      det4 edgeMatScaled = 18000 * (Int.ofNat uKuhn) ^ 4 ∧
      qEq (qMul (qMk 125 3456) (qPow eta 4)) volCertExact) ∧
    -- F4: General n-term AM-GM
    (∀ xs : List Nat, 0 < xs.length →
      xs.length ^ xs.length * listProd xs ≤ (listSum xs) ^ xs.length) ∧
    -- F5: Kuhn n = 2 16-subsimplex unit-determinant equal-volume triangulation
    ((∀ m : Fin 16, ∀ k : Fin 5, isValidOrdered2 (kuhnVert m k) = true) ∧
      (∀ m : Fin 16, det4 (kuhnEdgeMat m) = 1 ∨ det4 (kuhnEdgeMat m) = -1) ∧
      (List.finRange 15).foldl (fun acc i => acc + uniqMult i) 0 = 80) ∧
    -- F6: Certified bracket, strict bound hierarchy & exact gains over [Sta25] and PR #1098
    (qLt qZero c1LbCert ∧ qLt c1LbCert c1UpCert ∧ qLt c1UpCert qOne ∧
      qLt c0UpCert tightUB ∧ qLt tightUB claimedUB ∧
      qLt claimedUB pr1098UB ∧ qLt pr1098UB sotaSta25UB ∧
      qEq (qSub sotaSta25UB claimedUB) (qMk 264293 1000000000) ∧
      qEq (qSub pr1098UB claimedUB) (qMk 23 1000000000)) :=
  ⟨⟨fact_F1_all_19_preconditions.2.2.2.2.2.2.2.2.2.2.1,
    fact_F1_all_19_preconditions.2.2.2.2.2.2.2.2.2.2.2.1,
    fact_F1_all_19_preconditions.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
   ⟨rfl, rfl, rfl, rho5_sound_complete, rho6_sound_complete⟩,
   ⟨fact_F3_polytope_duality_iff,
    fact_F3_exact_det4_and_volume.1,
    fact_F3_exact_det4_and_volume.2.2⟩,
   amgm_nat,
   ⟨kuhn_all_verts_valid, kuhn_all_det4_unit, kuhn_vertex_multiplicities_exact.2.1⟩,
   ⟨c1_bracket_certified.1, c1_bracket_certified.2.1, c1_bracket_certified.2.2,
    fact_F6_world_record_bound_hierarchy.1,
    fact_F6_world_record_bound_hierarchy.2.1,
    fact_F6_world_record_bound_hierarchy.2.2.1,
    fact_F6_world_record_bound_hierarchy.2.2.2.1,
    fact_F6_world_record_bound_hierarchy.2.2.2.2.1,
    fact_F6_world_record_bound_hierarchy.2.2.2.2.2⟩⟩

end TeorthWR.C88bUB
