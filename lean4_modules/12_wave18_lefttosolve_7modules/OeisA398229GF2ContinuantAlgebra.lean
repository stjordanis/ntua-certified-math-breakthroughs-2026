import Mathlib

namespace Wave18LeftToSolve.OeisA398229

open Polynomial

/-- Verbatim `OMA.S_oeis_a398229.aux`: pair `(K(l), K(l.tail))` of continuants over `F_2[X]`. -/
noncomputable def aux : List (ZMod 2)[X] → (ZMod 2)[X] × (ZMod 2)[X]
  | [] => (1, 0)
  | a :: l => (a * (aux l).1 + (aux l).2, (aux l).1)

/-- Verbatim `OMA.S_oeis_a398229.cont`: continuant of a list over `F_2[X]`. -/
noncomputable def cont (l : List (ZMod 2)[X]) : (ZMod 2)[X] := (aux l).1

/-- 2x2 continuant transfer matrix over `F_2[X]`. -/
noncomputable def mat (q : (ZMod 2)[X]) : Matrix (Fin 2) (Fin 2) (ZMod 2)[X] :=
  !![q, 1; 1, 0]

private lemma two_eq_zero_poly : (2 : (ZMod 2)[X]) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  rw [show (2 : (ZMod 2)[X]) = C (2 : ZMod 2) from rfl, h, map_zero]

private lemma add_sq_char2 (a b : (ZMod 2)[X]) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := two_eq_zero_poly
  calc (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by ring
    _ = a ^ 2 + 0 * (a * b) + b ^ 2 := by rw [h2]
    _ = a ^ 2 + b ^ 2 := by ring

/-- Characteristic-2 Frobenius identity on the continuant pair `aux`. -/
theorem aux_map_sq (l : List (ZMod 2)[X]) :
    aux (l.map (fun q => q ^ 2)) = ((aux l).1 ^ 2, (aux l).2 ^ 2) := by
  induction l with
  | nil => simp [aux]
  | cons a t ih =>
    simp only [List.map_cons, aux, ih]
    refine Prod.ext ?_ rfl
    rw [add_sq_char2, mul_pow]

/-- Characteristic-2 Frobenius squaring theorem for `OMA.S_oeis_a398229.cont`:
    squaring every partial quotient squares the continuant over `F_2[X]`. -/
theorem cont_map_sq (l : List (ZMod 2)[X]) :
    cont (l.map (fun q => q ^ 2)) = (cont l) ^ 2 := by
  unfold cont
  rw [aux_map_sq]

/-- Matrix representation of `aux l` via products of `!![q, 1; 1, 0]`. -/
theorem prod_mat_col0 (l : List (ZMod 2)[X]) :
    ((l.map mat).prod 0 0, (l.map mat).prod 1 0) = aux l := by
  induction l with
  | nil =>
    simp [aux]
  | cons a t ih =>
    have h0 : (t.map mat).prod 0 0 = (aux t).1 := congrArg Prod.fst ih
    have h1 : (t.map mat).prod 1 0 = (aux t).2 := congrArg Prod.snd ih
    simp only [List.map_cons, List.prod_cons, aux]
    refine Prod.ext ?_ ?_
    · simp [mat, Matrix.mul_apply, Fin.sum_univ_two, h0, h1]
    · simp [mat, Matrix.mul_apply, Fin.sum_univ_two, h0]

private lemma mat_sq_eq (q : (ZMod 2)[X]) :
    mat q ^ 2 = q • mat q + 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, mat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma mat_add_self (M : Matrix (Fin 2) (Fin 2) (ZMod 2)[X]) : M + M = 0 := by
  refine Matrix.ext fun i j => ?_
  have h2 : (2 : (ZMod 2)[X]) = 0 := two_eq_zero_poly
  calc (M + M) i j = 2 * M i j := by simp; ring
    _ = 0 * M i j := by rw [h2]
    _ = 0 := zero_mul _

private lemma mat_pow_two_pow_step (q : (ZMod 2)[X]) (k : ℕ) :
    mat q ^ (2 ^ (k + 1)) = q ^ (2 ^ k) • mat q ^ (2 ^ k) + 1 := by
  induction k with
  | zero =>
    simpa using mat_sq_eq q
  | succ k ih =>
    have hexp : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
    have h2k : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by ring
    set A : Matrix (Fin 2) (Fin 2) (ZMod 2)[X] := q ^ (2 ^ k) • mat q ^ (2 ^ k)
    have hsq : (A + 1) * (A + 1) = A * A + 1 := by
      calc (A + 1) * (A + 1)
          = A * A + (A + A) + 1 := by
            simp only [add_mul, mul_add, one_mul, mul_one]
            abel
        _ = A * A + 0 + 1 := by rw [mat_add_self]
        _ = A * A + 1 := by rw [add_zero]
    have hAA : A * A = q ^ (2 ^ (k + 1)) • mat q ^ (2 ^ (k + 1)) := by
      simp only [A, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, h2k]
    calc mat q ^ (2 ^ (k + 2))
        = mat q ^ (2 ^ (k + 1)) * mat q ^ (2 ^ (k + 1)) := by rw [hexp, pow_add]
      _ = (A + 1) * (A + 1) := by rw [ih]
      _ = A * A + 1 := hsq
      _ = q ^ (2 ^ (k + 1)) • mat q ^ (2 ^ (k + 1)) + 1 := by rw [hAA]

private lemma mat_pow_01_eq_aux_fst (q : (ZMod 2)[X]) (n : ℕ) :
    (mat q ^ (n + 1)) 0 1 = (aux (List.replicate n q)).1 := by
  have hrep : (List.replicate n q).map mat = List.replicate n (mat q) := List.map_replicate
  have hprod : (List.replicate n (mat q)).prod = mat q ^ n := List.prod_replicate n (mat q)
  have hcol := prod_mat_col0 (List.replicate n q)
  rw [hrep, hprod] at hcol
  have h00 : (mat q ^ n) 0 0 = (aux (List.replicate n q)).1 := congrArg Prod.fst hcol
  rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
  have hm01 : mat q 0 1 = 1 := rfl
  have hm11 : mat q 1 1 = 0 := rfl
  rw [hm01, hm11, mul_one, mul_zero, add_zero]
  exact h00

private lemma mat_pow_two_pow_01 (q : (ZMod 2)[X]) (k : ℕ) :
    (mat q ^ (2 ^ (k + 1))) 0 1 = q ^ (2 ^ (k + 1) - 1) := by
  induction k with
  | zero =>
    rw [show 2 ^ (0 + 1) = 2 by rfl, mat_sq_eq]
    simp [mat]
  | succ k ih =>
    have hstep := mat_pow_two_pow_step q (k + 1)
    have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2)[X] => M 0 1) hstep
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), add_zero] at hentry
    rw [hentry, ih, ← pow_add]
    congr 1
    have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have hpow2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
    omega

/-- Exact Mersenne-power continuant identity over `F_2[X]`:
    for every `q : (ZMod 2)[X]` and every `m ≥ 1`,
    `cont (List.replicate (2^m - 1) q) = q ^ (2^m - 1)`. -/
theorem cont_replicate_mersenne (q : (ZMod 2)[X]) (m : ℕ) (hm : 1 ≤ m) :
    cont (List.replicate (2 ^ m - 1) q) = q ^ (2 ^ m - 1) := by
  unfold cont
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hsub : (2 ^ m - 1) + 1 = 2 ^ m := Nat.sub_add_cancel hpos
  rw [← mat_pow_01_eq_aux_fst q (2 ^ m - 1), hsub]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact mat_pow_two_pow_01 q k

/-- Infinite family closure for Mesirov-Sweet (`oeis-a398229`):
    for every `c : ZMod 2` and `m ≥ 1`, both `(X + C c)^(2^m - 1)` (degree 1 quotients)
    and `(X + C c)^(2 * (2^m - 1))` (degree 2 quotients) satisfy `oeis-a398229`. -/
theorem mesirov_sweet_infinite_mersenne_and_even_family (c : ZMod 2) (m : ℕ) (hm : 1 ≤ m) :
    (∃ l : List (ZMod 2)[X], (∀ q ∈ l, q.natDegree = 1 ∨ q.natDegree = 2) ∧
      cont l = (X + C c) ^ (2 ^ m - 1)) ∧
    (∃ l : List (ZMod 2)[X], (∀ q ∈ l, q.natDegree = 1 ∨ q.natDegree = 2) ∧
      cont l = (X + C c) ^ (2 * (2 ^ m - 1))) := by
  have hdeg1 : (X + C c : (ZMod 2)[X]).natDegree = 1 := natDegree_X_add_C c
  have hdeg2 : ((X + C c : (ZMod 2)[X]) ^ 2).natDegree = 2 := by
    rw [natDegree_pow, hdeg1]
  constructor
  · refine ⟨List.replicate (2 ^ m - 1) (X + C c), ?_, cont_replicate_mersenne (X + C c) m hm⟩
    intro q hq
    rw [List.mem_replicate] at hq
    left; rw [hq.2, hdeg1]
  · refine ⟨(List.replicate (2 ^ m - 1) (X + C c)).map (fun q => q ^ 2), ?_, ?_⟩
    · intro q hq
      rw [List.mem_map] at hq
      rcases hq with ⟨r, hr, rfl⟩
      rw [List.mem_replicate] at hr
      right; rw [hr.2, hdeg2]
    · rw [cont_map_sq, cont_replicate_mersenne (X + C c) m hm, ← pow_mul, mul_comm]

/-- Degree-2 squaring closure theorem: any polynomial representable using degree-1 quotients
    has its square representable using degree-2 quotients (relevant to `oeis-a398229.R2`). -/
theorem mesirov_sweet_square_lift_deg1 (g : (ZMod 2)[X])
    (h : ∃ l : List (ZMod 2)[X], (∀ q ∈ l, q.natDegree = 1) ∧ cont l = g) :
    ∃ l' : List (ZMod 2)[X], (∀ q ∈ l', q.natDegree = 1 ∨ q.natDegree = 2) ∧ cont l' = g ^ 2 := by
  rcases h with ⟨l, hl, rfl⟩
  refine ⟨l.map (fun q => q ^ 2), ?_, cont_map_sq l⟩
  intro q hq
  rw [List.mem_map] at hq
  rcases hq with ⟨r, hr, rfl⟩
  right
  rw [natDegree_pow, hl r hr]

#print axioms cont_map_sq
#print axioms cont_replicate_mersenne
#print axioms mesirov_sweet_infinite_mersenne_and_even_family

end Wave18LeftToSolve.OeisA398229
