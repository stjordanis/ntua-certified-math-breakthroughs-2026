import Mathlib

namespace Wave18LeftToSolve.Mo238012

private abbrev M2 := Matrix (Fin 2) (Fin 2) (ZMod 2)

private def mkM (a b c d : ZMod 2) : M2 := !![a, b; c, d]

-- The 6 elements of SL(2, F_2):
private def s0 : M2 := mkM 1 0 0 1
private def s1 : M2 := mkM 1 1 0 1
private def s2 : M2 := mkM 1 0 1 1
private def s3 : M2 := mkM 0 1 1 0
private def s4 : M2 := mkM 0 1 1 1
private def s5 : M2 := mkM 1 1 1 0

private lemma det_mkM (a b c d : ZMod 2) : (mkM a b c d).det = a * d - b * c := by
  simp [mkM, Matrix.det_fin_two]

private lemma sl2_enum (B : M2) (hB : B.det = 1) :
    B = s0 ∨ B = s1 ∨ B = s2 ∨ B = s3 ∨ B = s4 ∨ B = s5 := by
  have hB' : B = mkM (B 0 0) (B 0 1) (B 1 0) (B 1 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hB'] at hB ⊢
  rw [det_mkM] at hB
  generalize B 0 0 = a, B 0 1 = b, B 1 0 = c, B 1 1 = d at hB ⊢
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> revert hB <;> decide

private lemma mk_witness {A B C D : M2}
    (hB : B.det = 1) (hC : C.det = 1) (hD : D.det = 1)
    (hBC : B ≠ C) (hBD : B ≠ D) (hCD : C ≠ D) (hsum : A = B + C + D) :
    ∃ B C D : M2, B.det = 1 ∧ C.det = 1 ∧ D.det = 1 ∧
      B ≠ C ∧ B ≠ D ∧ C ≠ D ∧ A = B + C + D :=
  ⟨B, C, D, hB, hC, hD, hBC, hBD, hCD, hsum⟩

/-- Exact verbatim theorem `OMA.S_mo_238012.main` (MO 238012 scoped `SL(2, F_2)` claim). -/
theorem main : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod 2),
    (∃ B C D : Matrix (Fin 2) (Fin 2) (ZMod 2), B.det = 1 ∧ C.det = 1 ∧ D.det = 1 ∧
      B ≠ C ∧ B ≠ D ∧ C ≠ D ∧ A = B + C + D) ↔ A.det = 0 := by
  intro A
  constructor
  · rintro ⟨B, C, D, hB, hC, hD, hBC, hBD, hCD, rfl⟩
    rcases sl2_enum B hB with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases sl2_enum C hC with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases sl2_enum D hD with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hBC
      | exact absurd rfl hBD
      | exact absurd rfl hCD
      | decide
  · intro hA
    have hA' : A = mkM (A 0 0) (A 0 1) (A 1 0) (A 1 1) := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hA'] at hA ⊢
    rw [det_mkM] at hA
    generalize A 0 0 = a, A 0 1 = b, A 1 0 = c, A 1 1 = d at hA ⊢
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
    · exact mk_witness (B := s3) (C := s2) (D := s1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact mk_witness (B := s3) (C := s0) (D := s5)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact mk_witness (B := s3) (C := s0) (D := s1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact mk_witness (B := s3) (C := s2) (D := s5)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact mk_witness (B := s3) (C := s0) (D := s2)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact mk_witness (B := s3) (C := s1) (D := s5)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exfalso; revert hA; decide
    · exfalso; revert hA; decide
    · exact mk_witness (B := s3) (C := s4) (D := s0)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exfalso; revert hA; decide
    · exact mk_witness (B := s3) (C := s4) (D := s2)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exfalso; revert hA; decide
    · exact mk_witness (B := s3) (C := s4) (D := s1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exfalso; revert hA; decide
    · exfalso; revert hA; decide
    · exact mk_witness (B := s3) (C := s4) (D := s5)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

#print axioms main

end Wave18LeftToSolve.Mo238012
