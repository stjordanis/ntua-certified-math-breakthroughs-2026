import Sec4b_OuterSmall
import Sec5b_InnerSmall

open Brualdi
open OMA.S_minc_brualdi_cohesiveness_almost_all_ones_matrix

/-- Complete machine-checked resolution of Brualdi's 1985 cohesiveness conjecture
(Minc's Problem 14) for `C_n = J_n - I_n + E_{00}` for all `n ≥ 4`. -/
theorem OMA.solution : type_of% @OMA.S_minc_brualdi_cohesiveness_almost_all_ones_matrix.main := by
  intro n hn
  refine ⟨Xstar n, inFace_Xstar hn, pos_Xstar hn, ?_⟩
  intro X hX
  rw [permanent_Xstar hn]
  by_cases hball : frobNormSq (X - uniformMat n) ≤ (outerRadius n) ^ 2
  · have hle : (outerRadius n) ^ 2 ≤ (innerRadius n) ^ 2 :=
      pow_le_pow_left₀ (outerRadius_pos hn).le (outerRadius_le_innerRadius hn) 2
    exact inner_comparison hn hX (hball.trans hle)
  · push Not at hball
    have hsph : ∀ Y : Matrix (Fin n) (Fin n) ℝ,
        DoublyStochastic Y → frobNormSq (Y - uniformMat n) = (outerRadius n) ^ 2 → pStar n < Y.permanent :=
      fun _ hY hYsph => outer_comparison hn hY hYsph
    have hext := sphere_to_exterior (by omega) (outerRadius n) (pStar n) (outerRadius_pos hn).le hsph
      X (doublyStochastic_of_inFace hX) hball.le
    exact hext.le
