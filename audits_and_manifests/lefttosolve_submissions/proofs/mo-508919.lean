import OMAStatements.S_mo_508919

/-!
# Integer solution to `(3x - 1) y^2 + x z^2 = x^3 - 2`

Disproof of `OMA.S_mo_508919.main` (MathOverflow 508919, Bogdan Grechuk):
we exhibit the explicit integer solution

`(x, y, z) = (78417737604346066, 19775147899571350, 70541988543237903)`,

for which both sides equal
`482217799605092004623364026266692711270827079434694`.
-/

namespace OMA.P_mo_508919

private def x₀ : ℤ := 78417737604346066
private def y₀ : ℤ := 19775147899571350
private def z₀ : ℤ := 70541988543237903

private lemma solution_eq :
    (3 * x₀ - 1) * y₀ ^ 2 + x₀ * z₀ ^ 2 = x₀ ^ 3 - 2 := by
  unfold x₀ y₀ z₀
  norm_num

end OMA.P_mo_508919

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_508919.main) :=
  fun h => h ⟨OMA.P_mo_508919.x₀, OMA.P_mo_508919.y₀, OMA.P_mo_508919.z₀,
    OMA.P_mo_508919.solution_eq⟩
