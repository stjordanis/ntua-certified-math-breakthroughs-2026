import OMAStatements.S_mo_426338
namespace OMA426338
open WeierstrassCurve WeierstrassCurve.Affine
section S1
section VariableChangePoint
variable {F : Type*} [Field F]
lemma w0e (C : VariableChange F) (W : WeierstrassCurve F) (x y : F) :
   (C • W).toAffine.Equation (↑C.u⁻¹ ^ 2 * (x - C.r))
     (↑C.u⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) ↔ W.toAffine.Equation x y := by
 have hu : (↑C.u⁻¹ : F) ≠ 0 := C.u⁻¹.ne_zero
 have hu6 : (↑C.u⁻¹ : F) ^ 6 ≠ 0 := pow_ne_zero 6 hu
 rw [equation_iff', equation_iff']
 simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
   variableChange_a₆]
 have hident :
     (↑C.u⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) ^ 2 +
       ↑C.u⁻¹ * (W.a₁ + 2 * C.s) * (↑C.u⁻¹ ^ 2 * (x - C.r)) *
         (↑C.u⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) +
       ↑C.u⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) *
         (↑C.u⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) -
       ((↑C.u⁻¹ ^ 2 * (x - C.r)) ^ 3 +
         ↑C.u⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) *
           (↑C.u⁻¹ ^ 2 * (x - C.r)) ^ 2 +
         ↑C.u⁻¹ ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ -
           (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 - 2 * C.s * C.t) *
           (↑C.u⁻¹ ^ 2 * (x - C.r)) +
         ↑C.u⁻¹ ^ 6 * (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 -
           C.t * W.a₃ - C.t ^ 2 - C.r * C.t * W.a₁)) =
     (↑C.u⁻¹ : F) ^ 6 * (y ^ 2 + W.a₁ * x * y + W.a₃ * y -
       (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) := by ring
 rw [hident, mul_eq_zero, or_iff_right hu6]
lemma wJ (C : VariableChange F) (W : WeierstrassCurve F) (x y : F) :
   (C • W).toAffine.Nonsingular (↑C.u⁻¹ ^ 2 * (x - C.r))
     (↑C.u⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) ↔ W.toAffine.Nonsingular x y := by
 have hu : (↑C.u⁻¹ : F) ≠ 0 := C.u⁻¹.ne_zero
 rw [nonsingular_iff', nonsingular_iff']
 refine and_congr (w0e C W x y) ?_
 simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄]
 have hY :
     2 * (↑C.u⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) +
       ↑C.u⁻¹ * (W.a₁ + 2 * C.s) * (↑C.u⁻¹ ^ 2 * (x - C.r)) +
       ↑C.u⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) =
     (↑C.u⁻¹ : F) ^ 3 * (2 * y + W.a₁ * x + W.a₃) := by ring
 have hX :
     ↑C.u⁻¹ * (W.a₁ + 2 * C.s) * (↑C.u⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) -
       (3 * (↑C.u⁻¹ ^ 2 * (x - C.r)) ^ 2 +
         2 * (↑C.u⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2)) *
           (↑C.u⁻¹ ^ 2 * (x - C.r)) +
         ↑C.u⁻¹ ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ -
           (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 - 2 * C.s * C.t)) =
     (↑C.u⁻¹ : F) ^ 4 * ((W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) +
       C.s * (2 * y + W.a₁ * x + W.a₃)) := by ring
 rw [hX, hY]
 have hu3 : (↑C.u⁻¹ : F) ^ 3 ≠ 0 := pow_ne_zero 3 hu
 have hu4 : (↑C.u⁻¹ : F) ^ 4 ≠ 0 := pow_ne_zero 4 hu
 constructor
 · rintro (h | h)
   · by_cases hy : 2 * y + W.a₁ * x + W.a₃ = 0
     · left
       intro hx
       apply h
       rw [hx, hy]; ring
     · exact Or.inr hy
   · exact Or.inr (fun hy => h (by rw [hy, mul_zero]))
 · rintro (h | h)
   · by_cases hy : 2 * y + W.a₁ * x + W.a₃ = 0
     · left
       rw [hy, mul_zero, add_zero]
       exact mul_ne_zero hu4 h
     · exact Or.inr (mul_ne_zero hu3 hy)
   · exact Or.inr (mul_ne_zero hu3 h)
lemma w0E (C : VariableChange F) (W : WeierstrassCurve F) (x y : F) :
   (C • W).toAffine.negY (↑C.u⁻¹ ^ 2 * (x - C.r))
     (↑C.u⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) =
   ↑C.u⁻¹ ^ 3 * (W.toAffine.negY x y - C.s * (x - C.r) - C.t) := by
 simp only [negY, variableChange_a₁, variableChange_a₃]
 ring
lemma w0I [DecidableEq F] (C : VariableChange F) (W : WeierstrassCurve F) {x₁ x₂ y₁ y₂ : F}
   (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
   (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
   (C • W).toAffine.slope
     (↑C.u⁻¹ ^ 2 * (x₁ - C.r)) (↑C.u⁻¹ ^ 2 * (x₂ - C.r))
     (↑C.u⁻¹ ^ 3 * (y₁ - C.s * (x₁ - C.r) - C.t))
     (↑C.u⁻¹ ^ 3 * (y₂ - C.s * (x₂ - C.r) - C.t)) =
   ↑C.u⁻¹ * (W.toAffine.slope x₁ x₂ y₁ y₂ - C.s) := by
 have hu : (↑C.u⁻¹ : F) ≠ 0 := C.u⁻¹.ne_zero
 have hu2 : (↑C.u⁻¹ : F) ^ 2 ≠ 0 := pow_ne_zero 2 hu
 have hu3 : (↑C.u⁻¹ : F) ^ 3 ≠ 0 := pow_ne_zero 3 hu
 by_cases hx : x₁ = x₂
 · have hy : y₁ ≠ W.toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
   have hy12 : y₁ = y₂ := Y_eq_of_Y_ne h₁ h₂ hx hy
   have hx' : (↑C.u⁻¹ : F) ^ 2 * (x₁ - C.r) = ↑C.u⁻¹ ^ 2 * (x₂ - C.r) := by rw [hx]
   have hy' : (↑C.u⁻¹ : F) ^ 3 * (y₁ - C.s * (x₁ - C.r) - C.t) ≠
       (C • W).toAffine.negY (↑C.u⁻¹ ^ 2 * (x₂ - C.r))
         (↑C.u⁻¹ ^ 3 * (y₂ - C.s * (x₂ - C.r) - C.t)) := by
     rw [w0E]
     intro h
     have h1 := mul_left_cancel₀ hu3 h
     apply hy
     linear_combination h1 + C.s * hx
   rw [slope_of_Y_ne hx' hy',
     slope_of_Y_ne hx hy]
   have hden_ne : y₁ - W.toAffine.negY x₁ y₁ ≠ 0 := by
     rw [← hx, ← hy12] at hy; exact sub_ne_zero.mpr hy
   rw [w0E]
   have hden : (↑C.u⁻¹ : F) ^ 3 * (y₁ - C.s * (x₁ - C.r) - C.t) -
       ↑C.u⁻¹ ^ 3 * (W.toAffine.negY x₁ y₁ - C.s * (x₁ - C.r) - C.t) =
       (↑C.u⁻¹ : F) ^ 3 * (y₁ - W.toAffine.negY x₁ y₁) := by ring
   rw [hden]
   have hnum :
       3 * (↑C.u⁻¹ ^ 2 * (x₁ - C.r)) ^ 2 +
         2 * (C • W).a₂ * (↑C.u⁻¹ ^ 2 * (x₁ - C.r)) +
         (C • W).a₄ -
         (C • W).a₁ * (↑C.u⁻¹ ^ 3 * (y₁ - C.s * (x₁ - C.r) - C.t)) =
       (↑C.u⁻¹ : F) ^ 4 * ((3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) -
         C.s * (y₁ - W.toAffine.negY x₁ y₁)) := by
     simp only [variableChange_a₁, variableChange_a₂, variableChange_a₄,
       negY]
     ring
   rw [hnum]
   field_simp [hu, hden_ne]
 · have hx' : (↑C.u⁻¹ : F) ^ 2 * (x₁ - C.r) ≠ ↑C.u⁻¹ ^ 2 * (x₂ - C.r) := by
     intro h
     have h1 := mul_left_cancel₀ hu2 h
     exact hx (sub_left_inj.mp h1)
   rw [slope_of_X_ne hx', slope_of_X_ne hx]
   have hx_sub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
   have hx'_sub : (↑C.u⁻¹ : F) ^ 2 * (x₁ - C.r) - ↑C.u⁻¹ ^ 2 * (x₂ - C.r) =
       (↑C.u⁻¹ : F) ^ 2 * (x₁ - x₂) := by ring
   rw [hx'_sub]
   have hy'_sub : (↑C.u⁻¹ : F) ^ 3 * (y₁ - C.s * (x₁ - C.r) - C.t) -
       ↑C.u⁻¹ ^ 3 * (y₂ - C.s * (x₂ - C.r) - C.t) =
       (↑C.u⁻¹ : F) ^ 3 * ((y₁ - y₂) - C.s * (x₁ - x₂)) := by ring
   rw [hy'_sub]
   field_simp [hu, hx_sub]
def wB (C : VariableChange F) (W : WeierstrassCurve F) :
   W.toAffine.Point → (C • W).toAffine.Point
 | .zero => .zero
 | .some x y h => .some
     (↑C.u⁻¹ ^ 2 * (x - C.r))
     (↑C.u⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t))
     ((wJ C W x y).mpr h)
lemma w0m [DecidableEq F] (C : VariableChange F) (W : WeierstrassCurve F)
   (P Q : W.toAffine.Point) :
   wB C W (P + Q) = wB C W P + wB C W Q := by
 have hu : (↑C.u⁻¹ : F) ≠ 0 := C.u⁻¹.ne_zero
 have hu2 : (↑C.u⁻¹ : F) ^ 2 ≠ 0 := pow_ne_zero 2 hu
 have hu3 : (↑C.u⁻¹ : F) ^ 3 ≠ 0 := pow_ne_zero 3 hu
 rcases P with _ | ⟨x₁, y₁, h₁⟩
 · change wB C W (0 + Q) = 0 + wB C W Q; simp
 rcases Q with _ | ⟨x₂, y₂, h₂⟩
 · change wB C W (Point.some x₁ y₁ h₁ + 0) =
     wB C W (Point.some x₁ y₁ h₁) + 0
   simp
 by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
 · rw [Point.add_of_Y_eq hxy.1 hxy.2]
   change (0 : (C • W).toAffine.Point) = _
   symm
   apply Point.add_of_Y_eq
   · rw [hxy.1]
   · rw [w0E, hxy.1, hxy.2]
 · have hxy' : ¬((↑C.u⁻¹ : F) ^ 2 * (x₁ - C.r) = ↑C.u⁻¹ ^ 2 * (x₂ - C.r) ∧
       (↑C.u⁻¹ : F) ^ 3 * (y₁ - C.s * (x₁ - C.r) - C.t) =
       (C • W).toAffine.negY (↑C.u⁻¹ ^ 2 * (x₂ - C.r))
         (↑C.u⁻¹ ^ 3 * (y₂ - C.s * (x₂ - C.r) - C.t))) := by
     rintro ⟨hx', hy'⟩
     have hx : x₁ = x₂ := sub_left_inj.mp (mul_left_cancel₀ hu2 hx')
     rw [w0E] at hy'
     have hy : y₁ = W.toAffine.negY x₂ y₂ := by
       have h1 := mul_left_cancel₀ hu3 hy'
       linear_combination h1 + C.s * hx
     exact hxy ⟨hx, hy⟩
   rw [Point.add_some hxy]
   dsimp only [wB]
   rw [Point.add_some hxy']
   congr 1
   · rw [w0I C W h₁.1 h₂.1 hxy]
     simp only [addX, variableChange_a₁, variableChange_a₂]
     ring
   · rw [w0I C W h₁.1 h₂.1 hxy]
     simp only [addY, negAddY,
       negY, addX,
       variableChange_a₁, variableChange_a₂, variableChange_a₃]
     ring
def w0n {W₁ W₂ : WeierstrassCurve F} (h : W₁ = W₂) :
   W₁.toAffine.Point → W₂.toAffine.Point
 | .zero => .zero
 | .some x y hs => .some x y (h ▸ hs)
def w6 [DecidableEq F] (C : VariableChange F) (W : WeierstrassCurve F) :
   W.toAffine.Point ≃+ (C • W).toAffine.Point where
 toFun := wB C W
 invFun P := w0n (by rw [← mul_smul, inv_mul_cancel, one_smul]) (wB C⁻¹ (C • W) P)
 left_inv P := by
   have hu : (↑C.u⁻¹ : F) = (↑C.u : F)⁻¹ := Units.val_inv_eq_inv_val C.u
   rcases P with _ | ⟨x, y, h⟩
   · rfl
   · dsimp only [wB, w0n]
     simp only [Point.some.injEq, VariableChange.inv_def, inv_inv, hu]
     constructor <;> (field_simp [C.u.ne_zero]; ring)
 right_inv P := by
   have hu : (↑C.u⁻¹ : F) = (↑C.u : F)⁻¹ := Units.val_inv_eq_inv_val C.u
   rcases P with _ | ⟨x, y, h⟩
   · rfl
   · dsimp only [wB, w0n]
     simp only [Point.some.injEq, VariableChange.inv_def, inv_inv, hu]
     constructor <;> (field_simp [C.u.ne_zero]; ring)
 map_add' := w0m C W
lemma Wl [DecidableEq F] (C : VariableChange F) (W : WeierstrassCurve F)
   {x y : F} (h : W.toAffine.Nonsingular x y) :
   w6 C W (.some x y h) =
     .some (↑C.u⁻¹ ^ 2 * (x - C.r)) (↑C.u⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t))
       ((wJ C W x y).mpr h) := rfl
end VariableChangePoint
section FinitenessHelpers
lemma wZ {M : Type*} [AddCommGroup M]
   (h : Module.finrank ℤ M = 1) : ¬ Finite M := by
 intro hfin
 have h0 : Module.finrank ℤ M = 0 := by
   rw [Module.finrank_eq_zero_iff]
   intro x
   have hfinord : IsOfFinAddOrder x := isOfFinAddOrder_of_finite x
   have hpos : 0 < addOrderOf x := hfinord.addOrderOf_pos
   refine ⟨(addOrderOf x : ℤ), by positivity, ?_⟩
   rw [natCast_zsmul, addOrderOf_nsmul_eq_zero]
 omega
lemma WQ {W₁ W₂ : WeierstrassCurve ℚ} [W₁.IsElliptic] [W₂.IsElliptic]
   (hfin : Finite W₂.toAffine.Point)
   (badX : Finset ℚ)
   (f : ∀ x y : ℚ, W₁.toAffine.Equation x y → x ∉ badX → W₂.toAffine.Point)
   (hfiber : ∀ Q : W₂.toAffine.Point,
     Set.Finite {x : ℚ | ∃ (y : ℚ) (h : W₁.toAffine.Equation x y) (hx : x ∉ badX), f x y h hx = Q}) :
   Finite W₁.toAffine.Point := by
 have := Fintype.ofFinite W₂.toAffine.Point
 let Sx : Set ℚ := {x : ℚ | ∃ y : ℚ, W₁.toAffine.Equation x y}
 have hSx_sub : Sx ⊆ (badX : Set ℚ) ∪ ⋃ Q : W₂.toAffine.Point,
     {x : ℚ | ∃ (y : ℚ) (h : W₁.toAffine.Equation x y) (hx : x ∉ badX), f x y h hx = Q} := by
   intro x ⟨y, hy⟩
   by_cases hx : x ∈ badX
   · exact Or.inl hx
   · exact Or.inr (Set.mem_iUnion.mpr ⟨f x y hy hx, y, hy, hx, rfl⟩)
 have hSx_fin : Sx.Finite :=
   (badX.finite_toSet.union (Set.finite_iUnion hfiber)).subset hSx_sub
 have hSxy_fin : {p : ℚ × ℚ | W₁.toAffine.Equation p.1 p.2}.Finite := by
   have hsub : {p : ℚ × ℚ | W₁.toAffine.Equation p.1 p.2} ⊆
       ⋃ x ∈ Sx, {p : ℚ × ℚ | p.1 = x ∧ W₁.toAffine.Equation x p.2} := by
     intro ⟨x, y⟩ h
     exact Set.mem_biUnion ⟨y, h⟩ ⟨rfl, h⟩
   refine (hSx_fin.biUnion fun x _ => ?_).subset hsub
   let P : Polynomial ℚ :=
     Polynomial.X ^ 2 + Polynomial.C (W₁.a₁ * x + W₁.a₃) * Polynomial.X -
       Polynomial.C (x ^ 3 + W₁.a₂ * x ^ 2 + W₁.a₄ * x + W₁.a₆)
   have hP_ne : P ≠ 0 := by
     intro h0
     have hc := congr_arg (fun q => q.coeff 2) h0
     simp only [P, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
       Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero] at hc
     norm_num at hc
   have hroots : ({y : ℚ | W₁.toAffine.Equation x y}).Finite := by
     refine (P.roots.toFinset.finite_toSet).subset fun y hy => ?_
     change W₁.toAffine.Equation x y at hy
     simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne,
       Polynomial.IsRoot.def, P, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
       Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
     rw [equation_iff'] at hy
     linear_combination hy
   refine (hroots.image (fun y => (x, y))).subset ?_
   rintro ⟨x', y⟩ ⟨hx', hy⟩
   change x' = x at hx'
   exact ⟨y, hy, by simp [hx']⟩
 have : Finite {p : ℚ × ℚ // W₁.toAffine.Equation p.1 p.2} := hSxy_fin.to_subtype
 let emb : W₁.toAffine.Point → Option {p : ℚ × ℚ // W₁.toAffine.Equation p.1 p.2}
   | .zero => none
   | .some x y h => some ⟨(x, y), h.1⟩
 have hemb : Function.Injective emb := by
   rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h <;> simp [emb] at h ⊢
   exact h
 exact Finite.of_injective emb hemb
lemma w0M (N D : Polynomial ℚ) (x' : ℚ) (hne : N - Polynomial.C x' * D ≠ 0) :
   Set.Finite {x : ℚ | D.eval x ≠ 0 ∧ N.eval x / D.eval x = x'} := by
 refine ((N - Polynomial.C x' * D).roots.toFinset.finite_toSet).subset fun x ⟨hD, hdiv⟩ => ?_
 simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
   Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
 have h1 : N.eval x = x' * D.eval x := (div_eq_iff hD).mp hdiv
 linarith
end FinitenessHelpers
section PadicValuationBridge
open IsDedekindDomain.HeightOneSpectrum WithZero Multiplicative
def w7 (E : WeierstrassCurve ℚ) (p : ℕ) : Prop :=
 p.Prime ∧ ∀ (q : ℕ) [Fact q.Prime],
   let W := (E.baseChange ℚ_[q]).minimal ℤ_[q]
   if q = p then W.HasMultiplicativeReduction ℤ_[q] else W.HasGoodReduction ℤ_[q]
lemma w3 (q : ℕ) [Fact q.Prime] {x : ℤ_[q]} (hx : IsUnit x) :
   x.valuation = 0 := by
 have hnorm : ‖x‖ = 1 := PadicInt.isUnit_iff.mp hx
 have h1 := PadicInt.norm_eq_zpow_neg_valuation hx.ne_zero
 rw [hnorm] at h1
 have hqgt : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_lt
 by_contra hne
 have hpos : (0 : ℤ) < (x.valuation : ℤ) := by omega
 have hlt : (q : ℝ) ^ (-(x.valuation : ℤ)) < 1 := by
   rw [zpow_neg, inv_lt_one_iff₀]
   right
   exact one_lt_zpow₀ hqgt hpos
 linarith
lemma wm (q : ℕ) [Fact q.Prime] {z : ℤ} (hz : z ≠ 0) :
   (z : ℤ_[q]).valuation = padicValInt q z := by
 have hz' : (z : ℤ_[q]) ≠ 0 := Int.cast_ne_zero.mpr hz
 have hiff : ∀ n : ℕ, n ≤ (z : ℤ_[q]).valuation ↔ n ≤ padicValInt q z := by
   intro n
   rw [← PadicInt.norm_le_pow_iff_le_valuation (z : ℤ_[q]) hz' n,
     PadicInt.norm_int_le_pow_iff_dvd, padicValInt]
   rw [show (q : ℤ) ^ n = ((q ^ n : ℕ) : ℤ) by push_cast; rfl, Int.natCast_dvd,
     padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hz)]
 exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)
lemma wq (q : ℕ) [Fact q.Prime] (k : ℕ) (z : ℤ) :
   (q : ℤ) ^ k ∣ z ↔ (q : ℤ_[q]) ^ k ∣ (z : ℤ_[q]) := by
 rw [← PadicInt.norm_int_le_pow_iff_dvd, PadicInt.norm_le_pow_iff_mem_span_pow,
   Ideal.mem_span_singleton]
lemma wo {E : WeierstrassCurve ℚ} [E.IsElliptic]
   {W : WeierstrassCurve ℤ} {C : VariableChange ℚ} (hW : W.baseChange ℚ = C • E)
   (q : ℕ) [Fact q.Prime] :
   ∃ (m : ℕ) (u₀ : ℤ_[q]ˣ),
     let W_min := (E.baseChange ℚ_[q]).minimal ℤ_[q]
     let I := W_min.integralModel ℤ_[q]
     ((W.Δ : ℤ_[q]) = (q : ℤ_[q]) ^ (12 * m) * (u₀ : ℤ_[q]) ^ 12 * I.Δ) ∧
     ((W.c₄ : ℤ_[q]) = (q : ℤ_[q]) ^ (4 * m) * (u₀ : ℤ_[q]) ^ 4 * I.c₄) ∧
     ((W.c₆ : ℤ_[q]) = (q : ℤ_[q]) ^ (6 * m) * (u₀ : ℤ_[q]) ^ 6 * I.c₆) := by
 let v := IsDiscreteValuationRing.maximalIdeal ℤ_[q]
 let W_min := (E.baseChange ℚ_[q]).minimal ℤ_[q]
 let I := W_min.integralModel ℤ_[q]
 let C_min := (E.baseChange ℚ_[q]).exists_isMinimal ℤ_[q] |>.choose
 have hW_min_eq : W_min = C_min • (E.baseChange ℚ_[q]) := rfl
 have hWq : W.baseChange ℚ_[q] = (C.baseChange ℚ_[q]) • (E.baseChange ℚ_[q]) := by
   have h1 := congr_arg (WeierstrassCurve.map · (algebraMap ℚ ℚ_[q])) hW
   have hleft : (W.baseChange ℚ).map (algebraMap ℚ ℚ_[q]) = W.baseChange ℚ_[q] := by
     ext <;> simp [WeierstrassCurve.baseChange]
   have hright : (C • E).map (algebraMap ℚ ℚ_[q]) = (C.baseChange ℚ_[q]) • (E.baseChange ℚ_[q]) := by
     ext <;> simp [WeierstrassCurve.baseChange, VariableChange.baseChange, variableChange_def,
       VariableChange.map]
   rw [← hleft, h1, hright]
 let C_q : VariableChange ℚ_[q] := C.baseChange ℚ_[q] * C_min⁻¹
 have hrel : W.baseChange ℚ_[q] = C_q • W_min := by
   rw [hWq, hW_min_eq, ← mul_smul, mul_assoc, inv_mul_cancel, mul_one]
 have hWint : WeierstrassCurve.IsIntegral ℤ_[q] (W.baseChange ℚ_[q]) := by
   refine ⟨W.map (Int.castRingHom ℤ_[q]), ?_⟩
   ext <;> simp [WeierstrassCurve.baseChange]
 have hle_val : valuation ℚ_[q] v (W.baseChange ℚ_[q]).Δ ≤ valuation ℚ_[q] v W_min.Δ := by
   have hmax := (inferInstance : W_min.IsMinimal ℤ_[q]).val_Δ_maximal
   have hCq_int : WeierstrassCurve.IsIntegral ℤ_[q] (C_q • W_min) := hrel ▸ hWint
   have hcmp := hmax.2 hCq_int
   dsimp only at hcmp
   rw [one_smul] at hcmp
   have h1 := valuation_Δ_aux_eq_of_isIntegral ℤ_[q] (C_q • W_min)
   have h2 := valuation_Δ_aux_eq_of_isIntegral ℤ_[q] W_min
   have hle : valuation_Δ_aux ℤ_[q] (C_q • W_min) ≤ valuation_Δ_aux ℤ_[q] W_min :=
     le_of_not_gt fun hlt => not_le_of_gt hlt (hcmp hlt.le)
   change (valuation_Δ_aux ℤ_[q] (C_q • W_min)).1 ≤ (valuation_Δ_aux ℤ_[q] W_min).1 at hle
   rw [h1, h2, ← hrel] at hle
   exact hle
 have hΔ_min_ne : W_min.Δ ≠ 0 := by
   rw [hW_min_eq, variableChange_Δ]
   refine mul_ne_zero (pow_ne_zero 12 C_min.u⁻¹.ne_zero) ?_
   rw [WeierstrassCurve.baseChange, map_Δ]
   exact (RingHom.injective (algebraMap ℚ ℚ_[q])).ne_iff' (map_zero _) |>.mpr
     (E.coe_Δ' ▸ E.Δ'.ne_zero)
 have hval_u_le : valuation ℚ_[q] v (↑C_q.u⁻¹ : ℚ_[q]) ≤ 1 := by
   rw [hrel, variableChange_Δ, map_mul, map_pow] at hle_val
   have hpos : 0 < valuation ℚ_[q] v W_min.Δ :=
     zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hΔ_min_ne)
   have h12 : (valuation ℚ_[q] v (↑C_q.u⁻¹ : ℚ_[q])) ^ 12 ≤ 1 := by
     by_contra hgt
     push Not at hgt
     have hmul : valuation ℚ_[q] v W_min.Δ <
         (valuation ℚ_[q] v (↑C_q.u⁻¹ : ℚ_[q])) ^ 12 * valuation ℚ_[q] v W_min.Δ := by
       simpa using mul_lt_mul_of_pos_right hgt hpos
     exact not_lt_of_ge hle_val hmul
   by_contra hgt
   push Not at hgt
   have hpow : (1 : ℤᵐ⁰) < (valuation ℚ_[q] v (↑C_q.u⁻¹ : ℚ_[q])) ^ 12 := by
     simpa using pow_lt_pow_left₀ hgt zero_le_one (by norm_num : 12 ≠ 0)
   exact not_lt_of_ge h12 hpow
 have hnorm_le : ‖(↑C_q.u⁻¹ : ℚ_[q])‖ ≤ 1 := by
   by_contra hgt
   push Not at hgt
   have hinv_lt : ‖(C_q.u : ℚ_[q])‖ < 1 := by
     have : ‖(C_q.u : ℚ_[q])‖ * ‖(↑C_q.u⁻¹ : ℚ_[q])‖ = 1 := by
       rw [← norm_mul, Units.mul_inv, norm_one]
     nlinarith [norm_nonneg (C_q.u : ℚ_[q])]
   let cu : ℤ_[q] := ⟨(C_q.u : ℚ_[q]), hinv_lt.le⟩
   have hcu_val : valuation ℚ_[q] v (C_q.u : ℚ_[q]) < 1 := by
     change valuation ℚ_[q] v (algebraMap ℤ_[q] ℚ_[q] cu) < 1
     rw [valuation_lt_one_iff_mem]
     change cu ∈ IsLocalRing.maximalIdeal ℤ_[q]
     rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
     exact (PadicInt.norm_lt_one_iff_dvd cu).mp hinv_lt
   have hprod : valuation ℚ_[q] v (C_q.u : ℚ_[q]) * valuation ℚ_[q] v (↑C_q.u⁻¹ : ℚ_[q]) = 1 := by
     rw [← map_mul, Units.mul_inv, map_one]
   have hlt1 : valuation ℚ_[q] v (C_q.u : ℚ_[q]) * valuation ℚ_[q] v (↑C_q.u⁻¹ : ℚ_[q]) < 1 :=
     calc _ ≤ valuation ℚ_[q] v (C_q.u : ℚ_[q]) * 1 := mul_le_mul_right hval_u_le _
       _ < 1 := by simpa using hcu_val
   exact hlt1.ne hprod
 let z : ℤ_[q] := ⟨(↑C_q.u⁻¹ : ℚ_[q]), hnorm_le⟩
 have hz_ne : z ≠ 0 := fun h0 => C_q.u⁻¹.ne_zero (congr_arg Subtype.val h0)
 have hz_eq : (↑C_q.u⁻¹ : ℚ_[q]) =
     ((q : ℤ_[q]) ^ z.valuation * (PadicInt.unitCoeff hz_ne : ℤ_[q]) : ℤ_[q]) := by
   have hspec := congr_arg Subtype.val (PadicInt.unitCoeff_spec hz_ne)
   change (z : ℚ_[q]) = _
   rw [hspec, PadicInt.coe_mul, PadicInt.coe_mul, mul_comm]
 refine ⟨z.valuation, PadicInt.unitCoeff hz_ne, ?_, ?_, ?_⟩
 · apply Subtype.val_injective
   have h1 : ((W.Δ : ℤ_[q]) : ℚ_[q]) = (W.baseChange ℚ_[q]).Δ := by
     simp [WeierstrassCurve.baseChange, map_Δ]
   change ((W.Δ : ℤ_[q]) : ℚ_[q]) = _
   rw [h1, hrel, variableChange_Δ, ← integralModel_Δ_eq ℤ_[q] W_min, hz_eq]
   change _ = ((q : ℤ_[q]) ^ (12 * z.valuation) * (PadicInt.unitCoeff hz_ne : ℤ_[q]) ^ 12 *
     (integralModel ℤ_[q] W_min).Δ : ℚ_[q])
   push_cast
   change _ = (q : ℚ_[q]) ^ (12 * z.valuation) * ((PadicInt.unitCoeff hz_ne : ℤ_[q]) : ℚ_[q]) ^ 12 *
     (algebraMap ℤ_[q] ℚ_[q]) (integralModel ℤ_[q] W_min).Δ
   ring
 · apply Subtype.val_injective
   have h1 : ((W.c₄ : ℤ_[q]) : ℚ_[q]) = (W.baseChange ℚ_[q]).c₄ := by
     simp [WeierstrassCurve.baseChange, map_c₄]
   change ((W.c₄ : ℤ_[q]) : ℚ_[q]) = _
   rw [h1, hrel, variableChange_c₄, ← integralModel_c₄_eq ℤ_[q] W_min, hz_eq]
   change _ = ((q : ℤ_[q]) ^ (4 * z.valuation) * (PadicInt.unitCoeff hz_ne : ℤ_[q]) ^ 4 *
     (integralModel ℤ_[q] W_min).c₄ : ℚ_[q])
   push_cast
   change _ = (q : ℚ_[q]) ^ (4 * z.valuation) * ((PadicInt.unitCoeff hz_ne : ℤ_[q]) : ℚ_[q]) ^ 4 *
     (algebraMap ℤ_[q] ℚ_[q]) (integralModel ℤ_[q] W_min).c₄
   ring
 · apply Subtype.val_injective
   have h1 : ((W.c₆ : ℤ_[q]) : ℚ_[q]) = (W.baseChange ℚ_[q]).c₆ := by
     simp [WeierstrassCurve.baseChange, map_c₆]
   change ((W.c₆ : ℤ_[q]) : ℚ_[q]) = _
   rw [h1, hrel, variableChange_c₆, ← integralModel_c₆_eq ℤ_[q] W_min, hz_eq]
   change _ = ((q : ℤ_[q]) ^ (6 * z.valuation) * (PadicInt.unitCoeff hz_ne : ℤ_[q]) ^ 6 *
     (integralModel ℤ_[q] W_min).c₆ : ℚ_[q])
   push_cast
   change _ = (q : ℚ_[q]) ^ (6 * z.valuation) * ((PadicInt.unitCoeff hz_ne : ℤ_[q]) : ℚ_[q]) ^ 6 *
     (algebraMap ℤ_[q] ℚ_[q]) (integralModel ℤ_[q] W_min).c₆
   ring
lemma isUnit_integralModel_Δ_of_good (q : ℕ) [Fact q.Prime] {W_min : WeierstrassCurve ℚ_[q]}
   (hgood : W_min.HasGoodReduction ℤ_[q]) :
   IsUnit (W_min.integralModel ℤ_[q]).Δ := by
 rw [PadicInt.isUnit_iff]
 by_contra hne
 have hlt : ‖(W_min.integralModel ℤ_[q]).Δ‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) hne
 have hval_lt : valuation ℚ_[q] (IsDiscreteValuationRing.maximalIdeal ℤ_[q]) W_min.Δ < 1 := by
   rw [← integralModel_Δ_eq ℤ_[q], valuation_lt_one_iff_mem]
   change (W_min.integralModel ℤ_[q]).Δ ∈ IsLocalRing.maximalIdeal ℤ_[q]
   rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
   exact (PadicInt.norm_lt_one_iff_dvd _).mp hlt
 exact hval_lt.ne hgood.goodReduction
lemma wa {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : ℕ}
   (hcond : w7 E p)
   {W : WeierstrassCurve ℤ} {C : VariableChange ℚ} (hW : W.baseChange ℚ = C • E)
   (q : ℕ) [Fact q.Prime] (hqp : q ≠ p) :
   ∃ m : ℕ, padicValInt q W.Δ = 12 * m ∧ (q : ℤ) ^ (4 * m) ∣ W.c₄ ∧ (q : ℤ) ^ (6 * m) ∣ W.c₆ := by
 have hgood : ((E.baseChange ℚ_[q]).minimal ℤ_[q]).HasGoodReduction ℤ_[q] := by
   have h := hcond.2 q
   simpa [hqp] using h
 obtain ⟨m, u₀, hΔ, hc₄, hc₆⟩ := wo hW q
 have hWΔ_ne : W.Δ ≠ 0 := by
   intro h0
   have h1 : (W.baseChange ℚ).Δ = 0 := by simp [WeierstrassCurve.baseChange, map_Δ, h0]
   rw [hW, variableChange_Δ] at h1
   exact mul_ne_zero (pow_ne_zero 12 C.u⁻¹.ne_zero) (E.coe_Δ' ▸ E.Δ'.ne_zero) h1
 set I := ((E.baseChange ℚ_[q]).minimal ℤ_[q]).integralModel ℤ_[q]
 have hIΔ_unit : IsUnit I.Δ := isUnit_integralModel_Δ_of_good q hgood
 have hIΔ_val : I.Δ.valuation = 0 := w3 q hIΔ_unit
 have hu_val : ((u₀ : ℤ_[q]) ^ 12).valuation = 0 :=
   w3 q (u₀.isUnit.pow 12)
 refine ⟨m, ?_, ?_, ?_⟩
 · rw [← wm q hWΔ_ne, hΔ]
   have hmul_ne : (u₀ : ℤ_[q]) ^ 12 * I.Δ ≠ 0 := mul_ne_zero (u₀.isUnit.pow 12).ne_zero hIΔ_unit.ne_zero
   rw [mul_assoc, PadicInt.valuation_p_pow_mul (12 * m) _ hmul_ne,
     PadicInt.valuation_mul (u₀.isUnit.pow 12).ne_zero hIΔ_unit.ne_zero, hu_val, hIΔ_val, add_zero, add_zero]
 · rw [wq q (4 * m) W.c₄, hc₄, mul_assoc]
   exact dvd_mul_right _ _
 · rw [wq q (6 * m) W.c₆, hc₆, mul_assoc]
   exact dvd_mul_right _ _
lemma ws {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : ℕ}
   (hcond : w7 E p)
   {W : WeierstrassCurve ℤ} {C : VariableChange ℚ} (hW : W.baseChange ℚ = C • E) :
   ∃ m : ℕ, 12 * m + 1 ≤ padicValInt p W.Δ ∧ W.c₄ ≠ 0 ∧ padicValInt p W.c₄ = 4 * m := by
 have : Fact p.Prime := ⟨hcond.1⟩
 have hmult : ((E.baseChange ℚ_[p]).minimal ℤ_[p]).HasMultiplicativeReduction ℤ_[p] := by
   have h := hcond.2 p
   simpa using h
 obtain ⟨m, u₀, hΔ, hc₄, _⟩ := wo hW p
 have hWΔ_ne : W.Δ ≠ 0 := by
   intro h0
   have h1 : (W.baseChange ℚ).Δ = 0 := by simp [WeierstrassCurve.baseChange, map_Δ, h0]
   rw [hW, variableChange_Δ] at h1
   exact mul_ne_zero (pow_ne_zero 12 C.u⁻¹.ne_zero) (E.coe_Δ' ▸ E.Δ'.ne_zero) h1
 set I := ((E.baseChange ℚ_[p]).minimal ℤ_[p]).integralModel ℤ_[p]
 have hIΔ_ne : I.Δ ≠ 0 := by
   intro h0
   have hW0 : (W.Δ : ℤ_[p]) = 0 := by rw [hΔ, h0, mul_zero]
   exact hWΔ_ne (Int.cast_eq_zero.mp hW0)
 have hIΔ_val_pos : 1 ≤ I.Δ.valuation := by
   have hbad := hmult.badReduction
   rw [← integralModel_Δ_eq ℤ_[p], valuation_lt_one_iff_mem] at hbad
   change I.Δ ∈ IsLocalRing.maximalIdeal ℤ_[p] at hbad
   rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hbad
   have hlt : ‖I.Δ‖ < 1 := (PadicInt.norm_lt_one_iff_dvd I.Δ).mpr hbad
   have h1 := PadicInt.norm_eq_zpow_neg_valuation hIΔ_ne
   by_contra h0
   have hveq : I.Δ.valuation = 0 := by omega
   rw [hveq] at h1
   simp at h1
   linarith
 have hIc4_unit : IsUnit I.c₄ := by
   rw [PadicInt.isUnit_iff]
   by_contra hne
   have hlt : ‖I.c₄‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) hne
   have hval_lt : valuation ℚ_[p] (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
       ((E.baseChange ℚ_[p]).minimal ℤ_[p]).c₄ < 1 := by
     rw [← integralModel_c₄_eq ℤ_[p], valuation_lt_one_iff_mem]
     change I.c₄ ∈ IsLocalRing.maximalIdeal ℤ_[p]
     rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
     exact (PadicInt.norm_lt_one_iff_dvd I.c₄).mp hlt
   exact hval_lt.ne hmult.multiplicativeReduction
 have hWc4_ne : W.c₄ ≠ 0 := by
   intro h0
   have h1 : (W.c₄ : ℤ_[p]) = 0 := by simp [h0]
   rw [hc₄] at h1
   have hp_ne : (p : ℤ_[p]) ^ (4 * m) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hcond.1.ne_zero)
   exact mul_ne_zero (mul_ne_zero hp_ne (u₀.isUnit.pow 4).ne_zero) hIc4_unit.ne_zero h1
 have hIc4_val : I.c₄.valuation = 0 := w3 p hIc4_unit
 have hu4_val : ((u₀ : ℤ_[p]) ^ 4).valuation = 0 :=
   w3 p (u₀.isUnit.pow 4)
 have hu12_val : ((u₀ : ℤ_[p]) ^ 12).valuation = 0 :=
   w3 p (u₀.isUnit.pow 12)
 refine ⟨m, ?_, hWc4_ne, ?_⟩
 · rw [← wm p hWΔ_ne, hΔ]
   have hmul_ne : (u₀ : ℤ_[p]) ^ 12 * I.Δ ≠ 0 := mul_ne_zero (u₀.isUnit.pow 12).ne_zero hIΔ_ne
   rw [mul_assoc, PadicInt.valuation_p_pow_mul (12 * m) _ hmul_ne,
     PadicInt.valuation_mul (u₀.isUnit.pow 12).ne_zero hIΔ_ne, hu12_val, zero_add]
   omega
 · rw [← wm p hWc4_ne, hc₄]
   have hmul_ne : (u₀ : ℤ_[p]) ^ 4 * I.c₄ ≠ 0 := mul_ne_zero (u₀.isUnit.pow 4).ne_zero hIc4_unit.ne_zero
   rw [mul_assoc, PadicInt.valuation_p_pow_mul (4 * m) _ hmul_ne,
     PadicInt.valuation_mul (u₀.isUnit.pow 4).ne_zero hIc4_unit.ne_zero, hu4_val, hIc4_val, add_zero, add_zero]
private lemma w04 : ∀ x : ZMod (2 ^ 4), IsUnit x → x ^ 4 = 1 := by decide
private lemma w0d : ∀ x : ZMod (2 ^ 2), IsUnit x → x ^ 6 = 1 := by decide
private lemma w0F : ∀ x : ZMod 2, x = 1 ∨ x = 0 := by decide
private lemma w05 :
   ∀ x : ZMod (2 ^ 4), ZMod.castHom (by norm_num : 2 ∣ 2 ^ 4) (ZMod 2) x = 1 →
     ZMod.castHom (by norm_num : 2 ^ 2 ∣ 2 ^ 4) (ZMod (2 ^ 2)) x = 1 ∨
     ZMod.castHom (by norm_num : 2 ^ 2 ∣ 2 ^ 4) (ZMod (2 ^ 2)) x = 3 := by decide
private lemma w06 :
   ∀ x : ZMod (2 ^ 4), ZMod.castHom (by norm_num : 2 ∣ 2 ^ 4) (ZMod 2) x = 0 →
     ∃ k : ZMod (2 ^ 4), x = 2 * k := by decide
lemma Wq {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : ℕ}
   (hcond : w7 E p) (hp2 : p ≠ 2)
   {W : WeierstrassCurve ℤ} {C : VariableChange ℚ} (hW : W.baseChange ℚ = C • E) :
   ∃ (m : ℕ) (c4' c6' : ℤ),
     padicValInt 2 W.Δ = 12 * m ∧
     W.c₄ = 2 ^ (4 * m) * c4' ∧
     W.c₆ = 2 ^ (6 * m) * c6' ∧
     ((¬ (2 : ℤ) ∣ c4' ∧ c6' % 4 = 3) ∨ (16 : ℤ) ∣ c4') := by
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 obtain ⟨m, u₀, hΔ, hc₄, hc₆⟩ := wo hW 2
 have hgood : ((E.baseChange ℚ_[2]).minimal ℤ_[2]).HasGoodReduction ℤ_[2] := by
   have h := hcond.2 2
   simpa [hp2.symm] using h
 have hWΔ_ne : W.Δ ≠ 0 := by
   intro h0
   have h1 : (W.baseChange ℚ).Δ = 0 := by simp [WeierstrassCurve.baseChange, map_Δ, h0]
   rw [hW, variableChange_Δ] at h1
   exact mul_ne_zero (pow_ne_zero 12 C.u⁻¹.ne_zero) (E.coe_Δ' ▸ E.Δ'.ne_zero) h1
 set I := ((E.baseChange ℚ_[2]).minimal ℤ_[2]).integralModel ℤ_[2]
 have hIΔ_unit : IsUnit I.Δ := isUnit_integralModel_Δ_of_good 2 hgood
 have hIΔ_val : I.Δ.valuation = 0 := w3 2 hIΔ_unit
 have hu12_val : ((u₀ : ℤ_[2]) ^ 12).valuation = 0 :=
   w3 2 (u₀.isUnit.pow 12)
 have hΔ_val : padicValInt 2 W.Δ = 12 * m := by
   rw [← wm 2 hWΔ_ne, hΔ]
   have hmul_ne : (u₀ : ℤ_[2]) ^ 12 * I.Δ ≠ 0 := mul_ne_zero (u₀.isUnit.pow 12).ne_zero hIΔ_unit.ne_zero
   rw [mul_assoc, PadicInt.valuation_p_pow_mul (12 * m) _ hmul_ne,
     PadicInt.valuation_mul (u₀.isUnit.pow 12).ne_zero hIΔ_unit.ne_zero, hu12_val, hIΔ_val, add_zero, add_zero]
 have hdvd4 : (2 : ℤ) ^ (4 * m) ∣ W.c₄ := by
   have h := (wq 2 (4 * m) W.c₄).mpr (by rw [hc₄, mul_assoc]; exact dvd_mul_right _ _)
   simpa using h
 have hdvd6 : (2 : ℤ) ^ (6 * m) ∣ W.c₆ := by
   have h := (wq 2 (6 * m) W.c₆).mpr (by rw [hc₆, mul_assoc]; exact dvd_mul_right _ _)
   simpa using h
 obtain ⟨c4', hc4'⟩ := hdvd4
 obtain ⟨c6', hc6'⟩ := hdvd6
 refine ⟨m, c4', c6', hΔ_val, hc4', hc6', ?_⟩
 have h2_ne : (2 : ℤ_[2]) ≠ 0 := by norm_num
 have hc4_padic : (c4' : ℤ_[2]) = (u₀ : ℤ_[2]) ^ 4 * I.c₄ := by
   have h1 : (2 : ℤ_[2]) ^ (4 * m) * (c4' : ℤ_[2]) =
       (2 : ℤ_[2]) ^ (4 * m) * ((u₀ : ℤ_[2]) ^ 4 * I.c₄) := by
     have hcast : (W.c₄ : ℤ_[2]) = (2 : ℤ_[2]) ^ (4 * m) * (c4' : ℤ_[2]) := by
       rw [hc4']; push_cast; rfl
     rw [← hcast, hc₄, mul_assoc]; norm_cast
   exact mul_left_cancel₀ (pow_ne_zero _ h2_ne) h1
 have hc6_padic : (c6' : ℤ_[2]) = (u₀ : ℤ_[2]) ^ 6 * I.c₆ := by
   have h1 : (2 : ℤ_[2]) ^ (6 * m) * (c6' : ℤ_[2]) =
       (2 : ℤ_[2]) ^ (6 * m) * ((u₀ : ℤ_[2]) ^ 6 * I.c₆) := by
     have hcast : (W.c₆ : ℤ_[2]) = (2 : ℤ_[2]) ^ (6 * m) * (c6' : ℤ_[2]) := by
       rw [hc6']; push_cast; rfl
     rw [← hcast, hc₆, mul_assoc]; norm_cast
   exact mul_left_cancel₀ (pow_ne_zero _ h2_ne) h1
 let φ : ℤ_[2] →+* ZMod (2 ^ 4) := PadicInt.toZModPow 4
 have hu4_eq : (φ (u₀ : ℤ_[2])) ^ 4 = 1 := w04 _ (u₀.isUnit.map φ)
 have hφc4 : (c4' : ZMod (2 ^ 4)) = φ I.c₄ := by
   have h := congr_arg φ hc4_padic
   simp only [map_intCast, map_mul, map_pow, hu4_eq, one_mul] at h
   exact h
 let ψ : ℤ_[2] →+* ZMod (2 ^ 2) := PadicInt.toZModPow 2
 have hu6_eq : (ψ (u₀ : ℤ_[2])) ^ 6 = 1 := w0d _ (u₀.isUnit.map ψ)
 have hψc6 : (c6' : ZMod (2 ^ 2)) = ψ I.c₆ := by
   have h := congr_arg ψ hc6_padic
   simp only [map_intCast, map_mul, map_pow, hu6_eq, one_mul] at h
   exact h
 have hφc4_eq : φ I.c₄ = (φ I.a₁ ^ 2 + 4 * φ I.a₂) ^ 2 - 24 * (2 * φ I.a₄ + φ I.a₁ * φ I.a₃) := by
   simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
     map_sub, map_add, map_mul, map_pow, map_ofNat]
 have hφc6_eq : φ I.c₆ = -(φ I.a₁ ^ 2 + 4 * φ I.a₂) ^ 3 +
     36 * (φ I.a₁ ^ 2 + 4 * φ I.a₂) * (2 * φ I.a₄ + φ I.a₁ * φ I.a₃) -
     216 * (φ I.a₃ ^ 2 + 4 * φ I.a₆) := by
   simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
     map_sub, map_add, map_neg, map_mul, map_pow, map_ofNat]
 rcases w0F (ZMod.castHom (by norm_num : 2 ∣ 2 ^ 4) (ZMod 2) (φ I.a₁)) with hodd | heven
 · left
   have hc4_odd : ZMod.castHom (by norm_num : 2 ∣ 2 ^ 4) (ZMod 2) (c4' : ZMod (2 ^ 4)) ≠ 0 := by
     rw [hφc4, hφc4_eq]
     simp only [map_sub, map_pow, map_add, map_mul, map_ofNat, hodd]
     have h4z : (4 : ZMod 2) = 0 := rfl
     have h24z : (24 : ZMod 2) = 0 := rfl
     rw [h4z, h24z]; ring_nf; norm_num
   have hc6_mod4 : (c6' : ZMod (2 ^ 2)) = 3 := by
     have hcomp : ZMod.castHom (by norm_num : 2 ^ 2 ∣ 2 ^ 4) (ZMod (2 ^ 2)) (φ I.c₆) = ψ I.c₆ :=
       congr_arg (fun f => f I.c₆) (PadicInt.zmod_cast_comp_toZModPow 2 4 (by norm_num : 2 ≤ 4))
     rw [hψc6, ← hcomp, hφc6_eq]
     simp only [map_sub, map_add, map_neg, map_pow, map_mul, map_ofNat]
     have h4z : (4 : ZMod (2 ^ 2)) = 0 := rfl
     have h36z : (36 : ZMod (2 ^ 2)) = 0 := rfl
     have h216z : (216 : ZMod (2 ^ 2)) = 0 := rfl
     rw [h4z, h36z, h216z]
     rcases w05 (φ I.a₁) hodd with h | h <;> rw [h] <;> ring_nf <;> rfl
   constructor
   · intro h2
     apply hc4_odd
     rw [map_intCast]
     exact (ZMod.intCast_zmod_eq_zero_iff_dvd c4' 2).mpr (by simpa using h2)
   · have h5 : ((4 : ℕ) : ℤ) ∣ (c6' - 3) := by
       rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
       simpa [show (2 ^ 2 : ℕ) = 4 by norm_num] using sub_eq_zero.mpr hc6_mod4
     omega
 · right
   obtain ⟨k, hk⟩ := w06 (φ I.a₁) heven
   have hc4_zero : (c4' : ZMod (2 ^ 4)) = 0 := by
     rw [hφc4, hφc4_eq, hk]
     have h16 : (16 : ZMod (2 ^ 4)) = 0 := by decide
     have hcalc : ((2 * k) ^ 2 + 4 * φ I.a₂) ^ 2 - 24 * (2 * φ I.a₄ + 2 * k * φ I.a₃) =
         16 * (k ^ 4 + 2 * k ^ 2 * φ I.a₂ + φ I.a₂ ^ 2 - 3 * φ I.a₄ - 3 * k * φ I.a₃) := by ring
     rw [hcalc, h16, zero_mul]
   have h16 : ((16 : ℕ) : ℤ) ∣ c4' :=
     (ZMod.intCast_zmod_eq_zero_iff_dvd c4' 16).mp (by simpa [show (2 ^ 4 : ℕ) = 16 by norm_num] using hc4_zero)
   simpa using h16
end PadicValuationBridge
end S1
section S2
section GoodReductionTorsion
open scoped Classical
variable {q : ℕ} [Fact q.Prime]
lemma w1 (a b : ℚ_[q]) : ‖a + b‖ ≤ max ‖a‖ ‖b‖ :=
 Padic.nonarchimedean a b
lemma wb (a b : ℚ_[q]) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
 simpa [sub_eq_add_neg, norm_neg] using Padic.nonarchimedean a (-b)
private lemma w2 {x y B : ℝ} (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hyB : y ≤ B) :
   x * y ≤ B :=
 (mul_le_mul_of_nonneg_right hx1 hy0).trans (by rwa [one_mul])
lemma wF (W : WeierstrassCurve ℚ_[q]) [W.IsIntegral ℤ_[q]] :
   ‖W.a₁‖ ≤ 1 ∧ ‖W.a₂‖ ≤ 1 ∧ ‖W.a₃‖ ≤ 1 ∧ ‖W.a₄‖ ≤ 1 ∧ ‖W.a₆‖ ≤ 1 := by
 refine ⟨?_, ?_, ?_, ?_, ?_⟩
 · rw [← integralModel_a₁_eq ℤ_[q] W]; exact (W.integralModel ℤ_[q]).a₁.2
 · rw [← integralModel_a₂_eq ℤ_[q] W]; exact (W.integralModel ℤ_[q]).a₂.2
 · rw [← integralModel_a₃_eq ℤ_[q] W]; exact (W.integralModel ℤ_[q]).a₃.2
 · rw [← integralModel_a₄_eq ℤ_[q] W]; exact (W.integralModel ℤ_[q]).a₄.2
 · rw [← integralModel_a₆_eq ℤ_[q] W]; exact (W.integralModel ℤ_[q]).a₆.2
lemma w9 {W : WeierstrassCurve ℚ_[q]} [W.IsIntegral ℤ_[q]]
   {x y : ℚ_[q]} (heq : W.toAffine.Equation x y) (hx : ‖x‖ ≤ 1) : ‖y‖ ≤ 1 := by
 obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₆⟩ := wF W
 by_contra hgt
 push Not at hgt
 rw [equation_iff] at heq
 have hy2 : ‖y‖ < ‖y ^ 2‖ := by rw [norm_pow]; nlinarith
 have h1 : ‖W.a₁ * x * y‖ < ‖y ^ 2‖ := by
   rw [norm_mul, norm_mul, norm_pow]
   have : ‖W.a₁‖ * ‖x‖ ≤ 1 := by nlinarith [norm_nonneg W.a₁, norm_nonneg x]
   nlinarith [norm_nonneg y]
 have h2 : ‖W.a₃ * y‖ < ‖y ^ 2‖ := by
   rw [norm_mul, norm_pow]; nlinarith [norm_nonneg y]
 have hlhs_le : ‖W.a₁ * x * y + W.a₃ * y‖ < ‖y ^ 2‖ :=
   lt_of_le_of_lt (w1 _ _) (max_lt h1 h2)
 have hlhs : ‖y ^ 2 + W.a₁ * x * y + W.a₃ * y‖ = ‖y ^ 2‖ := by
   rw [add_assoc, Padic.add_eq_max_of_ne hlhs_le.ne', max_eq_left hlhs_le.le]
 have hrhs_le : ‖x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆‖ ≤ 1 := by
   have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
   have hx3 : ‖x ^ 3‖ ≤ 1 := by rw [norm_pow]; nlinarith [norm_nonneg x]
   have t1 : ‖W.a₂ * x ^ 2‖ ≤ 1 := by rw [norm_mul, norm_pow]; nlinarith [norm_nonneg W.a₂, norm_nonneg x]
   have t2 : ‖W.a₄ * x‖ ≤ 1 := by rw [norm_mul]; nlinarith [norm_nonneg W.a₄, norm_nonneg x]
   calc _ ≤ max ‖x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x‖ ‖W.a₆‖ := w1 _ _
     _ ≤ max (max ‖x ^ 3 + W.a₂ * x ^ 2‖ ‖W.a₄ * x‖) ‖W.a₆‖ :=
         max_le_max_right _ (w1 _ _)
     _ ≤ max (max (max ‖x ^ 3‖ ‖W.a₂ * x ^ 2‖) ‖W.a₄ * x‖) ‖W.a₆‖ :=
         max_le_max_right _ (max_le_max_right _ (w1 _ _))
     _ ≤ 1 := max_le (max_le (max_le hx3 t1) t2) ha₆
 rw [heq] at hlhs
 linarith
lemma wn {W : WeierstrassCurve ℚ_[q]} [W.IsIntegral ℤ_[q]]
   {x y : ℚ_[q]} (heq : W.toAffine.Equation x y) (hx : 1 < ‖x‖) :
   ‖y‖ ^ 2 = ‖x‖ ^ 3 ∧ y ≠ 0 ∧ 0 < ‖-x / y‖ ∧ ‖-x / y‖ < 1 ∧ ‖-1 / y‖ = ‖-x / y‖ ^ 3 := by
 obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₆⟩ := wF W
 rw [equation_iff] at heq
 have hx0 : 0 < ‖x‖ := by linarith
 have hx2 : ‖x‖ < ‖x‖ ^ 2 := by nlinarith
 have hx3 : ‖x‖ ^ 2 < ‖x‖ ^ 3 := by nlinarith
 have hrhs : ‖x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆‖ = ‖x‖ ^ 3 := by
   have t1 : ‖W.a₂ * x ^ 2‖ < ‖x ^ 3‖ := by
     rw [norm_mul, norm_pow, norm_pow]; nlinarith [norm_nonneg (x ^ 2)]
   have t2 : ‖W.a₄ * x‖ < ‖x ^ 3‖ := by
     rw [norm_mul, norm_pow]; nlinarith [norm_nonneg x]
   have t3 : ‖W.a₆‖ < ‖x ^ 3‖ := by rw [norm_pow]; nlinarith
   have hrem : ‖W.a₂ * x ^ 2 + W.a₄ * x + W.a₆‖ < ‖x ^ 3‖ := by
     calc _ ≤ max ‖W.a₂ * x ^ 2 + W.a₄ * x‖ ‖W.a₆‖ := w1 _ _
       _ ≤ max (max ‖W.a₂ * x ^ 2‖ ‖W.a₄ * x‖) ‖W.a₆‖ := max_le_max_right _ (w1 _ _)
       _ < ‖x ^ 3‖ := max_lt (max_lt t1 t2) t3
   have hre : x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ = x ^ 3 + (W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) := by ring
   rw [hre, Padic.add_eq_max_of_ne hrem.ne', max_eq_left hrem.le, norm_pow]
 have hxy : ‖x‖ < ‖y‖ := by
   by_contra hle
   push Not at hle
   have h1 : ‖y ^ 2‖ ≤ ‖x‖ ^ 2 := by rw [norm_pow]; nlinarith [norm_nonneg y]
   have h2 : ‖W.a₁ * x * y‖ ≤ ‖x‖ ^ 2 := by
     rw [norm_mul, norm_mul]
     have : ‖W.a₁‖ * ‖x‖ ≤ ‖x‖ := by nlinarith [norm_nonneg W.a₁]
     nlinarith [norm_nonneg y]
   have h3 : ‖W.a₃ * y‖ ≤ ‖x‖ ^ 2 := by
     rw [norm_mul]; nlinarith [norm_nonneg y]
   have hlhs : ‖y ^ 2 + W.a₁ * x * y + W.a₃ * y‖ ≤ ‖x‖ ^ 2 := by
     calc _ ≤ max ‖y ^ 2 + W.a₁ * x * y‖ ‖W.a₃ * y‖ := w1 _ _
       _ ≤ max (max ‖y ^ 2‖ ‖W.a₁ * x * y‖) ‖W.a₃ * y‖ := max_le_max_right _ (w1 _ _)
       _ ≤ ‖x‖ ^ 2 := max_le (max_le h1 h2) h3
   rw [heq, hrhs] at hlhs
   linarith
 have hlhs : ‖y ^ 2 + W.a₁ * x * y + W.a₃ * y‖ = ‖y‖ ^ 2 := by
   have h1 : ‖W.a₁ * x * y‖ < ‖y ^ 2‖ := by
     rw [norm_mul, norm_mul, norm_pow]
     have : ‖W.a₁‖ * ‖x‖ ≤ ‖x‖ := by nlinarith [norm_nonneg W.a₁]
     nlinarith [norm_nonneg y]
   have h2 : ‖W.a₃ * y‖ < ‖y ^ 2‖ := by
     rw [norm_mul, norm_pow]; nlinarith [norm_nonneg y]
   have hrem : ‖W.a₁ * x * y + W.a₃ * y‖ < ‖y ^ 2‖ :=
     lt_of_le_of_lt (w1 _ _) (max_lt h1 h2)
   rw [add_assoc, Padic.add_eq_max_of_ne hrem.ne', max_eq_left hrem.le, norm_pow]
 have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 3 := by rw [← hlhs, heq, hrhs]
 have hy_pos : 0 < ‖y‖ := by linarith
 have hy_ne : y ≠ 0 := norm_pos_iff.mp hy_pos
 have hz_pos : 0 < ‖-x / y‖ := by
   rw [norm_div, norm_neg]; exact div_pos hx0 hy_pos
 have hz_lt : ‖-x / y‖ < 1 := by
   rw [norm_div, norm_neg, div_lt_one hy_pos]; exact hxy
 have hw_eq : ‖-1 / y‖ = ‖-x / y‖ ^ 3 := by
   rw [norm_div, norm_neg, norm_one, norm_div, norm_neg, div_pow]
   field_simp [hy_pos.ne']
   linarith
 exact ⟨hsq, hy_ne, hz_pos, hz_lt, hw_eq⟩
noncomputable def zCoord {W : WeierstrassCurve ℚ_[q]} : W.toAffine.Point → ℚ_[q]
 | .zero => 0
 | .some x y _ => -x / y
def wC {W : WeierstrassCurve ℚ_[q]} : W.toAffine.Point → Prop
 | .zero => True
 | .some x _ _ => 1 < ‖x‖
lemma wW {W : WeierstrassCurve ℚ_[q]} [W.IsIntegral ℤ_[q]]
   {P : W.toAffine.Point} (hP : wC P) :
   wC (-P) ∧ ‖zCoord (-P) + zCoord P‖ ≤ ‖zCoord P‖ ^ 2 := by
 obtain ⟨ha₁, _, ha₃, _, _⟩ := wF W
 rcases P with _ | ⟨x, y, h⟩
 · have h0 : -(Point.zero : W.toAffine.Point) = .zero := neg_zero
   rw [h0]; exact ⟨trivial, by simp [zCoord]⟩
 · change 1 < ‖x‖ at hP
   obtain ⟨hsq, hy_ne, hz_pos, hz_lt, hw_eq⟩ := wn h.1 hP
   have hneg_in : wC (-Point.some x y h) := hP
   refine ⟨hneg_in, ?_⟩
   set z := -x / y
   set w := -1 / y
   have hneg_y : W.toAffine.negY x y = -y * (1 - W.a₁ * z - W.a₃ * w) := by
     simp only [negY, z, w]
     field_simp [hy_ne]; ring
   have hsub_lt : ‖W.a₁ * z + W.a₃ * w‖ ≤ ‖z‖ := by
     have h1 : ‖W.a₁ * z‖ ≤ ‖z‖ := by rw [norm_mul]; nlinarith [norm_nonneg z]
     have hz2 : ‖z‖ ^ 2 ≤ ‖z‖ := by nlinarith
     have h2 : ‖W.a₃ * w‖ ≤ ‖z‖ := by
       rw [norm_mul, hw_eq]
       have : ‖z‖ ^ 3 ≤ ‖z‖ := by nlinarith
       nlinarith [norm_nonneg W.a₃]
     exact (w1 _ _).trans (max_le h1 h2)
   have hden_norm : ‖1 - W.a₁ * z - W.a₃ * w‖ = 1 := by
     have hre : 1 - W.a₁ * z - W.a₃ * w = 1 + (-(W.a₁ * z + W.a₃ * w)) := by ring
     have hlt : ‖-(W.a₁ * z + W.a₃ * w)‖ < ‖(1 : ℚ_[q])‖ := by
       rw [norm_neg, norm_one]; exact lt_of_le_of_lt hsub_lt hz_lt
     rw [hre, Padic.add_eq_max_of_ne hlt.ne', max_eq_left hlt.le, norm_one]
   have hden_ne : 1 - W.a₁ * z - W.a₃ * w ≠ 0 := by
     intro h0; rw [h0, norm_zero] at hden_norm; norm_num at hden_norm
   change ‖-x / W.toAffine.negY x y + z‖ ≤ ‖z‖ ^ 2
   have hsum : -x / W.toAffine.negY x y + z =
       -z * (W.a₁ * z + W.a₃ * w) / (1 - W.a₁ * z - W.a₃ * w) := by
     rw [hneg_y]
     have hxz : -x = z * y := by simp only [z]; field_simp [hy_ne]
     rw [hxz]
     have h1 : z * y / (-y * (1 - W.a₁ * z - W.a₃ * w)) = -z / (1 - W.a₁ * z - W.a₃ * w) := by
       rw [div_eq_div_iff (mul_ne_zero (neg_ne_zero.mpr hy_ne) hden_ne) hden_ne]; ring
     rw [h1, div_add' _ _ _ hden_ne]; ring
   rw [hsum, norm_div, hden_norm, div_one, norm_mul, norm_neg]
   nlinarith [norm_nonneg z]
private lemma WZ {W : WeierstrassCurve ℚ_[q]} [W.IsIntegral ℤ_[q]]
   {x₁ y₁ x₂ y₂ : ℚ_[q]}
   (hs₁ : W.toAffine.Nonsingular x₁ y₁) (hs₂ : W.toAffine.Nonsingular x₂ y₂)
   (h₁ : 1 < ‖x₁‖) (h₂ : 1 < ‖x₂‖)
   (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
   let z₁ := -x₁ / y₁
   let w₁ := -1 / y₁
   let z₂ := -x₂ / y₂
   let w₂ := -1 / y₂
   let ρ := max ‖z₁‖ ‖z₂‖
   ∃ α β : ℚ_[q], ‖α‖ ≤ ρ ^ 2 ∧ ‖β‖ ≤ ρ ^ 3 ∧ β ≠ 0 ∧
     w₁ = α * z₁ + β ∧ w₂ = α * z₂ + β ∧
     W.toAffine.slope x₁ x₂ y₁ y₂ = α / β := by
 obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₆⟩ := wF W
 obtain ⟨_, hy₁_ne, hz₁_pos, hz₁_lt, hw₁_eq⟩ := wn hs₁.1 h₁
 obtain ⟨_, hy₂_ne, _, hz₂_lt, hw₂_eq⟩ := wn hs₂.1 h₂
 set z₁ := -x₁ / y₁
 set w₁ := -1 / y₁
 set z₂ := -x₂ / y₂
 set w₂ := -1 / y₂
 set ρ := max ‖z₁‖ ‖z₂‖
 have hρ_pos : 0 < ρ := lt_of_lt_of_le hz₁_pos (le_max_left _ _)
 have hρ_lt : ρ < 1 := max_lt hz₁_lt hz₂_lt
 have hz₁_le : ‖z₁‖ ≤ ρ := le_max_left _ _
 have hz₂_le : ‖z₂‖ ≤ ρ := le_max_right _ _
 have hw₁_le : ‖w₁‖ ≤ ρ ^ 3 := by rw [hw₁_eq]; gcongr
 have hw₂_le : ‖w₂‖ ≤ ρ ^ 3 := by rw [hw₂_eq]; gcongr
 have hw₁_ne : w₁ ≠ 0 := div_ne_zero (by norm_num) hy₁_ne
 have hw₂_ne : w₂ ≠ 0 := div_ne_zero (by norm_num) hy₂_ne
 have hx₁_eq : x₁ = z₁ / w₁ := by simp only [z₁, w₁]; field_simp [hy₁_ne]
 have hy₁_eq : y₁ = -1 / w₁ := by simp only [w₁]; field_simp [hy₁_ne]
 have hx₂_eq : x₂ = z₂ / w₂ := by simp only [z₂, w₂]; field_simp [hy₂_ne]
 have hy₂_eq : y₂ = -1 / w₂ := by simp only [w₂]; field_simp [hy₂_ne]
 have heq₁_zw : z₁ ^ 3 + W.a₁ * z₁ * w₁ + W.a₂ * z₁ ^ 2 * w₁ + W.a₃ * w₁ ^ 2 +
     W.a₄ * z₁ * w₁ ^ 2 + W.a₆ * w₁ ^ 3 - w₁ = 0 := by
   have h := (equation_iff x₁ y₁).mp hs₁.1
   rw [hx₁_eq, hy₁_eq] at h
   field_simp [hw₁_ne] at h
   linear_combination -h
 have heq₂_zw : z₂ ^ 3 + W.a₁ * z₂ * w₂ + W.a₂ * z₂ ^ 2 * w₂ + W.a₃ * w₂ ^ 2 +
     W.a₄ * z₂ * w₂ ^ 2 + W.a₆ * w₂ ^ 3 - w₂ = 0 := by
   have h := (equation_iff x₂ y₂).mp hs₂.1
   rw [hx₂_eq, hy₂_eq] at h
   field_simp [hw₂_ne] at h
   linear_combination -h
 set N := z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2 + W.a₁ * w₁ + W.a₂ * (z₁ + z₂) * w₁ + W.a₄ * w₁ ^ 2
 set D := 1 - W.a₁ * z₂ - W.a₂ * z₂ ^ 2 - W.a₃ * (w₁ + w₂) - W.a₄ * z₂ * (w₁ + w₂) -
     W.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)
 have hND : (w₁ - w₂) * D = (z₁ - z₂) * N := by
   simp only [N, D]; linear_combination -(heq₁_zw - heq₂_zw)
 have hρ2 : ρ ^ 3 ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ_pos.le hρ_lt.le (by norm_num)
 have hρ4 : ρ ^ 4 ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ_pos.le hρ_lt.le (by norm_num)
 have hρ6 : ρ ^ 6 ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ_pos.le hρ_lt.le (by norm_num)
 have hN_le : ‖N‖ ≤ ρ ^ 2 := by
   have h1 : ‖z₁ ^ 2‖ ≤ ρ ^ 2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hz₁_le 2
   have h2 : ‖z₁ * z₂‖ ≤ ρ ^ 2 := by
     rw [norm_mul, sq]; exact mul_le_mul hz₁_le hz₂_le (norm_nonneg _) hρ_pos.le
   have h3 : ‖z₂ ^ 2‖ ≤ ρ ^ 2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hz₂_le 2
   have h4 : ‖W.a₁ * w₁‖ ≤ ρ ^ 2 := by
     rw [norm_mul]; exact w2 ha₁ (norm_nonneg _) (hw₁_le.trans hρ2)
   have h5 : ‖W.a₂ * (z₁ + z₂) * w₁‖ ≤ ρ ^ 2 := by
     rw [norm_mul, norm_mul]
     have hz12 : ‖z₁ + z₂‖ ≤ ρ := (w1 _ _).trans (max_le hz₁_le hz₂_le)
     have h5a : ‖W.a₂‖ * ‖z₁ + z₂‖ ≤ 1 :=
       (w2 ha₂ (norm_nonneg _) hz12).trans hρ_lt.le
     exact w2 h5a (norm_nonneg _) (hw₁_le.trans hρ2)
   have h6 : ‖W.a₄ * w₁ ^ 2‖ ≤ ρ ^ 2 := by
     rw [norm_mul, norm_pow]
     have hw1sq : ‖w₁‖ ^ 2 ≤ ρ ^ 2 := by
       calc ‖w₁‖ ^ 2 ≤ (ρ ^ 3) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw₁_le 2
         _ = ρ ^ 6 := by ring
         _ ≤ ρ ^ 2 := hρ6
     exact w2 ha₄ (sq_nonneg _) hw1sq
   have s1 := (w1 _ _).trans (max_le h1 h2)
   have s2 := (w1 _ _).trans (max_le s1 h3)
   have s3 := (w1 _ _).trans (max_le s2 h4)
   have s4 := (w1 _ _).trans (max_le s3 h5)
   exact (w1 _ _).trans (max_le s4 h6)
 have hD_norm : ‖D‖ = 1 := by
   set R := W.a₁ * z₂ + W.a₂ * z₂ ^ 2 + W.a₃ * (w₁ + w₂) + W.a₄ * z₂ * (w₁ + w₂) +
       W.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)
   have hD_eq : D = 1 + (-R) := by simp only [D, R]; ring
   have hρ2_le : ρ ^ 2 ≤ ρ := by simpa [pow_one] using pow_le_pow_of_le_one hρ_pos.le hρ_lt.le (by norm_num : 1 ≤ 2)
   have hw12 : ‖w₁ + w₂‖ ≤ ρ ^ 3 := (w1 _ _).trans (max_le hw₁_le hw₂_le)
   have h1 : ‖W.a₁ * z₂‖ ≤ ρ := by rw [norm_mul]; exact w2 ha₁ (norm_nonneg _) hz₂_le
   have h2 : ‖W.a₂ * z₂ ^ 2‖ ≤ ρ := by
     rw [norm_mul, norm_pow]
     exact w2 ha₂ (sq_nonneg _)
       ((pow_le_pow_left₀ (norm_nonneg _) hz₂_le 2).trans hρ2_le)
   have h3 : ‖W.a₃ * (w₁ + w₂)‖ ≤ ρ := by
     rw [norm_mul]; exact w2 ha₃ (norm_nonneg _) (hw12.trans (hρ2.trans hρ2_le))
   have h4 : ‖W.a₄ * z₂ * (w₁ + w₂)‖ ≤ ρ := by
     rw [norm_mul, norm_mul]
     have h4a : ‖W.a₄‖ * ‖z₂‖ ≤ 1 := (w2 ha₄ (norm_nonneg _) hz₂_le).trans hρ_lt.le
     exact w2 h4a (norm_nonneg _) (hw12.trans (hρ2.trans hρ2_le))
   have h5 : ‖W.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)‖ ≤ ρ := by
     have p1 : ‖w₁ ^ 2‖ ≤ ρ ^ 6 := by
       rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) hw₁_le 2).trans_eq (by ring)
     have p2 : ‖w₁ * w₂‖ ≤ ρ ^ 6 := by
       rw [norm_mul]; exact (mul_le_mul hw₁_le hw₂_le (norm_nonneg _) (pow_nonneg hρ_pos.le 3)).trans_eq (by ring)
     have p3 : ‖w₂ ^ 2‖ ≤ ρ ^ 6 := by
       rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) hw₂_le 2).trans_eq (by ring)
     have p123 : ‖w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2‖ ≤ ρ ^ 6 :=
       (w1 _ _).trans (max_le ((w1 _ _).trans (max_le p1 p2)) p3)
     rw [norm_mul]; exact w2 ha₆ (norm_nonneg _) (p123.trans (hρ6.trans hρ2_le))
   have hR_le : ‖R‖ ≤ ρ := by
     have s1 := (w1 _ _).trans (max_le h1 h2)
     have s2 := (w1 _ _).trans (max_le s1 h3)
     have s3 := (w1 _ _).trans (max_le s2 h4)
     exact (w1 _ _).trans (max_le s3 h5)
   have hR_lt : ‖-R‖ < ‖(1 : ℚ_[q])‖ := by rw [norm_neg, norm_one]; exact lt_of_le_of_lt hR_le hρ_lt
   rw [hD_eq, Padic.add_eq_max_of_ne hR_lt.ne', max_eq_left hR_lt.le, norm_one]
 have hD_ne : D ≠ 0 := by intro h0; rw [h0, norm_zero] at hD_norm; norm_num at hD_norm
 set α := N / D
 set β := w₁ - α * z₁
 have hα_le : ‖α‖ ≤ ρ ^ 2 := by rw [norm_div, hD_norm, div_one]; exact hN_le
 have hβ_le : ‖β‖ ≤ ρ ^ 3 := by
   have hαz : ‖α * z₁‖ ≤ ρ ^ 3 := by
     rw [norm_mul]; exact (mul_le_mul hα_le hz₁_le (norm_nonneg _) (sq_nonneg _)).trans_eq (by ring)
   exact (wb _ _).trans (max_le hw₁_le hαz)
 have hline1 : w₁ = α * z₁ + β := by simp [β]
 have hline2 : w₂ = α * z₂ + β := by
   have h2 : (w₁ - w₂) * D = (α * (z₁ - z₂)) * D := by
     rw [hND]; simp only [α]; field_simp [hD_ne]
   have h3 : w₁ - w₂ = α * (z₁ - z₂) := mul_right_cancel₀ hD_ne h2
   linear_combination -h3 + hline1
 have hβ_ne : β ≠ 0 := by
   intro hβ0
   have hw1a : w₁ = α * z₁ := by rw [hline1, hβ0, add_zero]
   have hw2a : w₂ = α * z₂ := by rw [hline2, hβ0, add_zero]
   have hα_ne : α ≠ 0 := fun h0 => hw₁_ne (by rw [hw1a, h0, zero_mul])
   have hx_eq : x₁ = x₂ := by
     have hz1_ne : z₁ ≠ 0 := norm_pos_iff.mp hz₁_pos
     have hz2_ne : z₂ ≠ 0 := div_ne_zero (neg_ne_zero.mpr (by
       intro h0; rw [h0, norm_zero] at h₂; norm_num at h₂)) hy₂_ne
     rw [hx₁_eq, hx₂_eq, hw1a, hw2a]; field_simp [hα_ne, hz1_ne, hz2_ne]
   have hy_ne_neg : y₁ ≠ W.toAffine.negY x₂ y₂ := fun hy => hxy ⟨hx_eq, hy⟩
   have hy_eq : y₁ = y₂ := Y_eq_of_Y_ne hs₁.1 hs₂.1 hx_eq hy_ne_neg
   have hz_eq : z₂ = z₁ := by simp [z₁, z₂, hx_eq, hy_eq]
   have hw_eq' : w₂ = w₁ := by simp [w₁, w₂, hy_eq]
   have htan : (2 * y₁ + W.a₁ * x₁ + W.a₃) * w₁ ^ 2 = w₁ * D - z₁ * N := by
     rw [hx₁_eq, hy₁_eq]
     field_simp [hw₁_ne]
     simp only [N, D, hz_eq, hw_eq']
     linear_combination 3 * heq₁_zw
   have hzero : w₁ * D - z₁ * N = 0 := by
     have hαD : α * D = N := div_mul_cancel₀ N hD_ne
     have hβ_def : w₁ - α * z₁ = 0 := hβ0
     linear_combination D * hβ_def + z₁ * hαD
   rw [hzero] at htan
   have h2y0 : 2 * y₁ + W.a₁ * x₁ + W.a₃ = 0 := by
     rcases mul_eq_zero.mp htan with h | h
     · exact h
     · exact absurd h (pow_ne_zero 2 hw₁_ne)
   apply hy_ne_neg
   rw [← hx_eq, ← hy_eq, negY]
   linear_combination h2y0
 have hslope : W.toAffine.slope x₁ x₂ y₁ y₂ = α / β := by
   by_cases hx : x₁ = x₂
   · have hy_ne_neg : y₁ ≠ W.toAffine.negY x₂ y₂ := fun hy => hxy ⟨hx, hy⟩
     have hy_eq : y₁ = y₂ := Y_eq_of_Y_ne hs₁.1 hs₂.1 hx hy_ne_neg
     have hz_eq : z₂ = z₁ := by simp [z₁, z₂, hx, hy_eq]
     have hw_eq' : w₂ = w₁ := by simp [w₁, w₂, hy_eq]
     rw [slope_of_Y_ne hx hy_ne_neg]
     have hden_eq : (y₁ - W.toAffine.negY x₁ y₁) * w₁ ^ 2 = β * D := by
       have h1 : y₁ - W.toAffine.negY x₁ y₁ = 2 * y₁ + W.a₁ * x₁ + W.a₃ := by
         simp [negY]; ring
       rw [h1, hx₁_eq, hy₁_eq]
       have h2 : (-2 + W.a₁ * z₁ + W.a₃ * w₁) * w₁ = w₁ * D - z₁ * N := by
         simp only [N, D, hz_eq, hw_eq']
         linear_combination 3 * heq₁_zw
       have h3 : α * D = N := div_mul_cancel₀ N hD_ne
       have hβ_def : β = w₁ - α * z₁ := rfl
       have h4 : w₁ * D - z₁ * N = β * D := by linear_combination -D * hβ_def + z₁ * h3
       field_simp [hw₁_ne]
       linear_combination h2 + h4
     have hnum_eq : (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) * w₁ ^ 2 = α * D := by
       rw [hx₁_eq, hy₁_eq]
       have h3 : α * D = N := div_mul_cancel₀ N hD_ne
       rw [h3]
       simp only [N, hz_eq]
       field_simp [hw₁_ne]; ring
     have hden_ne : y₁ - W.toAffine.negY x₁ y₁ ≠ 0 := by
       rw [← hx, ← hy_eq] at hy_ne_neg; exact sub_ne_zero.mpr hy_ne_neg
     rw [div_eq_div_iff hden_ne hβ_ne]
     have hmul : (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) * β * (w₁ ^ 2 * D) =
         α * (y₁ - W.toAffine.negY x₁ y₁) * (w₁ ^ 2 * D) := by
       linear_combination β * D * hnum_eq - α * D * hden_eq
     exact mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hw₁_ne) hD_ne) hmul
   · rw [slope_of_X_ne hx]
     have hx_sub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
     rw [div_eq_div_iff hx_sub hβ_ne]
     have hzw_id2 : (y₁ - y₂) * β * (w₁ * w₂) = α * (x₁ - x₂) * (w₁ * w₂) := by
       rw [hx₁_eq, hy₁_eq, hx₂_eq, hy₂_eq]
       field_simp [hw₁_ne, hw₂_ne]
       rw [hline1, hline2]; ring
     exact mul_right_cancel₀ (mul_ne_zero hw₁_ne hw₂_ne) hzw_id2
 exact ⟨α, β, hα_le, hβ_le, hβ_ne, hline1, hline2, hslope⟩
private lemma Wv {W : WeierstrassCurve ℚ_[q]} [W.IsIntegral ℤ_[q]]
   {α β : ℚ_[q]} {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
   (hα_le : ‖α‖ ≤ ρ ^ 2) (hβ_le : ‖β‖ ≤ ρ ^ 3) :
   ‖1 + W.a₂ * α + W.a₄ * α ^ 2 + W.a₆ * α ^ 3‖ = 1 ∧
   ‖W.a₁ * α + W.a₂ * β + W.a₃ * α ^ 2 + 2 * W.a₄ * α * β + 3 * W.a₆ * α ^ 2 * β‖ ≤ ρ ^ 2 := by
 obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₆⟩ := wF W
 have hρ2 : ρ ^ 3 ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ_pos.le hρ_lt.le (by norm_num)
 have hρ4 : ρ ^ 4 ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ_pos.le hρ_lt.le (by norm_num)
 have hρ6 : ρ ^ 6 ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ_pos.le hρ_lt.le (by norm_num)
 have hα2_le : ‖α‖ ^ 2 ≤ ρ ^ 2 :=
   (pow_le_pow_left₀ (norm_nonneg _) hα_le 2).trans ((by ring_nf; exact hρ4 : (ρ ^ 2) ^ 2 ≤ ρ ^ 2))
 have hα3_le : ‖α‖ ^ 3 ≤ ρ ^ 2 :=
   (pow_le_pow_left₀ (norm_nonneg _) hα_le 3).trans ((by ring_nf; exact hρ6 : (ρ ^ 2) ^ 3 ≤ ρ ^ 2))
 have hC₃_norm : ‖1 + W.a₂ * α + W.a₄ * α ^ 2 + W.a₆ * α ^ 3‖ = 1 := by
   set R := W.a₂ * α + W.a₄ * α ^ 2 + W.a₆ * α ^ 3
   have h1 : ‖W.a₂ * α‖ ≤ ρ ^ 2 := by rw [norm_mul]; exact w2 ha₂ (norm_nonneg _) hα_le
   have h2 : ‖W.a₄ * α ^ 2‖ ≤ ρ ^ 2 := by
     rw [norm_mul, norm_pow]; exact w2 ha₄ (sq_nonneg _) hα2_le
   have h3 : ‖W.a₆ * α ^ 3‖ ≤ ρ ^ 2 := by
     rw [norm_mul, norm_pow]; exact w2 ha₆ (pow_nonneg (norm_nonneg _) 3) hα3_le
   have hR : ‖R‖ ≤ ρ ^ 2 := (w1 _ _).trans (max_le ((w1 _ _).trans (max_le h1 h2)) h3)
   have hlt : ‖R‖ < ‖(1 : ℚ_[q])‖ := by
     rw [norm_one]
     exact lt_of_le_of_lt hR (pow_lt_one₀ hρ_pos.le hρ_lt (by norm_num))
   have hC3_eq : 1 + W.a₂ * α + W.a₄ * α ^ 2 + W.a₆ * α ^ 3 = 1 + R := by simp only [R]; ring
   rw [hC3_eq, Padic.add_eq_max_of_ne hlt.ne', max_eq_left hlt.le, norm_one]
 have hC₂_le : ‖W.a₁ * α + W.a₂ * β + W.a₃ * α ^ 2 + 2 * W.a₄ * α * β + 3 * W.a₆ * α ^ 2 * β‖ ≤ ρ ^ 2 := by
   have hβ_le1 : ‖β‖ ≤ 1 := hβ_le.trans (pow_le_one₀ hρ_pos.le hρ_lt.le)
   have h1 : ‖W.a₁ * α‖ ≤ ρ ^ 2 := by rw [norm_mul]; exact w2 ha₁ (norm_nonneg _) hα_le
   have h2 : ‖W.a₂ * β‖ ≤ ρ ^ 2 := by rw [norm_mul]; exact w2 ha₂ (norm_nonneg _) (hβ_le.trans hρ2)
   have h3 : ‖W.a₃ * α ^ 2‖ ≤ ρ ^ 2 := by
     rw [norm_mul, norm_pow]; exact w2 ha₃ (sq_nonneg _) hα2_le
   have h4 : ‖2 * W.a₄ * α * β‖ ≤ ρ ^ 2 := by
     have h2n : ‖(2 : ℚ_[q])‖ ≤ 1 := by exact_mod_cast PadicInt.norm_le_one (2 : ℤ_[q])
     rw [norm_mul, norm_mul, norm_mul]
     have h24 : ‖(2 : ℚ_[q])‖ * ‖W.a₄‖ ≤ 1 := w2 h2n (norm_nonneg _) ha₄
     have h24α : ‖(2 : ℚ_[q])‖ * ‖W.a₄‖ * ‖α‖ ≤ ρ ^ 2 := w2 h24 (norm_nonneg _) hα_le
     exact (mul_le_mul_of_nonneg_left hβ_le1 (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))).trans
       (by rwa [mul_one])
   have h5 : ‖3 * W.a₆ * α ^ 2 * β‖ ≤ ρ ^ 2 := by
     have h3n : ‖(3 : ℚ_[q])‖ ≤ 1 := by exact_mod_cast PadicInt.norm_le_one (3 : ℤ_[q])
     rw [norm_mul, norm_mul, norm_mul, norm_pow]
     have h36 : ‖(3 : ℚ_[q])‖ * ‖W.a₆‖ ≤ 1 := w2 h3n (norm_nonneg _) ha₆
     have h36α : ‖(3 : ℚ_[q])‖ * ‖W.a₆‖ * ‖α‖ ^ 2 ≤ ρ ^ 2 := w2 h36 (sq_nonneg _) hα2_le
     exact (mul_le_mul_of_nonneg_left hβ_le1 (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (sq_nonneg _))).trans
       (by rwa [mul_one])
   have s1 := (w1 _ _).trans (max_le h1 h2)
   have s2 := (w1 _ _).trans (max_le s1 h3)
   have s3 := (w1 _ _).trans (max_le s2 h4)
   exact (w1 _ _).trans (max_le s3 h5)
 exact ⟨hC₃_norm, hC₂_le⟩
lemma w09 {W : WeierstrassCurve ℚ_[q]} [W.IsIntegral ℤ_[q]]
   {P₁ P₂ : W.toAffine.Point} (h₁ : wC P₁) (h₂ : wC P₂) :
   wC (P₁ + P₂) ∧
     ‖zCoord (P₁ + P₂) - (zCoord P₁ + zCoord P₂)‖ ≤ (max ‖zCoord P₁‖ ‖zCoord P₂‖) ^ 2 := by
 obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₆⟩ := wF W
 rcases P₁ with _ | ⟨x₁, y₁, hs₁⟩
 · change wC (0 + P₂) ∧ ‖zCoord (0 + P₂) - (0 + zCoord P₂)‖ ≤ (max ‖(0 : ℚ_[q])‖ ‖zCoord P₂‖) ^ 2
   rw [zero_add, zero_add, sub_self, norm_zero]; exact ⟨h₂, sq_nonneg _⟩
 rcases P₂ with _ | ⟨x₂, y₂, hs₂⟩
 · change wC (Point.some x₁ y₁ hs₁ + 0) ∧
     ‖zCoord (Point.some x₁ y₁ hs₁ + 0) - (zCoord (Point.some x₁ y₁ hs₁) + 0)‖ ≤
     (max ‖zCoord (Point.some x₁ y₁ hs₁)‖ ‖(0 : ℚ_[q])‖) ^ 2
   rw [add_zero, add_zero, sub_self, norm_zero]; exact ⟨h₁, sq_nonneg _⟩
 change 1 < ‖x₁‖ at h₁
 change 1 < ‖x₂‖ at h₂
 obtain ⟨_, hy₁_ne, hz₁_pos, hz₁_lt, _⟩ := wn hs₁.1 h₁
 obtain ⟨_, hy₂_ne, _, hz₂_lt, _⟩ := wn hs₂.1 h₂
 set z₁ := -x₁ / y₁
 set w₁ := -1 / y₁
 set z₂ := -x₂ / y₂
 set w₂ := -1 / y₂
 set ρ := max ‖z₁‖ ‖z₂‖
 have hρ_pos : 0 < ρ := lt_of_lt_of_le hz₁_pos (le_max_left _ _)
 have hρ_lt : ρ < 1 := max_lt hz₁_lt hz₂_lt
 have hz₁_le : ‖z₁‖ ≤ ρ := le_max_left _ _
 have hz₂_le : ‖z₂‖ ≤ ρ := le_max_right _ _
 have hw₁_ne : w₁ ≠ 0 := div_ne_zero (by norm_num) hy₁_ne
 have hw₂_ne : w₂ ≠ 0 := div_ne_zero (by norm_num) hy₂_ne
 have hx₁_eq : x₁ = z₁ / w₁ := by simp only [z₁, w₁]; field_simp [hy₁_ne]
 have hy₁_eq : y₁ = -1 / w₁ := by simp only [w₁]; field_simp [hy₁_ne]
 have hx₂_eq : x₂ = z₂ / w₂ := by simp only [z₂, w₂]; field_simp [hy₂_ne]
 by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
 · rw [Point.add_of_Y_eq hxy.1 hxy.2]
   refine ⟨trivial, ?_⟩
   have hP2_eq : Point.some x₁ y₁ hs₁ =
       -Point.some x₂ y₂ hs₂ := by
     simp [Point.neg_some, hxy.1, hxy.2]
   have hneg := (wW (P := Point.some x₂ y₂ hs₂) h₂).2
   rw [← hP2_eq] at hneg
   have hsq_le : ‖z₂‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg z₂) hz₂_le 2
   have hres : ‖z₁ + z₂‖ ≤ ρ ^ 2 := by
     simpa only [zCoord, z₁, z₂] using hneg.trans hsq_le
   change ‖0 - (z₁ + z₂)‖ ≤ ρ ^ 2
   rw [zero_sub, norm_neg]
   exact hres
 rw [Point.add_some hxy]
 obtain ⟨α, β, hα_le, hβ_le, hβ_ne, hline1, hline2, hslope⟩ :=
   WZ hs₁ hs₂ h₁ h₂ hxy
 change w₁ = α * z₁ + β at hline1
 change w₂ = α * z₂ + β at hline2
 obtain ⟨hC₃_norm, hC₂_le⟩ := Wv (W := W) hρ_pos hρ_lt hα_le hβ_le
 set C₃ := 1 + W.a₂ * α + W.a₄ * α ^ 2 + W.a₆ * α ^ 3
 set C₂ := W.a₁ * α + W.a₂ * β + W.a₃ * α ^ 2 + 2 * W.a₄ * α * β + 3 * W.a₆ * α ^ 2 * β
 have hC₃_ne : C₃ ≠ 0 := by intro h0; rw [h0, norm_zero] at hC₃_norm; norm_num at hC₃_norm
 have hρ2 : ρ ^ 3 ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ_pos.le hρ_lt.le (by norm_num)
 have hρ6 : ρ ^ 6 ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ_pos.le hρ_lt.le (by norm_num)
 set ℓ := W.toAffine.slope x₁ x₂ y₁ y₂
 set x₃ := W.toAffine.addX x₁ x₂ ℓ
 set y₃' := W.toAffine.negAddY x₁ x₂ y₁ ℓ
 set y₃ := W.toAffine.addY x₁ x₂ y₁ ℓ
 set z₃' := -z₁ - z₂ - C₂ / C₃
 open Polynomial in
 have hpoly_eq :
     C C₃ * (X - C z₁) * (X - C z₂) * (X - C z₃') =
     C (β ^ 2 / (w₁ * w₂)) * (X - C z₁) * (X - C z₂) * (C (1 - α * x₃) * X - C (β * x₃)) := by
   let L : Polynomial ℚ_[q] := C α * X + C β
   let P : Polynomial ℚ_[q] := X ^ 3 + C W.a₁ * X * L + C W.a₂ * X ^ 2 * L +
       C W.a₃ * L ^ 2 + C W.a₄ * X * L ^ 2 + C W.a₆ * L ^ 3 - L
   have hP_rhs : P = C (β ^ 2 / (w₁ * w₂)) * (X - C z₁) * (X - C z₂) *
       (C (1 - α * x₃) * X - C (β * x₃)) := by
     have hWline : ∀ t : ℚ_[q],
         (ℓ * (t - x₁) + y₁) ^ 2 + W.a₁ * t * (ℓ * (t - x₁) + y₁) + W.a₃ * (ℓ * (t - x₁) + y₁) -
           (t ^ 3 + W.a₂ * t ^ 2 + W.a₄ * t + W.a₆) =
         -(t - x₁) * (t - x₂) * (t - x₃) := by
       have hE1 : y₁ ^ 2 + W.a₁ * x₁ * y₁ + W.a₃ * y₁ - (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆) = 0 :=
         sub_eq_zero.mpr ((equation_iff x₁ y₁).mp hs₁.1)
       have hE2 : y₂ ^ 2 + W.a₁ * x₂ * y₂ + W.a₃ * y₂ - (x₂ ^ 3 + W.a₂ * x₂ ^ 2 + W.a₄ * x₂ + W.a₆) = 0 :=
         sub_eq_zero.mpr ((equation_iff x₂ y₂).mp hs₂.1)
       set K := ℓ * (2 * y₁ + W.a₁ * x₁ + W.a₃) -
           (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) + (x₁ - x₂) * (x₁ - x₃)
       have hident : ∀ t : ℚ_[q],
           ((ℓ * (t - x₁) + y₁) ^ 2 + W.a₁ * t * (ℓ * (t - x₁) + y₁) + W.a₃ * (ℓ * (t - x₁) + y₁) -
             (t ^ 3 + W.a₂ * t ^ 2 + W.a₄ * t + W.a₆)) - (-(t - x₁) * (t - x₂) * (t - x₃)) =
           (y₁ ^ 2 + W.a₁ * x₁ * y₁ + W.a₃ * y₁ - (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆)) +
             K * (t - x₁) := by
         intro t; simp only [K, x₃, addX]; ring
       have hK0 : K = 0 := by
         by_cases hx : x₁ = x₂
         · have hy_ne_neg : y₁ ≠ W.toAffine.negY x₂ y₂ := fun hy => hxy ⟨hx, hy⟩
           have hy_eq : y₁ = y₂ := Y_eq_of_Y_ne hs₁.1 hs₂.1 hx hy_ne_neg
           have hℓ_eq : ℓ = (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) / (2 * y₁ + W.a₁ * x₁ + W.a₃) := by
             simp only [ℓ, slope_of_Y_ne hx hy_ne_neg, negY]
             ring
           have hden_ne : 2 * y₁ + W.a₁ * x₁ + W.a₃ ≠ 0 := by
             intro h0; apply hy_ne_neg
             rw [← hx, ← hy_eq, negY]; linear_combination h0
           simp only [K, hx, sub_self, zero_mul, add_zero, hℓ_eq]
           rw [hx] at hden_ne
           rw [div_mul_cancel₀ _ hden_ne, sub_self]
         · have h2 := hident x₂
           have hline2_val : ℓ * (x₂ - x₁) + y₁ = y₂ := by
             have hℓ_eq : ℓ = (y₁ - y₂) / (x₁ - x₂) := slope_of_X_ne hx
             rw [hℓ_eq]; field_simp [sub_ne_zero.mpr hx]; ring
           rw [hline2_val, hE2, hE1, sub_self, mul_zero, zero_mul, sub_zero, zero_add] at h2
           exact (mul_eq_zero.mp h2.symm).resolve_right (sub_ne_zero.mpr (Ne.symm hx))
       intro t
       have := hident t
       rw [hE1, hK0, zero_mul, add_zero] at this
       exact sub_eq_zero.mp this
     by_contra hne
     have hdiff_ne : P - C (β ^ 2 / (w₁ * w₂)) * (X - C z₁) * (X - C z₂) *
         (C (1 - α * x₃) * X - C (β * x₃)) ≠ 0 := sub_ne_zero.mpr hne
     have hroot : ∀ Z : ℚ_[q], α * Z + β ≠ 0 →
         (P - C (β ^ 2 / (w₁ * w₂)) * (X - C z₁) * (X - C z₂) *
           (C (1 - α * x₃) * X - C (β * x₃))).eval Z = 0 := by
       intro Z hZ
       have hline_pt : ℓ * (Z / (α * Z + β) - x₁) + y₁ = -1 / (α * Z + β) := by
         rw [show ℓ = α / β from hslope, hx₁_eq, hy₁_eq]
         field_simp [hβ_ne, hw₁_ne, hZ]
         rw [hline1]; ring
       have hwl := hWline (Z / (α * Z + β))
       rw [hline_pt] at hwl
       have hPZ : P.eval Z = -(α * Z + β) ^ 3 *
           ((-1 / (α * Z + β)) ^ 2 + W.a₁ * (Z / (α * Z + β)) * (-1 / (α * Z + β)) +
             W.a₃ * (-1 / (α * Z + β)) -
             ((Z / (α * Z + β)) ^ 3 + W.a₂ * (Z / (α * Z + β)) ^ 2 +
               W.a₄ * (Z / (α * Z + β)) + W.a₆)) := by
         simp only [P, L, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
           Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
         set u := α * Z + β
         have hu : u ≠ 0 := hZ
         field_simp [hu]; ring
       rw [Polynomial.eval_sub, hPZ, hwl]
       simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
       rw [hx₁_eq, hx₂_eq]
       field_simp [hZ, hw₁_ne, hw₂_ne]
       rw [hline1, hline2]; ring
     have : Infinite ℚ_[q] := Infinite.of_injective (Nat.cast : ℕ → ℚ_[q]) Nat.cast_injective
     let S : Finset ℚ_[q] :=
       (P - C (β ^ 2 / (w₁ * w₂)) * (X - C z₁) * (X - C z₂) *
         (C (1 - α * x₃) * X - C (β * x₃))).roots.toFinset ∪
       (if α = 0 then ∅ else {-β / α})
     obtain ⟨Z₀, hZ₀⟩ := Infinite.exists_notMem_finset S
     have hZ₀_ne : α * Z₀ + β ≠ 0 := by
       intro h0
       apply hZ₀
       simp only [S, Finset.mem_union]
       right
       by_cases hα0 : α = 0
       · rw [hα0, zero_mul, zero_add] at h0; exact absurd h0 hβ_ne
       · simp only [if_neg hα0, Finset.mem_singleton]
         exact eq_div_of_mul_eq hα0 (by linear_combination h0)
     have hmem : Z₀ ∈ (P - C (β ^ 2 / (w₁ * w₂)) * (X - C z₁) * (X - C z₂) *
         (C (1 - α * x₃) * X - C (β * x₃))).roots.toFinset := by
       rw [Multiset.mem_toFinset, Polynomial.mem_roots hdiff_ne, Polynomial.IsRoot.def]
       exact hroot Z₀ hZ₀_ne
     exact hZ₀ (Finset.mem_union_left _ hmem)
   have hP_exp : P = C C₃ * X ^ 3 + C C₂ * X ^ 2 +
       C (W.a₁ * β + 2 * W.a₃ * α * β + W.a₄ * β ^ 2 + 3 * W.a₆ * α * β ^ 2 - α) * X +
       C (W.a₃ * β ^ 2 + W.a₆ * β ^ 3 - β) := by
     simp only [P, L, C₃, C₂, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
     ring
   have hP_c3 : P.coeff 3 = C₃ := by
     rw [hP_exp]
     simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
       Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
   have hP_c2 : P.coeff 2 = C₂ := by
     rw [hP_exp]
     simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
       Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
   have hrhs_exp :
       C (β ^ 2 / (w₁ * w₂)) * (X - C z₁) * (X - C z₂) * (C (1 - α * x₃) * X - C (β * x₃)) =
       C (β ^ 2 / (w₁ * w₂) * (1 - α * x₃)) * X ^ 3 +
       C (β ^ 2 / (w₁ * w₂) * (-(z₁ + z₂) * (1 - α * x₃) - β * x₃)) * X ^ 2 +
       C (β ^ 2 / (w₁ * w₂) * (z₁ * z₂ * (1 - α * x₃) + (z₁ + z₂) * β * x₃)) * X +
       C (β ^ 2 / (w₁ * w₂) * (-z₁ * z₂ * β * x₃)) := by
     simp only [map_mul, map_sub, map_add, map_neg]
     ring
   have hc3_eq : C₃ = β ^ 2 / (w₁ * w₂) * (1 - α * x₃) := by
     rw [← hP_c3, hP_rhs, hrhs_exp]
     simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
       Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
   have hc2_eq : C₂ = β ^ 2 / (w₁ * w₂) * (-(z₁ + z₂) * (1 - α * x₃) - β * x₃) := by
     rw [← hP_c2, hP_rhs, hrhs_exp]
     simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
       Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
   have hC3_z3 : C₃ * z₃' = β ^ 2 / (w₁ * w₂) * (β * x₃) := by
     simp only [z₃']
     have : C₃ * (-z₁ - z₂ - C₂ / C₃) = -(z₁ + z₂) * C₃ - C₂ := by field_simp [hC₃_ne]; ring
     rw [this, hc3_eq, hc2_eq]; ring
   have hlin : C C₃ * (X - C z₃') =
       C (β ^ 2 / (w₁ * w₂)) * (C (1 - α * x₃) * X - C (β * x₃)) := by
     have : C C₃ * (X - C z₃') = C C₃ * X - C (C₃ * z₃') := by simp [mul_sub]
     rw [this, hC3_z3, hc3_eq]
     simp only [map_mul, map_sub, map_one]; ring
   calc C C₃ * (X - C z₁) * (X - C z₂) * (X - C z₃')
       = (X - C z₁) * (X - C z₂) * (C C₃ * (X - C z₃')) := by ring
     _ = (X - C z₁) * (X - C z₂) * (C (β ^ 2 / (w₁ * w₂)) * (C (1 - α * x₃) * X - C (β * x₃))) := by rw [hlin]
     _ = _ := by ring
 have h1mx3_ne : 1 - α * x₃ ≠ 0 := by
   have hc3 := congr_arg (fun p => p.coeff 3) hpoly_eq
   have hlhs3 : (Polynomial.C C₃ * (Polynomial.X - Polynomial.C z₁) *
       (Polynomial.X - Polynomial.C z₂) * (Polynomial.X - Polynomial.C z₃')).coeff 3 = C₃ := by
     have : Polynomial.C C₃ * (Polynomial.X - Polynomial.C z₁) *
         (Polynomial.X - Polynomial.C z₂) * (Polynomial.X - Polynomial.C z₃') =
         Polynomial.C C₃ * Polynomial.X ^ 3 + Polynomial.C (-C₃ * (z₁ + z₂ + z₃')) * Polynomial.X ^ 2 +
         Polynomial.C (C₃ * (z₁ * z₂ + z₁ * z₃' + z₂ * z₃')) * Polynomial.X +
         Polynomial.C (-C₃ * z₁ * z₂ * z₃') := by
       simp only [map_mul, map_add, map_neg]; ring
     rw [this]
     simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
       Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
   have hrhs3 : (Polynomial.C (β ^ 2 / (w₁ * w₂)) * (Polynomial.X - Polynomial.C z₁) *
       (Polynomial.X - Polynomial.C z₂) * (Polynomial.C (1 - α * x₃) * Polynomial.X - Polynomial.C (β * x₃))).coeff 3 =
       β ^ 2 / (w₁ * w₂) * (1 - α * x₃) := by
     have : Polynomial.C (β ^ 2 / (w₁ * w₂)) * (Polynomial.X - Polynomial.C z₁) *
         (Polynomial.X - Polynomial.C z₂) * (Polynomial.C (1 - α * x₃) * Polynomial.X - Polynomial.C (β * x₃)) =
         Polynomial.C (β ^ 2 / (w₁ * w₂) * (1 - α * x₃)) * Polynomial.X ^ 3 +
         Polynomial.C (β ^ 2 / (w₁ * w₂) * (-(z₁ + z₂) * (1 - α * x₃) - β * x₃)) * Polynomial.X ^ 2 +
         Polynomial.C (β ^ 2 / (w₁ * w₂) * (z₁ * z₂ * (1 - α * x₃) + (z₁ + z₂) * β * x₃)) * Polynomial.X +
         Polynomial.C (β ^ 2 / (w₁ * w₂) * (-z₁ * z₂ * β * x₃)) := by
       simp only [map_mul, map_sub, map_add, map_neg]; ring
     rw [this]
     simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
       Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
   rw [hlhs3, hrhs3] at hc3
   intro h0; rw [h0, mul_zero] at hc3; exact hC₃_ne hc3
 have hy3'_eq : y₃' = (α * x₃ - 1) / β := by
   have hy_def : y₃' = ℓ * (x₃ - x₁) + y₁ := rfl
   rw [hy_def, show ℓ = α / β from hslope, hx₁_eq, hy₁_eq]
   field_simp [hβ_ne, hw₁_ne]; rw [hline1]; ring
 have hy3'_ne : y₃' ≠ 0 := by
   rw [hy3'_eq]
   exact div_ne_zero (fun h => h1mx3_ne (by linear_combination -h)) hβ_ne
 have hz3'_eq : z₃' = -x₃ / y₃' := by
   have hlin : Polynomial.C C₃ * (Polynomial.X - Polynomial.C z₃') =
       Polynomial.C (β ^ 2 / (w₁ * w₂)) * (Polynomial.C (1 - α * x₃) * Polynomial.X - Polynomial.C (β * x₃)) := by
     have hfac : ((Polynomial.X - Polynomial.C z₁) * (Polynomial.X - Polynomial.C z₂)) *
         (Polynomial.C C₃ * (Polynomial.X - Polynomial.C z₃')) =
         ((Polynomial.X - Polynomial.C z₁) * (Polynomial.X - Polynomial.C z₂)) *
         (Polynomial.C (β ^ 2 / (w₁ * w₂)) * (Polynomial.C (1 - α * x₃) * Polynomial.X - Polynomial.C (β * x₃))) := by
       linear_combination hpoly_eq
     exact mul_left_cancel₀ (mul_ne_zero (Polynomial.X_sub_C_ne_zero z₁) (Polynomial.X_sub_C_ne_zero z₂)) hfac
   have hlin_exp : Polynomial.C C₃ * Polynomial.X - Polynomial.C (C₃ * z₃') =
       Polynomial.C (β ^ 2 / (w₁ * w₂) * (1 - α * x₃)) * Polynomial.X -
         Polynomial.C (β ^ 2 / (w₁ * w₂) * (β * x₃)) := by
     simpa only [mul_sub, ← mul_assoc, ← Polynomial.C_mul] using hlin
   have hc1 : C₃ = β ^ 2 / (w₁ * w₂) * (1 - α * x₃) := by
     have h := congr_arg (fun p => p.coeff 1) hlin_exp
     simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X,
       Polynomial.coeff_C] at h
     simpa using h
   have hc0' : C₃ * z₃' = β ^ 2 / (w₁ * w₂) * (β * x₃) := by
     have h := congr_arg (fun p => -(p.coeff 0)) hlin_exp
     simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X,
       Polynomial.coeff_C] at h
     simpa using h
   have hprod : C₃ * (z₃' * (α * x₃ - 1)) = C₃ * (-x₃ * β) := by
     linear_combination (α * x₃ - 1) * hc0' + β * x₃ * hc1
   have hmul : z₃' * (α * x₃ - 1) = -x₃ * β := mul_left_cancel₀ hC₃_ne hprod
   rw [hy3'_eq, div_div_eq_mul_div,
     eq_div_iff (show α * x₃ - 1 ≠ 0 from fun h => h1mx3_ne (by linear_combination -h))]
   linear_combination hmul
 set w₃' := -1 / y₃'
 have hw3'_eq : w₃' = α * z₃' + β := by
   rw [hz3'_eq, hy3'_eq]
   simp only [w₃', hy3'_eq]
   field_simp [hβ_ne, show α * x₃ - 1 ≠ 0 from fun h => h1mx3_ne (by linear_combination -h)]
   ring
 have hz3'_le : ‖z₃'‖ ≤ ρ := by
   have hρ2_le : ρ ^ 2 ≤ ρ := by simpa [pow_one] using pow_le_pow_of_le_one hρ_pos.le hρ_lt.le (by norm_num : 1 ≤ 2)
   have h1 : ‖-z₁ - z₂‖ ≤ ρ := (wb _ _).trans (max_le (by simpa using hz₁_le) hz₂_le)
   have h2 : ‖C₂ / C₃‖ ≤ ρ ^ 2 := by rw [norm_div, hC₃_norm, div_one]; exact hC₂_le
   exact (wb _ _).trans (max_le h1 (h2.trans hρ2_le))
 have hw3'_le : ‖w₃'‖ ≤ ρ ^ 3 := by
   rw [hw3'_eq]
   have h1 : ‖α * z₃'‖ ≤ ρ ^ 3 := by
     rw [norm_mul]; exact (mul_le_mul hα_le hz3'_le (norm_nonneg _) (sq_nonneg _)).trans_eq (by ring)
   exact (w1 _ _).trans (max_le h1 hβ_le)
 have hw3'_ne : w₃' ≠ 0 := div_ne_zero (by norm_num) hy3'_ne
 have hx3_eq_zw : x₃ = z₃' / w₃' := by
   simp only [w₃', hz3'_eq]; field_simp [hy3'_ne]
 have hy3'_eq_w : y₃' = -1 / w₃' := by
   simp only [w₃']; field_simp [hy3'_ne]
 have heq3_zw : w₃' * (1 - W.a₁ * z₃' - W.a₂ * z₃' ^ 2 - W.a₃ * w₃' -
     W.a₄ * z₃' * w₃' - W.a₆ * w₃' ^ 2) = z₃' ^ 3 := by
   have heq3 : W.toAffine.Equation x₃ y₃' :=
     equation_negAdd hs₁.1 hs₂.1 hxy
   rw [equation_iff, hx3_eq_zw, hy3'_eq_w] at heq3
   field_simp [hw3'_ne] at heq3
   linear_combination heq3
 have hfac_norm : ‖1 - W.a₁ * z₃' - W.a₂ * z₃' ^ 2 - W.a₃ * w₃' -
     W.a₄ * z₃' * w₃' - W.a₆ * w₃' ^ 2‖ = 1 := by
   set R := W.a₁ * z₃' + W.a₂ * z₃' ^ 2 + W.a₃ * w₃' + W.a₄ * z₃' * w₃' + W.a₆ * w₃' ^ 2
   have hρ2_le : ρ ^ 2 ≤ ρ := by simpa [pow_one] using pow_le_pow_of_le_one hρ_pos.le hρ_lt.le (by norm_num : 1 ≤ 2)
   have h1 : ‖W.a₁ * z₃'‖ ≤ ρ := by rw [norm_mul]; exact w2 ha₁ (norm_nonneg _) hz3'_le
   have h2 : ‖W.a₂ * z₃' ^ 2‖ ≤ ρ := by
     rw [norm_mul, norm_pow]
     exact w2 ha₂ (sq_nonneg _) ((pow_le_pow_left₀ (norm_nonneg _) hz3'_le 2).trans hρ2_le)
   have h3 : ‖W.a₃ * w₃'‖ ≤ ρ := by
     rw [norm_mul]; exact w2 ha₃ (norm_nonneg _) (hw3'_le.trans (hρ2.trans hρ2_le))
   have h4 : ‖W.a₄ * z₃' * w₃'‖ ≤ ρ := by
     rw [norm_mul, norm_mul]
     have h4a : ‖W.a₄‖ * ‖z₃'‖ ≤ 1 := (w2 ha₄ (norm_nonneg _) hz3'_le).trans hρ_lt.le
     exact w2 h4a (norm_nonneg _) (hw3'_le.trans (hρ2.trans hρ2_le))
   have h5 : ‖W.a₆ * w₃' ^ 2‖ ≤ ρ := by
     rw [norm_mul, norm_pow]
     have hw3sq : ‖w₃'‖ ^ 2 ≤ ρ :=
       ((pow_le_pow_left₀ (norm_nonneg _) hw3'_le 2).trans_eq (by ring)).trans (hρ6.trans hρ2_le)
     exact w2 ha₆ (sq_nonneg _) hw3sq
   have hR : ‖R‖ ≤ ρ := by
     have s1 := (w1 _ _).trans (max_le h1 h2)
     have s2 := (w1 _ _).trans (max_le s1 h3)
     have s3 := (w1 _ _).trans (max_le s2 h4)
     exact (w1 _ _).trans (max_le s3 h5)
   have hlt : ‖-R‖ < ‖(1 : ℚ_[q])‖ := by rw [norm_neg, norm_one]; exact lt_of_le_of_lt hR hρ_lt
   have hre : 1 - W.a₁ * z₃' - W.a₂ * z₃' ^ 2 - W.a₃ * w₃' - W.a₄ * z₃' * w₃' - W.a₆ * w₃' ^ 2 = 1 + (-R) := by
     simp only [R]; ring
   rw [hre, Padic.add_eq_max_of_ne hlt.ne', max_eq_left hlt.le, norm_one]
 have hw3'_norm : ‖w₃'‖ = ‖z₃'‖ ^ 3 := by
   have h := congr_arg norm heq3_zw
   rw [norm_mul, hfac_norm, mul_one, norm_pow] at h
   exact h
 have hz3'_pos : 0 < ‖z₃'‖ := by
   have hwpos : 0 < ‖w₃'‖ := norm_pos_iff.mpr hw3'_ne
   rw [hw3'_norm] at hwpos
   by_contra h0
   have hz0 : ‖z₃'‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
   rw [hz0] at hwpos; norm_num at hwpos
 have hx3_gt : 1 < ‖x₃‖ := by
   rw [hx3_eq_zw, norm_div, hw3'_norm]
   have hz3'_lt1 : ‖z₃'‖ < 1 := lt_of_le_of_lt hz3'_le hρ_lt
   rw [one_lt_div (pow_pos hz3'_pos 3)]
   have hsq_lt : ‖z₃'‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hz3'_lt1 (by norm_num)
   have : ‖z₃'‖ ^ 3 = ‖z₃'‖ ^ 2 * ‖z₃'‖ := by ring
   rw [this]
   simpa [one_mul] using mul_lt_mul_of_pos_right hsq_lt hz3'_pos
 refine ⟨hx3_gt, ?_⟩
 have hs3' : W.toAffine.Nonsingular x₃ y₃' :=
   nonsingular_negAdd hs₁ hs₂ hxy
 have hP3_neg : -Point.some x₃ y₃' hs3' =
     Point.some x₃ y₃ (nonsingular_add hs₁ hs₂ hxy) := by
   simp [Point.neg_some, x₃, y₃, y₃', addY]
 have hneg3 := (wW (P := Point.some x₃ y₃' hs3') hx3_gt).2
 rw [hP3_neg] at hneg3
 change ‖zCoord (Point.some x₃ y₃ _) + (-x₃ / y₃')‖ ≤ ‖-x₃ / y₃'‖ ^ 2 at hneg3
 rw [← hz3'_eq] at hneg3
 have hterm1 : ‖zCoord (Point.some x₃ y₃ _) + z₃'‖ ≤ ρ ^ 2 :=
   hneg3.trans (pow_le_pow_left₀ (norm_nonneg _) hz3'_le 2)
 have hterm2 : ‖z₃' + (z₁ + z₂)‖ ≤ ρ ^ 2 := by
   have : z₃' + (z₁ + z₂) = -(C₂ / C₃) := by simp only [z₃']; ring
   rw [this, norm_neg, norm_div, hC₃_norm, div_one]; exact hC₂_le
 have hsplit : zCoord (Point.some x₃ y₃ (nonsingular_add hs₁ hs₂ hxy)) -
     (z₁ + z₂) = (zCoord (Point.some x₃ y₃ (nonsingular_add hs₁ hs₂ hxy)) + z₃') -
     (z₃' + (z₁ + z₂)) := by ring
 change ‖zCoord (Point.some x₃ y₃ _) - (z₁ + z₂)‖ ≤ ρ ^ 2
 rw [hsplit]
 exact (wb _ _).trans (max_le hterm1 hterm2)
lemma W1 {W : WeierstrassCurve ℚ_[q]} [W.IsIntegral ℤ_[q]]
   {R : W.toAffine.Point} (hR_in : wC R) (hR_ne : R ≠ 0)
   {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓq : ℓ ≠ q) : ℓ • R ≠ 0 := by
 have hz_bounds : 0 < ‖zCoord R‖ ∧ ‖zCoord R‖ < 1 := by
   rcases R with _ | ⟨x, y, h⟩
   · exact absurd rfl hR_ne
   · obtain ⟨_, _, hz_pos, hz_lt, _⟩ := wn h.1 hR_in
     exact ⟨hz_pos, hz_lt⟩
 have hind : ∀ n : ℕ, wC (n • R) ∧ ‖zCoord (n • R)‖ ≤ ‖zCoord R‖ ∧
     ‖zCoord (n • R) - (n : ℚ_[q]) * zCoord R‖ ≤ ‖zCoord R‖ ^ 2 := by
   intro n
   induction n with
   | zero =>
     refine ⟨trivial, by simp [zCoord], by simp [zCoord]⟩
   | succ n ih =>
     obtain ⟨hin, hle, hdiff⟩ := ih
     rw [succ_nsmul]
     obtain ⟨hin', hadd⟩ := w09 hin hR_in
     have hmax : max ‖zCoord (n • R)‖ ‖zCoord R‖ ≤ ‖zCoord R‖ := max_le hle le_rfl
     have hadd' : ‖zCoord (n • R + R) - (zCoord (n • R) + zCoord R)‖ ≤ ‖zCoord R‖ ^ 2 :=
       hadd.trans (pow_le_pow_left₀ (le_max_of_le_right (norm_nonneg _)) hmax 2)
     have hdiff' : ‖zCoord (n • R + R) - ((n + 1 : ℕ) : ℚ_[q]) * zCoord R‖ ≤ ‖zCoord R‖ ^ 2 := by
       have hre : zCoord (n • R + R) - ((n + 1 : ℕ) : ℚ_[q]) * zCoord R =
           (zCoord (n • R + R) - (zCoord (n • R) + zCoord R)) +
           (zCoord (n • R) - (n : ℚ_[q]) * zCoord R) := by push_cast; ring
       rw [hre]
       exact (w1 _ _).trans (max_le hadd' hdiff)
     have hle' : ‖zCoord (n • R + R)‖ ≤ ‖zCoord R‖ := by
       have hre : zCoord (n • R + R) =
           (zCoord (n • R + R) - ((n + 1 : ℕ) : ℚ_[q]) * zCoord R) +
           ((n + 1 : ℕ) : ℚ_[q]) * zCoord R := by ring
       rw [hre]
       have hn1 : ‖((n + 1 : ℕ) : ℚ_[q])‖ ≤ 1 := by exact_mod_cast PadicInt.norm_le_one ((n + 1 : ℕ) : ℤ_[q])
       have h2 : ‖((n + 1 : ℕ) : ℚ_[q]) * zCoord R‖ ≤ ‖zCoord R‖ := by
         rw [norm_mul]; nlinarith [norm_nonneg (zCoord R)]
       exact (w1 _ _).trans (max_le (by nlinarith) h2)
     exact ⟨hin', hle', hdiff'⟩
 intro hzero
 have hspec := (hind ℓ).2.2
 rw [hzero] at hspec
 have hz0 : zCoord (0 : W.toAffine.Point) = 0 := rfl
 rw [hz0, zero_sub, norm_neg, norm_mul] at hspec
 have hℓ_norm : ‖(ℓ : ℚ_[q])‖ = 1 := by
   have hndvd : ¬ (q ∣ ℓ) := by
     intro hd
     rcases hℓ.eq_one_or_self_of_dvd q hd with h1 | heq
     · exact (Fact.out : q.Prime).ne_one h1
     · exact hℓq heq.symm
   have hcop : q.Coprime ℓ := (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hndvd
   exact_mod_cast (PadicInt.norm_natCast_eq_one_iff (p := q) (n := ℓ)).mpr hcop
 rw [hℓ_norm, one_mul] at hspec
 nlinarith
lemma Wi {W : WeierstrassCurve ℚ_[q]} [W.HasGoodReduction ℤ_[q]]
   {x₁ y₁ x₂ y₂ : ℚ_[q]} (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
   (hx₁ : ‖x₁‖ ≤ 1) (hx₂ : ‖x₂‖ ≤ 1)
   (hdx : ‖x₁ - x₂‖ < 1) (hdy : ‖y₁ - y₂‖ < 1) :
   wC (Point.some x₁ y₁ h₁ -
     Point.some x₂ y₂ h₂) := by
 obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₆⟩ := wF W
 have hy₁ : ‖y₁‖ ≤ 1 := w9 h₁.1 hx₁
 have hy₂ : ‖y₂‖ ≤ 1 := w9 h₂.1 hx₂
 rw [sub_eq_add_neg, Point.neg_some]
 set y₂' := W.toAffine.negY x₂ y₂
 by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂'
 · rw [Point.add_of_Y_eq hxy.1 hxy.2]; trivial
 rw [Point.add_some hxy]
 change 1 < ‖W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂')‖
 suffices hsl : 1 < ‖W.toAffine.slope x₁ x₂ y₁ y₂'‖ by
   set ℓ := W.toAffine.slope x₁ x₂ y₁ y₂'
   simp only [addX]
   have hℓ2 : ‖ℓ‖ < ‖ℓ ^ 2‖ := by rw [norm_pow]; nlinarith
   have h1 : ‖W.a₁ * ℓ‖ < ‖ℓ ^ 2‖ := by rw [norm_mul, norm_pow]; nlinarith [norm_nonneg ℓ]
   have h2 : ‖W.a₂‖ < ‖ℓ ^ 2‖ := by rw [norm_pow]; nlinarith
   have h3 : ‖x₁‖ < ‖ℓ ^ 2‖ := by rw [norm_pow]; nlinarith
   have h4 : ‖x₂‖ < ‖ℓ ^ 2‖ := by rw [norm_pow]; nlinarith
   have hrem : ‖W.a₁ * ℓ - W.a₂ - x₁ - x₂‖ < ‖ℓ ^ 2‖ := by
     have s1 := (wb _ _).trans_lt (max_lt h1 h2)
     have s2 := (wb _ _).trans_lt (max_lt s1 h3)
     exact (wb _ _).trans_lt (max_lt s2 h4)
   have hre : ℓ ^ 2 + W.a₁ * ℓ - W.a₂ - x₁ - x₂ = ℓ ^ 2 + (W.a₁ * ℓ - W.a₂ - x₁ - x₂) := by ring
   rw [hre, Padic.add_eq_max_of_ne hrem.ne', max_eq_left hrem.le, norm_pow]
   nlinarith
 have hred_nonsing :
     ‖2 * y₁ + W.a₁ * x₁ + W.a₃‖ = 1 ∨ ‖3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁‖ = 1 := by
   let I := W.integralModel ℤ_[q]
   let x₁_z : ℤ_[q] := ⟨x₁, hx₁⟩
   let y₁_z : ℤ_[q] := ⟨y₁, hy₁⟩
   let res := IsLocalRing.residue ℤ_[q]
   have hI_ell : (W.reduction ℤ_[q]).IsElliptic :=
     (hasGoodReduction_iff_isElliptic_reduction ℤ_[q]).mp inferInstance
   have hI_eq : I.toAffine.Equation x₁_z y₁_z := by
     rw [equation_iff]
     apply Subtype.val_injective
     have h := (equation_iff x₁ y₁).mp h₁.1
     change (y₁_z ^ 2 + I.a₁ * x₁_z * y₁_z + I.a₃ * y₁_z : ℚ_[q]) =
       (x₁_z ^ 3 + I.a₂ * x₁_z ^ 2 + I.a₄ * x₁_z + I.a₆ : ℚ_[q])
     simpa [I, x₁_z, y₁_z, ← integralModel_a₁_eq ℤ_[q] W, ← integralModel_a₂_eq ℤ_[q] W,
       ← integralModel_a₃_eq ℤ_[q] W, ← integralModel_a₄_eq ℤ_[q] W,
       ← integralModel_a₆_eq ℤ_[q] W] using h
   have hred_eq : (W.reduction ℤ_[q]).toAffine.Equation (res x₁_z) (res y₁_z) := by
     rw [equation_iff] at hI_eq ⊢
     have := congr_arg res hI_eq
     simpa [WeierstrassCurve.reduction] using this
   have hred_ns : (W.reduction ℤ_[q]).toAffine.Nonsingular (res x₁_z) (res y₁_z) :=
     (equation_iff_nonsingular (W := (W.reduction ℤ_[q]).toAffine)).mp hred_eq
   rw [nonsingular_iff'] at hred_ns
   rcases hred_ns.2 with hX | hY
   · right
     let dX : ℤ_[q] := 3 * x₁_z ^ 2 + 2 * I.a₂ * x₁_z + I.a₄ - I.a₁ * y₁_z
     have hdX_cast : (dX : ℚ_[q]) = 3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁ := by
       change algebraMap ℤ_[q] ℚ_[q] (3 * x₁_z ^ 2 + 2 * I.a₂ * x₁_z + I.a₄ - I.a₁ * y₁_z) = _
       simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
       rw [integralModel_a₁_eq ℤ_[q] W, integralModel_a₂_eq ℤ_[q] W, integralModel_a₄_eq ℤ_[q] W]
       rfl
     rw [← hdX_cast]
     change ‖dX‖ = 1
     rw [← PadicInt.isUnit_iff]
     by_contra hnu
     have hmem : dX ∈ IsLocalRing.maximalIdeal ℤ_[q] := by
       rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
     have h0 : res dX = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
     apply hX
     have hcalc : res (I.a₁ * y₁_z - (3 * x₁_z ^ 2 + 2 * I.a₂ * x₁_z + I.a₄)) = 0 := by
       have hneg : I.a₁ * y₁_z - (3 * x₁_z ^ 2 + 2 * I.a₂ * x₁_z + I.a₄) = -dX := by
         simp only [dX]; ring
       rw [hneg, map_neg, h0, neg_zero]
     simp only [map_sub, map_add, map_mul, map_pow, map_ofNat] at hcalc
     exact hcalc
   · left
     let dY : ℤ_[q] := 2 * y₁_z + I.a₁ * x₁_z + I.a₃
     have hdY_cast : (dY : ℚ_[q]) = 2 * y₁ + W.a₁ * x₁ + W.a₃ := by
       change algebraMap ℤ_[q] ℚ_[q] (2 * y₁_z + I.a₁ * x₁_z + I.a₃) = _
       simp only [map_add, map_mul, map_ofNat]
       rw [integralModel_a₁_eq ℤ_[q] W, integralModel_a₃_eq ℤ_[q] W]
       rfl
     rw [← hdY_cast]
     change ‖dY‖ = 1
     rw [← PadicInt.isUnit_iff]
     by_contra hnu
     have hmem : dY ∈ IsLocalRing.maximalIdeal ℤ_[q] := by
       rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
     have h0 : res dY = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
     apply hY
     simp only [dY, map_add, map_mul, map_ofNat] at h0
     exact h0
 have hy₂'_le : ‖y₂'‖ ≤ 1 := by
   simp only [y₂', negY]
   have t1 : ‖W.a₁ * x₂‖ ≤ 1 := by rw [norm_mul]; nlinarith [norm_nonneg W.a₁, norm_nonneg x₂]
   exact (wb _ _).trans (max_le ((wb _ _).trans (max_le (by simpa using hy₂) t1)) ha₃)
 have hsum_y_lt : ‖y₁ + y₂' + W.a₁ * x₁ + W.a₃‖ < 1 := by
   have hre : y₁ + y₂' + W.a₁ * x₁ + W.a₃ = (y₁ - y₂) + W.a₁ * (x₁ - x₂) := by
     simp only [y₂', negY]; ring
   rw [hre]
   have t1 : ‖W.a₁ * (x₁ - x₂)‖ < 1 := by rw [norm_mul]; nlinarith [norm_nonneg (x₁ - x₂)]
   exact (w1 _ _).trans_lt (max_lt hdy t1)
 have h2y_lt_of_dY_lt : ‖2 * y₁ + W.a₁ * x₁ + W.a₃‖ < 1 → ‖y₁ - y₂'‖ < 1 := by
   intro hlt
   have hre : y₁ - y₂' = (2 * y₁ + W.a₁ * x₁ + W.a₃) - (y₁ + y₂' + W.a₁ * x₁ + W.a₃) := by ring
   rw [hre]; exact (wb _ _).trans_lt (max_lt hlt hsum_y_lt)
 by_cases hx : x₁ = x₂
 · have hy_ne : y₁ ≠ W.toAffine.negY x₂ y₂' := fun h => hxy ⟨hx, h⟩
   have hy1_eq : y₁ = y₂' := Y_eq_of_Y_ne h₁.1
     ((equation_neg x₂ y₂).mpr h₂.1) hx hy_ne
   rw [slope_of_Y_ne hx hy_ne, norm_div]
   have hden_eq : y₁ - W.toAffine.negY x₁ y₁ = 2 * y₁ + W.a₁ * x₁ + W.a₃ := by
     simp [negY]; ring
   have hden_lt : ‖y₁ - W.toAffine.negY x₁ y₁‖ < 1 := by
     rw [hden_eq]; simpa [← hy1_eq, two_mul] using hsum_y_lt
   have hden_pos : 0 < ‖y₁ - W.toAffine.negY x₁ y₁‖ := by
     rw [norm_pos_iff, sub_ne_zero]
     rw [← hx, ← hy1_eq] at hy_ne
     exact hy_ne
   have hnum_eq_1 : ‖3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁‖ = 1 := by
     rcases hred_nonsing with hY1 | hX1
     · rw [hden_eq] at hden_lt; linarith
     · exact hX1
   rw [hnum_eq_1, one_lt_div hden_pos]
   exact hden_lt
 · rw [slope_of_X_ne hx, norm_div]
   have hdx_pos : 0 < ‖x₁ - x₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
   rcases hred_nonsing with hY1 | hX1
   ·
     have hdy'_1 : ‖y₁ - y₂'‖ = 1 := by
       have hre : y₁ - y₂' = (2 * y₁ + W.a₁ * x₁ + W.a₃) + (-(y₁ + y₂' + W.a₁ * x₁ + W.a₃)) := by ring
       have hlt : ‖-(y₁ + y₂' + W.a₁ * x₁ + W.a₃)‖ < ‖2 * y₁ + W.a₁ * x₁ + W.a₃‖ := by
         rw [norm_neg, hY1]; exact hsum_y_lt
       rw [hre, Padic.add_eq_max_of_ne hlt.ne', max_eq_left hlt.le, hY1]
     rw [hdy'_1, one_lt_div hdx_pos]
     exact hdx
   ·
     have heq_diff : (y₁ - y₂') * (y₁ + y₂' + W.a₁ * x₁ + W.a₃) =
         (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₂') := by
       have e1 := (equation_iff x₁ y₁).mp h₁.1
       have e2 := (equation_iff x₂ y₂').mp
         ((equation_neg x₂ y₂).mpr h₂.1)
       linear_combination e1 - e2
     by_cases hY1' : ‖2 * y₁ + W.a₁ * x₁ + W.a₃‖ = 1
     · have hdy'_1 : ‖y₁ - y₂'‖ = 1 := by
         have hre : y₁ - y₂' = (2 * y₁ + W.a₁ * x₁ + W.a₃) + (-(y₁ + y₂' + W.a₁ * x₁ + W.a₃)) := by ring
         have hlt : ‖-(y₁ + y₂' + W.a₁ * x₁ + W.a₃)‖ < ‖2 * y₁ + W.a₁ * x₁ + W.a₃‖ := by
           rw [norm_neg, hY1']; exact hsum_y_lt
         rw [hre, Padic.add_eq_max_of_ne hlt.ne', max_eq_left hlt.le, hY1']
       rw [hdy'_1, one_lt_div hdx_pos]
       exact hdx
     · have hY_lt : ‖2 * y₁ + W.a₁ * x₁ + W.a₃‖ < 1 := by
         have h2y_le : ‖2 * y₁ + W.a₁ * x₁ + W.a₃‖ ≤ 1 := by
           have t1 : ‖2 * y₁‖ ≤ 1 := by
             have h2n : ‖(2 : ℚ_[q])‖ ≤ 1 := by exact_mod_cast PadicInt.norm_le_one (2 : ℤ_[q])
             rw [norm_mul]; nlinarith [norm_nonneg y₁]
           have t2 : ‖W.a₁ * x₁‖ ≤ 1 := by rw [norm_mul]; nlinarith [norm_nonneg x₁]
           exact (w1 _ _).trans (max_le ((w1 _ _).trans (max_le t1 t2)) ha₃)
         exact lt_of_le_of_ne h2y_le hY1'
       have hdy'_lt : ‖y₁ - y₂'‖ < 1 := h2y_lt_of_dY_lt hY_lt
       have hrhs_fac_1 : ‖x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₂'‖ = 1 := by
         have hre : x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₂' =
             (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) +
             (-(x₁ - x₂) * (2 * x₁ + x₂ + W.a₂) + W.a₁ * (y₁ - y₂')) := by ring
         have h2x_le : ‖2 * x₁ + x₂ + W.a₂‖ ≤ 1 := by
           have t1 : ‖2 * x₁‖ ≤ 1 := by
             have h2n : ‖(2 : ℚ_[q])‖ ≤ 1 := by exact_mod_cast PadicInt.norm_le_one (2 : ℤ_[q])
             rw [norm_mul]; nlinarith [norm_nonneg x₁]
           exact (w1 _ _).trans (max_le ((w1 _ _).trans (max_le t1 hx₂)) ha₂)
         have hp1 : ‖-(x₁ - x₂) * (2 * x₁ + x₂ + W.a₂)‖ < 1 := by
           rw [norm_mul, norm_neg]; nlinarith [norm_nonneg (x₁ - x₂), norm_nonneg (2 * x₁ + x₂ + W.a₂)]
         have hp2 : ‖W.a₁ * (y₁ - y₂')‖ < 1 := by
           rw [norm_mul]; nlinarith [norm_nonneg (y₁ - y₂')]
         have hrem_lt : ‖-(x₁ - x₂) * (2 * x₁ + x₂ + W.a₂) + W.a₁ * (y₁ - y₂')‖ < 1 :=
           (w1 _ _).trans_lt (max_lt hp1 hp2)
         rw [hre, Padic.add_eq_max_of_ne (by rw [hX1]; exact hrem_lt.ne'),
           max_eq_left (by rw [hX1]; exact hrem_lt.le), hX1]
       have hnorm_eq := congr_arg norm heq_diff
       rw [norm_mul, norm_mul, hrhs_fac_1, mul_one] at hnorm_eq
       rw [one_lt_div hdx_pos]
       have hpos_lhs : 0 < ‖y₁ - y₂'‖ * ‖y₁ + y₂' + W.a₁ * x₁ + W.a₃‖ := by linarith
       have hpos_dy' : 0 < ‖y₁ - y₂'‖ := by
         by_contra h0; have : ‖y₁ - y₂'‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
         rw [this, zero_mul] at hpos_lhs; linarith
       nlinarith
lemma WJ (W : WeierstrassCurve (ZMod q)) :
   ∃ (hf : Fintype W.toAffine.Point), @Fintype.card W.toAffine.Point hf ≤ 1 + 2 * q := by
 let S : Finset (ZMod q × ZMod q) := Finset.univ.filter fun p => W.toAffine.Equation p.1 p.2
 have hS_le : S.card ≤ 2 * q := by
   have hbi : S = Finset.univ.biUnion fun x : ZMod q =>
       (Finset.univ.filter fun y : ZMod q => W.toAffine.Equation x y).map
         ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩ := by
     ext ⟨x, y⟩
     simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
       Finset.mem_map]
     exact ⟨fun h => ⟨x, y, h, rfl⟩, fun ⟨_, _, h, hab⟩ => by cases hab; exact h⟩
   rw [hbi]
   calc (Finset.univ.biUnion _).card
       ≤ ∑ x : ZMod q, ((Finset.univ.filter fun y : ZMod q => W.toAffine.Equation x y).map
           ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩).card := Finset.card_biUnion_le
     _ = ∑ x : ZMod q, (Finset.univ.filter fun y : ZMod q => W.toAffine.Equation x y).card := by
           simp
     _ ≤ ∑ _x : ZMod q, 2 := by
           apply Finset.sum_le_sum
           intro x _
           let P : Polynomial (ZMod q) :=
             Polynomial.X ^ 2 + Polynomial.C (W.a₁ * x + W.a₃) * Polynomial.X -
               Polynomial.C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
           have hP_deg : P.natDegree = 2 := by
             have h1 : (Polynomial.C (W.a₁ * x + W.a₃) * Polynomial.X -
                 Polynomial.C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)).natDegree < 2 := by
               refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ?_ ?_)
               · calc (Polynomial.C (W.a₁ * x + W.a₃) * Polynomial.X).natDegree
                     ≤ (Polynomial.C (W.a₁ * x + W.a₃)).natDegree + Polynomial.X.natDegree :=
                       Polynomial.natDegree_mul_le
                   _ = 1 := by rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X]
                   _ < 2 := by norm_num
               · rw [Polynomial.natDegree_C]; norm_num
             have hre : P = Polynomial.X ^ 2 + (Polynomial.C (W.a₁ * x + W.a₃) * Polynomial.X -
                 Polynomial.C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) := by
               simp only [P]; ring
             rw [hre, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
             · simp
             · simpa using h1
           have hP_ne : P ≠ 0 := by
             intro h0; rw [h0, Polynomial.natDegree_zero] at hP_deg; norm_num at hP_deg
           have hsub : (Finset.univ.filter fun y : ZMod q => W.toAffine.Equation x y) ⊆
               P.roots.toFinset := by
             intro y hy
             simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
             rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
             simp only [P, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
               Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
             rw [equation_iff'] at hy
             linear_combination hy
           calc (Finset.univ.filter fun y : ZMod q => W.toAffine.Equation x y).card
               ≤ P.roots.toFinset.card := Finset.card_le_card hsub
             _ ≤ P.roots.card := Multiset.toFinset_card_le _
             _ ≤ P.natDegree := Polynomial.card_roots' P
             _ = 2 := hP_deg
     _ = q * 2 := by simp [ZMod.card]
     _ = 2 * q := Nat.mul_comm q 2
 let emb : W.toAffine.Point → Option S
   | .zero => none
   | .some x y h => some ⟨(x, y), by simp [S, h.1]⟩
 have hemb : Function.Injective emb := by
   rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h <;> simp [emb] at h ⊢
   exact h
 let hf : Fintype W.toAffine.Point := Fintype.ofInjective emb hemb
 refine ⟨hf, ?_⟩
 calc @Fintype.card W.toAffine.Point hf
     ≤ Fintype.card (Option S) := @Fintype.card_le_of_injective _ _ hf _ emb hemb
   _ = 1 + S.card := by simp [add_comm]
   _ ≤ 1 + 2 * q := by omega
lemma wy {W : WeierstrassCurve ℚ_[q]} [W.HasGoodReduction ℤ_[q]]
   {Q : W.toAffine.Point} {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓq : ℓ ≠ q)
   (hQ_ne : Q ≠ 0) (hℓQ : ℓ • Q = 0) : ℓ ≤ 1 + 2 * q := by
 let I := W.integralModel ℤ_[q]
 let redW : WeierstrassCurve (ZMod q) := I.map PadicInt.toZMod
 let redPt : W.toAffine.Point → redW.toAffine.Point
   | .zero => .zero
   | .some x y h =>
     if hx : ‖x‖ ≤ 1 then
       let xz : ℤ_[q] := ⟨x, hx⟩
       let yz : ℤ_[q] := ⟨y, w9 h.1 hx⟩
       have hI_eq : I.toAffine.Equation xz yz := by
         rw [equation_iff]
         apply Subtype.val_injective
         have he := (equation_iff x y).mp h.1
         change (yz ^ 2 + I.a₁ * xz * yz + I.a₃ * yz : ℚ_[q]) =
           (xz ^ 3 + I.a₂ * xz ^ 2 + I.a₄ * xz + I.a₆ : ℚ_[q])
         simpa [I, xz, yz, ← integralModel_a₁_eq ℤ_[q] W, ← integralModel_a₂_eq ℤ_[q] W,
           ← integralModel_a₃_eq ℤ_[q] W, ← integralModel_a₄_eq ℤ_[q] W,
           ← integralModel_a₆_eq ℤ_[q] W] using he
       have hred_ell : redW.IsElliptic := by
         rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ]
         have hunit : IsUnit I.Δ := isUnit_integralModel_Δ_of_good q inferInstance
         exact hunit.map PadicInt.toZMod
       have hred_eq : redW.toAffine.Equation (PadicInt.toZMod xz) (PadicInt.toZMod yz) := by
         rw [equation_iff] at hI_eq ⊢
         have h1 := congr_arg PadicInt.toZMod hI_eq
         simp only [map_add, map_mul, map_pow] at h1
         exact h1
       .some (PadicInt.toZMod xz) (PadicInt.toZMod yz)
         ((equation_iff_nonsingular (W := redW.toAffine)).mp hred_eq)
     else .zero
 have hinj : Function.Injective (fun k : Fin ℓ => redPt (k.val • Q)) := by
   intro k₁ k₂ heq
   have hdiff_in : wC ((k₁.val • Q) - (k₂.val • Q)) := by
     set P₁ := k₁.val • Q
     set P₂ := k₂.val • Q
     change redPt P₁ = redPt P₂ at heq
     rcases P₁ with _ | ⟨x₁, y₁, h₁⟩
     · rcases P₂ with _ | ⟨x₂, y₂, h₂⟩
       · change wC ((0 : W.toAffine.Point) - 0); simp [wC]
       · dsimp only [redPt] at heq
         by_cases hx₂ : ‖x₂‖ ≤ 1
         · rw [dif_pos hx₂] at heq; cases heq
         · change wC (0 - Point.some x₂ y₂ h₂)
           rw [zero_sub, Point.neg_some]
           exact not_le.mp hx₂
     · rcases P₂ with _ | ⟨x₂, y₂, h₂⟩
       · dsimp only [redPt] at heq
         by_cases hx₁ : ‖x₁‖ ≤ 1
         · rw [dif_pos hx₁] at heq; cases heq
         · change wC (Point.some x₁ y₁ h₁ - 0)
           rw [sub_zero]; exact not_le.mp hx₁
       · dsimp only [redPt] at heq
         by_cases hx₁ : ‖x₁‖ ≤ 1
         · by_cases hx₂ : ‖x₂‖ ≤ 1
           · rw [dif_pos hx₁, dif_pos hx₂] at heq
             have hxy_mod := Point.some.inj heq
             have hdx : ‖x₁ - x₂‖ < 1 := by
               let x₁z : ℤ_[q] := ⟨x₁, hx₁⟩
               let x₂z : ℤ_[q] := ⟨x₂, hx₂⟩
               let dx : ℤ_[q] := x₁z - x₂z
               have hker : PadicInt.toZMod dx = 0 := by
                 change PadicInt.toZMod (x₁z - x₂z) = 0
                 rw [map_sub, sub_eq_zero]
                 exact hxy_mod.1
               have hmem : dx ∈ IsLocalRing.maximalIdeal ℤ_[q] := by
                 rw [← PadicInt.ker_toZMod]; exact hker
               have hnu : ¬ IsUnit dx := (IsLocalRing.mem_maximalIdeal _).mp hmem
               exact lt_of_le_of_ne (PadicInt.norm_le_one dx) (fun h => hnu (PadicInt.isUnit_iff.mpr h))
             have hdy : ‖y₁ - y₂‖ < 1 := by
               let y₁z : ℤ_[q] := ⟨y₁, w9 h₁.1 hx₁⟩
               let y₂z : ℤ_[q] := ⟨y₂, w9 h₂.1 hx₂⟩
               let dy : ℤ_[q] := y₁z - y₂z
               have hker : PadicInt.toZMod dy = 0 := by
                 change PadicInt.toZMod (y₁z - y₂z) = 0
                 rw [map_sub, sub_eq_zero]
                 exact hxy_mod.2
               have hmem : dy ∈ IsLocalRing.maximalIdeal ℤ_[q] := by
                 rw [← PadicInt.ker_toZMod]; exact hker
               have hnu : ¬ IsUnit dy := (IsLocalRing.mem_maximalIdeal _).mp hmem
               exact lt_of_le_of_ne (PadicInt.norm_le_one dy) (fun h => hnu (PadicInt.isUnit_iff.mpr h))
             exact Wi h₁ h₂ hx₁ hx₂ hdx hdy
           · rw [dif_pos hx₁, dif_neg hx₂] at heq; cases heq
         · by_cases hx₂ : ‖x₂‖ ≤ 1
           · rw [dif_neg hx₁, dif_pos hx₂] at heq; cases heq
           · have hin1 : wC (Point.some x₁ y₁ h₁) := not_le.mp hx₁
             have hin2 : wC (Point.some x₂ y₂ h₂) := not_le.mp hx₂
             rw [sub_eq_add_neg]
             exact (w09 hin1 (wW hin2).1).1
   have hdiff_zero : k₁.val • Q - k₂.val • Q = 0 := by
     by_contra hne
     apply W1 hdiff_in hne hℓ hℓq
     rw [nsmul_sub, nsmul_left_comm, hℓQ, nsmul_zero, nsmul_left_comm, hℓQ, nsmul_zero, sub_self]
   have hord : addOrderOf Q = ℓ := by
     have hdvd := addOrderOf_dvd_of_nsmul_eq_zero hℓQ
     rcases hℓ.eq_one_or_self_of_dvd _ hdvd with h1 | heq
     · exfalso
       have h0 := addOrderOf_nsmul_eq_zero (x := Q)
       rw [h1, one_nsmul] at h0
       exact hQ_ne h0
     · exact heq
   have heqQ : k₁.val • Q = k₂.val • Q := sub_eq_zero.mp hdiff_zero
   ext
   by_contra hne
   rcases lt_or_gt_of_ne hne with hlt | hgt
   · have hsub : (k₂.val - k₁.val) • Q = 0 := by
       have h1 : (k₂.val - k₁.val) • Q + k₁.val • Q = 0 + k₁.val • Q := by
         rw [← add_nsmul, Nat.sub_add_cancel hlt.le, zero_add, heqQ]
       exact add_right_cancel h1
     have hdvd := addOrderOf_dvd_of_nsmul_eq_zero hsub
     rw [hord] at hdvd
     have hle := Nat.le_of_dvd (by omega) hdvd
     omega
   · have hsub : (k₁.val - k₂.val) • Q = 0 := by
       have h1 : (k₁.val - k₂.val) • Q + k₂.val • Q = 0 + k₂.val • Q := by
         rw [← add_nsmul, Nat.sub_add_cancel hgt.le, zero_add, heqQ]
       exact add_right_cancel h1
     have hdvd := addOrderOf_dvd_of_nsmul_eq_zero hsub
     rw [hord] at hdvd
     have hle := Nat.le_of_dvd (by omega) hdvd
     omega
 obtain ⟨hf, hcard⟩ := WJ redW
 calc ℓ = Fintype.card (Fin ℓ) := (Fintype.card_fin ℓ).symm
   _ ≤ @Fintype.card redW.toAffine.Point hf := @Fintype.card_le_of_injective _ _ _ hf _ hinj
   _ ≤ 1 + 2 * q := hcard
theorem Wf {E : WeierstrassCurve ℚ} [E.IsElliptic] {p ℓ : ℕ}
   (hcond : w7 E p) (hℓ : ℓ.Prime)
   {Q : E.toAffine.Point} (hQ_ne : Q ≠ 0) (hℓQ : ℓ • Q = 0) :
   ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 5 ∨ (ℓ = 7 ∧ p = 2) := by
 have transport_to_min : ∀ (q : ℕ) [Fact q.Prime],
     ∃ Q' : ((E.baseChange ℚ_[q]).minimal ℤ_[q]).toAffine.Point, Q' ≠ 0 ∧ ℓ • Q' = 0 := by
   intro q _
   let C_min := (E.baseChange ℚ_[q]).exists_isMinimal ℤ_[q] |>.choose
   let φ : E.toAffine.Point →+ (E.baseChange ℚ_[q]).toAffine.Point :=
     Point.baseChange ℚ ℚ_[q] (W' := E.toAffine)
   let ψ := w6 C_min (E.baseChange ℚ_[q])
   refine ⟨ψ (φ Q), ?_, ?_⟩
   · intro h0
     have h1 : φ Q = 0 := ψ.injective (h0.trans (map_zero ψ).symm)
     rcases Q with _ | ⟨x, y, h⟩
     · exact hQ_ne rfl
     · simp [φ, Point.map] at h1
   · exact (map_nsmul ψ ℓ (φ Q)).symm.trans (by rw [← map_nsmul φ ℓ Q, hℓQ, map_zero, map_zero]; rfl)
 by_cases hp2 : p = 2
 · by_cases hℓ2 : ℓ = 2
   · exact Or.inl hℓ2
   by_cases hℓ3 : ℓ = 3
   · exact Or.inr (Or.inl hℓ3)
   have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
   have hgood3 : ((E.baseChange ℚ_[3]).minimal ℤ_[3]).HasGoodReduction ℤ_[3] := by
     have h := hcond.2 3; simpa [hp2] using h
   obtain ⟨Q', hQ'_ne, hℓQ'⟩ := transport_to_min 3
   have hle : ℓ ≤ 1 + 2 * 3 := wy hℓ hℓ3 hQ'_ne hℓQ'
   have hℓ_ge : 2 ≤ ℓ := hℓ.two_le
   interval_cases ℓ
   · contradiction
   · contradiction
   · exfalso; exact absurd hℓ (by decide)
   · exact Or.inr (Or.inr (Or.inl rfl))
   · exfalso; exact absurd hℓ (by decide)
   · exact Or.inr (Or.inr (Or.inr ⟨rfl, hp2⟩))
 · by_cases hℓ2 : ℓ = 2
   · exact Or.inl hℓ2
   have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
   have hgood2 : ((E.baseChange ℚ_[2]).minimal ℤ_[2]).HasGoodReduction ℤ_[2] := by
     have h := hcond.2 2; simpa [Ne.symm hp2] using h
   obtain ⟨Q', hQ'_ne, hℓQ'⟩ := transport_to_min 2
   have hle : ℓ ≤ 1 + 2 * 2 := wy hℓ hℓ2 hQ'_ne hℓQ'
   have hℓ_ge : 2 ≤ ℓ := hℓ.two_le
   interval_cases ℓ
   · contradiction
   · exact Or.inr (Or.inl rfl)
   · exfalso; exact absurd hℓ (by decide)
   · exact Or.inr (Or.inr (Or.inl rfl))
end GoodReductionTorsion
end S2
section S3
section TateNormalForms
lemma WM : ∀ (n : ℕ) (A B : ℤ), B.natAbs = n → B ≠ 0 →
   ∃ (A' B' : ℤ) (d : ℕ), 0 < d ∧
     A = (d : ℤ) ^ 2 * A' ∧ B = (d : ℤ) ^ 4 * B' ∧
     ¬ ∃ q : ℕ, q.Prime ∧ (q : ℤ) ^ 2 ∣ A' ∧ (q : ℤ) ^ 4 ∣ B' := by
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
   intro A B hn hB
   by_cases hdiv : ∃ q : ℕ, q.Prime ∧ (q : ℤ) ^ 2 ∣ A ∧ (q : ℤ) ^ 4 ∣ B
   · obtain ⟨q, hq, ⟨A₁, hA₁⟩, ⟨B₁, hB₁⟩⟩ := hdiv
     have hB₁_ne : B₁ ≠ 0 := fun h0 => hB (by rw [hB₁, h0, mul_zero])
     have hlt : B₁.natAbs < n := by
       rw [← hn, hB₁, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
       have hq4 : 1 < q ^ 4 := one_lt_pow₀ hq.one_lt (by norm_num)
       have hpos : 0 < B₁.natAbs := Int.natAbs_pos.mpr hB₁_ne
       nlinarith
     obtain ⟨A', B', d', hd', hA', hB', hmin⟩ := ih B₁.natAbs hlt A₁ B₁ rfl hB₁_ne
     refine ⟨A', B', q * d', Nat.mul_pos hq.pos hd', ?_, ?_, hmin⟩
     · rw [hA₁, hA']; push_cast; ring
     · rw [hB₁, hB']; push_cast; ring
   · exact ⟨A, B, 1, one_pos, by ring, by ring, hdiv⟩
theorem tate_l2 {E : WeierstrassCurve ℚ} [E.IsElliptic] {Q : E.toAffine.Point}
   (hQ : Q ≠ 0) (h2Q : 2 • Q = 0) :
   ∃ (A B : ℤ) (C : VariableChange ℚ),
     (¬ ∃ q : ℕ, q.Prime ∧ (q : ℤ) ^ 2 ∣ A ∧ (q : ℤ) ^ 4 ∣ B) ∧
     ({ a₁ := 0, a₂ := A, a₃ := 0, a₄ := B, a₆ := 0 } : WeierstrassCurve ℤ).baseChange ℚ = C • E := by
 rcases Q with _ | ⟨x₀, y₀, hns⟩
 · exact absurd rfl hQ
 have h2y : 2 * y₀ + E.a₁ * x₀ + E.a₃ = 0 := by
   rw [two_nsmul] at h2Q
   by_contra hne
   have hny : y₀ ≠ E.toAffine.negY x₀ y₀ := by
     simp only [negY]
     intro h; apply hne; linear_combination h
   rw [Point.add_of_Y_ne hny] at h2Q
   cases h2Q
 let C₁ : VariableChange ℚ := ⟨1, x₀, -E.a₁ / 2, y₀⟩
 let E₁ := C₁ • E
 have hE₁_a₁ : E₁.a₁ = 0 := by simp [E₁, C₁, variableChange_a₁]; ring
 have hE₁_a₃ : E₁.a₃ = 0 := by simp [E₁, C₁, variableChange_a₃]; linear_combination h2y
 have hE₁_a₆ : E₁.a₆ = 0 := by
   have heq := (equation_iff' x₀ y₀).mp hns.1
   simp only [E₁, C₁, variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul]
   linear_combination -heq
 let D : ℕ := E₁.a₂.den * E₁.a₄.den
 have hD_pos : 0 < D := Nat.mul_pos E₁.a₂.den_pos E₁.a₄.den_pos
 have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
 let C₂ : VariableChange ℚ := ⟨Units.mk0 (1 / (D : ℚ)) (div_ne_zero one_ne_zero hD_ne), 0, 0, 0⟩
 let A₀ : ℤ := E₁.a₂.num * (E₁.a₂.den : ℤ) * (E₁.a₄.den : ℤ) ^ 2
 let B₀ : ℤ := E₁.a₄.num * (E₁.a₄.den : ℤ) ^ 3 * (E₁.a₂.den : ℤ) ^ 4
 have hA₀ : (A₀ : ℚ) = (D : ℚ) ^ 2 * E₁.a₂ := by
   simp only [A₀, D]
   have hden : (E₁.a₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr E₁.a₂.den_pos.ne'
   push_cast
   have hrat := Rat.mul_den_eq_num E₁.a₂
   linear_combination -(E₁.a₂.den : ℚ) * (E₁.a₄.den : ℚ) ^ 2 * hrat
 have hB₀ : (B₀ : ℚ) = (D : ℚ) ^ 4 * E₁.a₄ := by
   simp only [B₀, D]
   push_cast
   have hrat := Rat.mul_den_eq_num E₁.a₄
   linear_combination -(E₁.a₄.den : ℚ) ^ 3 * (E₁.a₂.den : ℚ) ^ 4 * hrat
 have hB₀_ne : B₀ ≠ 0 := by
   intro h0
   have hE1_a4 : E₁.a₄ = 0 := by
     have h1 : (D : ℚ) ^ 4 * E₁.a₄ = 0 := by rw [← hB₀, h0, Int.cast_zero]
     exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 4 hD_ne)
   have hΔ0 : E₁.Δ = 0 := by
     simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
       WeierstrassCurve.b₈, hE₁_a₁, hE₁_a₃, hE1_a4, hE₁_a₆]
   have hΔ_ne : E₁.Δ ≠ 0 := by
     rw [show E₁ = C₁ • E from rfl, variableChange_Δ]
     exact mul_ne_zero (pow_ne_zero 12 C₁.u⁻¹.ne_zero) (E.coe_Δ' ▸ E.Δ'.ne_zero)
   exact hΔ_ne hΔ0
 obtain ⟨A, B, d, hd_pos, hAd, hBd, hmin⟩ := WM B₀.natAbs A₀ B₀ rfl hB₀_ne
 have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
 let C₃ : VariableChange ℚ := ⟨Units.mk0 (d : ℚ) hd_ne, 0, 0, 0⟩
 refine ⟨A, B, C₃ * C₂ * C₁, hmin, ?_⟩
 rw [mul_smul, mul_smul]
 change _ = C₃ • (C₂ • E₁)
 ext
 · simp [WeierstrassCurve.baseChange, C₃, C₂, variableChange_a₁, hE₁_a₁]
 · simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₂,
     variableChange_a₂, C₃, C₂]
   simp only [Units.val_inv_eq_inv_val, Units.val_mk0, inv_div, div_one, zero_mul, sub_zero,
     mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)]
   have hA_eq : (A₀ : ℚ) = (d : ℚ) ^ 2 * (A : ℚ) := by exact_mod_cast hAd
   rw [hA₀] at hA_eq
   change (A : ℚ) = _
   field_simp [hd_ne]
   linear_combination -hA_eq
 · simp [WeierstrassCurve.baseChange, C₃, C₂, variableChange_a₃, hE₁_a₃]
 · simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₄,
     variableChange_a₄, C₃, C₂]
   simp only [Units.val_inv_eq_inv_val, Units.val_mk0, inv_div, div_one, zero_mul, sub_zero,
     mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)]
   have hB_eq : (B₀ : ℚ) = (d : ℚ) ^ 4 * (B : ℚ) := by exact_mod_cast hBd
   rw [hB₀] at hB_eq
   change (B : ℚ) = _
   field_simp [hd_ne]
   linear_combination -hB_eq
 · simp [WeierstrassCurve.baseChange, C₃, C₂, variableChange_a₆, hE₁_a₆]
lemma Wm {E : WeierstrassCurve ℚ} [E.IsElliptic] {Q : E.toAffine.Point}
   (h2Q : 2 • Q ≠ 0) :
   ∃ (C : VariableChange ℚ),
     let E₂ := C • E
     E₂.a₄ = 0 ∧ E₂.a₆ = 0 ∧ E₂.a₃ ≠ 0 ∧
     ∃ hns : E₂.toAffine.Nonsingular 0 0, w6 C E Q = .some 0 0 hns := by
 rcases Q with _ | ⟨x₀, y₀, hns⟩
 · change 2 • (0 : E.toAffine.Point) ≠ 0 at h2Q
   exact absurd (nsmul_zero 2) h2Q
 have h2y_ne : 2 * y₀ + E.a₁ * x₀ + E.a₃ ≠ 0 := by
   intro h0
   apply h2Q
   rw [two_nsmul]
   apply Point.add_of_Y_eq rfl
   simp only [negY]; linear_combination h0
 let C₁ : VariableChange ℚ := ⟨1, x₀, 0, y₀⟩
 let E₁ := C₁ • E
 have hE₁_a₆ : E₁.a₆ = 0 := by
   have heq := (equation_iff' x₀ y₀).mp hns.1
   simp only [E₁, C₁, variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul]
   linear_combination -heq
 have hE₁_a₃ : E₁.a₃ ≠ 0 := by
   simp only [E₁, C₁, variableChange_a₃, inv_one, Units.val_one, one_pow, one_mul]
   intro h0; apply h2y_ne; linear_combination h0
 let C₂ : VariableChange ℚ := ⟨1, 0, E₁.a₄ / E₁.a₃, 0⟩
 refine ⟨C₂ * C₁, ?_, ?_, ?_, ?_⟩
 · rw [mul_smul]; change (C₂ • E₁).a₄ = 0
   simp only [C₂, variableChange_a₄, inv_one, Units.val_one, one_pow, one_mul,
     mul_zero, zero_mul, add_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0)]
   field_simp [hE₁_a₃]; ring
 · rw [mul_smul]; change (C₂ • E₁).a₆ = 0; simp [C₂, variableChange_a₆, hE₁_a₆]
 · rw [mul_smul]; change (C₂ • E₁).a₃ ≠ 0; simpa [C₂, variableChange_a₃] using hE₁_a₃
 · have hns2 : ((C₂ * C₁) • E).toAffine.Nonsingular 0 0 := by
     have h1 := (wJ (C₂ * C₁) E x₀ y₀).mpr hns
     have hX : (↑(C₂ * C₁).u⁻¹ : ℚ) ^ 2 * (x₀ - (C₂ * C₁).r) = 0 := by
       simp [C₁, C₂, VariableChange.mul_def]
     have hY : (↑(C₂ * C₁).u⁻¹ : ℚ) ^ 3 * (y₀ - (C₂ * C₁).s * (x₀ - (C₂ * C₁).r) - (C₂ * C₁).t) = 0 := by
       simp [C₁, C₂, VariableChange.mul_def]
     rwa [hX, hY] at h1
   refine ⟨hns2, ?_⟩
   rw [Wl]
   simp only [Point.some.injEq]
   constructor <;> simp [C₁, C₂, VariableChange.mul_def]
lemma WL : ∀ (n : ℕ) (u v : ℤ), v.natAbs = n → v ≠ 0 →
   ∃ (u' v' : ℤ) (d : ℕ), 0 < d ∧
     u = (d : ℤ) * u' ∧ v = (d : ℤ) ^ 3 * v' ∧
     ¬ ∃ q : ℕ, q.Prime ∧ (q : ℤ) ∣ u' ∧ (q : ℤ) ^ 3 ∣ v' := by
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
   intro u v hn hv
   by_cases hdiv : ∃ q : ℕ, q.Prime ∧ (q : ℤ) ∣ u ∧ (q : ℤ) ^ 3 ∣ v
   · obtain ⟨q, hq, ⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩⟩ := hdiv
     have hv₁_ne : v₁ ≠ 0 := fun h0 => hv (by rw [hv₁, h0, mul_zero])
     have hlt : v₁.natAbs < n := by
       rw [← hn, hv₁, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
       have hq3 : 1 < q ^ 3 := one_lt_pow₀ hq.one_lt (by norm_num)
       have hpos : 0 < v₁.natAbs := Int.natAbs_pos.mpr hv₁_ne
       nlinarith
     obtain ⟨u', v', d', hd', hu', hv', hmin⟩ := ih v₁.natAbs hlt u₁ v₁ rfl hv₁_ne
     refine ⟨u', v', q * d', Nat.mul_pos hq.pos hd', ?_, ?_, hmin⟩
     · rw [hu₁, hu']; push_cast; ring
     · rw [hv₁, hv']; push_cast; ring
   · exact ⟨u, v, 1, one_pos, by ring, by ring, hdiv⟩
theorem tate_l3 {E : WeierstrassCurve ℚ} [E.IsElliptic] {Q : E.toAffine.Point}
   (hQ : Q ≠ 0) (h3Q : 3 • Q = 0) :
   ∃ (u v : ℤ) (C : VariableChange ℚ),
     (¬ ∃ q : ℕ, q.Prime ∧ (q : ℤ) ∣ u ∧ (q : ℤ) ^ 3 ∣ v) ∧
     ({ a₁ := u, a₂ := 0, a₃ := v, a₄ := 0, a₆ := 0 } : WeierstrassCurve ℤ).baseChange ℚ = C • E := by
 have h2Q : 2 • Q ≠ 0 := by
   intro h2
   have : Q = 0 := by
     have h1 : 3 • Q = 2 • Q + Q := by rw [succ_nsmul]
     rw [h3Q, h2, zero_add] at h1; exact h1.symm
   exact hQ this
 obtain ⟨C₁, ha₄, ha₆, ha₃, hns0, hQ1⟩ := Wm h2Q
 set E₁ := C₁ • E
 set Q₁ : E₁.toAffine.Point := .some 0 0 hns0
 have h3Q₁ : 3 • Q₁ = 0 := by
   rw [← hQ1, ← map_nsmul, h3Q, map_zero]
 have hny0 : (0 : ℚ) ≠ E₁.toAffine.negY 0 0 := by
   simp [negY, ha₃]
 have h2Q₁_eq : 2 • Q₁ = -Q₁ := eq_neg_of_add_eq_zero_left (by simpa [succ_nsmul] using h3Q₁)
 rw [two_nsmul, Point.add_of_Y_ne hny0,
   Point.neg_some] at h2Q₁_eq
 have hx_eq := (Point.some.inj h2Q₁_eq).1
 have hsl0 : E₁.toAffine.slope 0 0 0 0 = 0 := by
   rw [slope_of_Y_ne rfl hny0, ha₄]; simp
 rw [addX, hsl0] at hx_eq
 have ha₂ : E₁.a₂ = 0 := by linear_combination -hx_eq
 let D : ℕ := E₁.a₁.den * E₁.a₃.den
 have hD_pos : 0 < D := Nat.mul_pos E₁.a₁.den_pos E₁.a₃.den_pos
 have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
 let C₂ : VariableChange ℚ := ⟨Units.mk0 (1 / (D : ℚ)) (div_ne_zero one_ne_zero hD_ne), 0, 0, 0⟩
 let u₀ : ℤ := E₁.a₁.num * (E₁.a₃.den : ℤ)
 let v₀ : ℤ := E₁.a₃.num * (E₁.a₃.den : ℤ) ^ 2 * (E₁.a₁.den : ℤ) ^ 3
 have hu₀ : (u₀ : ℚ) = (D : ℚ) * E₁.a₁ := by
   simp only [u₀, D]; push_cast
   have hrat := Rat.mul_den_eq_num E₁.a₁
   linear_combination -(E₁.a₃.den : ℚ) * hrat
 have hv₀ : (v₀ : ℚ) = (D : ℚ) ^ 3 * E₁.a₃ := by
   simp only [v₀, D]; push_cast
   have hrat := Rat.mul_den_eq_num E₁.a₃
   linear_combination -(E₁.a₃.den : ℚ) ^ 2 * (E₁.a₁.den : ℚ) ^ 3 * hrat
 have hv₀_ne : v₀ ≠ 0 := by
   intro h0
   have h1 : (D : ℚ) ^ 3 * E₁.a₃ = 0 := by rw [← hv₀, h0, Int.cast_zero]
   exact ha₃ ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero 3 hD_ne))
 obtain ⟨u, v, d, hd_pos, hud, hvd, hmin⟩ := WL v₀.natAbs u₀ v₀ rfl hv₀_ne
 have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
 let C₃ : VariableChange ℚ := ⟨Units.mk0 (d : ℚ) hd_ne, 0, 0, 0⟩
 refine ⟨u, v, C₃ * C₂ * C₁, hmin, ?_⟩
 rw [mul_smul, mul_smul]
 change _ = C₃ • (C₂ • E₁)
 ext
 · simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
     variableChange_a₁, C₃, C₂]
   simp only [Units.val_inv_eq_inv_val, Units.val_mk0, inv_div, div_one, mul_zero, add_zero]
   have hu_eq : (u₀ : ℚ) = (d : ℚ) * (u : ℚ) := by exact_mod_cast hud
   rw [hu₀] at hu_eq
   change (u : ℚ) = _
   field_simp [hd_ne]; linear_combination -hu_eq
 · simp [WeierstrassCurve.baseChange, C₃, C₂, variableChange_a₂, ha₂]
 · simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₃,
     variableChange_a₃, C₃, C₂]
   simp only [Units.val_inv_eq_inv_val, Units.val_mk0, inv_div, div_one, mul_zero, add_zero, zero_mul]
   have hv_eq : (v₀ : ℚ) = (d : ℚ) ^ 3 * (v : ℚ) := by exact_mod_cast hvd
   rw [hv₀] at hv_eq
   change (v : ℚ) = _
   field_simp [hd_ne]; linear_combination -hv_eq
 · simp [WeierstrassCurve.baseChange, C₃, C₂, variableChange_a₄, ha₄]
 · simp [WeierstrassCurve.baseChange, C₃, C₂, variableChange_a₆, ha₆]
lemma WE {E : WeierstrassCurve ℚ} [E.IsElliptic] {Q : E.toAffine.Point}
   (h2Q : 2 • Q ≠ 0) (h3Q : 3 • Q ≠ 0) :
   ∃ (b c : ℚ) (C : VariableChange ℚ), b ≠ 0 ∧
     let E₃ := C • E
     E₃.a₁ = 1 - c ∧ E₃.a₂ = -b ∧ E₃.a₃ = -b ∧ E₃.a₄ = 0 ∧ E₃.a₆ = 0 ∧
     ∃ hns0 : E₃.toAffine.Nonsingular 0 0, w6 C E Q = .some 0 0 hns0 := by
 obtain ⟨C₁, ha₄, ha₆, ha₃, hns0, hQ1⟩ := Wm h2Q
 set E₁ := C₁ • E
 set Q₁ : E₁.toAffine.Point := .some 0 0 hns0
 have ha₂ : E₁.a₂ ≠ 0 := by
   intro h0
   have hny0 : (0 : ℚ) ≠ E₁.toAffine.negY 0 0 := by simp [negY, ha₃]
   have hsl0 : E₁.toAffine.slope 0 0 0 0 = 0 := by
     rw [slope_of_Y_ne rfl hny0, ha₄]; simp
   have h2eq : 2 • Q₁ = -Q₁ := by
     rw [two_nsmul, Point.add_of_Y_ne hny0,
       Point.neg_some]
     simp [addX, addY,
       negAddY, negY, hsl0, h0]
   have h3eq : 3 • Q₁ = 0 := by rw [succ_nsmul, h2eq, neg_add_cancel]
   apply h3Q
   have h1 : w6 C₁ E (3 • Q) = 0 := by rw [map_nsmul, hQ1]; exact h3eq
   exact (w6 C₁ E).injective (by simpa using h1)
 let u : ℚ := E₁.a₃ / E₁.a₂
 have hu_ne : u ≠ 0 := div_ne_zero ha₃ ha₂
 let C₂ : VariableChange ℚ := ⟨Units.mk0 u hu_ne, 0, 0, 0⟩
 set E₃ := (C₂ * C₁) • E
 have hE3_eq : E₃ = C₂ • E₁ := mul_smul C₂ C₁ E
 let b : ℚ := -E₃.a₃
 let c : ℚ := 1 - E₃.a₁
 have ha23 : E₃.a₂ = E₃.a₃ := by
   rw [hE3_eq]
   simp only [C₂, variableChange_a₂, variableChange_a₃, Units.val_inv_eq_inv_val, Units.val_mk0,
     u, mul_zero, zero_mul, sub_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)]
   field_simp [ha₂, ha₃]
 have hb_ne : b ≠ 0 := by
   simp only [b, neg_ne_zero, hE3_eq, C₂, variableChange_a₃, Units.val_inv_eq_inv_val, Units.val_mk0,
     zero_mul, add_zero, mul_zero]
   exact mul_ne_zero (pow_ne_zero 3 (inv_ne_zero hu_ne)) ha₃
 refine ⟨b, c, C₂ * C₁, hb_ne, ?_, ?_, ?_, ?_, ?_, ?_⟩
 · change E₃.a₁ = 1 - c; simp [c]
 · change E₃.a₂ = -b; simp [b, ha23]
 · change E₃.a₃ = -b; simp [b]
 · change E₃.a₄ = 0; rw [hE3_eq]; simp [C₂, variableChange_a₄, ha₄]
 · change E₃.a₆ = 0; rw [hE3_eq]; simp [C₂, variableChange_a₆, ha₆]
 · have hns3 : E₃.toAffine.Nonsingular 0 0 := by
     rw [hE3_eq]
     have h := (wJ C₂ E₁ 0 0).mpr hns0
     simpa [C₂, zero_mul, sub_zero, mul_zero] using h
   refine ⟨hns3, ?_⟩
   rcases Q with _ | ⟨x₀, y₀, hns⟩
   · change 2 • (0 : E.toAffine.Point) ≠ 0 at h2Q
     exact absurd (nsmul_zero 2) h2Q
   rw [Wl] at hQ1 ⊢
   have hxy := Point.some.inj hQ1
   simp only [Point.some.injEq]
   have hX1 : x₀ - C₁.r = 0 := by
     have h1 := hxy.1
     exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 C₁.u⁻¹.ne_zero)
   have hY1 : y₀ - C₁.s * (x₀ - C₁.r) - C₁.t = 0 := by
     have h2 := hxy.2
     exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 3 C₁.u⁻¹.ne_zero)
   constructor
   · simp only [VariableChange.mul_def, C₂, zero_mul, add_zero, zero_add]
     rw [hX1, mul_zero]
   · simp only [VariableChange.mul_def, C₂, zero_mul, add_zero, zero_add]
     rw [hX1, mul_zero, sub_zero] at hY1 ⊢
     rw [hY1, mul_zero]
lemma We {E₃ : WeierstrassCurve ℚ} {b c : ℚ} (hb : b ≠ 0)
   (ha₁ : E₃.a₁ = 1 - c) (ha₂ : E₃.a₂ = -b) (ha₃ : E₃.a₃ = -b)
   (ha₄ : E₃.a₄ = 0) (_ha₆ : E₃.a₆ = 0)
   (hns0 : E₃.toAffine.Nonsingular 0 0) :
   let Q := Point.some 0 0 hns0
   (∃ h2 : E₃.toAffine.Nonsingular b (c * b), 2 • Q = .some b (c * b) h2) ∧
   (∃ h3 : E₃.toAffine.Nonsingular c (b - c), 3 • Q = .some c (b - c) h3) := by
 intro Q
 have hny0 : (0 : ℚ) ≠ E₃.toAffine.negY 0 0 := by
   simp only [negY, ha₃, mul_zero, sub_zero, neg_zero, sub_neg_eq_add,
     zero_add]
   exact hb.symm
 have hsl0 : E₃.toAffine.slope 0 0 0 0 = 0 := by
   rw [slope_of_Y_ne rfl hny0, ha₄]; simp
 have h2_raw : 2 • Q = .some (E₃.toAffine.addX 0 0 (E₃.toAffine.slope 0 0 0 0))
     (E₃.toAffine.addY 0 0 0 (E₃.toAffine.slope 0 0 0 0))
     (nonsingular_add hns0 hns0 (fun h => hny0 h.2)) := by
   rw [two_nsmul, Point.add_of_Y_ne hny0]
 have hx2 : E₃.toAffine.addX 0 0 (E₃.toAffine.slope 0 0 0 0) = b := by
   rw [addX, hsl0, ha₂]; ring
 have hy2 : E₃.toAffine.addY 0 0 0 (E₃.toAffine.slope 0 0 0 0) = c * b := by
   rw [addY, negAddY,
     negY, hx2, hsl0, ha₁, ha₃]; ring
 have hns2 : E₃.toAffine.Nonsingular b (c * b) := by
   rw [← hy2, ← hx2]
   exact nonsingular_add hns0 hns0 (fun h => hny0 h.2)
 have h2eq : 2 • Q = .some b (c * b) hns2 := by
   rw [h2_raw, Point.some.injEq]
   exact ⟨hx2, hy2⟩
 have h3_raw : 3 • Q = .some b (c * b) hns2 + .some 0 0 hns0 := by
   rw [succ_nsmul, h2eq]
 rw [Point.add_of_X_ne hb] at h3_raw
 have hsl2 : E₃.toAffine.slope b 0 (c * b) 0 = c := by
   rw [slope_of_X_ne hb]; field_simp [hb]; ring
 have hx3 : E₃.toAffine.addX b 0 (E₃.toAffine.slope b 0 (c * b) 0) = c := by
   rw [addX, hsl2, ha₁, ha₂]; ring
 have hy3 : E₃.toAffine.addY b 0 (c * b) (E₃.toAffine.slope b 0 (c * b) 0) = b - c := by
   rw [addY, negAddY,
     negY, hx3, hsl2, ha₁, ha₃]; ring
 have hns3 : E₃.toAffine.Nonsingular c (b - c) := by
   have h := nonsingular_add hns2 hns0 (fun h => hb h.1)
   rwa [hx3, hy3] at h
 have h3eq : 3 • Q = .some c (b - c) hns3 := by
   rw [h3_raw, Point.some.injEq]
   exact ⟨hx3, hy3⟩
 exact ⟨⟨hns2, h2eq⟩, ⟨hns3, h3eq⟩⟩
theorem tate_l5 {E : WeierstrassCurve ℚ} [E.IsElliptic] {Q : E.toAffine.Point}
   (hQ : Q ≠ 0) (h5Q : 5 • Q = 0) :
   ∃ (r s : ℤ) (C : VariableChange ℚ), IsCoprime r s ∧ 0 < s ∧ r ≠ 0 ∧
     ({ a₁ := s - r, a₂ := -r * s, a₃ := -r * s ^ 2, a₄ := 0, a₆ := 0 } : WeierstrassCurve ℤ).baseChange ℚ = C • E := by
 have h2Q : 2 • Q ≠ 0 := by
   intro h2
   have h1 : Q = 0 := by
     have : 5 • Q = 2 • (2 • Q) + Q := by rw [← mul_nsmul, show 2 * 2 = 4 from rfl, ← succ_nsmul]
     rw [h5Q, h2, nsmul_zero, zero_add] at this; exact this.symm
   exact hQ h1
 have h3Q : 3 • Q ≠ 0 := by
   intro h3
   have h1 : 2 • Q = 0 := by
     have : 5 • Q = 3 • Q + 2 • Q := by rw [← add_nsmul]
     rw [h5Q, h3, zero_add] at this; exact this.symm
   exact h2Q h1
 obtain ⟨b, c, C₁, hb, ha₁, ha₂, ha₃, ha₄, ha₆, hns0, hQ1⟩ := WE h2Q h3Q
 set E₃ := C₁ • E
 set Q₃ : E₃.toAffine.Point := .some 0 0 hns0
 have h5Q₃ : 5 • Q₃ = 0 := by rw [← hQ1, ← map_nsmul, h5Q, map_zero]
 obtain ⟨⟨hns2, h2eq⟩, ⟨hns3, h3eq⟩⟩ := We hb ha₁ ha₂ ha₃ ha₄ ha₆ hns0
 have h3_neg2 : (3 : ℕ) • Q₃ = -((2 : ℕ) • Q₃) := eq_neg_of_add_eq_zero_left (by
   rw [← add_nsmul]; exact h5Q₃)
 change (3 : ℕ) • Point.some 0 0 hns0 =
     -((2 : ℕ) • Point.some 0 0 hns0) at h3_neg2
 rw [h3eq, h2eq, Point.neg_some] at h3_neg2
 have hcb : c = b := (Point.some.inj h3_neg2).1
 let r : ℤ := b.num
 let s : ℤ := (b.den : ℤ)
 have hs_pos : 0 < s := Int.natCast_pos.mpr b.den_pos
 have hs_ne : (s : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hs_pos.ne'
 have hr_ne : r ≠ 0 := Rat.num_ne_zero.mpr hb
 have hcop : IsCoprime r s :=
   Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [r, s, Int.gcd, Nat.Coprime] using b.reduced)
 have hb_eq : b = (r : ℚ) / (s : ℚ) := by simp [r, s, Rat.num_div_den]
 let C₂ : VariableChange ℚ := ⟨Units.mk0 (1 / (s : ℚ)) (div_ne_zero one_ne_zero hs_ne), 0, 0, 0⟩
 refine ⟨r, s, C₂ * C₁, hcop, hs_pos, hr_ne, ?_⟩
 rw [mul_smul]; change _ = C₂ • E₃
 ext
 · simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
     variableChange_a₁, C₂, ha₁, hcb, hb_eq, Units.val_inv_eq_inv_val, Units.val_mk0,
     inv_div, div_one, mul_zero, add_zero]
   change ((s - r : ℤ) : ℚ) = _
   push_cast; field_simp [hs_ne]
 · simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₂,
     variableChange_a₂, C₂, ha₂, hb_eq, Units.val_inv_eq_inv_val, Units.val_mk0,
     inv_div, div_one, mul_zero, zero_mul, sub_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)]
   change ((-r * s : ℤ) : ℚ) = _
   push_cast; field_simp [hs_ne]
 · simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₃,
     variableChange_a₃, C₂, ha₃, hb_eq, Units.val_inv_eq_inv_val, Units.val_mk0,
     inv_div, div_one, mul_zero, zero_mul, add_zero]
   change ((-r * s ^ 2 : ℤ) : ℚ) = _
   push_cast; field_simp [hs_ne]
 · simp [WeierstrassCurve.baseChange, C₂, variableChange_a₄, ha₄]
 · simp [WeierstrassCurve.baseChange, C₂, variableChange_a₆, ha₆]
theorem tate_l7 {E : WeierstrassCurve ℚ} [E.IsElliptic] {Q : E.toAffine.Point}
   (hQ : Q ≠ 0) (h7Q : 7 • Q = 0) :
   ∃ (r s : ℤ) (C : VariableChange ℚ), IsCoprime r s ∧ 0 < s ∧ r ≠ 0 ∧ r ≠ s ∧
     ({ a₁ := s ^ 2 + r * s - r ^ 2, a₂ := r ^ 2 * s * (s - r),
        a₃ := r ^ 2 * s ^ 3 * (s - r), a₄ := 0, a₆ := 0 } : WeierstrassCurve ℤ).baseChange ℚ = C • E := by
 have hord : addOrderOf Q = 7 := by
   have hdvd := addOrderOf_dvd_of_nsmul_eq_zero h7Q
   rcases (by decide : Nat.Prime 7).eq_one_or_self_of_dvd _ hdvd with h1 | heq
   · exfalso
     have h0 := addOrderOf_nsmul_eq_zero (x := Q)
     rw [h1, one_nsmul] at h0
     exact hQ h0
   · exact heq
 have hnot_lt : ∀ k : ℕ, 0 < k → k < 7 → k • Q ≠ 0 := by
   intro k hk1 hk2 h0
   have hd := addOrderOf_dvd_of_nsmul_eq_zero h0
   rw [hord] at hd
   have := Nat.le_of_dvd hk1 hd
   omega
 obtain ⟨b, c, C₁, hb, ha₁, ha₂, ha₃, ha₄, ha₆, hns0, hQ1⟩ :=
   WE (hnot_lt 2 (by norm_num) (by norm_num)) (hnot_lt 3 (by norm_num) (by norm_num))
 set E₃ := C₁ • E
 set Q₃ : E₃.toAffine.Point := .some 0 0 hns0
 have h7Q₃ : 7 • Q₃ = 0 := by rw [← hQ1, ← map_nsmul, h7Q, map_zero]
 have h4Q₃ : 4 • Q₃ ≠ 0 := by
   intro h0; apply hnot_lt 4 (by norm_num) (by norm_num)
   exact (w6 C₁ E).injective (by rw [map_nsmul, hQ1, h0, map_zero])
 have h5Q₃ : 5 • Q₃ ≠ 0 := by
   intro h0; apply hnot_lt 5 (by norm_num) (by norm_num)
   exact (w6 C₁ E).injective (by rw [map_nsmul, hQ1, h0, map_zero])
 obtain ⟨⟨hns2, h2eq⟩, ⟨hns3, h3eq⟩⟩ := We hb ha₁ ha₂ ha₃ ha₄ ha₆ hns0
 have hc_ne : c ≠ 0 := by
   intro hc0
   apply h4Q₃
   have : 3 • Q₃ = -Q₃ := by
     rw [h3eq, Point.neg_some]
     simp [negY, ha₃, hc0]
   rw [succ_nsmul, this, neg_add_cancel]
 have hcb_ne : c ≠ b := by
   intro hcb
   apply h5Q₃
   have h3m2 : (3 : ℕ) • Q₃ = -((2 : ℕ) • Q₃) := by
     change (3 : ℕ) • Point.some 0 0 hns0 =
         -((2 : ℕ) • Point.some 0 0 hns0)
     rw [h3eq, h2eq, Point.neg_some]
     simp [negY, ha₁, ha₃, hcb]; ring
   have h5split : (5 : ℕ) • Q₃ = (3 : ℕ) • Q₃ + (2 : ℕ) • Q₃ := by rw [← add_nsmul]
   rw [h5split, h3m2, neg_add_cancel]
 have h4_neg3 : (2 : ℕ) • ((2 : ℕ) • Q₃) = -((3 : ℕ) • Q₃) := by
   have h4eq : (2 : ℕ) • ((2 : ℕ) • Q₃) = (4 : ℕ) • Q₃ := by rw [← mul_nsmul]
   rw [h4eq]
   exact eq_neg_of_add_eq_zero_left (by rw [← add_nsmul]; exact h7Q₃)
 change (2 : ℕ) • ((2 : ℕ) • Point.some 0 0 hns0) =
     -((3 : ℕ) • Point.some 0 0 hns0) at h4_neg3
 rw [h2eq, h3eq, two_nsmul, Point.neg_some] at h4_neg3
 have hny2 : c * b ≠ E₃.toAffine.negY b (c * b) := by
   simp only [negY, ha₁, ha₃]
   intro h; have : c * b = 0 := by linear_combination h
   rcases mul_eq_zero.mp this with hc0 | hb0
   · exact hc_ne hc0
   · exact hb hb0
 rw [Point.add_of_Y_ne hny2] at h4_neg3
 have hx4 : E₃.toAffine.addX b b (E₃.toAffine.slope b b (c * b) (c * b)) = c :=
   (Point.some.inj h4_neg3).1
 have hsl4 : E₃.toAffine.slope b b (c * b) (c * b) = (b - c + c ^ 2) / c := by
   rw [slope_of_Y_ne rfl hny2, negY, ha₁, ha₂, ha₃, ha₄]
   have hden : c * b - (-(c * b) - (1 - c) * b - -b) = c * b := by ring
   rw [hden]
   have hcb0 : c * b ≠ 0 := mul_ne_zero hc_ne hb
   rw [div_eq_div_iff hcb0 hc_ne]; ring
 rw [addX, hsl4, ha₁, ha₂] at hx4
 have hbc_eq : b ^ 2 - c * b - c ^ 3 = 0 := by
   field_simp [hc_ne] at hx4
   linear_combination hx4
 let d : ℚ := b / c
 have hd_ne : d ≠ 0 := div_ne_zero hb hc_ne
 have hd_ne1 : d ≠ 1 := by
   intro h1; apply hcb_ne
   have : b = c := by rw [← div_eq_one_iff_eq hc_ne]; exact h1
   exact this.symm
 have hc_d : c = d ^ 2 - d := by
   simp only [d]; field_simp [hc_ne]; linear_combination -hbc_eq
 have hb_d : b = d ^ 3 - d ^ 2 := by
   have : b = d * c := by simp only [d]; field_simp [hc_ne]
   rw [this, hc_d]; ring
 let r : ℤ := d.num
 let s : ℤ := (d.den : ℤ)
 have hs_pos : 0 < s := Int.natCast_pos.mpr d.den_pos
 have hs_ne : (s : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hs_pos.ne'
 have hr_ne : r ≠ 0 := Rat.num_ne_zero.mpr hd_ne
 have hrs_ne : r ≠ s := by
   intro h
   apply hd_ne1
   rw [← Rat.num_div_den d]
   change (r : ℚ) / (s : ℚ) = 1
   rw [h, div_self hs_ne]
 have hcop : IsCoprime r s :=
   Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [r, s, Int.gcd, Nat.Coprime] using d.reduced)
 have hd_eq : d = (r : ℚ) / (s : ℚ) := by simp [r, s, Rat.num_div_den]
 let C₂ : VariableChange ℚ := ⟨Units.mk0 (1 / (s : ℚ) ^ 2) (div_ne_zero one_ne_zero (pow_ne_zero 2 hs_ne)), 0, 0, 0⟩
 refine ⟨r, s, C₂ * C₁, hcop, hs_pos, hr_ne, hrs_ne, ?_⟩
 rw [mul_smul]; change _ = C₂ • E₃
 ext
 · simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
     variableChange_a₁, C₂, ha₁, hc_d, hd_eq, Units.val_inv_eq_inv_val, Units.val_mk0,
     inv_div, div_one, mul_zero, add_zero]
   change ((s ^ 2 + r * s - r ^ 2 : ℤ) : ℚ) = _
   push_cast; field_simp [hs_ne]; ring
 · simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₂,
     variableChange_a₂, C₂, ha₂, hb_d, hd_eq, Units.val_inv_eq_inv_val, Units.val_mk0,
     inv_div, div_one, mul_zero, zero_mul, sub_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)]
   change ((r ^ 2 * s * (s - r) : ℤ) : ℚ) = _
   push_cast; field_simp [hs_ne]; ring
 · simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₃,
     variableChange_a₃, C₂, ha₃, hb_d, hd_eq, Units.val_inv_eq_inv_val, Units.val_mk0,
     inv_div, div_one, mul_zero, zero_mul, add_zero]
   change ((r ^ 2 * s ^ 3 * (s - r) : ℤ) : ℚ) = _
   push_cast; field_simp [hs_ne]; ring
 · simp [WeierstrassCurve.baseChange, C₂, variableChange_a₄, ha₄]
 · simp [WeierstrassCurve.baseChange, C₂, variableChange_a₆, ha₆]
end TateNormalForms
section EliminateL7
lemma w4 {z : ℤ} (_hz : z ≠ 0) (hodd : ¬ (2 : ℤ) ∣ z)
   (hno : ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ((q : ℤ) ∣ z)) : z = 1 ∨ z = -1 := by
 by_contra hne
 have hgt : 1 < z.natAbs := by omega
 obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd (by omega : z.natAbs ≠ 1)
 have hqz : (q : ℤ) ∣ z := Int.natCast_dvd.mpr hqdvd
 by_cases hq2 : q = 2
 · rw [hq2] at hqz; exact hodd (by simpa using hqz)
 · exact hno q hq hq2 hqz
theorem w0G {E : WeierstrassCurve ℚ} [E.IsElliptic]
   (hcond : w7 E 2) {Q : E.toAffine.Point} (hQ : Q ≠ 0) (h7Q : 7 • Q = 0) : False := by
 obtain ⟨r, s, C, hcop, hs_pos, hr_ne, hrs_ne, hW⟩ := tate_l7 hQ h7Q
 let W : WeierstrassCurve ℤ :=
   { a₁ := s ^ 2 + r * s - r ^ 2, a₂ := r ^ 2 * s * (s - r),
     a₃ := r ^ 2 * s ^ 3 * (s - r), a₄ := 0, a₆ := 0 }
 let Q7 : ℤ := r ^ 3 - 8 * r ^ 2 * s + 5 * r * s ^ 2 + s ^ 3
 have hWΔ : W.Δ = -(r ^ 7 * s ^ 7 * (s - r) ^ 7 * Q7) := by
   simp only [W, Q7, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
     WeierstrassCurve.b₆, WeierstrassCurve.b₈]
   ring
 have hWΔ_ne : W.Δ ≠ 0 := by
   intro h0
   have h1 : (W.baseChange ℚ).Δ = 0 := by simp [WeierstrassCurve.baseChange, map_Δ, h0]
   rw [hW, variableChange_Δ] at h1
   exact mul_ne_zero (pow_ne_zero 12 C.u⁻¹.ne_zero) (E.coe_Δ' ▸ E.Δ'.ne_zero) h1
 have hQ7_ne : Q7 ≠ 0 := fun h0 => hWΔ_ne (by rw [hWΔ, h0, mul_zero, neg_zero])
 have hno_odd : ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ((q : ℤ) ∣ W.Δ) := by
   intro q hq hq2 hqΔ
   have : Fact q.Prime := ⟨hq⟩
   obtain ⟨m, hmΔ, hmc₄, _⟩ := wa hcond hW q hq2
   have hm_pos : 1 ≤ m := by
     have hpos : 1 ≤ padicValInt q W.Δ := by
       rw [padicValInt]
       exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr hWΔ_ne) (Int.natCast_dvd.mp hqΔ)
     change padicValInt q W.Δ = 12 * m at hmΔ
     omega
   have hq_c4 : (q : ℤ) ∣ W.c₄ := dvd_trans (dvd_pow_self (q : ℤ) (by omega : 4 * m ≠ 0)) hmc₄
   have hq_prime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
   have hfac : (q : ℤ) ∣ r ∨ (q : ℤ) ∣ s ∨ (q : ℤ) ∣ (s - r) ∨ (q : ℤ) ∣ Q7 := by
     rw [hWΔ, dvd_neg] at hqΔ
     rcases hq_prime.dvd_or_dvd hqΔ with h123 | h4
     · rcases hq_prime.dvd_or_dvd h123 with h12 | h3
       · rcases hq_prime.dvd_or_dvd h12 with h1 | h2
         · exact Or.inl (hq_prime.dvd_of_dvd_pow h1)
         · exact Or.inr (Or.inl (hq_prime.dvd_of_dvd_pow h2))
       · exact Or.inr (Or.inr (Or.inl (hq_prime.dvd_of_dvd_pow h3)))
     · exact Or.inr (Or.inr (Or.inr h4))
   have hnot_both : ¬ ((q : ℤ) ∣ r ∧ (q : ℤ) ∣ s) := by
     rintro ⟨hr, hs⟩
     obtain ⟨a, b, hab⟩ := hcop
     have h1 : (q : ℤ) ∣ 1 := by rw [← hab]; exact dvd_add (dvd_mul_of_dvd_right hr a) (dvd_mul_of_dvd_right hs b)
     exact hq_prime.not_isUnit (isUnit_of_dvd_one h1)
   have hnot_r : ¬ ((q : ℤ) ∣ r) := by
     intro hqr
     have hr0 : (r : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd r q).mpr hqr
     have hc4_0 : (W.c₄ : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd W.c₄ q).mpr hq_c4
     have hs8_0 : (s : ZMod q) ^ 8 = 0 := by
       have hcalc : (W.c₄ : ZMod q) = (s : ZMod q) ^ 8 := by
         simp only [W, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
         push_cast; rw [hr0]; ring
       rw [← hcalc, hc4_0]
     have hs0 : (s : ZMod q) = 0 := eq_zero_of_pow_eq_zero hs8_0
     have hqs : (q : ℤ) ∣ s := (ZMod.intCast_zmod_eq_zero_iff_dvd s q).mp hs0
     exact hnot_both ⟨hqr, hqs⟩
   have hnot_s : ¬ ((q : ℤ) ∣ s) := by
     intro hqs
     have hs0 : (s : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd s q).mpr hqs
     have hc4_0 : (W.c₄ : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd W.c₄ q).mpr hq_c4
     have hr8_0 : (r : ZMod q) ^ 8 = 0 := by
       have hcalc : (W.c₄ : ZMod q) = (r : ZMod q) ^ 8 := by
         simp only [W, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
         push_cast; rw [hs0]; ring
       rw [← hcalc, hc4_0]
     have hr0 : (r : ZMod q) = 0 := eq_zero_of_pow_eq_zero hr8_0
     have hqr : (q : ℤ) ∣ r := (ZMod.intCast_zmod_eq_zero_iff_dvd r q).mp hr0
     exact hnot_both ⟨hqr, hqs⟩
   have hnot_sr : ¬ ((q : ℤ) ∣ (s - r)) := by
     intro hqsr
     have hsr0 : ((s - r : ℤ) : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (s - r) q).mpr hqsr
     have hrs_eq : (r : ZMod q) = (s : ZMod q) := by
       rw [Int.cast_sub, sub_eq_zero] at hsr0; exact hsr0.symm
     have hc4_0 : (W.c₄ : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd W.c₄ q).mpr hq_c4
     have hs8_0 : (s : ZMod q) ^ 8 = 0 := by
       have hcalc : (W.c₄ : ZMod q) = (s : ZMod q) ^ 8 := by
         simp only [W, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
         push_cast; rw [hrs_eq]; ring
       rw [← hcalc, hc4_0]
     have hs0 : (s : ZMod q) = 0 := eq_zero_of_pow_eq_zero hs8_0
     exact hnot_s ((ZMod.intCast_zmod_eq_zero_iff_dvd s q).mp hs0)
   rcases hfac with hqr | hqs | hqsr | hqQ7
   · exact hnot_r hqr
   · exact hnot_s hqs
   · exact hnot_sr hqsr
   · have hbez : (444 * r ^ 7 - 4781 * r ^ 6 * s + 12530 * r ^ 5 * s ^ 2 -
         6853 * r ^ 4 * s ^ 3 - 693 * r ^ 3 * s ^ 4 + 6776 * r ^ 2 * s ^ 5 -
         1540 * r * s ^ 6 - 1661 * s ^ 7) * Q7 +
         (-444 * r ^ 2 + 3005 * r * s + 1710 * s ^ 2) * W.c₄ = 49 * s ^ 10 := by
       simp only [W, Q7, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
       ring
     have hq49s : (q : ℤ) ∣ 49 * s ^ 10 := by
       rw [← hbez]
       exact dvd_add (dvd_mul_of_dvd_right hqQ7 _) (dvd_mul_of_dvd_right hq_c4 _)
     have hq49 : (q : ℤ) ∣ 49 := by
       rcases hq_prime.dvd_or_dvd hq49s with h | h
       · exact h
       · exact absurd (hq_prime.dvd_of_dvd_pow h) hnot_s
     have hq7 : q = 7 := by
       have hnat : q ∣ 49 := Int.natCast_dvd_natCast.mp hq49
       have h7 : q ∣ 7 := hq.dvd_of_dvd_pow (show q ∣ 7 ^ 2 by simpa using hnat)
       exact ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp h7)
     subst hq7
     have hQ7_id : Q7 = (r - 5 * s) ^ 3 + 7 * s * (r - 5 * s) ^ 2 - 49 * s ^ 3 := by
       simp only [Q7]; ring
     have h7_rm5s : (7 : ℤ) ∣ (r - 5 * s) := by
       have h7_cube : (7 : ℤ) ∣ (r - 5 * s) ^ 3 := by
         have : (r - 5 * s) ^ 3 = Q7 - 7 * (s * (r - 5 * s) ^ 2 - 7 * s ^ 3) := by
           linear_combination -hQ7_id
         rw [this]
         exact dvd_sub hqQ7 (dvd_mul_right 7 _)
       exact hq_prime.dvd_of_dvd_pow h7_cube
     obtain ⟨t, ht⟩ := h7_rm5s
     have hQ7_3 : ¬ ((7 : ℤ) ^ 3 ∣ Q7) := by
       intro h3
       have hQ7_t : Q7 = 49 * (7 * t ^ 3 + 7 * t ^ 2 * s - s ^ 3) := by
         rw [hQ7_id, ht]; ring
       rw [hQ7_t] at h3
       have h7_fac : (7 : ℤ) ∣ (7 * t ^ 3 + 7 * t ^ 2 * s - s ^ 3) := by
         obtain ⟨k, hk⟩ := h3
         exact ⟨k, by linarith⟩
       have h7_s3 : (7 : ℤ) ∣ s ^ 3 := by
         have : s ^ 3 = 7 * (t ^ 3 + t ^ 2 * s) - (7 * t ^ 3 + 7 * t ^ 2 * s - s ^ 3) := by ring
         rw [this]; exact dvd_sub (dvd_mul_right 7 _) h7_fac
       exact hnot_s (hq_prime.dvd_of_dvd_pow h7_s3)
     have h7_dvd12 : (7 : ℤ) ^ 3 ∣ W.Δ := by
       have h12 : (7 : ℤ) ^ (12 * m) ∣ W.Δ := by
         rw [← hmΔ]; exact padicValInt_dvd W.Δ
       exact dvd_trans (pow_dvd_pow (7 : ℤ) (by omega : 3 ≤ 12 * m)) h12
     rw [hWΔ, dvd_neg] at h7_dvd12
     have hcop7 : IsCoprime ((7 : ℤ) ^ 3) (r ^ 7 * s ^ 7 * (s - r) ^ 7) := by
       have h1 : IsCoprime (7 : ℤ) r := (hq_prime.coprime_iff_not_dvd).mpr hnot_r
       have h2 : IsCoprime (7 : ℤ) s := (hq_prime.coprime_iff_not_dvd).mpr hnot_s
       have h3 : IsCoprime (7 : ℤ) (s - r) := (hq_prime.coprime_iff_not_dvd).mpr hnot_sr
       exact (((h1.pow_right).mul_right (h2.pow_right)).mul_right (h3.pow_right)).pow_left
     exact hQ7_3 (hcop7.dvd_of_dvd_mul_left h7_dvd12)
 have hno_r : ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ((q : ℤ) ∣ r) := fun q hq hq2 hr =>
   hno_odd q hq hq2 (by rw [hWΔ, dvd_neg]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow hr (by norm_num)) _) _) _)
 have hno_s : ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ((q : ℤ) ∣ s) := fun q hq hq2 hs =>
   hno_odd q hq hq2 (by rw [hWΔ, dvd_neg]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hs (by norm_num)) _) _) _)
 have hno_sr : ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ((q : ℤ) ∣ (s - r)) := fun q hq hq2 hsr =>
   hno_odd q hq hq2 (by rw [hWΔ, dvd_neg]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hsr (by norm_num)) _) _)
 have hno_Q7 : ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ((q : ℤ) ∣ Q7) := fun q hq hq2 hQ =>
   hno_odd q hq hq2 (by rw [hWΔ, dvd_neg]; exact dvd_mul_of_dvd_right hQ _)
 have hnot_both_even : ¬ ((2 : ℤ) ∣ r ∧ (2 : ℤ) ∣ s) := by
   rintro ⟨hr2, hs2⟩
   obtain ⟨a, b, hab⟩ := hcop
   have h1 : (2 : ℤ) ∣ 1 := by rw [← hab]; exact dvd_add (dvd_mul_of_dvd_right hr2 a) (dvd_mul_of_dvd_right hs2 b)
   omega
 have h13 : (13 : ℤ) ∣ Q7 := by
   by_cases hr2 : (2 : ℤ) ∣ r
   · have hs_odd : ¬ (2 : ℤ) ∣ s := fun hs2 => hnot_both_even ⟨hr2, hs2⟩
     have hsr_odd : ¬ (2 : ℤ) ∣ (s - r) := fun h => hs_odd (by obtain ⟨k, hk⟩ := hr2; obtain ⟨m, hm⟩ := h; exact ⟨m + k, by omega⟩)
     have hs1 : s = 1 := by
       rcases w4 hs_pos.ne' hs_odd hno_s with h | h <;> omega
     have hsr1 : s - r = 1 ∨ s - r = -1 :=
       w4 (sub_ne_zero.mpr hrs_ne.symm) hsr_odd hno_sr
     have hr_val : r = 2 := by omega
     simp only [Q7, hs1, hr_val]; norm_num
   · by_cases hs2 : (2 : ℤ) ∣ s
     · have hsr_odd : ¬ (2 : ℤ) ∣ (s - r) := fun h => hr2 (by obtain ⟨k, hk⟩ := hs2; obtain ⟨m, hm⟩ := h; exact ⟨k - m, by omega⟩)
       have hr1 : r = 1 ∨ r = -1 := w4 hr_ne hr2 hno_r
       have hsr1 : s - r = 1 ∨ s - r = -1 :=
         w4 (sub_ne_zero.mpr hrs_ne.symm) hsr_odd hno_sr
       rcases hr1 with rfl | rfl <;> rcases hsr1 with h | h
       · have hs_val : s = 2 := by omega
         simp only [Q7, hs_val]; norm_num
       · omega
       · omega
       · omega
     · have hr1 : r = 1 ∨ r = -1 := w4 hr_ne hr2 hno_r
       have hs1 : s = 1 := by
         rcases w4 hs_pos.ne' hs2 hno_s with h | h <;> omega
       have hr_val : r = -1 := by rcases hr1 with h | h <;> omega
       simp only [Q7, hs1, hr_val]; norm_num
 exact hno_Q7 13 (by decide) (by norm_num) h13
end EliminateL7
end S3
section S4
section NaiveHeightDescent
def w0 (A B C : ℤ) : WeierstrassCurve ℚ :=
 ({ a₁ := 0, a₂ := A, a₃ := 0, a₄ := B, a₆ := C } : WeierstrassCurve ℤ).baseChange ℚ
@[simp] lemma shortCurve_a₁ (A B C : ℤ) : (w0 A B C).a₁ = 0 := by simp [w0, WeierstrassCurve.baseChange]
@[simp] lemma shortCurve_a₂ (A B C : ℤ) : (w0 A B C).a₂ = (A : ℚ) := by simp [w0, WeierstrassCurve.baseChange]
@[simp] lemma shortCurve_a₃ (A B C : ℤ) : (w0 A B C).a₃ = 0 := by simp [w0, WeierstrassCurve.baseChange]
@[simp] lemma shortCurve_a₄ (A B C : ℤ) : (w0 A B C).a₄ = (B : ℚ) := by simp [w0, WeierstrassCurve.baseChange]
@[simp] lemma shortCurve_a₆ (A B C : ℤ) : (w0 A B C).a₆ = (C : ℚ) := by simp [w0, WeierstrassCurve.baseChange]
def wg (x : ℚ) : ℕ := max x.num.natAbs x.den
def w5 {W : WeierstrassCurve ℚ} : W.toAffine.Point → ℕ
 | .zero => 0
 | .some x _ _ => wg x
lemma wz {p q : ℤ} (hq : q ≠ 0) :
   max p.natAbs q.natAbs = Nat.gcd p.natAbs q.natAbs * wg ((p : ℚ) / (q : ℚ)) := by
 set x : ℚ := (p : ℚ) / (q : ℚ)
 have hcross : p * (x.den : ℤ) = x.num * q := by
   have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq
   have hd' : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_pos.ne'
   have hrat : (x.num : ℚ) / (x.den : ℚ) = (p : ℚ) / (q : ℚ) := Rat.num_div_den x
   have heq : (p : ℚ) * (x.den : ℚ) = (x.num : ℚ) * (q : ℚ) := by
     field_simp [hq', hd'] at hrat; linear_combination -hrat
   exact_mod_cast heq
 have hnat : p.natAbs * x.den = x.num.natAbs * q.natAbs := by
   have h := congr_arg Int.natAbs hcross
   simpa [Int.natAbs_mul] using h
 have hcop : Nat.Coprime x.num.natAbs x.den := x.reduced
 have hdvd_q : x.den ∣ q.natAbs := by
   have : x.den ∣ x.num.natAbs * q.natAbs := ⟨p.natAbs, by linarith⟩
   exact hcop.symm.dvd_of_dvd_mul_left this
 obtain ⟨k, hk⟩ := hdvd_q
 have hp_eq : p.natAbs = k * x.num.natAbs := by
   have h1 : p.natAbs * x.den = (k * x.num.natAbs) * x.den := by
     rw [hnat, hk]; ring
   exact Nat.eq_of_mul_eq_mul_right x.den_pos h1
 have hq_eq : q.natAbs = k * x.den := by rw [hk, mul_comm]
 have hgcd : Nat.gcd p.natAbs q.natAbs = k := by
   rw [hp_eq, hq_eq, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
 rw [hgcd, hp_eq, hq_eq, wg, ← Nat.mul_max_mul_left]
private lemma w0h (A B C u v : ℤ) :
   4 * v * (-3 * u ^ 2 - 2 * A * u * v + (A ^ 2 - 4 * B) * v ^ 2) *
     (u ^ 4 - 2 * B * u ^ 2 * v ^ 2 - 8 * C * u * v ^ 3 + (B ^ 2 - 4 * A * C) * v ^ 4) +
   (3 * u ^ 3 - A * u ^ 2 * v - 5 * B * u * v ^ 2 + (2 * A * B - 27 * C) * v ^ 3) *
     (4 * (u ^ 3 * v + A * u ^ 2 * v ^ 2 + B * u * v ^ 3 + C * v ^ 4)) =
   4 * (A ^ 2 * B ^ 2 - 4 * B ^ 3 - 4 * A ^ 3 * C - 27 * C ^ 2 + 18 * A * B * C) * v ^ 7 := by
 ring
private lemma w0i (A B C u v : ℤ) :
   4 * v * ((-4 * A ^ 3 * C + A ^ 2 * B ^ 2 + 6 * A * B * C - B ^ 3 - 3 * C ^ 2) * u ^ 2 +
     (-4 * A ^ 2 * B * C + A * B ^ 3 + 4 * A * C ^ 2 + B ^ 2 * C) * u * v +
     (-C * (4 * A ^ 2 * C - A * B ^ 2 - 2 * B * C)) * v ^ 2) *
     (u ^ 4 - 2 * B * u ^ 2 * v ^ 2 - 8 * C * u * v ^ 3 + (B ^ 2 - 4 * A * C) * v ^ 4) +
   ((3 * (4 * A * B * C - B ^ 3 - 8 * C ^ 2)) * u ^ 3 +
     (-8 * A ^ 2 * B * C + 2 * A * B ^ 3 + 20 * A * C ^ 2 - B ^ 2 * C) * u ^ 2 * v +
     (-16 * A ^ 2 * C ^ 2 + B ^ 4 + 16 * B * C ^ 2) * u * v ^ 2 +
     (-(4 * A * C - B ^ 2) * (4 * A ^ 2 * C - A * B ^ 2 - 2 * B * C)) * v ^ 3) *
     (4 * (u ^ 3 * v + A * u ^ 2 * v ^ 2 + B * u * v ^ 3 + C * v ^ 4)) =
   4 * (A ^ 2 * B ^ 2 - 4 * B ^ 3 - 4 * A ^ 3 * C - 27 * C ^ 2 + 18 * A * B * C) * u ^ 6 * v := by
 ring
theorem WK (A B C : ℤ) (hΔ : A ^ 2 * B ^ 2 - 4 * B ^ 3 - 4 * A ^ 3 * C - 27 * C ^ 2 + 18 * A * B * C ≠ 0) :
   ∃ K : ℕ, 0 < K ∧ ∀ Q : (w0 A B C).toAffine.Point, 2 • Q ≠ 0 →
     w5 Q ^ 3 ≤ K * w5 (2 • Q) := by
 set D3 : ℤ := A ^ 2 * B ^ 2 - 4 * B ^ 3 - 4 * A ^ 3 * C - 27 * C ^ 2 + 18 * A * B * C
 have hD3_ne : D3 ≠ 0 := hΔ
 set c_p2 : ℤ := -4 * A ^ 3 * C + A ^ 2 * B ^ 2 + 6 * A * B * C - B ^ 3 - 3 * C ^ 2
 set c_p1 : ℤ := -4 * A ^ 2 * B * C + A * B ^ 3 + 4 * A * C ^ 2 + B ^ 2 * C
 set c_p0 : ℤ := -C * (4 * A ^ 2 * C - A * B ^ 2 - 2 * B * C)
 set c_q3 : ℤ := 3 * (4 * A * B * C - B ^ 3 - 8 * C ^ 2)
 set c_q2 : ℤ := -8 * A ^ 2 * B * C + 2 * A * B ^ 3 + 20 * A * C ^ 2 - B ^ 2 * C
 set c_q1 : ℤ := -16 * A ^ 2 * C ^ 2 + B ^ 4 + 16 * B * C ^ 2
 set c_q0 : ℤ := -(4 * A * C - B ^ 2) * (4 * A ^ 2 * C - A * B ^ 2 - 2 * B * C)
 set M1 : ℕ := 4 * (c_p2.natAbs + c_p1.natAbs + c_p0.natAbs) +
     (c_q3.natAbs + c_q2.natAbs + c_q1.natAbs + c_q0.natAbs)
 set M2 : ℕ := 4 * (3 + (2 * A).natAbs + (A ^ 2 - 4 * B).natAbs) +
     (3 + A.natAbs + (5 * B).natAbs + (2 * A * B - 27 * C).natAbs)
 refine ⟨max M1 M2 + 1, by omega, ?_⟩
 intro Q h2Q
 rcases Q with _ | ⟨x, y, hns⟩
 · change 2 • (0 : (w0 A B C).toAffine.Point) ≠ 0 at h2Q
   exact absurd (nsmul_zero 2) h2Q
 have hy_ne : y ≠ 0 := by
   intro hy0
   apply h2Q
   rw [two_nsmul]
   apply Point.add_of_Y_eq rfl
   simp [negY, hy0]
 have hny : y ≠ (w0 A B C).toAffine.negY x y := by
   simp only [negY, shortCurve_a₁, shortCurve_a₃, zero_mul, sub_zero]
   intro h; apply hy_ne; linear_combination h / 2
 have h2_eq : 2 • Point.some x y hns =
     .some ((w0 A B C).toAffine.addX x x ((w0 A B C).toAffine.slope x x y y))
       ((w0 A B C).toAffine.addY x x y ((w0 A B C).toAffine.slope x x y y))
       (nonsingular_add hns hns (fun h => hny h.2)) := by
   rw [two_nsmul, Point.add_of_Y_ne hny]
 let u : ℤ := x.num
 let v : ℤ := (x.den : ℤ)
 have hv_pos : 0 < v := Nat.cast_pos.mpr x.den_pos
 have hv_ne : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv_pos.ne'
 have hx_eq : x = (u : ℚ) / (v : ℚ) := by simp [u, v, Rat.num_div_den]
 set F : ℤ := u ^ 4 - 2 * B * u ^ 2 * v ^ 2 - 8 * C * u * v ^ 3 + (B ^ 2 - 4 * A * C) * v ^ 4
 set G0 : ℤ := u ^ 3 * v + A * u ^ 2 * v ^ 2 + B * u * v ^ 3 + C * v ^ 4
 set G : ℤ := 4 * G0
 have hcurve : y ^ 2 = x ^ 3 + (A : ℚ) * x ^ 2 + (B : ℚ) * x + (C : ℚ) := by
   have h := (equation_iff x y).mp hns.1
   simpa [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆] using h
 have hG_ne : G ≠ 0 := by
   intro h0
   have hG0 : (G0 : ℚ) = 0 := by
     have : G0 = 0 := by omega
     exact_mod_cast this
   have hy2 : y ^ 2 = (G0 : ℚ) / (v : ℚ) ^ 4 := by
     rw [hcurve, hx_eq]; simp only [G0]; push_cast; field_simp [hv_ne]
   rw [hG0, zero_div] at hy2
   exact hy_ne (sq_eq_zero_iff.mp hy2)
 have hx2_eq : (w0 A B C).toAffine.addX x x ((w0 A B C).toAffine.slope x x y y) =
     (F : ℚ) / (G : ℚ) := by
   rw [slope_of_Y_ne rfl hny, addX]
   simp only [negY, shortCurve_a₁, shortCurve_a₂, shortCurve_a₃,
     shortCurve_a₄, zero_mul, sub_zero, add_zero, sub_neg_eq_add]
   have hden1 : y + y ≠ 0 := by intro h; exact hy_ne (by linear_combination h / 2)
   have hG_q : (G : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hG_ne
   rw [eq_div_iff hG_q]
   have hstep : ((3 * x ^ 2 + 2 * (A : ℚ) * x + (B : ℚ)) / (y + y)) ^ 2 - (A : ℚ) - x - x =
       (x ^ 4 - 2 * (B : ℚ) * x ^ 2 - 8 * (C : ℚ) * x + ((B : ℚ) ^ 2 - 4 * (A : ℚ) * (C : ℚ))) /
         (4 * y ^ 2) := by
     rw [show y + y = 2 * y by ring, div_pow, show (2 * y) ^ 2 = 4 * y ^ 2 by ring]
     field_simp [hy_ne]
     linear_combination -(4 * (A : ℚ) + 8 * x) * hcurve
   rw [hstep, hcurve, hx_eq]
   have hGq2 : 4 * (((u : ℚ) / (v : ℚ)) ^ 3 + (A : ℚ) * ((u : ℚ) / (v : ℚ)) ^ 2 +
       (B : ℚ) * ((u : ℚ) / (v : ℚ)) + (C : ℚ)) = (G : ℚ) / (v : ℚ) ^ 4 := by
     simp only [G, G0]; push_cast; field_simp [hv_ne]
   rw [hGq2]
   simp only [F]; push_cast; field_simp [hv_ne, hG_q]
 have hbez2 : 4 * v * (-3 * u ^ 2 - 2 * A * u * v + (A ^ 2 - 4 * B) * v ^ 2) * F +
     (3 * u ^ 3 - A * u ^ 2 * v - 5 * B * u * v ^ 2 + (2 * A * B - 27 * C) * v ^ 3) * G =
     4 * D3 * v ^ 7 := w0h A B C u v
 have hbez1 : 4 * v * (c_p2 * u ^ 2 + c_p1 * u * v + c_p0 * v ^ 2) * F +
     (c_q3 * u ^ 3 + c_q2 * u ^ 2 * v + c_q1 * u * v ^ 2 + c_q0 * v ^ 3) * G =
     4 * D3 * u ^ 6 * v := w0i A B C u v
 set d := Nat.gcd F.natAbs G.natAbs
 have hd_dvd_F : (d : ℤ) ∣ F := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
 have hd_dvd_G : (d : ℤ) ∣ G := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
 have hd_dvd_u6v : (d : ℤ) ∣ 4 * D3 * u ^ 6 * v := by
   rw [← hbez1]; exact dvd_add (dvd_mul_of_dvd_right hd_dvd_F _) (dvd_mul_of_dvd_right hd_dvd_G _)
 have hd_dvd_v7 : (d : ℤ) ∣ 4 * D3 * v ^ 7 := by
   rw [← hbez2]; exact dvd_add (dvd_mul_of_dvd_right hd_dvd_F _) (dvd_mul_of_dvd_right hd_dvd_G _)
 have hd_dvd_4D3 : d ∣ (4 * D3).natAbs := by
   have hcop_uv : Nat.Coprime u.natAbs v.natAbs := by simpa [u, v] using x.reduced
   have hcop_Fv : IsCoprime F v := by
     have hcop_u4v : IsCoprime (u ^ 4) v := (Int.isCoprime_iff_gcd_eq_one.mpr hcop_uv).pow_left
     obtain ⟨r, s, hrs⟩ := hcop_u4v
     exact ⟨r, s + r * (2 * B * u ^ 2 * v + 8 * C * u * v ^ 2 - (B ^ 2 - 4 * A * C) * v ^ 3), by
       simp only [F]; linear_combination hrs⟩
   have hcop_dv : Nat.Coprime d v.natAbs := by
     obtain ⟨r, s, hrs⟩ := hcop_Fv
     obtain ⟨k, hk⟩ := hd_dvd_F
     have hcdv : IsCoprime (d : ℤ) v := ⟨r * k, s, by linear_combination hrs - r * hk⟩
     have hgcd : Int.gcd (d : ℤ) v = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcdv
     simpa [Nat.Coprime, Int.gcd] using hgcd
   have hu6 : d ∣ (4 * D3).natAbs * u.natAbs ^ 6 := by
     have h1 : d ∣ ((4 * D3).natAbs * u.natAbs ^ 6) * v.natAbs := by
       have := Int.natCast_dvd.mp hd_dvd_u6v; simpa [Int.natAbs_mul, Int.natAbs_pow, mul_assoc] using this
     exact hcop_dv.dvd_of_dvd_mul_right h1
   have hv7 : d ∣ (4 * D3).natAbs * v.natAbs ^ 7 := by
     have := Int.natCast_dvd.mp hd_dvd_v7; simpa [Int.natAbs_mul, Int.natAbs_pow] using this
   have hcop67 : Nat.Coprime (u.natAbs ^ 6) (v.natAbs ^ 7) := hcop_uv.pow 6 7
   have hgcd_uv : d ∣ Nat.gcd ((4 * D3).natAbs * u.natAbs ^ 6) ((4 * D3).natAbs * v.natAbs ^ 7) :=
     Nat.dvd_gcd hu6 hv7
   rwa [Nat.gcd_mul_left, hcop67.gcd_eq_one, mul_one] at hgcd_uv
 have hd_le : d ≤ (4 * D3).natAbs :=
   Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_ne_zero (by norm_num) hD3_ne)) hd_dvd_4D3
 set H := wg x
 have hu_le : u.natAbs ≤ H := le_max_left _ _
 have hv_le : v.natAbs ≤ H := le_max_right _ _
 have hH_pos : 1 ≤ H := le_trans x.den_pos (le_max_right _ _)
 set mFG := max F.natAbs G.natAbs
 have hF_le : F.natAbs ≤ mFG := le_max_left _ _
 have hG_le : G.natAbs ≤ mFG := le_max_right _ _
 have hv_ge1 : 1 ≤ v.natAbs := x.den_pos
 have hbd_u : (4 * D3).natAbs * u.natAbs ^ 6 ≤ M1 * H ^ 3 * mFG := by
   have hle_v : (4 * D3).natAbs * u.natAbs ^ 6 ≤ (4 * D3 * u ^ 6 * v).natAbs := by
     have h1 : (4 * D3 * u ^ 6 * v).natAbs = (4 * D3).natAbs * u.natAbs ^ 6 * v.natAbs := by
       simp [Int.natAbs_mul, Int.natAbs_pow]
     rw [h1]
     exact Nat.le_mul_of_pos_right _ hv_ge1
   refine hle_v.trans ?_
   rw [← hbez1]
   have hP1 : (c_p2 * u ^ 2 + c_p1 * u * v + c_p0 * v ^ 2).natAbs ≤
       (c_p2.natAbs + c_p1.natAbs + c_p0.natAbs) * H ^ 2 := by
     calc _ ≤ (c_p2 * u ^ 2 + c_p1 * u * v).natAbs + (c_p0 * v ^ 2).natAbs := Int.natAbs_add_le _ _
       _ ≤ (c_p2 * u ^ 2).natAbs + (c_p1 * u * v).natAbs + (c_p0 * v ^ 2).natAbs :=
           Nat.add_le_add_right (Int.natAbs_add_le _ _) _
       _ = c_p2.natAbs * u.natAbs ^ 2 + c_p1.natAbs * u.natAbs * v.natAbs + c_p0.natAbs * v.natAbs ^ 2 := by
           simp [Int.natAbs_mul, Int.natAbs_pow]
       _ ≤ c_p2.natAbs * H ^ 2 + c_p1.natAbs * H ^ 2 + c_p0.natAbs * H ^ 2 := by
           have h_uu : u.natAbs ^ 2 ≤ H ^ 2 := Nat.pow_le_pow_left hu_le 2
           have h_uv : u.natAbs * v.natAbs ≤ H ^ 2 := by rw [sq]; exact Nat.mul_le_mul hu_le hv_le
           have h_vv : v.natAbs ^ 2 ≤ H ^ 2 := Nat.pow_le_pow_left hv_le 2
           have t1 : c_p2.natAbs * u.natAbs ^ 2 ≤ c_p2.natAbs * H ^ 2 := Nat.mul_le_mul_left _ h_uu
           have t2 : c_p1.natAbs * u.natAbs * v.natAbs ≤ c_p1.natAbs * H ^ 2 := by
             rw [mul_assoc]; exact Nat.mul_le_mul_left _ h_uv
           have t3 : c_p0.natAbs * v.natAbs ^ 2 ≤ c_p0.natAbs * H ^ 2 := Nat.mul_le_mul_left _ h_vv
           exact Nat.add_le_add (Nat.add_le_add t1 t2) t3
       _ = (c_p2.natAbs + c_p1.natAbs + c_p0.natAbs) * H ^ 2 := by ring
   have hQ1 : (c_q3 * u ^ 3 + c_q2 * u ^ 2 * v + c_q1 * u * v ^ 2 + c_q0 * v ^ 3).natAbs ≤
       (c_q3.natAbs + c_q2.natAbs + c_q1.natAbs + c_q0.natAbs) * H ^ 3 := by
     calc _ ≤ (c_q3 * u ^ 3 + c_q2 * u ^ 2 * v + c_q1 * u * v ^ 2).natAbs + (c_q0 * v ^ 3).natAbs :=
           Int.natAbs_add_le _ _
       _ ≤ (c_q3 * u ^ 3 + c_q2 * u ^ 2 * v).natAbs + (c_q1 * u * v ^ 2).natAbs + (c_q0 * v ^ 3).natAbs :=
           Nat.add_le_add_right (Int.natAbs_add_le _ _) _
       _ ≤ (c_q3 * u ^ 3).natAbs + (c_q2 * u ^ 2 * v).natAbs + (c_q1 * u * v ^ 2).natAbs + (c_q0 * v ^ 3).natAbs :=
           Nat.add_le_add_right (Nat.add_le_add_right (Int.natAbs_add_le _ _) _) _
       _ = c_q3.natAbs * u.natAbs ^ 3 + c_q2.natAbs * u.natAbs ^ 2 * v.natAbs +
           c_q1.natAbs * u.natAbs * v.natAbs ^ 2 + c_q0.natAbs * v.natAbs ^ 3 := by
           simp [Int.natAbs_mul, Int.natAbs_pow]
       _ ≤ c_q3.natAbs * H ^ 3 + c_q2.natAbs * H ^ 3 + c_q1.natAbs * H ^ 3 + c_q0.natAbs * H ^ 3 := by
           have h3 : u.natAbs ^ 3 ≤ H ^ 3 := Nat.pow_le_pow_left hu_le 3
           have h21 : u.natAbs ^ 2 * v.natAbs ≤ H ^ 3 := by
             rw [show H ^ 3 = H ^ 2 * H by ring]
             exact Nat.mul_le_mul (Nat.pow_le_pow_left hu_le 2) hv_le
           have h12 : u.natAbs * v.natAbs ^ 2 ≤ H ^ 3 := by
             rw [show H ^ 3 = H * H ^ 2 by ring]
             exact Nat.mul_le_mul hu_le (Nat.pow_le_pow_left hv_le 2)
           have h03 : v.natAbs ^ 3 ≤ H ^ 3 := Nat.pow_le_pow_left hv_le 3
           have t1 : c_q3.natAbs * u.natAbs ^ 3 ≤ c_q3.natAbs * H ^ 3 := Nat.mul_le_mul_left _ h3
           have t2 : c_q2.natAbs * u.natAbs ^ 2 * v.natAbs ≤ c_q2.natAbs * H ^ 3 := by
             rw [mul_assoc]; exact Nat.mul_le_mul_left _ h21
           have t3 : c_q1.natAbs * u.natAbs * v.natAbs ^ 2 ≤ c_q1.natAbs * H ^ 3 := by
             rw [mul_assoc]; exact Nat.mul_le_mul_left _ h12
           have t4 : c_q0.natAbs * v.natAbs ^ 3 ≤ c_q0.natAbs * H ^ 3 := Nat.mul_le_mul_left _ h03
           exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add t1 t2) t3) t4
       _ = (c_q3.natAbs + c_q2.natAbs + c_q1.natAbs + c_q0.natAbs) * H ^ 3 := by ring
   calc _ ≤ (4 * v * (c_p2 * u ^ 2 + c_p1 * u * v + c_p0 * v ^ 2) * F).natAbs +
           ((c_q3 * u ^ 3 + c_q2 * u ^ 2 * v + c_q1 * u * v ^ 2 + c_q0 * v ^ 3) * G).natAbs :=
         Int.natAbs_add_le _ _
     _ = 4 * v.natAbs * (c_p2 * u ^ 2 + c_p1 * u * v + c_p0 * v ^ 2).natAbs * F.natAbs +
           (c_q3 * u ^ 3 + c_q2 * u ^ 2 * v + c_q1 * u * v ^ 2 + c_q0 * v ^ 3).natAbs * G.natAbs := by
         simp [Int.natAbs_mul]
     _ ≤ 4 * ((c_p2.natAbs + c_p1.natAbs + c_p0.natAbs) * H ^ 3) * mFG +
           ((c_q3.natAbs + c_q2.natAbs + c_q1.natAbs + c_q0.natAbs) * H ^ 3) * mFG := by
         have t1 : v.natAbs * (c_p2 * u ^ 2 + c_p1 * u * v + c_p0 * v ^ 2).natAbs ≤
             (c_p2.natAbs + c_p1.natAbs + c_p0.natAbs) * H ^ 3 := by
           calc v.natAbs * (c_p2 * u ^ 2 + c_p1 * u * v + c_p0 * v ^ 2).natAbs
               ≤ H * ((c_p2.natAbs + c_p1.natAbs + c_p0.natAbs) * H ^ 2) := Nat.mul_le_mul hv_le hP1
             _ = (c_p2.natAbs + c_p1.natAbs + c_p0.natAbs) * H ^ 3 := by ring
         have t1' : 4 * v.natAbs * (c_p2 * u ^ 2 + c_p1 * u * v + c_p0 * v ^ 2).natAbs ≤
             4 * ((c_p2.natAbs + c_p1.natAbs + c_p0.natAbs) * H ^ 3) := by
           rw [mul_assoc]; exact Nat.mul_le_mul_left 4 t1
         exact Nat.add_le_add (Nat.mul_le_mul t1' hF_le) (Nat.mul_le_mul hQ1 hG_le)
     _ = M1 * H ^ 3 * mFG := by simp only [M1]; ring
 have hbd_v : (4 * D3).natAbs * v.natAbs ^ 6 ≤ M2 * H ^ 3 * mFG := by
   have hle_v : (4 * D3).natAbs * v.natAbs ^ 6 ≤ (4 * D3 * v ^ 7).natAbs := by
     have h1 : (4 * D3 * v ^ 7).natAbs = (4 * D3).natAbs * v.natAbs ^ 6 * v.natAbs := by
       rw [pow_succ, ← mul_assoc]; simp [Int.natAbs_mul, Int.natAbs_pow]
     rw [h1]
     exact Nat.le_mul_of_pos_right _ hv_ge1
   refine hle_v.trans ?_
   rw [← hbez2]
   have hP2 : (-3 * u ^ 2 - 2 * A * u * v + (A ^ 2 - 4 * B) * v ^ 2).natAbs ≤
       (3 + (2 * A).natAbs + (A ^ 2 - 4 * B).natAbs) * H ^ 2 := by
     have hre : -3 * u ^ 2 - 2 * A * u * v + (A ^ 2 - 4 * B) * v ^ 2 =
         ((-3) * u ^ 2 + (-(2 * A)) * u * v) + (A ^ 2 - 4 * B) * v ^ 2 := by ring
     rw [hre]
     have s1 : (((-3) * u ^ 2 + (-(2 * A)) * u * v) + (A ^ 2 - 4 * B) * v ^ 2).natAbs ≤
         ((-3) * u ^ 2 + (-(2 * A)) * u * v).natAbs + ((A ^ 2 - 4 * B) * v ^ 2).natAbs :=
       Int.natAbs_add_le _ _
     have s2 : ((-3) * u ^ 2 + (-(2 * A)) * u * v).natAbs + ((A ^ 2 - 4 * B) * v ^ 2).natAbs ≤
         ((-3) * u ^ 2).natAbs + ((-(2 * A)) * u * v).natAbs + ((A ^ 2 - 4 * B) * v ^ 2).natAbs :=
       Nat.add_le_add_right (Int.natAbs_add_le _ _) _
     have s3 : ((-3) * u ^ 2).natAbs + ((-(2 * A)) * u * v).natAbs + ((A ^ 2 - 4 * B) * v ^ 2).natAbs =
         3 * u.natAbs ^ 2 + (2 * A).natAbs * u.natAbs * v.natAbs + (A ^ 2 - 4 * B).natAbs * v.natAbs ^ 2 := by
       simp [Int.natAbs_mul, Int.natAbs_pow]
     have s4 : 3 * u.natAbs ^ 2 + (2 * A).natAbs * u.natAbs * v.natAbs + (A ^ 2 - 4 * B).natAbs * v.natAbs ^ 2 ≤
         (3 + (2 * A).natAbs + (A ^ 2 - 4 * B).natAbs) * H ^ 2 := by
       have h_uu : u.natAbs ^ 2 ≤ H ^ 2 := Nat.pow_le_pow_left hu_le 2
       have h_uv : u.natAbs * v.natAbs ≤ H ^ 2 := by rw [sq]; exact Nat.mul_le_mul hu_le hv_le
       have h_vv : v.natAbs ^ 2 ≤ H ^ 2 := Nat.pow_le_pow_left hv_le 2
       have t1 : 3 * u.natAbs ^ 2 ≤ 3 * H ^ 2 := Nat.mul_le_mul_left 3 h_uu
       have t2 : (2 * A).natAbs * u.natAbs * v.natAbs ≤ (2 * A).natAbs * H ^ 2 := by
         rw [mul_assoc]; exact Nat.mul_le_mul_left _ h_uv
       have t3 : (A ^ 2 - 4 * B).natAbs * v.natAbs ^ 2 ≤ (A ^ 2 - 4 * B).natAbs * H ^ 2 :=
         Nat.mul_le_mul_left _ h_vv
       exact (Nat.add_le_add (Nat.add_le_add t1 t2) t3).trans_eq (by ring)
     exact (s1.trans s2).trans (s3 ▸ s4)
   have hQ2 : (3 * u ^ 3 - A * u ^ 2 * v - 5 * B * u * v ^ 2 + (2 * A * B - 27 * C) * v ^ 3).natAbs ≤
       (3 + A.natAbs + (5 * B).natAbs + (2 * A * B - 27 * C).natAbs) * H ^ 3 := by
     have hre : 3 * u ^ 3 - A * u ^ 2 * v - 5 * B * u * v ^ 2 + (2 * A * B - 27 * C) * v ^ 3 =
         ((3 * u ^ 3 + (-A) * u ^ 2 * v) + (-(5 * B)) * u * v ^ 2) + (2 * A * B - 27 * C) * v ^ 3 := by ring
     rw [hre]
     have s1 : (((3 * u ^ 3 + (-A) * u ^ 2 * v) + (-(5 * B)) * u * v ^ 2) + (2 * A * B - 27 * C) * v ^ 3).natAbs ≤
         ((3 * u ^ 3 + (-A) * u ^ 2 * v) + (-(5 * B)) * u * v ^ 2).natAbs + ((2 * A * B - 27 * C) * v ^ 3).natAbs :=
       Int.natAbs_add_le _ _
     have s2 : ((3 * u ^ 3 + (-A) * u ^ 2 * v) + (-(5 * B)) * u * v ^ 2).natAbs + ((2 * A * B - 27 * C) * v ^ 3).natAbs ≤
         (3 * u ^ 3 + (-A) * u ^ 2 * v).natAbs + ((-(5 * B)) * u * v ^ 2).natAbs + ((2 * A * B - 27 * C) * v ^ 3).natAbs :=
       Nat.add_le_add_right (Int.natAbs_add_le _ _) _
     have s3 : (3 * u ^ 3 + (-A) * u ^ 2 * v).natAbs + ((-(5 * B)) * u * v ^ 2).natAbs + ((2 * A * B - 27 * C) * v ^ 3).natAbs ≤
         (3 * u ^ 3).natAbs + ((-A) * u ^ 2 * v).natAbs + ((-(5 * B)) * u * v ^ 2).natAbs + ((2 * A * B - 27 * C) * v ^ 3).natAbs :=
       Nat.add_le_add_right (Nat.add_le_add_right (Int.natAbs_add_le _ _) _) _
     have s4 : (3 * u ^ 3).natAbs + ((-A) * u ^ 2 * v).natAbs + ((-(5 * B)) * u * v ^ 2).natAbs + ((2 * A * B - 27 * C) * v ^ 3).natAbs =
         3 * u.natAbs ^ 3 + A.natAbs * u.natAbs ^ 2 * v.natAbs +
           (5 * B).natAbs * u.natAbs * v.natAbs ^ 2 + (2 * A * B - 27 * C).natAbs * v.natAbs ^ 3 := by
       simp [Int.natAbs_mul, Int.natAbs_pow]
     have s5 : 3 * u.natAbs ^ 3 + A.natAbs * u.natAbs ^ 2 * v.natAbs +
         (5 * B).natAbs * u.natAbs * v.natAbs ^ 2 + (2 * A * B - 27 * C).natAbs * v.natAbs ^ 3 ≤
         (3 + A.natAbs + (5 * B).natAbs + (2 * A * B - 27 * C).natAbs) * H ^ 3 := by
       have h3 : u.natAbs ^ 3 ≤ H ^ 3 := Nat.pow_le_pow_left hu_le 3
       have h21 : u.natAbs ^ 2 * v.natAbs ≤ H ^ 3 := by
         rw [show H ^ 3 = H ^ 2 * H by ring]
         exact Nat.mul_le_mul (Nat.pow_le_pow_left hu_le 2) hv_le
       have h12 : u.natAbs * v.natAbs ^ 2 ≤ H ^ 3 := by
         rw [show H ^ 3 = H * H ^ 2 by ring]
         exact Nat.mul_le_mul hu_le (Nat.pow_le_pow_left hv_le 2)
       have h03 : v.natAbs ^ 3 ≤ H ^ 3 := Nat.pow_le_pow_left hv_le 3
       have t1 : 3 * u.natAbs ^ 3 ≤ 3 * H ^ 3 := Nat.mul_le_mul_left 3 h3
       have t2 : A.natAbs * u.natAbs ^ 2 * v.natAbs ≤ A.natAbs * H ^ 3 := by
         rw [mul_assoc]; exact Nat.mul_le_mul_left _ h21
       have t3 : (5 * B).natAbs * u.natAbs * v.natAbs ^ 2 ≤ (5 * B).natAbs * H ^ 3 := by
         rw [mul_assoc]; exact Nat.mul_le_mul_left _ h12
       have t4 : (2 * A * B - 27 * C).natAbs * v.natAbs ^ 3 ≤ (2 * A * B - 27 * C).natAbs * H ^ 3 :=
         Nat.mul_le_mul_left _ h03
       exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add t1 t2) t3) t4).trans_eq (by ring)
     exact ((s1.trans s2).trans s3).trans (s4 ▸ s5)
   calc _ ≤ (4 * v * (-3 * u ^ 2 - 2 * A * u * v + (A ^ 2 - 4 * B) * v ^ 2) * F).natAbs +
           ((3 * u ^ 3 - A * u ^ 2 * v - 5 * B * u * v ^ 2 + (2 * A * B - 27 * C) * v ^ 3) * G).natAbs :=
         Int.natAbs_add_le _ _
     _ = 4 * v.natAbs * (-3 * u ^ 2 - 2 * A * u * v + (A ^ 2 - 4 * B) * v ^ 2).natAbs * F.natAbs +
           (3 * u ^ 3 - A * u ^ 2 * v - 5 * B * u * v ^ 2 + (2 * A * B - 27 * C) * v ^ 3).natAbs * G.natAbs := by
         simp [Int.natAbs_mul]
     _ ≤ 4 * ((3 + (2 * A).natAbs + (A ^ 2 - 4 * B).natAbs) * H ^ 3) * mFG +
           ((3 + A.natAbs + (5 * B).natAbs + (2 * A * B - 27 * C).natAbs) * H ^ 3) * mFG := by
         have t1 : v.natAbs * (-3 * u ^ 2 - 2 * A * u * v + (A ^ 2 - 4 * B) * v ^ 2).natAbs ≤
             (3 + (2 * A).natAbs + (A ^ 2 - 4 * B).natAbs) * H ^ 3 := by
           calc v.natAbs * (-3 * u ^ 2 - 2 * A * u * v + (A ^ 2 - 4 * B) * v ^ 2).natAbs
               ≤ H * ((3 + (2 * A).natAbs + (A ^ 2 - 4 * B).natAbs) * H ^ 2) := Nat.mul_le_mul hv_le hP2
             _ = (3 + (2 * A).natAbs + (A ^ 2 - 4 * B).natAbs) * H ^ 3 := by ring
         have t1' : 4 * v.natAbs * (-3 * u ^ 2 - 2 * A * u * v + (A ^ 2 - 4 * B) * v ^ 2).natAbs ≤
             4 * ((3 + (2 * A).natAbs + (A ^ 2 - 4 * B).natAbs) * H ^ 3) := by
           rw [mul_assoc]; exact Nat.mul_le_mul_left 4 t1
         exact Nat.add_le_add (Nat.mul_le_mul t1' hF_le) (Nat.mul_le_mul hQ2 hG_le)
     _ = M2 * H ^ 3 * mFG := by simp only [M2]; ring
 have hbd_H : (4 * D3).natAbs * H ^ 6 ≤ max M1 M2 * H ^ 3 * mFG := by
   rcases max_choice u.natAbs v.natAbs with hH | hH
   · have huH : u.natAbs = H := by simp only [H, wg, u, v, Int.natAbs_natCast] at *; exact hH.symm
     conv_lhs => rw [← huH]
     exact hbd_u.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _)))
   · have hvH : v.natAbs = H := by simp only [H, wg, u, v, Int.natAbs_natCast] at *; exact hH.symm
     conv_lhs => rw [← hvH]
     exact hbd_v.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _)))
 have hmFG_eq : mFG = d * w5 (2 • Point.some x y hns) := by
   rw [h2_eq]
   change mFG = d * wg _
   rw [hx2_eq]
   exact wz (p := F) hG_ne
 rw [hmFG_eq] at hbd_H
 have h4D3_pos : 0 < (4 * D3).natAbs := Int.natAbs_pos.mpr (mul_ne_zero (by norm_num) hD3_ne)
 have hH3_pos : 0 < H ^ 3 := pow_pos (by omega) 3
 have hcancel : (4 * D3).natAbs * H ^ 3 * H ^ 3 ≤
     (4 * D3).natAbs * H ^ 3 * ((max M1 M2 + 1) * w5 (2 • Point.some x y hns)) := by
   calc (4 * D3).natAbs * H ^ 3 * H ^ 3
       = (4 * D3).natAbs * H ^ 6 := by ring
     _ ≤ max M1 M2 * H ^ 3 * (d * w5 (2 • Point.some x y hns)) := hbd_H
     _ ≤ (max M1 M2 + 1) * H ^ 3 * ((4 * D3).natAbs * w5 (2 • Point.some x y hns)) := by
         have hle1 : max M1 M2 * H ^ 3 ≤ (max M1 M2 + 1) * H ^ 3 :=
           Nat.mul_le_mul_right _ (Nat.le_succ _)
         have hle2 : d * w5 (2 • Point.some x y hns) ≤
             (4 * D3).natAbs * w5 (2 • Point.some x y hns) :=
           Nat.mul_le_mul_right _ hd_le
         exact Nat.mul_le_mul hle1 hle2
     _ = (4 * D3).natAbs * H ^ 3 * ((max M1 M2 + 1) * w5 (2 • Point.some x y hns)) := by ring
 exact Nat.le_of_mul_le_mul_left hcancel (Nat.mul_pos h4D3_pos hH3_pos)
lemma W6 (A B C x₀ : ℤ)
   (ht : (w0 A B C).toAffine.Nonsingular (x₀ : ℚ) 0) :
   ∃ M : ℕ, 0 < M ∧ ∀ R : (w0 A B C).toAffine.Point,
     w5 R ≤ M * (w5 (Point.some (x₀ : ℚ) 0 ht + R) + 1) := by
 let t : (w0 A B C).toAffine.Point := .some (x₀ : ℚ) 0 ht
 have h2t : t + t = 0 := by
   apply Point.add_of_Y_eq rfl
   simp [negY]
 have hx0_root : x₀ ^ 3 + A * x₀ ^ 2 + B * x₀ + C = 0 := by
   have h := (equation_iff (x₀ : ℚ) 0).mp ht.1
   simp only [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆,
     zero_pow (by norm_num : 2 ≠ 0), zero_mul, mul_zero, add_zero] at h
   exact_mod_cast h.symm
 set D0 : ℤ := B + 2 * A * x₀ + 2 * x₀ ^ 2
 let M : ℕ := 1 + 2 * x₀.natAbs + D0.natAbs + wg (x₀ : ℚ)
 refine ⟨M, by omega, ?_⟩
 intro R
 set S := t + R
 have hR_eq : R = t + S := by
   simp only [S, ← add_assoc, h2t, zero_add]
 rw [hR_eq]
 rcases S with _ | ⟨x, y, hS⟩
 ·
   change w5 (t + 0) ≤ M * (0 + 1)
   rw [add_zero]
   change wg (x₀ : ℚ) ≤ M * (0 + 1)
   simp only [M]; omega
 by_cases hxx : x = (x₀ : ℚ)
 ·
   have hy0 : y = 0 := by
     have h1 := (equation_iff x y).mp hS.1
     rw [hxx] at h1
     simp only [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆,
       zero_mul, add_zero] at h1
     have hr : (x₀ : ℚ) ^ 3 + (A : ℚ) * (x₀ : ℚ) ^ 2 + (B : ℚ) * (x₀ : ℚ) + (C : ℚ) = 0 := by
       exact_mod_cast hx0_root
     rw [hr] at h1
     exact sq_eq_zero_iff.mp h1
   have htS : t + Point.some x y hS = 0 := by
     apply Point.add_of_Y_eq hxx.symm
     simp [negY, hy0]
   rw [htS]; simp [w5]
 ·
   have hne : (x₀ : ℚ) ≠ x := Ne.symm hxx
   have hadd : t + Point.some x y hS =
       .some ((w0 A B C).toAffine.addX (x₀ : ℚ) x ((w0 A B C).toAffine.slope (x₀ : ℚ) x 0 y))
         ((w0 A B C).toAffine.addY (x₀ : ℚ) x 0 ((w0 A B C).toAffine.slope (x₀ : ℚ) x 0 y)) _ :=
     Point.add_of_X_ne hne
   rw [hadd]
   change wg _ ≤ M * (wg x + 1)
   have hmob : (w0 A B C).toAffine.addX (x₀ : ℚ) x
       ((w0 A B C).toAffine.slope (x₀ : ℚ) x 0 y) =
       ((x₀ : ℚ) * x + (D0 : ℚ)) / (x - (x₀ : ℚ)) := by
     rw [slope_of_X_ne hne, addX]
     simp only [shortCurve_a₁, shortCurve_a₂, zero_mul, add_zero, zero_sub]
     have hcur : y ^ 2 = x ^ 3 + (A : ℚ) * x ^ 2 + (B : ℚ) * x + (C : ℚ) := by
       have h := (equation_iff x y).mp hS.1
       simpa [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆] using h
     have hr : (x₀ : ℚ) ^ 3 + (A : ℚ) * (x₀ : ℚ) ^ 2 + (B : ℚ) * (x₀ : ℚ) + (C : ℚ) = 0 := by
       exact_mod_cast hx0_root
     have hsub2 : x - (x₀ : ℚ) ≠ 0 := sub_ne_zero.mpr hxx
     simp only [D0]; push_cast
     rw [show (x₀ : ℚ) - x = -(x - (x₀ : ℚ)) by ring]
     field_simp [hsub2]
     linear_combination hcur + hr
   rw [hmob]
   let u : ℤ := x.num
   let v : ℤ := (x.den : ℤ)
   have hv_ne : (v : ℚ) ≠ 0 := by simp only [v]; exact_mod_cast x.den_pos.ne'
   have hx_eq : x = (u : ℚ) / (v : ℚ) := by simp [u, v, Rat.num_div_den]
   set p : ℤ := x₀ * u + D0 * v
   set q : ℤ := u - x₀ * v
   have hq_ne : q ≠ 0 := by
     intro h0
     apply hxx
     rw [hx_eq]
     have hq' : (u : ℚ) - (x₀ : ℚ) * (v : ℚ) = 0 := by exact_mod_cast h0
     field_simp [hv_ne]; linear_combination hq'
   have hfrac : ((x₀ : ℚ) * x + (D0 : ℚ)) / (x - (x₀ : ℚ)) = (p : ℚ) / (q : ℚ) := by
     rw [hx_eq]; simp only [p, q]; push_cast
     have hsub2 : (u : ℚ) / (v : ℚ) - (x₀ : ℚ) ≠ 0 := by rwa [← hx_eq, sub_ne_zero]
     have hq' : (u : ℚ) - (x₀ : ℚ) * (v : ℚ) ≠ 0 := by exact_mod_cast hq_ne
     field_simp [hv_ne, hsub2, hq']
   rw [hfrac]
   have hmul := wz (p := p) hq_ne
   have hgcd_pos : 1 ≤ Nat.gcd p.natAbs q.natAbs :=
     Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hq_ne)
   have hrat_le : wg ((p : ℚ) / (q : ℚ)) ≤ max p.natAbs q.natAbs := by
     rw [hmul]; exact Nat.le_mul_of_pos_left _ hgcd_pos
   have hu_le : u.natAbs ≤ wg x := le_max_left _ _
   have hv_le : v.natAbs ≤ wg x := le_max_right _ _
   have hp_le : p.natAbs ≤ (x₀.natAbs + D0.natAbs) * wg x := by
     calc p.natAbs ≤ (x₀ * u).natAbs + (D0 * v).natAbs := Int.natAbs_add_le _ _
       _ = x₀.natAbs * u.natAbs + D0.natAbs * v.natAbs := by simp [Int.natAbs_mul]
       _ ≤ x₀.natAbs * wg x + D0.natAbs * wg x :=
         Nat.add_le_add (Nat.mul_le_mul_left _ hu_le) (Nat.mul_le_mul_left _ hv_le)
       _ = (x₀.natAbs + D0.natAbs) * wg x := by ring
   have hq_le : q.natAbs ≤ (1 + x₀.natAbs) * wg x := by
     have hq_add : q.natAbs ≤ u.natAbs + (-(x₀ * v)).natAbs := by
       rw [show q = u + -(x₀ * v) by simp only [q]; ring]
       exact Int.natAbs_add_le u (-(x₀ * v))
     have hq_eq : u.natAbs + (-(x₀ * v)).natAbs = u.natAbs + x₀.natAbs * v.natAbs := by
       simp [Int.natAbs_mul]
     have hq_bd : u.natAbs + x₀.natAbs * v.natAbs ≤ (1 + x₀.natAbs) * wg x :=
       (Nat.add_le_add hu_le (Nat.mul_le_mul_left _ hv_le)).trans_eq (by ring)
     exact hq_add.trans (hq_eq ▸ hq_bd)
   have hmax_le : max p.natAbs q.natAbs ≤ M * (wg x + 1) := by
     have h1 : x₀.natAbs + D0.natAbs ≤ M := by simp only [M]; omega
     have h2 : 1 + x₀.natAbs ≤ M := by simp only [M]; omega
     have hle1 : wg x ≤ wg x + 1 := Nat.le_succ _
     exact max_le (hp_le.trans (Nat.mul_le_mul h1 hle1)) (hq_le.trans (Nat.mul_le_mul h2 hle1))
   exact hrat_le.trans hmax_le
lemma WP (A B C : ℤ) (B_ht : ℕ) :
   {P : (w0 A B C).toAffine.Point | w5 P ≤ B_ht}.Finite := by
 let Sx : Finset ℚ :=
   (Finset.Icc (-(B_ht : ℤ)) (B_ht : ℤ) ×ˢ Finset.Icc 1 B_ht).image
     (fun uv => (uv.1 : ℚ) / (uv.2 : ℚ))
 have hx_mem : ∀ x : ℚ, wg x ≤ B_ht → x ∈ Sx := by
   intro x hx
   simp only [Sx, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
   refine ⟨(x.num, x.den), ⟨⟨?_, ?_⟩, ⟨x.den_pos, ?_⟩⟩, Rat.num_div_den x⟩
   · have : x.num.natAbs ≤ B_ht := (le_max_left _ _).trans hx; omega
   · have : x.num.natAbs ≤ B_ht := (le_max_left _ _).trans hx; omega
   · exact (le_max_right _ _).trans hx
 have hSxy : {p : ℚ × ℚ | p.1 ∈ Sx ∧ (w0 A B C).toAffine.Equation p.1 p.2}.Finite := by
   have hsub : {p : ℚ × ℚ | p.1 ∈ Sx ∧ (w0 A B C).toAffine.Equation p.1 p.2} ⊆
       ⋃ x ∈ (Sx : Set ℚ), {p : ℚ × ℚ | p.1 = x ∧ (w0 A B C).toAffine.Equation x p.2} := by
     rintro ⟨x, y⟩ ⟨hx, heq⟩; exact Set.mem_biUnion hx ⟨rfl, heq⟩
   refine (Sx.finite_toSet.biUnion fun x _ => ?_).subset hsub
   let P : Polynomial ℚ := Polynomial.X ^ 2 -
     Polynomial.C (x ^ 3 + (A : ℚ) * x ^ 2 + (B : ℚ) * x + (C : ℚ))
   have hP_ne : P ≠ 0 := by
     intro h0
     have hc := congr_arg (fun q => q.coeff 2) h0
     simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
       Polynomial.coeff_zero] at hc
     norm_num at hc
   have hroots : ({y : ℚ | (w0 A B C).toAffine.Equation x y}).Finite := by
     refine P.roots.toFinset.finite_toSet.subset fun y hy => ?_
     change (w0 A B C).toAffine.Equation x y at hy
     rw [equation_iff'] at hy
     simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne,
       Polynomial.IsRoot.def, P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
       Polynomial.eval_C]
     simp only [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆,
       zero_mul, add_zero] at hy
     linear_combination hy
   refine (hroots.image (fun y => (x, y))).subset ?_
   rintro ⟨x', y⟩ ⟨hx', hy⟩; change x' = x at hx'; exact ⟨y, hy, by simp [hx']⟩
 have : Finite {p : ℚ × ℚ // p.1 ∈ Sx ∧ (w0 A B C).toAffine.Equation p.1 p.2} := hSxy.to_subtype
 let emb : {P : (w0 A B C).toAffine.Point // w5 P ≤ B_ht} →
     Option {p : ℚ × ℚ // p.1 ∈ Sx ∧ (w0 A B C).toAffine.Equation p.1 p.2}
   | ⟨.zero, _⟩ => none
   | ⟨.some x y h, hpt⟩ => some ⟨(x, y), hx_mem x hpt, h.1⟩
 have hemb : Function.Injective emb := by
   rintro ⟨_ | ⟨x₁, y₁, h₁⟩, _⟩ ⟨_ | ⟨x₂, y₂, h₂⟩, _⟩ h <;> simp [emb] at h ⊢
   exact h
 exact Set.finite_coe_iff.mp (Finite.of_injective emb hemb)
theorem w8 (A B C : ℤ)
   (hΔ : A ^ 2 * B ^ 2 - 4 * B ^ 3 - 4 * A ^ 3 * C - 27 * C ^ 2 + 18 * A * B * C ≠ 0)
   (T : Finset (w0 A B C).toAffine.Point)
   (hT : ∀ t ∈ T, t = 0 ∨ ∃ (x₀ : ℤ) (ht : (w0 A B C).toAffine.Nonsingular (x₀ : ℚ) 0),
     t = .some (x₀ : ℚ) 0 ht)
   (hhalve : ∀ P : (w0 A B C).toAffine.Point, ∃ t ∈ T, ∃ Q, P = t + 2 • Q) :
   Finite (w0 A B C).toAffine.Point := by
 classical
 have hM_each : ∀ t ∈ T, ∃ M : ℕ, 0 < M ∧ ∀ R : (w0 A B C).toAffine.Point,
     w5 R ≤ M * (w5 (t + R) + 1) := by
   intro t ht
   rcases hT t ht with rfl | ⟨x₀, hns, rfl⟩
   · exact ⟨1, one_pos, fun R => by simp⟩
   · exact W6 A B C x₀ hns
 choose fM hfM using hM_each
 let M_T : ℕ := T.attach.sup (fun t => fM t.1 t.2) + 1
 have hM_T : ∀ t ∈ T, ∀ R : (w0 A B C).toAffine.Point,
     w5 R ≤ M_T * (w5 (t + R) + 1) := by
   intro t ht R
   have h1 := (hfM t ht).2 R
   have hle : fM t ht ≤ M_T := Nat.le_succ_of_le (Finset.le_sup (f := fun s : {x // x ∈ T} => fM s.1 s.2) (Finset.mem_attach T ⟨t, ht⟩))
   exact h1.trans (Nat.mul_le_mul_right _ hle)
 obtain ⟨K, hK_pos, hK⟩ := WK A B C hΔ
 let B_ht : ℕ := max (2 * K * M_T + 1) (A.natAbs + B.natAbs + C.natAbs + 1)
 have hstrict : ∀ t ∈ T, ∀ Q : (w0 A B C).toAffine.Point,
     B_ht < w5 Q → w5 Q < w5 (t + 2 • Q) := by
   intro t ht Q hQ_gt
   have h2Q_ne : 2 • Q ≠ 0 := by
     intro h2Q
     rcases Q with _ | ⟨x, y, hns⟩
     · simp [w5] at hQ_gt
     have hy0 : y = 0 := by
       rw [two_nsmul] at h2Q
       by_contra hy_ne
       have hny : y ≠ (w0 A B C).toAffine.negY x y := by
         simp only [negY, shortCurve_a₁, shortCurve_a₃, zero_mul, sub_zero]
         intro h; apply hy_ne; linear_combination h / 2
       rw [Point.add_of_Y_ne hny] at h2Q
       cases h2Q
     have hroot : x ^ 3 + (A : ℚ) * x ^ 2 + (B : ℚ) * x + (C : ℚ) = 0 := by
       have h := (equation_iff x y).mp hns.1
       rw [hy0] at h
       simp only [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆,
         zero_pow (by norm_num : 2 ≠ 0), zero_mul, mul_zero, add_zero] at h
       exact h.symm
     let u : ℤ := x.num
     let v : ℤ := (x.den : ℤ)
     have hv_ne : (v : ℚ) ≠ 0 := by simp only [v]; exact_mod_cast x.den_pos.ne'
     have hcubic : u ^ 3 + A * u ^ 2 * v + B * u * v ^ 2 + C * v ^ 3 = 0 := by
       have hx : x = (u : ℚ) / (v : ℚ) := by simp [u, v, Rat.num_div_den]
       rw [hx] at hroot; field_simp [hv_ne] at hroot
       have hq : (u : ℚ) ^ 3 + (A : ℚ) * (u : ℚ) ^ 2 * (v : ℚ) +
           (B : ℚ) * (u : ℚ) * (v : ℚ) ^ 2 + (C : ℚ) * (v : ℚ) ^ 3 = 0 := by
         linear_combination hroot
       exact_mod_cast hq
     have hv_dvd_u3 : v ∣ u ^ 3 := ⟨-(A * u ^ 2 + B * u * v + C * v ^ 2), by linear_combination hcubic⟩
     have hv1 : x.den = 1 := by
       have hcop : Nat.Coprime x.den u.natAbs := x.reduced.symm
       have hd : x.den ∣ u.natAbs ^ 3 := by
         have := Int.natCast_dvd.mp (show ((x.den : ℕ) : ℤ) ∣ u ^ 3 from hv_dvd_u3)
         simpa [Int.natAbs_pow] using this
       exact Nat.eq_one_of_dvd_one ((hcop.pow_right 3).dvd_of_dvd_mul_right (by simpa using hd))
     have hv_eq1 : v = 1 := by simp [v, hv1]
     rw [hv_eq1] at hcubic
     have hu_le : u.natAbs ≤ A.natAbs + B.natAbs + C.natAbs + 1 := by
       by_contra hbig
       push Not at hbig
       have hu1 : 1 ≤ u.natAbs := by omega
       have h3 : (u ^ 3).natAbs = (-(A * u ^ 2 + B * u + C)).natAbs := by
         congr 1; linear_combination hcubic
       rw [Int.natAbs_pow, Int.natAbs_neg] at h3
       have hu_le_sq : u.natAbs ≤ u.natAbs ^ 2 := by nlinarith
       have h1_le_sq : 1 ≤ u.natAbs ^ 2 := by nlinarith
       have hbd : (A * u ^ 2 + B * u + C).natAbs ≤ (A.natAbs + B.natAbs + C.natAbs) * u.natAbs ^ 2 := by
         calc _ ≤ (A * u ^ 2 + B * u).natAbs + C.natAbs := Int.natAbs_add_le _ _
           _ ≤ (A * u ^ 2).natAbs + (B * u).natAbs + C.natAbs := Nat.add_le_add_right (Int.natAbs_add_le _ _) _
           _ = A.natAbs * u.natAbs ^ 2 + B.natAbs * u.natAbs + C.natAbs := by simp [Int.natAbs_mul, Int.natAbs_pow]
           _ ≤ A.natAbs * u.natAbs ^ 2 + B.natAbs * u.natAbs ^ 2 + C.natAbs * u.natAbs ^ 2 :=
               Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ hu_le_sq) _)
                 (by simpa using Nat.mul_le_mul_left C.natAbs h1_le_sq)
           _ = (A.natAbs + B.natAbs + C.natAbs) * u.natAbs ^ 2 := by ring
       have hlt3 : (A.natAbs + B.natAbs + C.natAbs) * u.natAbs ^ 2 < u.natAbs ^ 3 := by
         rw [show u.natAbs ^ 3 = u.natAbs * u.natAbs ^ 2 by ring]
         exact Nat.mul_lt_mul_of_pos_right (by omega) (by nlinarith)
       omega
     have hpt : w5 (Point.some x y hns) ≤ A.natAbs + B.natAbs + C.natAbs + 1 := by
       change max u.natAbs x.den ≤ _; rw [hv1]; exact max_le hu_le (by omega)
     have hB_ge : A.natAbs + B.natAbs + C.natAbs + 1 ≤ B_ht := le_max_right _ _
     omega
   have h1 := hK Q h2Q_ne
   have h2 := hM_T t ht (2 • Q)
   have h3 : w5 Q ^ 3 ≤ K * M_T * (w5 (t + 2 • Q) + 1) := by
     calc w5 Q ^ 3 ≤ K * w5 (2 • Q) := h1
       _ ≤ K * (M_T * (w5 (t + 2 • Q) + 1)) := Nat.mul_le_mul_left K h2
       _ = K * M_T * (w5 (t + 2 • Q) + 1) := by ring
   have hKM : 1 ≤ K * M_T := Nat.mul_pos hK_pos (by omega)
   have hQ_gt1 : 2 * K * M_T + 1 < w5 Q := lt_of_le_of_lt (le_max_left _ _) hQ_gt
   by_contra hle
   push Not at hle
   have h4 : w5 Q ^ 3 ≤ K * M_T * (w5 Q + 1) :=
     h3.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hle 1))
   have h5 : K * M_T * (w5 Q + 1) < w5 Q ^ 3 := by
     have h2q : 2 * K * M_T < w5 Q := by omega
     have hqp1 : w5 Q + 1 ≤ 2 * w5 Q := by omega
     calc K * M_T * (w5 Q + 1) ≤ K * M_T * (2 * w5 Q) := Nat.mul_le_mul_left _ hqp1
       _ = (2 * K * M_T) * w5 Q := by ring
       _ < w5 Q * w5 Q := Nat.mul_lt_mul_of_pos_right h2q (by omega)
       _ ≤ w5 Q * w5 Q * w5 Q := Nat.le_mul_of_pos_right _ (by omega)
       _ = w5 Q ^ 3 := by ring
   omega
 have h2T : ∀ t ∈ T, 2 • t = 0 := by
   intro t ht
   rcases hT t ht with rfl | ⟨x₀, hns, rfl⟩
   · simp
   · rw [two_nsmul]; apply Point.add_of_Y_eq rfl; simp [negY]
 let S : Finset (w0 A B C).toAffine.Point := (WP A B C B_ht).toFinset
 have hS_iff : ∀ P, P ∈ S ↔ w5 P ≤ B_ht := fun P => by simp [S]
 choose t_of ht_of Q_of hQ_of using hhalve
 have hS_closed : ∀ P ∈ S, Q_of P ∈ S := by
   intro P hP
   rw [hS_iff] at hP ⊢
   by_contra hgt
   have hlt := hstrict (t_of P) (ht_of P) (Q_of P) (Nat.lt_of_not_ge hgt)
   rw [← hQ_of P] at hlt
   omega
 have hS_tor : ∀ P ∈ S, ∃ m : ℕ, 0 < m ∧ m • P = 0 := by
   intro P hP
   have horb_in : ∀ n : ℕ, Q_of^[n] P ∈ S := by
     intro n
     induction n with
     | zero => exact hP
     | succ n ih => rw [Function.iterate_succ_apply']; exact hS_closed _ ih
   have horb_eq : ∀ n : ℕ, 2 • P = (2 ^ (n + 1)) • (Q_of^[n] P) := by
     intro n
     induction n with
     | zero => simp
     | succ n ih =>
       rw [Function.iterate_succ_apply']
       have hstep := hQ_of (Q_of^[n] P)
       have h2step : 2 • (Q_of^[n] P) = 4 • Q_of (Q_of^[n] P) := by
         conv_lhs => rw [hstep]
         rw [nsmul_add, h2T _ (ht_of _), zero_add, ← mul_nsmul]
       calc 2 • P = 2 ^ (n + 1) • (Q_of^[n] P) := ih
         _ = 2 ^ n • (2 • (Q_of^[n] P)) := by rw [← mul_nsmul, pow_succ, mul_comm]
         _ = 2 ^ n • (4 • Q_of (Q_of^[n] P)) := by rw [h2step]
         _ = 2 ^ (n + 1 + 1) • Q_of (Q_of^[n] P) := by rw [← mul_nsmul]; congr 1; ring
   have hnotinj : ¬ Function.Injective (fun k : Fin (S.card + 1) => (⟨Q_of^[k.val] P, horb_in k.val⟩ : S)) := by
     intro hinj
     have hle := Fintype.card_le_of_injective _ hinj
     simp at hle
   rw [Function.Injective] at hnotinj
   push Not at hnotinj
   obtain ⟨k₁, k₂, hkeq, hkne⟩ := hnotinj
   have hval_eq : Q_of^[k₁.val] P = Q_of^[k₂.val] P := congr_arg Subtype.val hkeq
   wlog hlt : k₁.val < k₂.val generalizing k₁ k₂
   · exact this k₂ k₁ hkeq.symm hkne.symm hval_eq.symm (lt_of_le_of_ne (not_lt.mp hlt) (fun h => hkne (Fin.ext h.symm)))
   have hmul : (2 ^ (k₂.val - k₁.val)) • (2 • P) = 2 • P := by
     conv_lhs => rw [horb_eq k₁.val]
     rw [← mul_nsmul, mul_comm (2 ^ (k₁.val + 1)), ← pow_add,
       show k₂.val - k₁.val + (k₁.val + 1) = k₂.val + 1 by omega, hval_eq, ← horb_eq k₂.val]
   have hpow_gt : 1 < 2 ^ (k₂.val - k₁.val) :=
     Nat.one_lt_pow (by omega : k₂.val - k₁.val ≠ 0) (by norm_num)
   refine ⟨(2 ^ (k₂.val - k₁.val) - 1) * 2, by omega, ?_⟩
   rw [mul_comm, mul_nsmul]
   apply add_right_cancel (b := 2 • P)
   rw [← succ_nsmul, Nat.sub_add_cancel hpow_gt.le, zero_add, hmul]
 let G : Finset (w0 A B C).toAffine.Point := T ∪ S
 have hG_tor : ∀ g ∈ G, ∃ m : ℕ, 0 < m ∧ m • g = 0 := by
   intro g hg
   rcases Finset.mem_union.mp hg with ht | hs
   · exact ⟨2, by norm_num, h2T g ht⟩
   · exact hS_tor g hs
 have hgen : ∀ P : (w0 A B C).toAffine.Point,
     P ∈ AddSubgroup.closure (G : Set (w0 A B C).toAffine.Point) := by
   intro P
   suffices ∀ n : ℕ, ∀ P : (w0 A B C).toAffine.Point, w5 P = n →
       P ∈ AddSubgroup.closure (G : Set (w0 A B C).toAffine.Point) from this (w5 P) P rfl
   intro n
   induction n using Nat.strong_induction_on with
   | h n ih =>
     intro P hn
     by_cases hle : w5 P ≤ B_ht
     · exact AddSubgroup.subset_closure (Finset.mem_union_right _ ((hS_iff P).mpr hle))
     · have hgt : B_ht < w5 P := lt_of_not_ge hle
       have hQ_lt : w5 (Q_of P) < w5 P := by
         by_cases hQ_le : w5 (Q_of P) ≤ B_ht
         · omega
         · have hst := hstrict (t_of P) (ht_of P) (Q_of P) (lt_of_not_ge hQ_le)
           rwa [← hQ_of P] at hst
       have hQ_mem := ih (w5 (Q_of P)) (hn ▸ hQ_lt) (Q_of P) rfl
       have ht_mem : t_of P ∈ AddSubgroup.closure (G : Set (w0 A B C).toAffine.Point) :=
         AddSubgroup.subset_closure (Finset.mem_union_left _ (ht_of P))
       rw [hQ_of P]
       exact AddSubgroup.add_mem _ ht_mem (AddSubgroup.nsmul_mem _ hQ_mem 2)
 choose m_of hm_pos hm_zero using hG_tor
 let Dom := ∀ g : G, Fin (m_of g.1 g.2)
 have : ∀ g : G, NeZero (m_of g.1 g.2) := fun g => ⟨(hm_pos g.1 g.2).ne'⟩
 have : Finite Dom := inferInstance
 let eval : Dom → (w0 A B C).toAffine.Point := fun f => ∑ g : G, (f g).val • g.1
 have hsurj : Function.Surjective eval := by
   have hmod_smul : ∀ (g : G) (k : ℕ), (k % m_of g.1 g.2) • g.1 = k • g.1 := by
     intro g k
     have hdiv := Nat.div_add_mod k (m_of g.1 g.2)
     conv_rhs => rw [← hdiv]
     rw [add_nsmul, mul_nsmul, hm_zero g.1 g.2, nsmul_zero, zero_add]
   let Hsub : AddSubgroup (w0 A B C).toAffine.Point :=
     { carrier := Set.range eval
       zero_mem' := ⟨fun g => ⟨0, hm_pos g.1 g.2⟩, by simp [eval]⟩
       add_mem' := by
         rintro _ _ ⟨f₁, rfl⟩ ⟨f₂, rfl⟩
         refine ⟨fun g => ⟨((f₁ g).val + (f₂ g).val) % m_of g.1 g.2,
           Nat.mod_lt _ (hm_pos g.1 g.2)⟩, ?_⟩
         simp only [eval, ← Finset.sum_add_distrib]
         refine Finset.sum_congr rfl fun g _ => ?_
         rw [hmod_smul, add_nsmul]
       neg_mem' := by
         rintro _ ⟨f, rfl⟩
         refine ⟨fun g => ⟨(m_of g.1 g.2 - (f g).val) % m_of g.1 g.2,
           Nat.mod_lt _ (hm_pos g.1 g.2)⟩, ?_⟩
         apply eq_neg_of_add_eq_zero_left
         simp only [eval, ← Finset.sum_add_distrib]
         rw [Finset.sum_eq_zero]
         intro g _
         rw [hmod_smul, ← add_nsmul, Nat.sub_add_cancel (le_of_lt (f g).isLt), hm_zero g.1 g.2] }
   have hG_sub : (G : Set (w0 A B C).toAffine.Point) ⊆ Hsub := by
     intro x hx
     refine ⟨fun g => if h : g.1 = x then ⟨1 % m_of g.1 g.2, Nat.mod_lt _ (hm_pos g.1 g.2)⟩
       else ⟨0, hm_pos g.1 g.2⟩, ?_⟩
     simp only [eval]
     rw [Finset.sum_eq_single ⟨x, hx⟩]
     · simp only [↓reduceDIte]
       exact (hmod_smul ⟨x, hx⟩ 1).trans (one_nsmul x)
     · intro g _ hne
       have : g.1 ≠ x := fun h => hne (Subtype.ext h)
       simp [dif_neg this]
     · intro h; exact absurd (Finset.mem_univ _) h
   intro P
   exact AddSubgroup.closure_induction (fun x hx => hG_sub hx) Hsub.zero_mem
     (fun _ _ _ _ hx hy => Hsub.add_mem hx hy) (fun _ _ hx => Hsub.neg_mem hx) (hgen P)
 exact Finite.of_surjective eval hsurj
end NaiveHeightDescent
end S4
section S5
section SetzerNeumannDescent
private lemma shortCurve_Δ (A B C : ℤ) :
   (w0 A B C).Δ = 16 * ((A : ℚ) ^ 2 * (B : ℚ) ^ 2 - 4 * (B : ℚ) ^ 3 -
     4 * (A : ℚ) ^ 3 * (C : ℚ) - 27 * (C : ℚ) ^ 2 + 18 * (A : ℚ) * (B : ℚ) * (C : ℚ)) := by
 simp only [w0, WeierstrassCurve.baseChange, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
   WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.map_a₁,
   WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
   WeierstrassCurve.map_a₆, eq_intCast]
 push_cast; ring
lemma wx {W₁ W₂ : WeierstrassCurve ℚ} [W₁.IsElliptic] [W₂.IsElliptic]
   (hfin : Finite W₂.toAffine.Point) (f : W₁.toAffine.Point → W₂.toAffine.Point)
   (hfiber : ∀ Q : W₂.toAffine.Point,
     Set.Finite {x : ℚ | ∃ (y : ℚ) (h : W₁.toAffine.Nonsingular x y), f (.some x y h) = Q}) :
   Finite W₁.toAffine.Point :=
 WQ hfin ∅
   (fun x y heq _ => f (.some x y ((equation_iff_nonsingular (W := W₁.toAffine)).mp heq)))
   (fun Q => (hfiber Q).subset (by rintro x ⟨y, heq, _, hfx⟩; exact ⟨y, _, hfx⟩))
private lemma wS {a b c : ℕ} (hcop : Nat.Coprime a b) (h : a * b = c * c) :
   IsSquare a := by
 induction a using Nat.strong_induction_on generalizing c with
 | h a ih =>
   by_cases ha0 : a = 0
   · exact ⟨0, by simp [ha0]⟩
   by_cases ha1 : a = 1
   · exact ⟨1, by simp [ha1]⟩
   let p := a.minFac
   have hp : p.Prime := Nat.minFac_prime ha1
   have hpa : p ∣ a := Nat.minFac_dvd a
   have hpc : p ∣ c := hp.dvd_of_dvd_pow (by rw [sq, ← h]; exact dvd_mul_of_dvd_left hpa b)
   obtain ⟨c', rfl⟩ := hpc
   have hp2a : p * p ∣ a := by
     have h1 : p * p ∣ a * b := ⟨c' * c', by rw [h]; ring⟩
     have hcop2 : Nat.Coprime (p * p) b :=
       (hcop.coprime_dvd_left hpa).mul_left (hcop.coprime_dvd_left hpa)
     exact hcop2.dvd_of_dvd_mul_right h1
   obtain ⟨a', ha'⟩ := hp2a
   have ha'_lt : a' < a := by
     rw [ha']
     have ha'_pos : 0 < a' := by
       by_contra h0; have : a' = 0 := by omega
       rw [this, mul_zero] at ha'; exact ha0 ha'
     have hp2 : 2 ≤ p := hp.two_le
     have hp4 : 1 < p * p := by nlinarith
     exact lt_mul_of_one_lt_left ha'_pos hp4
   have hcop' : Nat.Coprime a' b := hcop.coprime_dvd_left ⟨p * p, by rw [ha']; ring⟩
   have h' : a' * b = c' * c' := by
     have h1 : (p * p) * (a' * b) = (p * p) * (c' * c') := by rw [← mul_assoc, ← ha']; linarith
     exact Nat.eq_of_mul_eq_mul_left (mul_pos hp.pos hp.pos) h1
   obtain ⟨u, hu⟩ := ih a' ha'_lt hcop' h'
   exact ⟨p * u, by rw [ha', hu]; ring⟩
lemma wN {A B : ℤ}
   (hE'_ell : (w0 (-2 * A) (A ^ 2 - 4 * B) 0).IsElliptic)
   (hfin : Finite (w0 (-2 * A) (A ^ 2 - 4 * B) 0).toAffine.Point) :
   Finite (w0 A B 0).toAffine.Point := by
 let E := w0 A B 0
 let E' := w0 (-2 * A) (A ^ 2 - 4 * B) 0
 have hE_ell : E.IsElliptic := by
   have hE'Δ : E'.Δ ≠ 0 := E'.coe_Δ' ▸ E'.Δ'.ne_zero
   have hΔ' : E'.Δ = 256 * (B : ℚ) * ((A : ℚ) ^ 2 - 4 * (B : ℚ)) ^ 2 := by
     simp only [E', shortCurve_Δ]; push_cast; ring
   have hΔ : E.Δ = 16 * (B : ℚ) ^ 2 * ((A : ℚ) ^ 2 - 4 * (B : ℚ)) := by
     simp only [E, shortCurve_Δ]; push_cast; ring
   rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, hΔ]
   rw [hΔ'] at hE'Δ
   intro h0
   have hB : (B : ℚ) ≠ 0 := fun h => hE'Δ (by rw [h]; ring)
   have hD : (A : ℚ) ^ 2 - 4 * (B : ℚ) ≠ 0 := fun h => hE'Δ (by rw [h]; ring)
   exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hB)) hD h0
 have hphi_eq : ∀ x y : ℚ, x ≠ 0 → E.toAffine.Equation x y →
     E'.toAffine.Equation (y ^ 2 / x ^ 2) (y * (x ^ 2 - (B : ℚ)) / x ^ 2) := by
   intro x y hx heq
   rw [equation_iff] at heq ⊢
   simp only [E, E', shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆,
     zero_mul, add_zero, Int.cast_neg, Int.cast_ofNat, Int.cast_mul, Int.cast_sub, Int.cast_pow] at heq ⊢
   field_simp [hx]
   linear_combination -y ^ 2 * (y ^ 2 + x ^ 3 - (A : ℚ) * x ^ 2 + (B : ℚ) * x) * heq
 let f : E.toAffine.Point → E'.toAffine.Point
   | .zero => .zero
   | .some x y h =>
     if hx : x = 0 then .zero
     else .some (y ^ 2 / x ^ 2) (y * (x ^ 2 - (B : ℚ)) / x ^ 2)
       ((equation_iff_nonsingular (W := E'.toAffine)).mp (hphi_eq x y hx h.1))
 refine wx hfin f ?_
 intro Q'
 rcases Q' with _ | ⟨x', y', _⟩
 ·
   refine (Set.finite_singleton (0 : ℚ)).subset ?_
   rintro x ⟨y, hns, hfx⟩
   dsimp only [f] at hfx
   by_cases hx : x = 0
   · exact Set.mem_singleton_iff.mpr hx
   · rw [dif_neg hx] at hfx; cases hfx
 ·
   let Ppoly : Polynomial ℚ :=
     Polynomial.X ^ 2 + Polynomial.C ((A : ℚ) - x') * Polynomial.X + Polynomial.C (B : ℚ)
   have hP_ne : Ppoly ≠ 0 := by
     intro h0
     have hc2 := congr_arg (fun p => p.coeff 2) h0
     simp only [Ppoly, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X,
       Polynomial.coeff_C, Polynomial.coeff_zero] at hc2
     norm_num at hc2
   refine Ppoly.roots.toFinset.finite_toSet.subset ?_
   rintro x ⟨y, hns, hfx⟩
   dsimp only [f] at hfx
   by_cases hx : x = 0
   · rw [dif_pos hx] at hfx; cases hfx
   rw [dif_neg hx] at hfx
   have hxe : y ^ 2 / x ^ 2 = x' := (Point.some.inj hfx).1
   have heq := (equation_iff x y).mp hns.1
   simp only [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆,
     zero_mul, add_zero] at heq
   have hy2 : y ^ 2 = x' * x ^ 2 := by
     have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
     exact (div_eq_iff hx2).mp hxe
   have hroot : x ^ 2 + ((A : ℚ) - x') * x + (B : ℚ) = 0 := by
     have hmul : x * (x ^ 2 + ((A : ℚ) - x') * x + (B : ℚ)) = 0 := by
       linear_combination -heq + hy2
     exact (mul_eq_zero.mp hmul).resolve_left hx
   rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
   simp only [Ppoly, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
     Polynomial.eval_mul, Polynomial.eval_C]
   exact hroot
lemma wv {A B : ℤ} {x y : ℚ} (hx_ne : x ≠ 0)
   (heq : y ^ 2 = x ^ 3 + (A : ℚ) * x ^ 2 + (B : ℚ) * x) :
   ∃ (d u v w : ℤ), 0 < v ∧ u ≠ 0 ∧ d ∣ B ∧
     IsCoprime (d * u ^ 2) (v ^ 2) ∧
     x = ((d * u ^ 2 : ℤ) : ℚ) / ((v ^ 2 : ℤ) : ℚ) ∧
     (d * u ^ 2) ^ 2 + A * (d * u ^ 2) * v ^ 2 + B * v ^ 4 = d * w ^ 2 := by
 let a : ℤ := x.num
 let b : ℤ := (x.den : ℤ)
 have hb_pos : 0 < b := Nat.cast_pos.mpr x.den_pos
 have hb_ne : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb_pos.ne'
 have ha_ne : a ≠ 0 := Rat.num_ne_zero.mpr hx_ne
 have hcop : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [a, b, Int.gcd] using x.reduced)
 have hx_eq : x = (a : ℚ) / (b : ℚ) := by simp [a, b, Rat.num_div_den]
 set M : ℤ := a * (a ^ 2 + A * a * b + B * b ^ 2)
 have hcop_Mb : IsCoprime M (b ^ 3) := by
   have h1 : IsCoprime (a ^ 2 + A * a * b + B * b ^ 2) b := by
     have ha2 : IsCoprime (a ^ 2) b := hcop.pow_left
     obtain ⟨r, s, hrs⟩ := ha2
     exact ⟨r, s - r * (A * a + B * b), by linear_combination hrs⟩
   exact (hcop.mul_left h1).pow_right
 have hy2_eq : y ^ 2 = (M : ℚ) / ((b ^ 3 : ℤ) : ℚ) := by
   rw [heq, hx_eq]; simp only [M]; push_cast; field_simp [hb_ne]
 have hy_cop : Nat.Coprime (y.num ^ 2).natAbs (y.den ^ 2) := by
   simpa [Int.natAbs_pow] using y.reduced.pow 2 2
 have hMb_cop : Nat.Coprime M.natAbs (b ^ 3).natAbs :=
   Int.isCoprime_iff_gcd_eq_one.mp hcop_Mb
 have hcross : (y.num ^ 2 : ℤ) * b ^ 3 = M * ((y.den : ℤ) ^ 2) := by
   have hyd : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_pos.ne'
   have h1 : ((y.num : ℚ) / (y.den : ℚ)) ^ 2 = (M : ℚ) / ((b ^ 3 : ℤ) : ℚ) := by
     rw [Rat.num_div_den]; exact hy2_eq
   have hb3 : ((b ^ 3 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (pow_ne_zero 3 hb_pos.ne')
   have h2 : (y.num : ℚ) ^ 2 * ((b ^ 3 : ℤ) : ℚ) = (M : ℚ) * (y.den : ℚ) ^ 2 := by
     field_simp [hyd, hb3] at h1; linear_combination h1
   exact_mod_cast h2
 have hden_eq : (b ^ 3).natAbs = y.den ^ 2 := by
   have hnat : (y.num ^ 2).natAbs * (b ^ 3).natAbs = M.natAbs * y.den ^ 2 := by
     have h := congr_arg Int.natAbs hcross
     simpa [Int.natAbs_mul, Int.natAbs_pow] using h
   have hd1 : (b ^ 3).natAbs ∣ y.den ^ 2 :=
     hMb_cop.symm.dvd_of_dvd_mul_left ⟨(y.num ^ 2).natAbs, by linarith [hnat]⟩
   have hd2 : y.den ^ 2 ∣ (b ^ 3).natAbs :=
     hy_cop.symm.dvd_of_dvd_mul_left ⟨M.natAbs, by linarith [hnat]⟩
   exact Nat.dvd_antisymm hd1 hd2
 have hb_dvd_yden : x.den ∣ y.den := by
   have h3 : x.den ^ 3 = y.den ^ 2 := by simpa [b, Int.natAbs_pow] using hden_eq
   have hdvd : x.den ^ 2 ∣ y.den ^ 2 := ⟨x.den, by linarith⟩
   exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hdvd
 obtain ⟨v_nat, hv_nat⟩ := hb_dvd_yden
 have hb_sq : x.den = v_nat ^ 2 := by
   have h3 : x.den ^ 3 = (x.den * v_nat) ^ 2 := by rw [← hv_nat]; simpa [b, Int.natAbs_pow] using hden_eq
   have h2 : x.den ^ 2 * x.den = x.den ^ 2 * v_nat ^ 2 := by linarith
   exact Nat.eq_of_mul_eq_mul_left (pow_pos x.den_pos 2) h2
 let v : ℤ := (v_nat : ℤ)
 have hv_pos : 0 < v := by
   have : 0 < v_nat := by
     by_contra h0; have : v_nat = 0 := by omega
     rw [this] at hb_sq; have := x.den_pos; omega
   exact Nat.cast_pos.mpr this
 have hb_eq_v2 : b = v ^ 2 := by simp only [b, v, hb_sq]; push_cast; rfl
 have hM_eq : M = y.num ^ 2 := by
   have hb3_eq : b ^ 3 = (y.den : ℤ) ^ 2 := by
     have h1 : ((b ^ 3).natAbs : ℤ) = ((y.den ^ 2 : ℕ) : ℤ) := by exact_mod_cast hden_eq
     rw [Int.natAbs_of_nonneg (pow_nonneg hb_pos.le 3)] at h1
     simpa using h1
   rw [hb3_eq] at hcross
   exact mul_right_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr y.den_pos.ne')) hcross.symm
 set Q := a ^ 2 + A * a * b + B * b ^ 2
 set g : ℤ := (Int.gcd a Q : ℤ)
 have hg_pos : 0 < g := Nat.cast_pos.mpr (Int.gcd_pos_of_ne_zero_left Q ha_ne)
 have hg_dvd_a : g ∣ a := Int.gcd_dvd_left a Q
 have hg_dvd_Q : g ∣ Q := Int.gcd_dvd_right a Q
 have hg_dvd_B : g ∣ B := by
   have hg_Bb2 : g ∣ B * b ^ 2 := by
     have : B * b ^ 2 = Q - a * (a + A * b) := by simp only [Q]; ring
     rw [this]; exact dvd_sub hg_dvd_Q (dvd_mul_of_dvd_left hg_dvd_a _)
   have hcop_gb : IsCoprime g (b ^ 2) := by
     obtain ⟨r, s, hrs⟩ := hcop
     obtain ⟨k, hk⟩ := hg_dvd_a
     have h1 : IsCoprime g b := ⟨r * k, s, by linear_combination hrs - r * hk⟩
     exact h1.pow_right
   exact hcop_gb.dvd_of_dvd_mul_right hg_Bb2
 obtain ⟨a₁, ha₁⟩ := hg_dvd_a
 obtain ⟨Q₁, hQ₁⟩ := hg_dvd_Q
 have ha₁_ne : a₁ ≠ 0 := fun h0 => ha_ne (by rw [ha₁, h0, mul_zero])
 have hcop_a1Q1 : IsCoprime a₁ Q₁ := by
   have hgcd_pos : 0 < Int.gcd a Q := Int.gcd_pos_of_ne_zero_left Q ha_ne
   have h1 := Int.gcd_div_gcd_div_gcd hgcd_pos
   have ha1_div : a / g = a₁ := by rw [ha₁, Int.mul_ediv_cancel_left _ hg_pos.ne']
   have hQ1_div : Q / g = Q₁ := by rw [hQ₁, Int.mul_ediv_cancel_left _ hg_pos.ne']
   exact Int.isCoprime_iff_gcd_eq_one.mpr (by rwa [show (Int.gcd a Q : ℤ) = g from rfl, ha1_div, hQ1_div] at h1)
 have hprod_sq : g ^ 2 * (a₁ * Q₁) = y.num ^ 2 := by
   have : M = g ^ 2 * (a₁ * Q₁) := by
     have hMQ : M = a * Q := rfl
     rw [hMQ, ha₁, hQ₁]; ring
   rw [← this, hM_eq]
 have hg_dvd_ynum : g ∣ y.num := by
   have h1 : g ^ 2 ∣ y.num ^ 2 := ⟨a₁ * Q₁, hprod_sq.symm⟩
   have h2 : g.natAbs ^ 2 ∣ y.num.natAbs ^ 2 := by
     have := Int.natAbs_dvd_natAbs.mpr h1; simpa [Int.natAbs_pow] using this
   exact Int.natAbs_dvd_natAbs.mp ((Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp h2)
 obtain ⟨y₁, hy₁⟩ := hg_dvd_ynum
 have ha1Q1_sq : a₁ * Q₁ = y₁ ^ 2 := by
   have h1 : g ^ 2 * (a₁ * Q₁) = g ^ 2 * y₁ ^ 2 := by rw [hprod_sq, hy₁]; ring
   exact mul_left_cancel₀ (pow_ne_zero 2 hg_pos.ne') h1
 have hcop_nat : Nat.Coprime a₁.natAbs Q₁.natAbs := Int.isCoprime_iff_gcd_eq_one.mp hcop_a1Q1
 have hmul_nat : a₁.natAbs * Q₁.natAbs = y₁.natAbs * y₁.natAbs := by
   have h := congr_arg Int.natAbs ha1Q1_sq; simpa [Int.natAbs_mul, sq] using h
 obtain ⟨u_nat, hu_nat⟩ := wS hcop_nat hmul_nat
 obtain ⟨w_nat, hw_nat⟩ := wS hcop_nat.symm (by rwa [mul_comm])
 let sgn : ℤ := if 0 ≤ a₁ then 1 else -1
 let d : ℤ := sgn * g
 let u : ℤ := (u_nat : ℤ)
 let w : ℤ := (w_nat : ℤ)
 have hu_ne : u ≠ 0 := by
   intro h0; apply ha₁_ne
   have : u_nat = 0 := Int.natCast_eq_zero.mp h0
   rw [this, mul_zero] at hu_nat
   exact Int.natAbs_eq_zero.mp hu_nat
 have ha1_eq : a₁ = sgn * u ^ 2 := by
   have hsq : (a₁.natAbs : ℤ) = u ^ 2 := by simp only [u, hu_nat]; push_cast; ring
   by_cases hpos : 0 ≤ a₁
   · simp only [sgn, if_pos hpos, one_mul]; rw [← hsq, Int.natAbs_of_nonneg hpos]
   · simp only [sgn, if_neg hpos, neg_one_mul]; rw [← hsq]
     have hneg : a₁ < 0 := lt_of_not_ge hpos
     omega
 have hQ1_eq : Q₁ = sgn * w ^ 2 := by
   have hsq : (Q₁.natAbs : ℤ) = w ^ 2 := by simp only [w, hw_nat]; push_cast; ring
   have hprod_nonneg : 0 ≤ a₁ * Q₁ := by rw [ha1Q1_sq]; exact sq_nonneg y₁
   by_cases hpos : 0 ≤ a₁
   · have hQ_nonneg : 0 ≤ Q₁ := by
       have ha1_pos : 0 < a₁ := lt_of_le_of_ne hpos ha₁_ne.symm
       nlinarith
     simp only [sgn, if_pos hpos, one_mul]; rw [← hsq, Int.natAbs_of_nonneg hQ_nonneg]
   · have hQ_nonpos : Q₁ ≤ 0 := by
       have ha1_neg : a₁ < 0 := lt_of_not_ge hpos
       nlinarith
     simp only [sgn, if_neg hpos, neg_one_mul]; rw [← hsq]; omega
 have ha_eq : a = d * u ^ 2 := by rw [ha₁, ha1_eq]; simp only [d]; ring
 have hQ_eq : Q = d * w ^ 2 := by rw [hQ₁, hQ1_eq]; simp only [d]; ring
 have hd_dvd_B : d ∣ B := by
   obtain ⟨k, hk⟩ := hg_dvd_B
   refine ⟨sgn * k, ?_⟩
   by_cases hpos : 0 ≤ a₁ <;> simp only [d, sgn, hpos, ↓reduceIte] <;> linear_combination hk
 refine ⟨d, u, v, w, hv_pos, hu_ne, hd_dvd_B, ?_, ?_, ?_⟩
 · rwa [← ha_eq, ← hb_eq_v2]
 · rw [hx_eq, ha_eq, hb_eq_v2]
 · rw [← ha_eq, ← hb_eq_v2, ← hQ_eq]; simp only [Q, hb_eq_v2]; ring
lemma w0v {d : ℤ} (hd : d ∣ (-16 : ℤ)) :
   ∃ (d₀ t : ℤ), (d₀ = 1 ∨ d₀ = -1 ∨ d₀ = 2 ∨ d₀ = -2) ∧ d = d₀ * t ^ 2 := by
 have hd16 : d.natAbs ∣ 16 := by
   have := Int.natAbs_dvd_natAbs.mpr hd; simpa using this
 obtain ⟨j, hj, hjd⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show d.natAbs ∣ 2 ^ 4 from hd16)
 have hcases : d.natAbs = 1 ∨ d.natAbs = 2 ∨ d.natAbs = 4 ∨ d.natAbs = 8 ∨ d.natAbs = 16 := by
   interval_cases j <;> simp [hjd]
 rcases Int.natAbs_eq d with h | h
 · rcases hcases with c | c | c | c | c <;> rw [c] at h
   · exact ⟨1, 1, Or.inl rfl, by omega⟩
   · exact ⟨2, 1, Or.inr (Or.inr (Or.inl rfl)), by omega⟩
   · exact ⟨1, 2, Or.inl rfl, by omega⟩
   · exact ⟨2, 2, Or.inr (Or.inr (Or.inl rfl)), by omega⟩
   · exact ⟨1, 4, Or.inl rfl, by omega⟩
 · rcases hcases with c | c | c | c | c <;> rw [c] at h
   · exact ⟨-1, 1, Or.inr (Or.inl rfl), by omega⟩
   · exact ⟨-2, 1, Or.inr (Or.inr (Or.inr rfl)), by omega⟩
   · exact ⟨-1, 2, Or.inr (Or.inl rfl), by omega⟩
   · exact ⟨-2, 2, Or.inr (Or.inr (Or.inr rfl)), by omega⟩
   · exact ⟨-1, 4, Or.inr (Or.inl rfl), by omega⟩
lemma wX {A u v w sgn : ℤ} (hA : A % 4 = 1) (hv_odd : ¬ (2 : ℤ) ∣ v)
   (hsgn : sgn = 1 ∨ sgn = -1)
   (heq : (2 * sgn * u ^ 2) ^ 2 + A * (2 * sgn * u ^ 2) * v ^ 2 - 16 * v ^ 4 = 2 * sgn * w ^ 2) : False := by
 have hdiv : 2 * sgn * u ^ 4 + A * u ^ 2 * v ^ 2 - 8 * sgn * v ^ 4 = w ^ 2 := by
   rcases hsgn with rfl | rfl <;> linarith
 have hv2_mod8 : v ^ 2 % 8 = 1 := by
   set q := v / 4
   have h : v = 4 * q + 1 ∨ v = 4 * q + 3 := by omega
   rcases h with h | h <;> (rw [h]; ring_nf; omega)
 obtain ⟨kA, rfl⟩ : ∃ kA, A = 4 * kA + 1 := ⟨A / 4, by omega⟩
 by_cases hu_even : (2 : ℤ) ∣ u
 · obtain ⟨u₁, rfl⟩ := hu_even
   have hw_even : (2 : ℤ) ∣ w := by
     have h4w : (4 : ℤ) ∣ w ^ 2 := by
       rw [← hdiv]; exact ⟨8 * sgn * u₁ ^ 4 + (4 * kA + 1) * u₁ ^ 2 * v ^ 2 - 2 * sgn * v ^ 4, by ring⟩
     have h2w : (2 : ℤ) ∣ w ^ 2 := dvd_trans (by norm_num : (2 : ℤ) ∣ 4) h4w
     exact (Int.prime_two.dvd_or_dvd (by simpa [sq] using h2w)).elim id id
   obtain ⟨w₁, rfl⟩ := hw_even
   have hdiv4 : 8 * sgn * u₁ ^ 4 + (4 * kA + 1) * u₁ ^ 2 * v ^ 2 - 2 * sgn * v ^ 4 = w₁ ^ 2 := by
     linarith
   have hu1_sq : u₁ ^ 2 % 4 = 0 ∨ u₁ ^ 2 % 4 = 1 := by
     have : u₁ % 2 = 0 ∨ u₁ % 2 = 1 := by omega
     rcases this with h | h
     · obtain ⟨k, rfl⟩ : ∃ k, u₁ = 2 * k := ⟨u₁ / 2, by omega⟩; left; ring_nf; omega
     · obtain ⟨k, rfl⟩ : ∃ k, u₁ = 2 * k + 1 := ⟨u₁ / 2, by omega⟩; right; ring_nf; omega
   have hw1_sq : w₁ ^ 2 % 4 = 0 ∨ w₁ ^ 2 % 4 = 1 := by
     have : w₁ % 2 = 0 ∨ w₁ % 2 = 1 := by omega
     rcases this with h | h
     · obtain ⟨k, rfl⟩ : ∃ k, w₁ = 2 * k := ⟨w₁ / 2, by omega⟩; left; ring_nf; omega
     · obtain ⟨k, rfl⟩ : ∃ k, w₁ = 2 * k + 1 := ⟨w₁ / 2, by omega⟩; right; ring_nf; omega
   obtain ⟨kv, hkv⟩ : ∃ kv, v ^ 2 = 4 * kv + 1 := ⟨v ^ 2 / 4, by omega⟩
   have hv4 : v ^ 4 = (4 * kv + 1) ^ 2 := by rw [show v ^ 4 = (v ^ 2) ^ 2 by ring, hkv]
   rcases hsgn with rfl | rfl <;> rcases hu1_sq with hu | hu
   · obtain ⟨ku, hku⟩ : ∃ ku, u₁ ^ 2 = 4 * ku := ⟨u₁ ^ 2 / 4, by omega⟩
     rw [hku, hkv, hv4] at hdiv4
     have : w₁ ^ 2 % 4 = 2 := by rw [← hdiv4]; ring_nf; omega
     omega
   · obtain ⟨ku, hku⟩ : ∃ ku, u₁ ^ 2 = 4 * ku + 1 := ⟨u₁ ^ 2 / 4, by omega⟩
     rw [hku, hkv, hv4] at hdiv4
     have : w₁ ^ 2 % 4 = 3 := by rw [← hdiv4]; ring_nf; omega
     omega
   · obtain ⟨ku, hku⟩ : ∃ ku, u₁ ^ 2 = 4 * ku := ⟨u₁ ^ 2 / 4, by omega⟩
     rw [hku, hkv, hv4] at hdiv4
     have : w₁ ^ 2 % 4 = 2 := by rw [← hdiv4]; ring_nf; omega
     omega
   · obtain ⟨ku, hku⟩ : ∃ ku, u₁ ^ 2 = 4 * ku + 1 := ⟨u₁ ^ 2 / 4, by omega⟩
     rw [hku, hkv, hv4] at hdiv4
     have : w₁ ^ 2 % 4 = 3 := by rw [← hdiv4]; ring_nf; omega
     omega
 · have hu2_mod8 : u ^ 2 % 8 = 1 := by
     set q := u / 4
     have h : u = 4 * q + 1 ∨ u = 4 * q + 3 := by omega
     rcases h with h | h <;> (rw [h]; ring_nf; omega)
   have hw2_mod8 : w ^ 2 % 8 = 0 ∨ w ^ 2 % 8 = 1 ∨ w ^ 2 % 8 = 4 := by
     set q := w / 4
     have h : w = 4 * q ∨ w = 4 * q + 1 ∨ w = 4 * q + 2 ∨ w = 4 * q + 3 := by omega
     rcases h with h | h | h | h
     · left; rw [h]; ring_nf; omega
     · right; left; rw [h]; ring_nf; omega
     · right; right; rw [h]; ring_nf; omega
     · right; left; rw [h]; ring_nf; omega
   obtain ⟨ku, hku⟩ : ∃ ku, u ^ 2 = 8 * ku + 1 := ⟨u ^ 2 / 8, by omega⟩
   obtain ⟨kv, hkv⟩ : ∃ kv, v ^ 2 = 8 * kv + 1 := ⟨v ^ 2 / 8, by omega⟩
   have hu4 : u ^ 4 = (8 * ku + 1) ^ 2 := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hku]
   rcases hsgn with rfl | rfl
   · rw [hu4, hku, hkv] at hdiv
     have : w ^ 2 % 8 = (4 * kA + 3) % 8 := by rw [← hdiv]; ring_nf; omega
     omega
   · rw [hu4, hku, hkv] at hdiv
     have : w ^ 2 % 8 = (4 * kA - 1) % 8 := by rw [← hdiv]; ring_nf; omega
     omega
lemma wR {p : ℕ} (hp : p.Prime) {k : ℕ} {d : ℤ}
   (hd_pos : 0 < d) (hd : d ∣ (p : ℤ) ^ k) :
   ∃ t : ℤ, d = t ^ 2 ∨ d = (p : ℤ) * t ^ 2 := by
 have hd_nat : d.natAbs ∣ p ^ k := by
   have := Int.natAbs_dvd_natAbs.mpr hd
   simpa [Int.natAbs_pow] using this
 obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hd_nat
 have hd_eq : d = (p : ℤ) ^ j := by
   have h1 : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd_pos.le
   rw [← h1, hj]; push_cast; rfl
 rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
 · refine ⟨(p : ℤ) ^ m, Or.inl ?_⟩
   rw [hd_eq, hm]; ring
 · refine ⟨(p : ℤ) ^ m, Or.inr ?_⟩
   rw [hd_eq, hm]; ring
private lemma WF (xp yp : ℚ) (hxp17 : xp ≠ 17)
   (heq' : yp ^ 2 = xp ^ 3 + 30 * xp ^ 2 + 289 * xp) :
   let E' := w0 30 289 0
   let x3 := E'.toAffine.addX xp 17 (E'.toAffine.slope xp 17 yp 136)
   let y3 := E'.toAffine.addY xp 17 yp (E'.toAffine.slope xp 17 yp 136)
   x3 = 17 * (xp ^ 2 + 94 * xp - 16 * yp + 289) / (xp - 17) ^ 2 ∧
   y3 = 8 * ((xp + 17) / (xp - 17)) * x3 ∧
   x3 * (17 * (xp ^ 2 + 94 * xp + 16 * yp + 289) / (xp - 17) ^ 2) = 289 := by
 intro E' x3 y3
 have hsub17 : xp - 17 ≠ 0 := sub_ne_zero.mpr hxp17
 have hx3_eq : x3 = 17 * (xp ^ 2 + 94 * xp - 16 * yp + 289) / (xp - 17) ^ 2 := by
   simp only [x3, addX, slope_of_X_ne hxp17,
     E', shortCurve_a₁, shortCurve_a₂, zero_mul, add_zero, Int.cast_ofNat]
   field_simp [hsub17]; linear_combination heq'
 have hy3_eq : y3 = 8 * ((xp + 17) / (xp - 17)) * x3 := by
   simp only [y3, addY, negAddY,
     negY]
   change -(E'.toAffine.slope xp 17 yp 136 * (x3 - xp) + yp) - E'.a₁ * x3 - E'.a₃ = _
   rw [slope_of_X_ne hxp17, hx3_eq]
   simp only [E', shortCurve_a₁, shortCurve_a₃, zero_mul, sub_zero]
   field_simp [hsub17]
   linear_combination 272 * heq'
 have hx3_prod : x3 * (17 * (xp ^ 2 + 94 * xp + 16 * yp + 289) / (xp - 17) ^ 2) = 289 := by
   rw [hx3_eq]; field_simp [hsub17]
   linear_combination -73984 * heq'
 exact ⟨hx3_eq, hy3_eq, hx3_prod⟩
private lemma W7 (px py : ℚ) (hpx_ne16 : px ≠ 16)
   (hE_eq_p : py ^ 2 = px ^ 3 - 15 * px ^ 2 - 16 * px) :
   let E := w0 (-15) (-16) 0
   E.toAffine.addX px 16 (E.toAffine.slope px 16 py 0) = 16 * (px + 1) / (px - 16) ∧
   E.toAffine.addY px 16 py (E.toAffine.slope px 16 py 0) = -272 * py / (px - 16) ^ 2 := by
 intro E
 have hsub : px - 16 ≠ 0 := sub_ne_zero.mpr hpx_ne16
 have hsx : E.toAffine.addX px 16 (E.toAffine.slope px 16 py 0) = 16 * (px + 1) / (px - 16) := by
   rw [slope_of_X_ne hpx_ne16, addX]
   simp only [E, shortCurve_a₁, shortCurve_a₂, zero_mul, add_zero, sub_zero, Int.cast_neg, Int.cast_ofNat]
   field_simp [hsub]
   linear_combination hE_eq_p
 have hsy : E.toAffine.addY px 16 py (E.toAffine.slope px 16 py 0) = -272 * py / (px - 16) ^ 2 := by
   rw [addY, negAddY,
     negY, hsx, slope_of_X_ne hpx_ne16]
   simp only [E, shortCurve_a₁, shortCurve_a₃, zero_mul, sub_zero]
   field_simp [hsub]; ring
 exact ⟨hsx, hsy⟩
private lemma Wj (xp yp x3 y3 : ℚ) (hxp0 : xp ≠ 0) (hxp17 : xp ≠ 17)
   (hx3_ne : x3 ≠ 0) (heq' : yp ^ 2 = xp ^ 3 + 30 * xp ^ 2 + 289 * xp)
   (hx3_eq : x3 = 17 * (xp ^ 2 + 94 * xp - 16 * yp + 289) / (xp - 17) ^ 2)
   (hy3_eq : y3 = 8 * ((xp + 17) / (xp - 17)) * x3)
   (hx3_prod : x3 * (17 * (xp ^ 2 + 94 * xp + 16 * yp + 289) / (xp - 17) ^ 2) = 289) :
   let px := yp ^ 2 / (4 * xp ^ 2)
   let py := yp * (xp ^ 2 - 289) / (8 * xp ^ 2)
   y3 ^ 2 / (4 * x3 ^ 2) = 16 * (px + 1) / (px - 16) ∧
   y3 * (x3 ^ 2 - 289) / (8 * x3 ^ 2) = -272 * py / (px - 16) ^ 2 := by
 intro px py
 have hsub17 : xp - 17 ≠ 0 := sub_ne_zero.mpr hxp17
 have hpx_sub16 : px - 16 = (xp - 17) ^ 2 / (4 * xp) := by
   simp only [px]; field_simp [hxp0]; linear_combination heq'
 have hpx_add1 : px + 1 = (xp + 17) ^ 2 / (4 * xp) := by
   simp only [px]; field_simp [hxp0]; linear_combination heq'
 rw [hpx_add1, hpx_sub16]
 constructor
 · rw [hy3_eq]; field_simp [hx3_ne, hsub17, hxp0]; ring
 · have hx3_sub : x3 - 289 / x3 = -544 * yp / (xp - 17) ^ 2 := by
     have hinv : 289 / x3 = 17 * (xp ^ 2 + 94 * xp + 16 * yp + 289) / (xp - 17) ^ 2 := by
       rw [div_eq_iff hx3_ne, mul_comm]; exact hx3_prod.symm
     rw [hinv, hx3_eq]; field_simp [hsub17]; ring
   have hlhs : y3 * (x3 ^ 2 - 289) / (8 * x3 ^ 2) = ((xp + 17) / (xp - 17)) * (x3 - 289 / x3) := by
     rw [hy3_eq]; field_simp [hx3_ne, hsub17]
   rw [hlhs, hx3_sub]
   simp only [py]; field_simp [hsub17, hxp0]; ring
private lemma Wk
   (h16E : (w0 (-15) (-16) 0).toAffine.Nonsingular 16 0)
   (hQ0' : (w0 30 289 0).toAffine.Nonsingular 17 136)
   (phihat : (w0 30 289 0).toAffine.Point → (w0 (-15) (-16) 0).toAffine.Point)
   (hphihat_some : ∀ x' y' h', x' ≠ 0 →
     ∃ h2, phihat (.some x' y' h') = .some (y' ^ 2 / (4 * x' ^ 2)) (y' * (x' ^ 2 - 289) / (8 * x' ^ 2)) h2)
   (xp yp : ℚ) (hns' : (w0 30 289 0).toAffine.Nonsingular xp yp)
   (hxp0 : xp ≠ 0) (hxp17 : xp ≠ 17)
   (x3 y3 : ℚ)
   (hx3_def : x3 = (w0 30 289 0).toAffine.addX xp 17 ((w0 30 289 0).toAffine.slope xp 17 yp 136))
   (hy3_def : y3 = (w0 30 289 0).toAffine.addY xp 17 yp ((w0 30 289 0).toAffine.slope xp 17 yp 136))
   (hx3_ne : x3 ≠ 0)
   (px py : ℚ) (hpx_def : px = yp ^ 2 / (4 * xp ^ 2)) (hpy_def : py = yp * (xp ^ 2 - 289) / (8 * xp ^ 2))
   (hpx_ne16 : px ≠ 16)
   (hmatch : y3 ^ 2 / (4 * x3 ^ 2) = (w0 (-15) (-16) 0).toAffine.addX px 16 ((w0 (-15) (-16) 0).toAffine.slope px 16 py 0) ∧
             y3 * (x3 ^ 2 - 289) / (8 * x3 ^ 2) = (w0 (-15) (-16) 0).toAffine.addY px 16 py ((w0 (-15) (-16) 0).toAffine.slope px 16 py 0)) :
   phihat (.some xp yp hns' + .some 17 136 hQ0') =
     phihat (.some xp yp hns') + .some 16 0 h16E := by
 have hns3 : (w0 30 289 0).toAffine.Nonsingular x3 y3 := by
   rw [hx3_def, hy3_def]
   exact nonsingular_add hns' hQ0' (fun h => hxp17 h.1)
 have hadd' : (Point.some xp yp hns' : (w0 30 289 0).toAffine.Point) +
     .some 17 136 hQ0' = .some x3 y3 hns3 := by
   rw [Point.add_of_X_ne hxp17, Point.some.injEq]
   exact ⟨hx3_def.symm, hy3_def.symm⟩
 obtain ⟨_, hphi_add⟩ := hphihat_some x3 y3 hns3 hx3_ne
 obtain ⟨h2_p, hphi_p⟩ := hphihat_some xp yp hns' hxp0
 rw [hadd', hphi_add, hphi_p]
 have h2_p' : (w0 (-15) (-16) 0).toAffine.Nonsingular px py := by rwa [hpx_def, hpy_def]
 have hsome_eq : (Point.some (yp ^ 2 / (4 * xp ^ 2)) (yp * (xp ^ 2 - 289) / (8 * xp ^ 2)) h2_p : (w0 (-15) (-16) 0).toAffine.Point) =
     .some px py h2_p' := by
   rw [Point.some.injEq]; exact ⟨hpx_def.symm, hpy_def.symm⟩
 rw [hsome_eq, Point.add_of_X_ne hpx_ne16, Point.some.injEq]
 exact hmatch
private lemma phihat_17a1_add_Q0'
   (h16E : (w0 (-15) (-16) 0).toAffine.Nonsingular 16 0)
   (hQ0' : (w0 30 289 0).toAffine.Nonsingular 17 136)
   (phihat : (w0 30 289 0).toAffine.Point → (w0 (-15) (-16) 0).toAffine.Point)
   (hphihat_some : ∀ x' y' h', x' ≠ 0 →
     ∃ h2, phihat (.some x' y' h') = .some (y' ^ 2 / (4 * x' ^ 2)) (y' * (x' ^ 2 - 289) / (8 * x' ^ 2)) h2)
   (xp yp : ℚ) (hns' : (w0 30 289 0).toAffine.Nonsingular xp yp)
   (hxp0 : xp ≠ 0) (hxp17 : xp ≠ 17) :
   phihat (.some xp yp hns' + .some 17 136 hQ0') =
     phihat (.some xp yp hns') + .some 16 0 h16E := by
 have heq' : yp ^ 2 = xp ^ 3 + 30 * xp ^ 2 + 289 * xp := by
   have h := (equation_iff xp yp).mp hns'.1
   simp only [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆,
     zero_mul, add_zero, Int.cast_ofNat] at h
   linear_combination h
 obtain ⟨hx3_eq, hy3_eq, hx3_prod⟩ := WF xp yp hxp17 heq'
 set x3 := (w0 30 289 0).toAffine.addX xp 17 ((w0 30 289 0).toAffine.slope xp 17 yp 136)
 set y3 := (w0 30 289 0).toAffine.addY xp 17 yp ((w0 30 289 0).toAffine.slope xp 17 yp 136)
 have hx3_ne : x3 ≠ 0 := by
   intro h0; rw [h0, zero_mul] at hx3_prod; norm_num at hx3_prod
 set px := yp ^ 2 / (4 * xp ^ 2)
 set py := yp * (xp ^ 2 - 289) / (8 * xp ^ 2)
 have hpx_ne16 : px ≠ 16 := by
   have hpx_sub16 : px - 16 = (xp - 17) ^ 2 / (4 * xp) := by
     simp only [px]; field_simp [hxp0]; linear_combination heq'
   intro h0; rw [h0, sub_self] at hpx_sub16
   exact div_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hxp17)) (mul_ne_zero (by norm_num) hxp0) hpx_sub16.symm
 obtain ⟨h2_p, _⟩ := hphihat_some xp yp hns' hxp0
 have hE_eq_p : py ^ 2 = px ^ 3 - 15 * px ^ 2 - 16 * px := by
   have h := (equation_iff px py).mp h2_p.1
   simp only [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆,
     zero_mul, add_zero, Int.cast_neg, Int.cast_ofNat] at h
   linear_combination h
 obtain ⟨hsx, hsy⟩ := W7 px py hpx_ne16 hE_eq_p
 have hmatch : y3 ^ 2 / (4 * x3 ^ 2) = (w0 (-15) (-16) 0).toAffine.addX px 16 ((w0 (-15) (-16) 0).toAffine.slope px 16 py 0) ∧
     y3 * (x3 ^ 2 - 289) / (8 * x3 ^ 2) = (w0 (-15) (-16) 0).toAffine.addY px 16 py ((w0 (-15) (-16) 0).toAffine.slope px 16 py 0) := by
   rw [hsx, hsy]
   exact Wj xp yp x3 y3 hxp0 hxp17 hx3_ne heq' hx3_eq hy3_eq hx3_prod
 exact Wk h16E hQ0' phihat hphihat_some xp yp hns' hxp0 hxp17
   x3 y3 rfl rfl hx3_ne px py rfl rfl hpx_ne16 hmatch
private lemma w0b
   (hE_ell : (w0 (-15) (-16) 0).IsElliptic)
   (hE'_ell : (w0 30 289 0).IsElliptic)
   (h0E : (w0 (-15) (-16) 0).toAffine.Nonsingular 0 0)
   (phi : (w0 (-15) (-16) 0).toAffine.Point → (w0 30 289 0).toAffine.Point)
   (phihat : (w0 30 289 0).toAffine.Point → (w0 (-15) (-16) 0).toAffine.Point)
   (hphihat_zero : phihat .zero = .zero)
   (hphihat_x0 : ∀ y h, phihat (.some 0 y h) = .zero)
   (hphihat_eq : ∀ x' y' : ℚ, x' ≠ 0 → (w0 30 289 0).toAffine.Equation x' y' →
     (w0 (-15) (-16) 0).toAffine.Equation (y' ^ 2 / (4 * x' ^ 2)) (y' * (x' ^ 2 - 289) / (8 * x' ^ 2)))
   (hphihat_some : ∀ x' y' h' (hx' : x' ≠ 0),
     phihat (.some x' y' h') = .some (y' ^ 2 / (4 * x' ^ 2)) (y' * (x' ^ 2 - 289) / (8 * x' ^ 2))
       ((equation_iff_nonsingular (W := (w0 (-15) (-16) 0).toAffine)).mp
         (hphihat_eq x' y' hx' h'.1)))
   (hcomp : ∀ P, phihat (phi P) = 2 • P)
   (him_phi : ∀ x' y' (hns' : (w0 30 289 0).toAffine.Nonsingular x' y') (r : ℚ),
     r ≠ 0 → x' = r ^ 2 → ∃ Q, phi Q = .some x' y' hns')
   (hE_mod_phihat : ∀ P : (w0 (-15) (-16) 0).toAffine.Point,
     ∃ t₁, (t₁ = 0 ∨ t₁ = .some 0 0 h0E) ∧ ∃ Q', P = t₁ + phihat Q') :
   Finite (w0 (-15) (-16) 0).toAffine.Point := by
 let E := w0 (-15) (-16) 0
 let E' := w0 30 289 0
 have hΔE : (-15 : ℤ) ^ 2 * (-16) ^ 2 - 4 * (-16) ^ 3 - 4 * (-15) ^ 3 * 0 - 27 * 0 ^ 2 +
     18 * (-15) * (-16) * 0 ≠ 0 := by norm_num
 let P0 : E.toAffine.Point := .some 0 0 h0E
 have h16E : E.toAffine.Nonsingular 16 0 := by
   rw [← equation_iff_nonsingular (W := E.toAffine)]
   simp [equation_iff, E]; norm_num
 have hm1E : E.toAffine.Nonsingular (-1) 0 := by
   rw [← equation_iff_nonsingular (W := E.toAffine)]
   simp [equation_iff, E]; norm_num
 let P16 : E.toAffine.Point := .some 16 0 h16E
 let Pm1 : E.toAffine.Point := .some (-1) 0 hm1E
 have hQ0' : E'.toAffine.Nonsingular 17 136 := by
   rw [← equation_iff_nonsingular (W := E'.toAffine)]
   simp [equation_iff, E']; norm_num
 let Q0' : E'.toAffine.Point := .some 17 136 hQ0'
 have hP0_add_P16 : P0 + P16 = Pm1 := by
   have hne : (0 : ℚ) ≠ 16 := by norm_num
   change Point.some 0 0 h0E + .some 16 0 h16E = .some (-1) 0 hm1E
   rw [Point.add_of_X_ne hne, Point.some.injEq]
   simp [addX, addY, negAddY,
     negY]; norm_num
 have h2P16 : P16 + P16 = 0 := by
   apply Point.add_of_Y_eq rfl
   simp [negY, E]
 have hphihat_add_Q0' : ∀ xp yp : ℚ, ∀ hns' : E'.toAffine.Nonsingular xp yp,
     xp ≠ 0 → xp ≠ 17 →
     phihat (.some xp yp hns' + Q0') = phihat (.some xp yp hns') + P16 :=
   fun xp yp hns' hxp0 hxp17 =>
     phihat_17a1_add_Q0' h16E hQ0' phihat (fun x' y' h' hx' => ⟨_, hphihat_some x' y' h' hx'⟩) xp yp hns' hxp0 hxp17
 let T : Finset E.toAffine.Point := {0, P0, P16, Pm1}
 refine w8 (-15) (-16) 0 hΔE T ?_ ?_
 · intro t ht
   simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
   rcases ht with rfl | rfl | rfl | rfl
   · exact Or.inl rfl
   · exact Or.inr ⟨0, h0E, rfl⟩
   · exact Or.inr ⟨16, h16E, rfl⟩
   · exact Or.inr ⟨-1, hm1E, rfl⟩
 · intro P
   obtain ⟨t₁, ht₁, Q', rfl⟩ := hE_mod_phihat P
   have hQ'_decomp : ∃ t₂ : E.toAffine.Point, (t₂ = 0 ∨ t₂ = P16) ∧
       ∃ Q : E.toAffine.Point, phihat Q' = t₂ + 2 • Q := by
     rcases Q' with _ | ⟨x', y', hns'⟩
     · exact ⟨0, Or.inl rfl, 0, by rw [hphihat_zero, zero_add, nsmul_zero]; rfl⟩
     by_cases hx' : x' = 0
     · subst hx'; exact ⟨0, Or.inl rfl, 0, by rw [hphihat_x0, zero_add, nsmul_zero]; rfl⟩
     have heq' : y' ^ 2 = x' ^ 3 + (30 : ℚ) * x' ^ 2 + (289 : ℚ) * x' := by
       have h := (equation_iff x' y').mp hns'.1
       simp only [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆,
         zero_mul, add_zero, Int.cast_ofNat] at h
       linear_combination h
     have hx'_pos : 0 < x' := by
       have hfac : x' * ((x' + 15) ^ 2 + 64) = y' ^ 2 := by linear_combination -heq'
       have hpos2 : 0 < (x' + 15) ^ 2 + 64 := by nlinarith [sq_nonneg (x' + 15)]
       have hnonneg : 0 ≤ x' * ((x' + 15) ^ 2 + 64) := by rw [hfac]; exact sq_nonneg y'
       have hle : 0 ≤ x' := by nlinarith
       exact lt_of_le_of_ne hle (Ne.symm hx')
     obtain ⟨d, u, v, _, hv_pos, hu_ne, hd_dvd, _, hx'_eq, _⟩ :=
       wv hx' (A := 30) (B := 289) (by simpa using heq')
     have hd_pos : 0 < d := by
       have hu2 : (0 : ℚ) < ((u ^ 2 : ℤ) : ℚ) := by exact_mod_cast sq_pos_of_ne_zero hu_ne
       have hv2 : (0 : ℚ) < ((v ^ 2 : ℤ) : ℚ) := by exact_mod_cast sq_pos_of_ne_zero hv_pos.ne'
       rw [hx'_eq] at hx'_pos
       have hdq : (0 : ℚ) < (d : ℚ) := by
         have h1 : 0 < ((d * u ^ 2 : ℤ) : ℚ) := (div_pos_iff_of_pos_right hv2).mp hx'_pos
         push_cast at h1; nlinarith
       exact_mod_cast hdq
     have hd_dvd' : d ∣ (17 : ℤ) ^ 2 := by simpa using hd_dvd
     obtain ⟨t, ht_sq | ht_17⟩ := wR (by decide : Nat.Prime 17) hd_pos hd_dvd'
     · have ht_ne : t ≠ 0 := by intro h0; rw [h0] at ht_sq; linarith
       obtain ⟨Q, hQ⟩ := him_phi x' y' hns' (((t * u : ℤ) : ℚ) / (v : ℚ))
         (div_ne_zero (Int.cast_ne_zero.mpr (mul_ne_zero ht_ne hu_ne)) (Int.cast_ne_zero.mpr hv_pos.ne'))
         (by rw [hx'_eq, ht_sq]; push_cast; ring)
       exact ⟨0, Or.inl rfl, Q, by rw [zero_add, ← hQ, hcomp]⟩
     · have ht_ne : t ≠ 0 := by intro h0; rw [h0] at ht_17; linarith
       let r : ℚ := |((t * u : ℤ) : ℚ) / (v : ℚ)|
       have hr_pos : 0 < r := abs_pos.mpr (div_ne_zero (Int.cast_ne_zero.mpr (mul_ne_zero ht_ne hu_ne))
         (Int.cast_ne_zero.mpr hv_pos.ne'))
       have hx'17r : x' = 17 * r ^ 2 := by
         rw [hx'_eq, ht_17]; simp only [r, sq_abs]; push_cast; ring
       by_cases hr1 : r = 1
       · have hx'17 : x' = 17 := by rw [hx'17r, hr1]; norm_num
         have hy'sq : y' ^ 2 = 136 ^ 2 := by rw [heq', hx'17]; norm_num
         refine ⟨P16, Or.inr rfl, 0, ?_⟩
         rw [nsmul_zero, add_zero, hphihat_some x' y' hns' hx']
         simp only [P16, Point.some.injEq]
         rw [hx'17, hy'sq]; norm_num
       · have hx'ne17 : x' ≠ 17 := by
           rw [hx'17r]; intro h; have : r ^ 2 = 1 := by linarith
           have : (r - 1) * (r + 1) = 0 := by linarith
           rcases mul_eq_zero.mp this with h1 | h2
           · exact hr1 (by linarith)
           · linarith
         let s : ℚ := y' / (17 * r)
         have hs_sq : s ^ 2 = 17 * r ^ 4 + 30 * r ^ 2 + 17 := by
           simp only [s]; field_simp [hr_pos.ne']
           rw [heq', hx'17r]; ring
         have h8rs_ne : 8 * r - s ≠ 0 := by
           intro h0
           have hs8 : s = 8 * r := by linarith
           rw [hs8] at hs_sq
           have hfac : 17 * (r ^ 2 - 1) ^ 2 = 0 := by linear_combination -hs_sq
           have hr2 : r ^ 2 = 1 := by
             have : (r ^ 2 - 1) ^ 2 = 0 := by linarith
             linarith [sq_eq_zero_iff.mp this]
           have : (r - 1) * (r + 1) = 0 := by linarith
           rcases mul_eq_zero.mp this with h1 | h2
           · exact hr1 (by linarith)
           · linarith
         have hr2_ne1 : r ^ 2 - 1 ≠ 0 := by
           intro h0; have : (r - 1) * (r + 1) = 0 := by linarith
           rcases mul_eq_zero.mp this with h1 | h2
           · exact hr1 (by linarith)
           · linarith
         have hadd' : Point.some x' y' hns' + Q0' =
             .some (E'.toAffine.addX x' 17 (E'.toAffine.slope x' 17 y' 136))
               (E'.toAffine.addY x' 17 y' (E'.toAffine.slope x' 17 y' 136))
               (nonsingular_add hns' hQ0' (fun h => hx'ne17 h.1)) :=
           Point.add_of_X_ne hx'ne17
         have hx3_sq : E'.toAffine.addX x' 17 (E'.toAffine.slope x' 17 y' 136) =
             ((8 * r - s) / (r ^ 2 - 1)) ^ 2 := by
           rw [addX, slope_of_X_ne hx'ne17]
           simp only [E', shortCurve_a₁, shortCurve_a₂, zero_mul, add_zero, Int.cast_ofNat]
           have hy'eq : y' = 17 * r * s := by simp only [s]; field_simp [hr_pos.ne']
           rw [hx'17r, hy'eq]
           have hsub : 17 * r ^ 2 - 17 ≠ 0 := by rw [← hx'17r]; exact sub_ne_zero.mpr hx'ne17
           field_simp [hsub, hr2_ne1]
           linear_combination 289 * (r ^ 2 - 1) * hs_sq
         obtain ⟨Q, hQ⟩ := him_phi _ _ _ ((8 * r - s) / (r ^ 2 - 1))
           (div_ne_zero h8rs_ne hr2_ne1) hx3_sq
         have h2Q : 2 • Q = phihat (.some x' y' hns') + P16 := by
           rw [← hcomp Q, hQ, ← hadd', hphihat_add_Q0' x' y' hns' hx' hx'ne17]
         refine ⟨P16, Or.inr rfl, Q, ?_⟩
         rw [h2Q]
         calc phihat (.some x' y' hns')
             = phihat (.some x' y' hns') + 0 := (add_zero _).symm
           _ = phihat (.some x' y' hns') + (P16 + P16) := by rw [h2P16]
           _ = P16 + (phihat (.some x' y' hns') + P16) := by abel
   obtain ⟨t₂, ht₂, Q, hQ⟩ := hQ'_decomp
   rw [hQ, ← add_assoc]
   refine ⟨t₁ + t₂, ?_, Q, rfl⟩
   rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl
   · simp [T]
   · simp [T]
   · simp [T, P0]
   · rw [hP0_add_P16]; simp [T]
theorem wM {A : ℤ} {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
   (hA : A % 4 = 1) (hpk : A ^ 2 + 64 = (p : ℤ) ^ k) :
   Finite (w0 A (-16) 0).toAffine.Point := by
 let E := w0 A (-16) 0
 let E' := w0 (-2 * A) ((p : ℤ) ^ k) 0
 have hpk_pos : (0 : ℤ) < (p : ℤ) ^ k := pow_pos (by exact_mod_cast hp.pos) k
 have hpk_q : ((p : ℤ) ^ k : ℚ) = (A : ℚ) ^ 2 + 64 := by exact_mod_cast hpk.symm
 have hΔE : A ^ 2 * (-16) ^ 2 - 4 * (-16) ^ 3 - 4 * A ^ 3 * 0 - 27 * 0 ^ 2 + 18 * A * (-16) * 0 ≠ 0 := by
   have : A ^ 2 * (-16) ^ 2 - 4 * (-16) ^ 3 - 4 * A ^ 3 * 0 - 27 * 0 ^ 2 + 18 * A * (-16) * 0 =
       256 * (A ^ 2 + 64) := by ring
   rw [this]; nlinarith
 have hE_ell : E.IsElliptic := by
   rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
   simp only [E, shortCurve_Δ]
   have hcalc : (16 * (-16) ^ 2 * (A ^ 2 + 64) : ℤ) ≠ 0 := by nlinarith
   have hq : ((16 * (-16) ^ 2 * (A ^ 2 + 64) : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hcalc
   convert hq using 1; push_cast; ring
 have hE'_ell : E'.IsElliptic := by
   rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
   simp only [E', shortCurve_Δ]
   have hcalc : (16 * ((p : ℤ) ^ k) ^ 2 * (-256) : ℤ) ≠ 0 := by nlinarith
   have hq : ((16 * ((p : ℤ) ^ k) ^ 2 * (-256) : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hcalc
   convert hq using 1
   push_cast
   linear_combination -64 * ((p : ℤ) ^ k : ℚ) ^ 2 * hpk_q
 have h0E : E.toAffine.Nonsingular 0 0 := by
   rw [← equation_iff_nonsingular (W := E.toAffine)]
   simp [equation_iff, E]
 have h0E' : E'.toAffine.Nonsingular 0 0 := by
   rw [← equation_iff_nonsingular (W := E'.toAffine)]
   simp [equation_iff, E']
 let P0 : E.toAffine.Point := .some 0 0 h0E
 let P0' : E'.toAffine.Point := .some 0 0 h0E'
 have hphi_eq : ∀ x y : ℚ, x ≠ 0 → E.toAffine.Equation x y →
     E'.toAffine.Equation (y ^ 2 / x ^ 2) (y * (x ^ 2 + 16) / x ^ 2) := by
   intro x y hx heq
   rw [equation_iff] at heq ⊢
   simp only [E, E', shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆,
     zero_mul, add_zero, Int.cast_zero, Int.cast_neg, Int.cast_ofNat, Int.cast_mul, Int.cast_pow] at heq ⊢
   rw [hpk_q]
   field_simp [hx]
   linear_combination -y ^ 2 * (y ^ 2 + x ^ 3 - (A : ℚ) * x ^ 2 - 16 * x) * heq
 have hphihat_eq : ∀ x' y' : ℚ, x' ≠ 0 → E'.toAffine.Equation x' y' →
     E.toAffine.Equation (y' ^ 2 / (4 * x' ^ 2)) (y' * (x' ^ 2 - ((p : ℤ) ^ k : ℚ)) / (8 * x' ^ 2)) := by
   intro x' y' hx' heq
   rw [equation_iff] at heq ⊢
   simp only [E, E', shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆,
     zero_mul, add_zero, Int.cast_zero, Int.cast_neg, Int.cast_ofNat, Int.cast_mul, Int.cast_pow] at heq ⊢
   rw [hpk_q] at heq ⊢
   have h1 : (y' * (x' ^ 2 - ((A : ℚ) ^ 2 + 64)) / (8 * x' ^ 2)) ^ 2 =
       x' ^ 2 * y' ^ 2 * (x' ^ 2 - ((A : ℚ) ^ 2 + 64)) ^ 2 / (64 * x' ^ 6) := by
     field_simp [hx']; ring
   have h2 : (y' ^ 2 / (4 * x' ^ 2)) ^ 3 + (A : ℚ) * (y' ^ 2 / (4 * x' ^ 2)) ^ 2 +
       -16 * (y' ^ 2 / (4 * x' ^ 2)) =
       (y' ^ 6 + 4 * (A : ℚ) * x' ^ 2 * y' ^ 4 - 256 * x' ^ 4 * y' ^ 2) / (64 * x' ^ 6) := by
     field_simp [hx']; ring
   rw [h1, h2]; congr 1
   linear_combination -y' ^ 2 * (y' ^ 2 + x' ^ 3 + 2 * (A : ℚ) * x' ^ 2 + ((A : ℚ) ^ 2 + 64) * x') * heq
 let phi : E.toAffine.Point → E'.toAffine.Point
   | .zero => .zero
   | .some x y h =>
     if hx : x = 0 then .zero
     else .some (y ^ 2 / x ^ 2) (y * (x ^ 2 + 16) / x ^ 2)
       ((equation_iff_nonsingular (W := E'.toAffine)).mp (hphi_eq x y hx h.1))
 let phihat : E'.toAffine.Point → E.toAffine.Point
   | .zero => .zero
   | .some x' y' h' =>
     if hx' : x' = 0 then .zero
     else .some (y' ^ 2 / (4 * x' ^ 2)) (y' * (x' ^ 2 - ((p : ℤ) ^ k : ℚ)) / (8 * x' ^ 2))
       ((equation_iff_nonsingular (W := E.toAffine)).mp (hphihat_eq x' y' hx' h'.1))
 have hcomp : ∀ P : E.toAffine.Point, phihat (phi P) = 2 • P := by
   intro P
   rcases P with _ | ⟨x, y, hns⟩
   · change phihat .zero = 2 • (0 : E.toAffine.Point); rw [nsmul_zero]; rfl
   by_cases hx : x = 0
   · have hy0 : y = 0 := by
       have h := (equation_iff x y).mp hns.1
       rw [hx] at h; simp [E] at h; exact h
     have hphi0 : phi (.some x y hns) = .zero := by simp [phi, hx]
     rw [hphi0]; change (0 : E.toAffine.Point) = 2 • _
     rw [two_nsmul]; symm
     apply Point.add_of_Y_eq rfl
     simp [negY, E, hy0]
   by_cases hy : y = 0
   · have hphi0 : phi (.some x y hns) = .some 0 0 h0E' := by
       simp only [phi, dif_neg hx, hy, Point.some.injEq]
       norm_num
     rw [hphi0]; simp only [phihat, ↓reduceDIte]
     change (0 : E.toAffine.Point) = 2 • _
     rw [two_nsmul]; symm
     apply Point.add_of_Y_eq rfl
     simp [negY, E, hy]
   have heq : y ^ 2 = x ^ 3 + (A : ℚ) * x ^ 2 - 16 * x := by
     have h := (equation_iff x y).mp hns.1
     simp only [E, shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆,
       zero_mul, add_zero, Int.cast_zero, Int.cast_neg, Int.cast_ofNat] at h
     linear_combination h
   have hx'ne : y ^ 2 / x ^ 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 2 hx)
   have hny : y ≠ E.toAffine.negY x y := by
     simp only [negY, E, shortCurve_a₁, shortCurve_a₃, zero_mul, sub_zero]
     intro h; apply hy; linear_combination h / 2
   have h2 : 2 • Point.some x y hns =
       .some (E.toAffine.addX x x (E.toAffine.slope x x y y))
         (E.toAffine.addY x x y (E.toAffine.slope x x y y))
         (nonsingular_add hns hns (fun h => hny h.2)) := by
     rw [two_nsmul, Point.add_of_Y_ne hny]
   rw [h2]
   simp only [phi, dif_neg hx, phihat, dif_neg hx'ne, Point.some.injEq]
   have hsl : E.toAffine.slope x x y y = (3 * x ^ 2 + 2 * (A : ℚ) * x - 16) / (2 * y) := by
     rw [slope_of_Y_ne rfl hny, negY]
     simp only [E, shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, zero_mul,
       sub_zero, Int.cast_neg, Int.cast_ofNat]
     field_simp [hy]; ring
   constructor
   · rw [addX, hsl]
     simp only [E, shortCurve_a₁, shortCurve_a₂, zero_mul, add_zero]
     have h1 : (y * (x ^ 2 + 16) / x ^ 2) ^ 2 / (4 * (y ^ 2 / x ^ 2) ^ 2) =
         (x ^ 2 + 16) ^ 2 / (4 * y ^ 2) := by field_simp [hx, hy]
     have h2 : ((3 * x ^ 2 + 2 * (A : ℚ) * x - 16) / (2 * y)) ^ 2 - (A : ℚ) - x - x =
         ((3 * x ^ 2 + 2 * (A : ℚ) * x - 16) ^ 2 - 4 * y ^ 2 * ((A : ℚ) + 2 * x)) / (4 * y ^ 2) := by
       field_simp [hy]; ring
     rw [h1, h2]; congr 1; linear_combination 4 * ((A : ℚ) + 2 * x) * heq
   · rw [addY, negAddY,
       negY, addX, hsl, hpk_q]
     simp only [E, shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, zero_mul, add_zero, sub_zero]
     have h1 : y * (x ^ 2 + 16) / x ^ 2 * ((y ^ 2 / x ^ 2) ^ 2 - ((A : ℚ) ^ 2 + 64)) /
         (8 * (y ^ 2 / x ^ 2) ^ 2) =
         (x ^ 2 + 16) * (y ^ 4 - ((A : ℚ) ^ 2 + 64) * x ^ 4) / (8 * x ^ 2 * y ^ 3) := by
       field_simp [hx, hy]
     have h2 : -((3 * x ^ 2 + 2 * (A : ℚ) * x - 16) / (2 * y) *
         (((3 * x ^ 2 + 2 * (A : ℚ) * x - 16) / (2 * y)) ^ 2 - (A : ℚ) - x - x - x) + y) =
         (-(3 * x ^ 2 + 2 * (A : ℚ) * x - 16) *
           ((3 * x ^ 2 + 2 * (A : ℚ) * x - 16) ^ 2 - 4 * y ^ 2 * ((A : ℚ) + 3 * x)) - 8 * y ^ 4) *
           x ^ 2 / (8 * x ^ 2 * y ^ 3) := by
       field_simp [hx, hy]; ring
     rw [h1, h2]; congr 1
     linear_combination (-(8 * (A : ℚ) ^ 2 * x ^ 3) - 27 * (A : ℚ) * x ^ 4 + 80 * (A : ℚ) * x ^ 2 -
       27 * x ^ 5 + 64 * x ^ 3 - 256 * x + y ^ 2 * (9 * x ^ 2 + 16)) * heq
 have him_phihat : ∀ x y : ℚ, ∀ hns : E.toAffine.Nonsingular x y, ∀ r : ℚ, r ≠ 0 → x = r ^ 2 →
     ∃ Q' : E'.toAffine.Point, phihat Q' = .some x y hns := by
   intro x y hns r hr hxr
   have heq : y ^ 2 = r ^ 2 * (r ^ 4 + (A : ℚ) * r ^ 2 - 16) := by
     have h := (equation_iff x y).mp hns.1
     rw [hxr] at h
     simp only [E, shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆,
       zero_mul, add_zero, Int.cast_zero, Int.cast_neg, Int.cast_ofNat] at h
     linear_combination h
   let x' : ℚ := 2 * r ^ 2 + (A : ℚ) + 2 * y / r
   let x'_conj : ℚ := 2 * r ^ 2 + (A : ℚ) - 2 * y / r
   let y' : ℚ := 2 * r * x'
   have hprod : x' * x'_conj = (A : ℚ) ^ 2 + 64 := by
     simp only [x', x'_conj]; field_simp [hr]
     linear_combination -4 * heq
   have hx'_ne : x' ≠ 0 := by
     intro h0; rw [h0, zero_mul] at hprod; nlinarith [sq_nonneg (A : ℚ)]
   have hE'eq : E'.toAffine.Equation x' y' := by
     rw [equation_iff]
     simp only [E', shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆,
       zero_mul, add_zero, Int.cast_zero, Int.cast_neg, Int.cast_ofNat, Int.cast_mul, Int.cast_pow]
     rw [hpk_q, ← hprod]
     have hsum : x' + x'_conj = 4 * r ^ 2 + 2 * (A : ℚ) := by simp only [x', x'_conj]; ring
     simp only [y']; linear_combination x' ^ 2 * hsum
   have hns' : E'.toAffine.Nonsingular x' y' :=
     (equation_iff_nonsingular (W := E'.toAffine)).mp hE'eq
   refine ⟨.some x' y' hns', ?_⟩
   simp only [phihat, dif_neg hx'_ne, Point.some.injEq]
   constructor
   · simp only [y', hxr]; field_simp [hx'_ne]; norm_num
   · rw [hpk_q, ← hprod]
     have hdiff' : r * (x' - x'_conj) = 4 * y := by simp only [x', x'_conj]; field_simp [hr]; ring
     have halg : ∀ a b c u v : ℚ, a ≠ 0 → c = 2 * u * a → u * (a - b) = 4 * v →
         c * (a ^ 2 - a * b) / (8 * a ^ 2) = v := by
       intro a b c u v ha hc hd
       rw [hc]
       have h1 : 2 * u * a * (a ^ 2 - a * b) / (8 * a ^ 2) = u * (a - b) / 4 := by
         field_simp [ha]; ring
       rw [h1, hd]; ring
     exact halg x' x'_conj y' r y hx'_ne rfl hdiff'
 have him_phi : ∀ x' y' : ℚ, ∀ hns' : E'.toAffine.Nonsingular x' y', ∀ r : ℚ, r ≠ 0 → x' = r ^ 2 →
     ∃ Q : E.toAffine.Point, phi Q = .some x' y' hns' := by
   intro x' y' hns' r hr hxr
   have heq' : y' ^ 2 = r ^ 2 * (r ^ 4 - 2 * (A : ℚ) * r ^ 2 + (A : ℚ) ^ 2 + 64) := by
     have h := (equation_iff x' y').mp hns'.1
     rw [hxr] at h
     simp only [E', shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆,
       zero_mul, add_zero, Int.cast_zero, Int.cast_neg, Int.cast_ofNat, Int.cast_mul, Int.cast_pow] at h
     rw [hpk_q] at h
     linear_combination h
   let x : ℚ := (r ^ 2 - (A : ℚ) + y' / r) / 2
   let x_conj : ℚ := (r ^ 2 - (A : ℚ) - y' / r) / 2
   let y : ℚ := r * x
   have hprod : x * x_conj = -16 := by
     simp only [x, x_conj]; field_simp [hr]
     linear_combination -heq'
   have hx_ne : x ≠ 0 := by
     intro h0; rw [h0, zero_mul] at hprod; norm_num at hprod
   have hEeq : E.toAffine.Equation x y := by
     rw [equation_iff]
     simp only [E, shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆,
       zero_mul, add_zero, Int.cast_zero, Int.cast_neg, Int.cast_ofNat]
     have hsum : x + x_conj = r ^ 2 - (A : ℚ) := by simp only [x, x_conj]; ring
     simp only [y]
     linear_combination -x ^ 2 * hsum + x * hprod
   have hns : E.toAffine.Nonsingular x y :=
     (equation_iff_nonsingular (W := E.toAffine)).mp hEeq
   refine ⟨.some x y hns, ?_⟩
   simp only [phi, dif_neg hx_ne, Point.some.injEq]
   constructor
   · simp only [y, hxr]; field_simp [hx_ne]
   · have hdiff : r * (x - x_conj) = y' := by simp only [x, x_conj]; field_simp [hr]; ring
     have halg : ∀ a b c u v : ℚ, a ≠ 0 → c = u * a → a * b = -16 → u * (a - b) = v →
         c * (a ^ 2 + 16) / a ^ 2 = v := by
       intro a b c u v ha hc hp' hd
       rw [hc]
       have h1 : u * a * (a ^ 2 + 16) / a ^ 2 = u * (a - b) + u * (a * b + 16) / a := by
         field_simp [ha]; ring
       rw [h1, hd, hp']; ring
     exact halg x x_conj y r y' hx_ne rfl hprod hdiff
 have hE_mod_phihat : ∀ P : E.toAffine.Point,
     ∃ t₁ : E.toAffine.Point, (t₁ = 0 ∨ t₁ = P0) ∧ ∃ Q' : E'.toAffine.Point, P = t₁ + phihat Q' := by
   intro P
   rcases P with _ | ⟨x, y, hns⟩
   · exact ⟨0, Or.inl rfl, .zero, by change (0 : E.toAffine.Point) = 0 + 0; simp⟩
   by_cases hx : x = 0
   · have hy0 : y = 0 := by
       have h := (equation_iff x y).mp hns.1
       rw [hx] at h; simp [E] at h; exact h
     refine ⟨P0, Or.inr rfl, .zero, ?_⟩
     change Point.some x y hns = P0 + 0
     rw [add_zero]; simp only [P0, Point.some.injEq]; exact ⟨hx, hy0⟩
   have heq : y ^ 2 = x ^ 3 + (A : ℚ) * x ^ 2 + ((-16 : ℤ) : ℚ) * x := by
     have h := (equation_iff x y).mp hns.1
     simp only [E, shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆,
       zero_mul, add_zero, Int.cast_zero, Int.cast_neg, Int.cast_ofNat] at h ⊢
     exact h
   obtain ⟨d, u, v, w, hv_pos, hu_ne, hd_dvd, hcop, hx_eq, hquad⟩ := wv hx heq
   obtain ⟨d₀, t, hd₀, rfl⟩ := w0v hd_dvd
   have ht_ne : t ≠ 0 := by
     intro h0; rw [h0, zero_pow (by norm_num), mul_zero, zero_mul] at hx_eq
     simp at hx_eq; exact hx hx_eq
   have hv_ne : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv_pos.ne'
   rcases hd₀ with rfl | rfl | rfl | rfl
   · obtain ⟨Q', hQ'⟩ := him_phihat x y hns (((t * u : ℤ) : ℚ) / (v : ℚ))
       (div_ne_zero (Int.cast_ne_zero.mpr (mul_ne_zero ht_ne hu_ne)) hv_ne)
       (by rw [hx_eq]; push_cast; ring)
     exact ⟨0, Or.inl rfl, Q', by rw [zero_add, hQ']⟩
   · have h2P0 : P0 + P0 = 0 := by
       apply Point.add_of_Y_eq rfl
       simp [negY, E]
     have hadd : Point.some x y hns + P0 =
         .some (E.toAffine.addX x 0 (E.toAffine.slope x 0 y 0))
           (E.toAffine.addY x 0 y (E.toAffine.slope x 0 y 0))
           (nonsingular_add hns h0E (fun h => hx h.1)) :=
       Point.add_of_X_ne hx
     have hx_add : E.toAffine.addX x 0 (E.toAffine.slope x 0 y 0) = -16 / x := by
       rw [slope_of_X_ne hx, addX]
       simp only [E, shortCurve_a₁, shortCurve_a₂, zero_mul, add_zero, sub_zero]
       field_simp [hx]
       linear_combination heq
     have htu_ne : ((t * u : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (mul_ne_zero ht_ne hu_ne)
     have hx_sq : E.toAffine.addX x 0 (E.toAffine.slope x 0 y 0) = (4 * (v : ℚ) / ((t * u : ℤ) : ℚ)) ^ 2 := by
       rw [hx_add, hx_eq]; push_cast; field_simp [htu_ne, hv_ne]; ring
     obtain ⟨Q', hQ'⟩ := him_phihat _ _ _ (4 * (v : ℚ) / ((t * u : ℤ) : ℚ))
       (div_ne_zero (mul_ne_zero (by norm_num) hv_ne) htu_ne) hx_sq
     refine ⟨P0, Or.inr rfl, Q', ?_⟩
     rw [hQ', ← hadd]
     calc Point.some x y hns
         = 0 + Point.some x y hns := (zero_add _).symm
       _ = (P0 + P0) + Point.some x y hns := by rw [h2P0]
       _ = P0 + (Point.some x y hns + P0) := by abel
   · exfalso
     have hv_odd : ¬ (2 : ℤ) ∣ v := by
       intro hv2
       have h2a : (2 : ℤ) ∣ 2 * t ^ 2 * u ^ 2 := ⟨t ^ 2 * u ^ 2, by ring⟩
       have h2b : (2 : ℤ) ∣ v ^ 2 := dvd_pow hv2 (by norm_num)
       obtain ⟨r, s, hrs⟩ := hcop
       have h21 : (2 : ℤ) ∣ 1 := by
         rw [← hrs]; exact dvd_add (dvd_mul_of_dvd_right h2a r) (dvd_mul_of_dvd_right h2b s)
       omega
     exact wX hA hv_odd (Or.inl rfl) (by
       have : (2 * 1 * (t * u) ^ 2) ^ 2 + A * (2 * 1 * (t * u) ^ 2) * v ^ 2 - 16 * v ^ 4 =
           2 * 1 * (t * w) ^ 2 := by linear_combination hquad
       exact this)
   · exfalso
     have hv_odd : ¬ (2 : ℤ) ∣ v := by
       intro hv2
       have h2a : (2 : ℤ) ∣ -2 * t ^ 2 * u ^ 2 := ⟨-t ^ 2 * u ^ 2, by ring⟩
       have h2b : (2 : ℤ) ∣ v ^ 2 := dvd_pow hv2 (by norm_num)
       obtain ⟨r, s, hrs⟩ := hcop
       have h21 : (2 : ℤ) ∣ 1 := by
         rw [← hrs]; exact dvd_add (dvd_mul_of_dvd_right h2a r) (dvd_mul_of_dvd_right h2b s)
       omega
     exact wX hA hv_odd (Or.inr rfl) (by
       have : (2 * (-1) * (t * u) ^ 2) ^ 2 + A * (2 * (-1) * (t * u) ^ 2) * v ^ 2 - 16 * v ^ 4 =
           2 * (-1) * (t * w) ^ 2 := by linear_combination hquad
       exact this)
 have hphihat_add_P0' : ∀ x' y' : ℚ, ∀ hns' : E'.toAffine.Nonsingular x' y', x' ≠ 0 →
     phihat (.some x' y' hns' + P0') = phihat (.some x' y' hns') := by
   intro x' y' hns' hx'
   have heq' : y' ^ 2 = x' ^ 3 - 2 * (A : ℚ) * x' ^ 2 + ((p : ℤ) ^ k : ℚ) * x' := by
     have h := (equation_iff x' y').mp hns'.1
     simp only [E', shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆,
       zero_mul, add_zero, Int.cast_zero, Int.cast_neg, Int.cast_ofNat, Int.cast_mul, Int.cast_pow] at h
     linear_combination h
   have hadd : Point.some x' y' hns' + P0' =
       .some (E'.toAffine.addX x' 0 (E'.toAffine.slope x' 0 y' 0))
         (E'.toAffine.addY x' 0 y' (E'.toAffine.slope x' 0 y' 0))
         (nonsingular_add hns' h0E' (fun h => hx' h.1)) :=
     Point.add_of_X_ne hx'
   have hx_add : E'.toAffine.addX x' 0 (E'.toAffine.slope x' 0 y' 0) = ((p : ℤ) ^ k : ℚ) / x' := by
     rw [slope_of_X_ne hx', addX]
     simp only [E', shortCurve_a₁, shortCurve_a₂, zero_mul, add_zero, sub_zero,
       Int.cast_neg, Int.cast_mul, Int.cast_ofNat]
     field_simp [hx']; linear_combination heq'
   have hy_add : E'.toAffine.addY x' 0 y' (E'.toAffine.slope x' 0 y' 0) = -((p : ℤ) ^ k : ℚ) * y' / x' ^ 2 := by
     rw [addY, negAddY,
       negY, hx_add, slope_of_X_ne hx']
     simp only [E', shortCurve_a₁, shortCurve_a₃, zero_mul, sub_zero]
     field_simp [hx']; ring
   have hpk_q_ne : (((p : ℤ) : ℚ) ^ k) ≠ 0 :=
     pow_ne_zero k (Int.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero))
   have hx_add_ne : E'.toAffine.addX x' 0 (E'.toAffine.slope x' 0 y' 0) ≠ 0 := by
     rw [hx_add]; exact div_ne_zero hpk_q_ne hx'
   rw [hadd]
   simp only [phihat, dif_neg hx_add_ne, dif_neg hx', Point.some.injEq]
   rw [hx_add, hy_add]
   constructor
   · field_simp [hx', hpk_q_ne]
   · field_simp [hx', hpk_q_ne]; ring
 rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
 · have h17 : p = 17 ∧ k = 2 ∧ A = -15 := by
     have hm_pos : 1 ≤ m := by omega
     have hfac : ((p : ℤ) ^ m - A) * ((p : ℤ) ^ m + A) = 64 := by
       have hpm2 : ((p : ℤ) ^ m) ^ 2 = (p : ℤ) ^ k := by rw [hm, sq, ← pow_add]
       linear_combination hpm2 - hpk
     have hpm_pos : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast hp.pos) m
     have hsum_pos : 0 < ((p : ℤ) ^ m - A) + ((p : ℤ) ^ m + A) := by linarith
     have hd1_pos : 0 < (p : ℤ) ^ m - A := by nlinarith
     have hd2_pos : 0 < (p : ℤ) ^ m + A := by nlinarith
     have hd1_dvd : ((p : ℤ) ^ m - A).natAbs ∣ 64 := by
       have h1 : ((p : ℤ) ^ m - A) ∣ 64 := ⟨(p : ℤ) ^ m + A, hfac.symm⟩
       simpa using Int.natAbs_dvd_natAbs.mpr h1
     have hpm_odd : (p : ℤ) ^ m % 2 = 1 := by
       have hp_odd : (p : ℤ) % 2 = 1 := by have := hp.eq_two_or_odd; omega
       exact Int.odd_iff.mp (Odd.pow (Int.odd_iff.mpr hp_odd))
     obtain ⟨j, hj, hjd⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show _ ∣ 2 ^ 6 from hd1_dvd)
     have hd1_val : (p : ℤ) ^ m - A = 1 ∨ (p : ℤ) ^ m - A = 2 ∨ (p : ℤ) ^ m - A = 4 ∨
         (p : ℤ) ^ m - A = 8 ∨ (p : ℤ) ^ m - A = 16 ∨ (p : ℤ) ^ m - A = 32 ∨ (p : ℤ) ^ m - A = 64 := by
       have hcases : ((p : ℤ) ^ m - A).natAbs = 1 ∨ ((p : ℤ) ^ m - A).natAbs = 2 ∨
           ((p : ℤ) ^ m - A).natAbs = 4 ∨ ((p : ℤ) ^ m - A).natAbs = 8 ∨
           ((p : ℤ) ^ m - A).natAbs = 16 ∨ ((p : ℤ) ^ m - A).natAbs = 32 ∨
           ((p : ℤ) ^ m - A).natAbs = 64 := by
         interval_cases j <;> simp [hjd]
       omega
     have hpm17 : (p : ℤ) ^ m = 17 ∧ A = -15 := by
       rcases hd1_val with h | h | h | h | h | h | h
       · exfalso; rw [h] at hfac; omega
       · exfalso; rw [h] at hfac; omega
       · exfalso; rw [h] at hfac; omega
       · exfalso; rw [h] at hfac; omega
       · exfalso; rw [h] at hfac; omega
       · rw [h] at hfac; constructor <;> omega
       · exfalso; rw [h] at hfac; omega
     have hpm_nat : p ^ m = 17 := by exact_mod_cast hpm17.1
     have hp_dvd17 : p ∣ 17 := by rw [← hpm_nat]; exact dvd_pow_self p (by omega)
     have hp17 : p = 17 := by
       rcases (by decide : Nat.Prime 17).eq_one_or_self_of_dvd p hp_dvd17 with h1 | h17'
       · exact absurd h1 hp.ne_one
       · exact h17'
     have hm1 : m = 1 := by
       rw [hp17] at hpm_nat
       by_contra hne
       have hm2 : 2 ≤ m := by omega
       have : 17 ^ 2 ≤ 17 ^ m := Nat.pow_le_pow_right (by norm_num) hm2
       omega
     exact ⟨hp17, by omega, hpm17.2⟩
   obtain ⟨rfl, rfl, rfl⟩ := h17
   exact w0b hE_ell hE'_ell h0E phi phihat rfl (fun y h => by simp [phihat])
     (by intro x' y' hx' heq; have h := hphihat_eq x' y' hx' heq; norm_num at h; exact h)
     (fun x' y' h' hx' => by simp only [phihat, dif_neg hx']; norm_num)
     hcomp him_phi hE_mod_phihat
 ·
   let T : Finset E.toAffine.Point := {0, P0}
   refine w8 A (-16) 0 hΔE T ?_ ?_
   · intro t ht
     simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
     rcases ht with rfl | rfl
     · exact Or.inl rfl
     · exact Or.inr ⟨0, h0E, rfl⟩
   · intro P
     obtain ⟨t₁, ht₁, Q', rfl⟩ := hE_mod_phihat P
     have ht₁_mem : t₁ ∈ T := by rcases ht₁ with rfl | rfl <;> simp [T]
     refine ⟨t₁, ht₁_mem, ?_⟩
     rcases Q' with _ | ⟨x', y', hns'⟩
     · exact ⟨0, by rw [nsmul_zero, add_zero]; change t₁ + 0 = t₁; rw [add_zero]⟩
     by_cases hx' : x' = 0
     · exact ⟨0, by simp only [phihat, dif_pos hx']; rw [nsmul_zero, add_zero]; change t₁ + 0 = t₁; rw [add_zero]⟩
     have heq' : y' ^ 2 = x' ^ 3 + ((-2 * A : ℤ) : ℚ) * x' ^ 2 + (((p : ℤ) ^ k : ℤ) : ℚ) * x' := by
       have h := (equation_iff x' y').mp hns'.1
       simp only [E', shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆,
         zero_mul, add_zero, Int.cast_zero, Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_pow] at h ⊢
       exact h
     have hx'_pos : 0 < x' := by
       have hfac : x' * ((x' - (A : ℚ)) ^ 2 + 64) = y' ^ 2 := by
         have h1 := heq'
         rw [show (((p : ℤ) ^ k : ℤ) : ℚ) = (A : ℚ) ^ 2 + 64 from by push_cast; exact hpk_q] at h1
         push_cast at h1; linear_combination -h1
       have hpos2 : 0 < (x' - (A : ℚ)) ^ 2 + 64 := by nlinarith [sq_nonneg (x' - (A : ℚ))]
       have hnonneg : 0 ≤ x' * ((x' - (A : ℚ)) ^ 2 + 64) := by rw [hfac]; exact sq_nonneg y'
       have hle : 0 ≤ x' := by nlinarith
       exact lt_of_le_of_ne hle (Ne.symm hx')
     obtain ⟨d, u, v, _, hv_pos, hu_ne, hd_dvd, _, hx'_eq, _⟩ := wv hx' heq'
     have hd_pos : 0 < d := by
       have hu2 : (0 : ℚ) < ((u ^ 2 : ℤ) : ℚ) := by exact_mod_cast sq_pos_of_ne_zero hu_ne
       have hv2 : (0 : ℚ) < ((v ^ 2 : ℤ) : ℚ) := by exact_mod_cast sq_pos_of_ne_zero hv_pos.ne'
       rw [hx'_eq] at hx'_pos
       have hdq : (0 : ℚ) < (d : ℚ) := by
         have h1 : 0 < ((d * u ^ 2 : ℤ) : ℚ) := (div_pos_iff_of_pos_right hv2).mp hx'_pos
         push_cast at h1; nlinarith
       exact_mod_cast hdq
     obtain ⟨t, ht_sq | ht_p⟩ := wR hp hd_pos hd_dvd
     · have ht_ne : t ≠ 0 := by intro h0; rw [h0] at ht_sq; linarith
       obtain ⟨Q, hQ⟩ := him_phi x' y' hns' (((t * u : ℤ) : ℚ) / (v : ℚ))
         (div_ne_zero (Int.cast_ne_zero.mpr (mul_ne_zero ht_ne hu_ne)) (Int.cast_ne_zero.mpr hv_pos.ne'))
         (by rw [hx'_eq, ht_sq]; push_cast; ring)
       exact ⟨Q, by rw [← hQ, hcomp]⟩
     ·
       have ht_ne : t ≠ 0 := by intro h0; rw [h0] at ht_p; linarith
       have hadd : Point.some x' y' hns' + P0' =
           .some (E'.toAffine.addX x' 0 (E'.toAffine.slope x' 0 y' 0))
             (E'.toAffine.addY x' 0 y' (E'.toAffine.slope x' 0 y' 0))
             (nonsingular_add hns' h0E' (fun h => hx' h.1)) :=
         Point.add_of_X_ne hx'
       have hx_add : E'.toAffine.addX x' 0 (E'.toAffine.slope x' 0 y' 0) = ((p : ℤ) ^ k : ℚ) / x' := by
         rw [slope_of_X_ne hx', addX]
         simp only [E', shortCurve_a₁, shortCurve_a₂, zero_mul, add_zero, sub_zero,
           Int.cast_neg, Int.cast_mul, Int.cast_ofNat]
         field_simp [hx']
         have h1 := heq'; push_cast at h1 ⊢; linear_combination h1
       have hp_q_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
       have htu_ne : ((t * u : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (mul_ne_zero ht_ne hu_ne)
       have hv_ne : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv_pos.ne'
       have hx_sq : E'.toAffine.addX x' 0 (E'.toAffine.slope x' 0 y' 0) =
           ((p : ℚ) ^ m * (v : ℚ) / ((t * u : ℤ) : ℚ)) ^ 2 := by
         rw [hx_add, hx'_eq, ht_p, hm]; push_cast
         field_simp [hp_q_ne, htu_ne, hv_ne]; ring
       obtain ⟨Q, hQ⟩ := him_phi _ _ _ ((p : ℚ) ^ m * (v : ℚ) / ((t * u : ℤ) : ℚ))
         (div_ne_zero (mul_ne_zero (pow_ne_zero m hp_q_ne) hv_ne) htu_ne) hx_sq
       exact ⟨Q, by rw [← hphihat_add_P0' x' y' hns' hx', hadd, ← hQ, hcomp]⟩
end SetzerNeumannDescent
section L2Classification
lemma wl {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : ℕ}
   (hcond : w7 E p) {A B : ℤ} {C : VariableChange ℚ}
   (hmin : ∀ q : ℕ, q.Prime → ¬ ((q : ℤ) ^ 2 ∣ A ∧ (q : ℤ) ^ 4 ∣ B))
   (hW : ({ a₁ := 0, a₂ := A, a₃ := 0, a₄ := B, a₆ := 0 } : WeierstrassCurve ℤ).baseChange ℚ = C • E)
   {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqB : (q : ℤ) ∣ B) (hqD : (q : ℤ) ∣ (A ^ 2 - 4 * B)) : False := by
 let W : WeierstrassCurve ℤ := { a₁ := 0, a₂ := A, a₃ := 0, a₄ := B, a₆ := 0 }
 have hWΔ : W.Δ = 16 * B ^ 2 * (A ^ 2 - 4 * B) := by
   simp [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
     WeierstrassCurve.b₈]; ring
 have hWc4 : W.c₄ = 16 * (A ^ 2 - 3 * B) := by
   simp [W, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
 have hWΔ_ne : W.Δ ≠ 0 := by
   intro h0
   have hCE : (C • E).Δ ≠ 0 := (C • E).coe_Δ' ▸ (C • E).Δ'.ne_zero
   have h1 : (W.Δ : ℚ) = (C • E).Δ := by
     rw [← hW, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]; rfl
   rw [h0, Int.cast_zero] at h1; exact hCE h1.symm
 have hB_ne : B ≠ 0 := fun h0 => hWΔ_ne (by rw [hWΔ, h0]; ring)
 have hD_ne : A ^ 2 - 4 * B ≠ 0 := fun h0 => hWΔ_ne (by rw [hWΔ, h0]; ring)
 have hq_prime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
 have hqA : (q : ℤ) ∣ A := by
   have hA2 : (q : ℤ) ∣ A ^ 2 := by
     have : A ^ 2 = (A ^ 2 - 4 * B) + 4 * B := by ring
     rw [this]; exact dvd_add hqD (dvd_mul_of_dvd_right hqB 4)
   exact hq_prime.dvd_of_dvd_pow hA2
 have hq_c4 : (q : ℤ) ∣ W.c₄ := by
   rw [hWc4]; exact dvd_mul_of_dvd_right (dvd_sub (dvd_pow hqA (by norm_num)) (dvd_mul_of_dvd_right hqB 3)) 16
 have : Fact q.Prime := ⟨hq⟩
 have hm_exists : ∃ m : ℕ, 1 ≤ m ∧ 12 * m ≤ padicValInt q W.Δ ∧ (q : ℤ) ^ (4 * m) ∣ W.c₄ := by
   by_cases hqp : q = p
   · subst hqp
     obtain ⟨m, hmΔ, hne, hmc4⟩ := ws hcond hW
     have hm1 : 1 ≤ m := by
       have hpos : 1 ≤ padicValInt q W.c₄ := by
         rw [padicValInt]
         exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr hne) (Int.natCast_dvd.mp hq_c4)
       change padicValInt q W.c₄ = 4 * m at hmc4
       omega
     have hc4_dvd : (q : ℤ) ^ (4 * m) ∣ W.c₄ := by
       change padicValInt q W.c₄ = 4 * m at hmc4
       rw [← hmc4]; exact padicValInt_dvd W.c₄
     exact ⟨m, hm1, by change 12 * m + 1 ≤ padicValInt q W.Δ at hmΔ; omega, hc4_dvd⟩
   · obtain ⟨m, hmΔ, hmc4, _⟩ := wa hcond hW q hqp
     have hm1 : 1 ≤ m := by
       have hqΔ : (q : ℤ) ∣ W.Δ := by
         rw [hWΔ]; exact dvd_mul_of_dvd_right hqD _
       have hpos : 1 ≤ padicValInt q W.Δ := by
         rw [padicValInt]
         exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr hWΔ_ne) (Int.natCast_dvd.mp hqΔ)
       change padicValInt q W.Δ = 12 * m at hmΔ
       omega
     exact ⟨m, hm1, by change padicValInt q W.Δ = 12 * m at hmΔ; omega, hmc4⟩
 obtain ⟨m, hm1, hmΔ, hmc4⟩ := hm_exists
 have hq4_c4 : (q : ℤ) ^ 4 ∣ W.c₄ := dvd_trans (pow_dvd_pow (q : ℤ) (by omega)) hmc4
 have hq_cop16 : IsCoprime ((q : ℤ) ^ 4) (16 : ℤ) := by
   have hcop2 : Nat.Coprime q 2 := (hq.coprime_iff_not_dvd).mpr (fun hd =>
     hq2 (by rcases (Nat.prime_two.eq_one_or_self_of_dvd q hd) with h1 | h2; exact absurd h1 hq.ne_one; exact h2))
   have h1 : Nat.Coprime (q ^ 4) 16 := by simpa using hcop2.pow 4 4
   exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd, Int.natAbs_pow] using h1)
 have hq4_A23B : (q : ℤ) ^ 4 ∣ (A ^ 2 - 3 * B) :=
   hq_cop16.dvd_of_dvd_mul_left (by rwa [← hWc4])
 have hq12_BD : (q : ℤ) ^ 12 ∣ B ^ 2 * (A ^ 2 - 4 * B) := by
   have hd1 : (q : ℤ) ^ 12 ∣ W.Δ := dvd_trans (pow_dvd_pow (q : ℤ) (by omega)) (padicValInt_dvd W.Δ)
   have hcop16_12 : IsCoprime ((q : ℤ) ^ 12) (16 : ℤ) := by
     have hcop2 : Nat.Coprime q 2 := (hq.coprime_iff_not_dvd).mpr (fun hd =>
       hq2 (by rcases (Nat.prime_two.eq_one_or_self_of_dvd q hd) with h1 | h2; exact absurd h1 hq.ne_one; exact h2))
     exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd, Int.natAbs_pow] using hcop2.pow 12 4)
   rw [hWΔ, mul_assoc] at hd1
   exact hcop16_12.dvd_of_dvd_mul_left hd1
 by_cases hq2A : (q : ℤ) ^ 2 ∣ A
 · have hnot_q4B : ¬ ((q : ℤ) ^ 4 ∣ B) := fun h4 => hmin q hq ⟨hq2A, h4⟩
   have hq4_3B : (q : ℤ) ^ 4 ∣ 3 * B := by
     have hq4A2 : (q : ℤ) ^ 4 ∣ A ^ 2 := by
       obtain ⟨a₁, rfl⟩ := hq2A; exact ⟨a₁ ^ 2, by ring⟩
     have : 3 * B = A ^ 2 - (A ^ 2 - 3 * B) := by ring
     rw [this]; exact dvd_sub hq4A2 hq4_A23B
   by_cases hq3 : q = 3
   · subst hq3
     obtain ⟨B₁, rfl⟩ : (27 : ℤ) ∣ B := by
       obtain ⟨k, hk⟩ := hq4_3B; norm_num at hk; exact ⟨k, by linarith⟩
     have h3_ndvd_B1 : ¬ ((3 : ℤ) ∣ B₁) := fun ⟨k, hk⟩ => hnot_q4B ⟨k, by rw [hk]; ring⟩
     obtain ⟨A₁, rfl⟩ := hq2A
     have h3_dvd : (3 : ℤ) ∣ B₁ ^ 2 * (3 * A₁ ^ 2 - 4 * B₁) := by
       obtain ⟨k, hk⟩ := hq12_BD
       norm_num at hk
       refine ⟨9 * k, ?_⟩; linarith
     rcases hq_prime.dvd_or_dvd h3_dvd with h1 | h2
     · exact h3_ndvd_B1 (hq_prime.dvd_of_dvd_pow h1)
     · have : (3 : ℤ) ∣ 4 * B₁ := by
         have hsub : 4 * B₁ = 3 * A₁ ^ 2 - (3 * A₁ ^ 2 - 4 * B₁) := by ring
         rw [hsub]; exact dvd_sub ⟨A₁ ^ 2, by ring⟩ h2
       rcases hq_prime.dvd_or_dvd this with h4 | hB1
       · omega
       · exact h3_ndvd_B1 hB1
   · have hcop3 : IsCoprime ((q : ℤ) ^ 4) (3 : ℤ) := by
       have h3 : Nat.Coprime q 3 := hq.coprime_iff_not_dvd.mpr (fun hd =>
         hq3 (by rcases (by decide : Nat.Prime 3).eq_one_or_self_of_dvd q hd with h1 | h3'; exact absurd h1 hq.ne_one; exact h3'))
       exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd, Int.natAbs_pow] using h3.pow_left 4)
     exact hnot_q4B (hcop3.dvd_of_dvd_mul_left hq4_3B)
 · obtain ⟨A₁, rfl⟩ := hqA
   have hq_ndvd_A1 : ¬ ((q : ℤ) ∣ A₁) := fun ⟨k, hk⟩ => hq2A ⟨k, by rw [hk]; ring⟩
   have hq2_3B : (q : ℤ) ^ 2 ∣ 3 * B := by
     have hq2_diff : (q : ℤ) ^ 2 ∣ ((q : ℤ) * A₁) ^ 2 - 3 * B :=
       dvd_trans (pow_dvd_pow (q : ℤ) (by norm_num : 2 ≤ 4)) hq4_A23B
     have : 3 * B = ((q : ℤ) * A₁) ^ 2 - (((q : ℤ) * A₁) ^ 2 - 3 * B) := by ring
     rw [this]; exact dvd_sub ⟨A₁ ^ 2, by ring⟩ hq2_diff
   by_cases hq3 : q = 3
   · subst hq3
     obtain ⟨B₁, rfl⟩ := hqB
     have h3_ndvd_B1 : ¬ ((3 : ℤ) ∣ B₁) := by
       intro hB1
       have h3_A12 : (3 : ℤ) ∣ A₁ ^ 2 := by
         obtain ⟨k, hk⟩ := hq4_A23B
         norm_num at hk
         have : A₁ ^ 2 = B₁ + 9 * k := by linarith
         rw [this]; exact dvd_add hB1 ⟨3 * k, by ring⟩
       exact hq_ndvd_A1 (hq_prime.dvd_of_dvd_pow h3_A12)
     have h3_dvd : (3 : ℤ) ∣ B₁ ^ 2 * (3 * A₁ ^ 2 - 4 * B₁) := by
       obtain ⟨k, hk⟩ := hq12_BD
       norm_num at hk
       refine ⟨3 ^ 8 * k, ?_⟩; linarith
     rcases hq_prime.dvd_or_dvd h3_dvd with h1 | h2
     · exact h3_ndvd_B1 (hq_prime.dvd_of_dvd_pow h1)
     · have : (3 : ℤ) ∣ 4 * B₁ := by
         have : 4 * B₁ = 3 * A₁ ^ 2 - (3 * A₁ ^ 2 - 4 * B₁) := by ring
         rw [this]; exact dvd_sub ⟨A₁ ^ 2, by ring⟩ h2
       rcases hq_prime.dvd_or_dvd this with h4 | hB1
       · omega
       · exact h3_ndvd_B1 hB1
   · have hcop3 : IsCoprime ((q : ℤ) ^ 2) (3 : ℤ) := by
       have h3 : Nat.Coprime q 3 := hq.coprime_iff_not_dvd.mpr (fun hd =>
         hq3 (by rcases (by decide : Nat.Prime 3).eq_one_or_self_of_dvd q hd with h1 | h3'; exact absurd h1 hq.ne_one; exact h3'))
       exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd, Int.natAbs_pow] using h3.pow_left 2)
     obtain ⟨B₁, rfl⟩ : (q : ℤ) ^ 2 ∣ B := hcop3.dvd_of_dvd_mul_left hq2_3B
     have hq2_diff : (q : ℤ) ^ 2 ∣ (A₁ ^ 2 - 3 * B₁) := by
       obtain ⟨k, hk⟩ := hq4_A23B
       refine ⟨k, ?_⟩
       have hmul : (q : ℤ) ^ 2 * (A₁ ^ 2 - 3 * B₁) = (q : ℤ) ^ 2 * ((q : ℤ) ^ 2 * k) := by
         linear_combination hk
       exact mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hq.ne_zero)) hmul
     have hq_ndvd_B1 : ¬ ((q : ℤ) ∣ B₁) := by
       intro hB1
       have hq_A12 : (q : ℤ) ∣ A₁ ^ 2 := by
         have : A₁ ^ 2 = (A₁ ^ 2 - 3 * B₁) + 3 * B₁ := by ring
         rw [this]
         exact dvd_add (dvd_trans (dvd_pow_self (q : ℤ) (by norm_num)) hq2_diff) (dvd_mul_of_dvd_right hB1 3)
       exact hq_ndvd_A1 (hq_prime.dvd_of_dvd_pow hq_A12)
     have hq_dvd : (q : ℤ) ∣ B₁ ^ 2 * (A₁ ^ 2 - 4 * B₁) := by
       obtain ⟨k, hk⟩ := hq12_BD
       refine ⟨(q : ℤ) ^ 5 * k, ?_⟩
       have hmul : (q : ℤ) ^ 6 * (B₁ ^ 2 * (A₁ ^ 2 - 4 * B₁)) = (q : ℤ) ^ 6 * ((q : ℤ) * ((q : ℤ) ^ 5 * k)) := by
         linear_combination hk
       exact mul_left_cancel₀ (pow_ne_zero 6 (Nat.cast_ne_zero.mpr hq.ne_zero)) hmul
     rcases hq_prime.dvd_or_dvd hq_dvd with h1 | h2
     · exact hq_ndvd_B1 (hq_prime.dvd_of_dvd_pow h1)
     · have hq_B1 : (q : ℤ) ∣ B₁ := by
         have : B₁ = (A₁ ^ 2 - 3 * B₁) - (A₁ ^ 2 - 4 * B₁) := by ring
         rw [this]
         exact dvd_sub (dvd_trans (dvd_pow_self (q : ℤ) (by norm_num)) hq2_diff) h2
       exact hq_ndvd_B1 hq_B1
lemma ww {A B : ℤ} (hmin2 : ¬ ((4 : ℤ) ∣ A ∧ (16 : ℤ) ∣ B))
   (h16 : (16 : ℤ) ∣ (A ^ 2 - 3 * B)) (hΔ : 16 * B ^ 2 * (A ^ 2 - 4 * B) ≠ 0) :
   padicValInt 2 (16 * B ^ 2 * (A ^ 2 - 4 * B)) ≤ 10 := by
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 by_contra hgt
 have h11 : 11 ≤ padicValInt 2 (16 * B ^ 2 * (A ^ 2 - 4 * B)) :=
   Nat.succ_le_of_lt (lt_of_not_ge hgt)
 have h2_11 : (2 : ℤ) ^ 11 ∣ 16 * B ^ 2 * (A ^ 2 - 4 * B) :=
   dvd_trans (pow_dvd_pow (2 : ℤ) h11) (padicValInt_dvd _)
 have h2_7 : (128 : ℤ) ∣ B ^ 2 * (A ^ 2 - 4 * B) := by
   obtain ⟨k, hk⟩ := h2_11; exact ⟨k, by linarith⟩
 by_cases hA2 : (2 : ℤ) ∣ A
 · by_cases hA4 : (4 : ℤ) ∣ A
   ·
     obtain ⟨a₁, rfl⟩ := hA4
     have h16_3B : (16 : ℤ) ∣ 3 * B := by
       obtain ⟨k, hk⟩ := h16; exact ⟨a₁ ^ 2 - k, by linarith⟩
     have h16_B : (16 : ℤ) ∣ B := by obtain ⟨k, hk⟩ := h16_3B; omega
     exact hmin2 ⟨⟨a₁, rfl⟩, h16_B⟩
   ·
     obtain ⟨A₁, rfl⟩ := hA2
     have hA1_odd : ¬ (2 : ℤ) ∣ A₁ := fun ⟨k, hk⟩ => hA4 ⟨k, by rw [hk]; ring⟩
     have h4_3B : (4 : ℤ) ∣ 3 * B := by obtain ⟨k, hk⟩ := h16; exact ⟨A₁ ^ 2 - 4 * k, by linarith⟩
     obtain ⟨B₁, rfl⟩ : (4 : ℤ) ∣ B := by obtain ⟨k, hk⟩ := h4_3B; omega
     have hB1_odd : ¬ (2 : ℤ) ∣ B₁ := by
       intro ⟨k, hk⟩
       rw [hk] at h16
       obtain ⟨m, hm⟩ := h16
       have : A₁ ^ 2 = 6 * k + 4 * m := by linarith
       have : (2 : ℤ) ∣ A₁ ^ 2 := ⟨3 * k + 2 * m, by linarith⟩
       exact hA1_odd ((Int.prime_two.dvd_or_dvd (by simpa [sq] using this)).elim id id)
     have h2_odd : (2 : ℤ) ∣ B₁ ^ 2 * (A₁ ^ 2 - 4 * B₁) := by
       obtain ⟨k, hk⟩ := h2_7; exact ⟨k, by linarith⟩
     rcases Int.prime_two.dvd_or_dvd h2_odd with h1 | h2
     · exact hB1_odd ((Int.prime_two.dvd_or_dvd (by simpa [sq] using h1)).elim id id)
     · have : (2 : ℤ) ∣ A₁ ^ 2 := by
         obtain ⟨k, hk⟩ := h2; exact ⟨k + 2 * B₁, by linarith⟩
       exact hA1_odd ((Int.prime_two.dvd_or_dvd (by simpa [sq] using this)).elim id id)
 ·
   have hB_odd : ¬ (2 : ℤ) ∣ B := by
     intro ⟨b₁, hb₁⟩; rw [hb₁] at h16; obtain ⟨k, hk⟩ := h16
     have : (2 : ℤ) ∣ A ^ 2 := ⟨3 * b₁ + 8 * k, by linarith⟩
     exact hA2 ((Int.prime_two.dvd_or_dvd (by simpa [sq] using this)).elim id id)
   have h2_odd : (2 : ℤ) ∣ B ^ 2 * (A ^ 2 - 4 * B) := dvd_trans (by norm_num : (2 : ℤ) ∣ 128) h2_7
   rcases Int.prime_two.dvd_or_dvd h2_odd with h1 | h2
   · exact hB_odd ((Int.prime_two.dvd_or_dvd (by simpa [sq] using h1)).elim id id)
   · have : (2 : ℤ) ∣ A ^ 2 := by obtain ⟨k, hk⟩ := h2; exact ⟨k + 2 * B, by linarith⟩
     exact hA2 ((Int.prime_two.dvd_or_dvd (by simpa [sq] using this)).elim id id)
lemma W0 {t : ℤ} {e : ℕ} (he : 6 ≤ e)
   (h : t ^ 2 - 1 = (2 : ℤ) ^ e ∨ t ^ 2 - 1 = -((2 : ℤ) ^ e)) : False := by
 have hfac : (t - 1) * (t + 1) = (2 : ℤ) ^ e ∨ (t - 1) * (t + 1) = -((2 : ℤ) ^ e) := by
   rcases h with h1 | h2
   · left; linarith
   · right; linarith
 have habs : (t - 1).natAbs * (t + 1).natAbs = 2 ^ e := by
   rcases hfac with h1 | h2
   · have := congr_arg Int.natAbs h1; simpa [Int.natAbs_mul, Int.natAbs_pow] using this
   · have := congr_arg Int.natAbs h2; simpa [Int.natAbs_mul, Int.natAbs_pow] using this
 obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨(t + 1).natAbs, habs.symm⟩
 obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨(t - 1).natAbs, by rw [mul_comm]; exact habs.symm⟩
 have hsum_or_diff : (t + 1).natAbs - (t - 1).natAbs = 2 ∨ (t - 1).natAbs - (t + 1).natAbs = 2 ∨
     (t + 1).natAbs + (t - 1).natAbs = 2 := by omega
 have h2ge : 64 ≤ 2 ^ e := by
   calc 64 = 2 ^ 6 := by norm_num
     _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
 have hle_a_or_b : a ≤ 1 ∨ b ≤ 1 := by
   by_contra hboth
   push Not at hboth
   have ha4 : 4 ∣ (t - 1).natAbs := by rw [ha]; exact pow_dvd_pow 2 hboth.1
   have hb4 : 4 ∣ (t + 1).natAbs := by rw [hb]; exact pow_dvd_pow 2 hboth.2
   omega
 rcases hle_a_or_b with ha1 | hb1
 · have h1 : (t - 1).natAbs ≤ 2 := by rw [ha]; exact Nat.pow_le_pow_right (by norm_num) ha1
   have h2 : (t + 1).natAbs ≤ 4 := by omega
   have hmul : (t - 1).natAbs * (t + 1).natAbs ≤ 2 * 4 := Nat.mul_le_mul h1 h2
   omega
 · have h1 : (t + 1).natAbs ≤ 2 := by rw [hb]; exact Nat.pow_le_pow_right (by norm_num) hb1
   have h2 : (t - 1).natAbs ≤ 4 := by omega
   have hmul : (t - 1).natAbs * (t + 1).natAbs ≤ 4 * 2 := Nat.mul_le_mul h2 h1
   omega
lemma wp {n : ℤ} (hn : n ≠ 0) {p : ℕ} (hp : p.Prime)
   (hdiv : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ n → q = 2 ∨ q = p) :
   ∃ a b : ℕ, n.natAbs = 2 ^ a * p ^ b := by
 suffices ∀ m : ℕ, 0 < m → (∀ q : ℕ, q.Prime → q ∣ m → q = 2 ∨ q = p) →
     ∃ a b : ℕ, m = 2 ^ a * p ^ b by
   exact this n.natAbs (Int.natAbs_pos.mpr hn) (fun q hq hd => hdiv q hq (Int.natCast_dvd.mpr hd))
 intro m
 induction m using Nat.strong_induction_on with
 | h m ih =>
   intro hm hq
   by_cases hm1 : m = 1
   · exact ⟨0, 0, by simp [hm1]⟩
   obtain ⟨q, hqp, hqm⟩ := Nat.exists_prime_and_dvd hm1
   obtain ⟨m', rfl⟩ := hqm
   have hm'_pos : 0 < m' := by
     by_contra h0; have : m' = 0 := by omega
     rw [this, mul_zero] at hm; omega
   have hm'_lt : m' < q * m' := lt_mul_of_one_lt_left hm'_pos hqp.one_lt
   obtain ⟨a, b, hab⟩ := ih m' hm'_lt hm'_pos (fun r hr hr' => hq r hr (dvd_mul_of_dvd_right hr' q))
   rcases hq q hqp (dvd_mul_right q m') with rfl | rfl
   · exact ⟨a + 1, b, by rw [hab]; ring⟩
   · exact ⟨a, b + 1, by rw [hab]; ring⟩
lemma wc {u v : ℤ} {p k : ℕ} (hp : p.Prime)
   (hcop : IsCoprime u v) (hprod : (u * v).natAbs = p ^ k) :
   u.natAbs = 1 ∨ v.natAbs = 1 := by
 have hnat : u.natAbs * v.natAbs = p ^ k := by rwa [Int.natAbs_mul] at hprod
 obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).mp ⟨v.natAbs, hnat.symm⟩
 obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hp).mp ⟨u.natAbs, by rw [mul_comm]; exact hnat.symm⟩
 by_cases ha0 : a = 0
 · left; rw [ha, ha0, pow_zero]
 by_cases hb0 : b = 0
 · right; rw [hb, hb0, pow_zero]
 exfalso
 have hpu : (p : ℤ) ∣ u := Int.natCast_dvd.mpr (by rw [ha]; exact dvd_pow_self p ha0)
 have hpv : (p : ℤ) ∣ v := Int.natCast_dvd.mpr (by rw [hb]; exact dvd_pow_self p hb0)
 obtain ⟨r, s, hrs⟩ := hcop
 have hp1 : (p : ℤ) ∣ 1 := by rw [← hrs]; exact dvd_add (dvd_mul_of_dvd_right hpu r) (dvd_mul_of_dvd_right hpv s)
 exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_one hp1)
theorem w0H {E : WeierstrassCurve ℚ} [E.IsElliptic]
   (hcond : w7 E 2) {Q : E.toAffine.Point} (hQ : Q ≠ 0) (h2Q : 2 • Q = 0) : False := by
 obtain ⟨A, B, C, hmin, hW⟩ := tate_l2 hQ h2Q
 have hmin' : ∀ q : ℕ, q.Prime → ¬ ((q : ℤ) ^ 2 ∣ A ∧ (q : ℤ) ^ 4 ∣ B) := fun q hq h => hmin ⟨q, hq, h⟩
 let W : WeierstrassCurve ℤ := { a₁ := 0, a₂ := A, a₃ := 0, a₄ := B, a₆ := 0 }
 have hWΔ : W.Δ = 16 * B ^ 2 * (A ^ 2 - 4 * B) := by
   simp [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
     WeierstrassCurve.b₈]; ring
 have hWc4 : W.c₄ = 16 * (A ^ 2 - 3 * B) := by
   simp [W, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
 have hWΔ_ne : W.Δ ≠ 0 := by
   intro h0
   have hCE : (C • E).Δ ≠ 0 := (C • E).coe_Δ' ▸ (C • E).Δ'.ne_zero
   have h1 : (W.Δ : ℚ) = (C • E).Δ := by rw [← hW, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]; rfl
   rw [h0, Int.cast_zero] at h1; exact hCE h1.symm
 have hB_ne : B ≠ 0 := fun h0 => hWΔ_ne (by rw [hWΔ, h0]; ring)
 have hD_ne : A ^ 2 - 4 * B ≠ 0 := fun h0 => hWΔ_ne (by rw [hWΔ, h0]; ring)
 have hno_odd : ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ((q : ℤ) ∣ W.Δ) := by
   intro q hq hq2 hqΔ
   have : Fact q.Prime := ⟨hq⟩
   obtain ⟨m, hmΔ, hmc4, _⟩ := wa hcond hW q hq2
   have hm1 : 1 ≤ m := by
     have hpos : 1 ≤ padicValInt q W.Δ := by
       rw [padicValInt]
       exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr hWΔ_ne) (Int.natCast_dvd.mp hqΔ)
     change padicValInt q W.Δ = 12 * m at hmΔ; omega
   have hq_c4 : (q : ℤ) ∣ W.c₄ := dvd_trans (dvd_pow_self (q : ℤ) (by omega : 4 * m ≠ 0)) hmc4
   have hq_prime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
   have hq_cop16 : IsCoprime (q : ℤ) 16 := by
     have hcop2 : Nat.Coprime q 2 := hq.coprime_iff_not_dvd.mpr (fun hd =>
       hq2 (by rcases Nat.prime_two.eq_one_or_self_of_dvd q hd with h1 | h2; exact absurd h1 hq.ne_one; exact h2))
     exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hcop2.pow_right 4)
   have hq_A23B : (q : ℤ) ∣ (A ^ 2 - 3 * B) := hq_cop16.dvd_of_dvd_mul_left (by rwa [← hWc4])
   have hq_BD : (q : ℤ) ∣ B ^ 2 * (A ^ 2 - 4 * B) :=
     hq_cop16.dvd_of_dvd_mul_left (by rwa [← mul_assoc, ← hWΔ])
   rcases hq_prime.dvd_or_dvd hq_BD with hqB2 | hqD
   · have hqB : (q : ℤ) ∣ B := hq_prime.dvd_of_dvd_pow hqB2
     have hqD : (q : ℤ) ∣ (A ^ 2 - 4 * B) := by
       have : A ^ 2 - 4 * B = (A ^ 2 - 3 * B) - B := by ring
       rw [this]; exact dvd_sub hq_A23B hqB
     exact wl hcond hmin' hW hq hq2 hqB hqD
   · have hqB : (q : ℤ) ∣ B := by
       have : B = (A ^ 2 - 3 * B) - (A ^ 2 - 4 * B) := by ring
       rw [this]; exact dvd_sub hq_A23B hqD
     exact wl hcond hmin' hW hq hq2 hqB hqD
 obtain ⟨a, _, ha_eq⟩ := wp hB_ne Nat.prime_two (fun q hq hqB => by
   by_cases hq2 : q = 2
   · exact Or.inl hq2
   · exfalso; exact hno_odd q hq hq2 (by rw [hWΔ]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hqB (by norm_num)) 16) _))
 obtain ⟨b, _, hb_eq⟩ := wp hD_ne Nat.prime_two (fun q hq hqD => by
   by_cases hq2 : q = 2
   · exact Or.inl hq2
   · exfalso; exact hno_odd q hq hq2 (by rw [hWΔ]; exact dvd_mul_of_dvd_right hqD _))
 have hB_pow : ∃ eB : ℕ, B.natAbs = 2 ^ eB := ⟨_, by rw [ha_eq, ← pow_add]⟩
 have hD_pow : ∃ eD : ℕ, (A ^ 2 - 4 * B).natAbs = 2 ^ eD := ⟨_, by rw [hb_eq, ← pow_add]⟩
 obtain ⟨eB, heB⟩ := hB_pow
 obtain ⟨eD, heD⟩ := hD_pow
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 obtain ⟨m, hmΔ, hc4_ne, hmc4⟩ := ws hcond hW
 change 12 * m + 1 ≤ padicValInt 2 W.Δ at hmΔ
 change padicValInt 2 W.c₄ = 4 * m at hmc4
 have hm1 : 1 ≤ m := by
   have h4 : 4 ≤ padicValInt 2 W.c₄ := by
     rw [padicValInt]
     have hd16 : 2 ^ 4 ∣ W.c₄.natAbs := by
       have : (16 : ℤ) ∣ W.c₄ := by rw [hWc4]; exact dvd_mul_right 16 _
       simpa using Int.natAbs_dvd_natAbs.mpr this
     exact (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hc4_ne)).mp hd16
   omega
 by_cases hm2 : 2 ≤ m
 ·
   have h2_8 : (2 : ℤ) ^ 8 ∣ W.c₄ := by
     have : (2 : ℤ) ^ (4 * m) ∣ W.c₄ := by rw [← hmc4]; exact padicValInt_dvd W.c₄
     exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) this
   have h16 : (16 : ℤ) ∣ (A ^ 2 - 3 * B) := by
     rw [hWc4] at h2_8; obtain ⟨k, hk⟩ := h2_8; exact ⟨k, by linarith⟩
   have hle10 := ww (hmin' 2 Nat.prime_two) h16 (by rwa [← hWΔ])
   rw [← hWΔ] at hle10; omega
 ·
   have hm_eq1 : m = 1 := by omega
   have hval_Δ : padicValInt 2 W.Δ = 4 + 2 * eB + eD := by
     have hnat : W.Δ.natAbs = 2 ^ (4 + 2 * eB + eD) := by
       rw [hWΔ, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, heB, heD]
       norm_num; ring
     rw [padicValInt, hnat, padicValNat.prime_pow]
   have hodd_c4 : ¬ (2 : ℤ) ∣ (A ^ 2 - 3 * B) := by
     intro h2
     have h32 : (2 : ℤ) ^ 5 ∣ W.c₄ := by rw [hWc4]; obtain ⟨k, hk⟩ := h2; exact ⟨k, by linarith⟩
     have h5 : 5 ≤ padicValInt 2 W.c₄ := by
       rw [padicValInt]
       exact (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hc4_ne)).mp (by simpa using Int.natAbs_dvd_natAbs.mpr h32)
     omega
   by_cases hB_even : 1 ≤ eB
   ·
     have h2B : (2 : ℤ) ∣ B := Int.natCast_dvd.mpr (by rw [heB]; exact dvd_pow_self 2 (by omega))
     have hA_odd : ¬ (2 : ℤ) ∣ A := by
       intro hA2; apply hodd_c4
       exact dvd_sub (dvd_pow hA2 (by norm_num)) (dvd_mul_of_dvd_right h2B 3)
     have heD0 : eD = 0 := by
       by_contra hpos
       have h2D : (2 : ℤ) ∣ (A ^ 2 - 4 * B) := Int.natCast_dvd.mpr (by rw [heD]; exact dvd_pow_self 2 hpos)
       have h2A2 : (2 : ℤ) ∣ A ^ 2 := by obtain ⟨k, hk⟩ := h2D; exact ⟨k + 2 * B, by linarith⟩
       exact hA_odd ((Int.prime_two.dvd_or_dvd (by simpa [sq] using h2A2)).elim id id)
     have heB5 : 5 ≤ eB := by omega
     have hD_pm1 : A ^ 2 - 4 * B = 1 ∨ A ^ 2 - 4 * B = -1 := by
       rw [heD0, pow_zero] at heD; omega
     have hB_pm : B = (2 : ℤ) ^ eB ∨ B = -((2 : ℤ) ^ eB) := by
       have h1 := Int.natAbs_eq B; rw [heB] at h1; push_cast at h1; omega
     have hD_pos1 : A ^ 2 - 4 * B = 1 := by
       rcases hD_pm1 with h1 | hm1
       · exact h1
       · exfalso
         have h4B : (4 : ℤ) ∣ 4 * B := dvd_mul_right 4 B
         have hA2_mod4 : A ^ 2 % 4 = 1 := by
           have : A % 2 = 1 := by omega
           obtain ⟨k, rfl⟩ : ∃ k, A = 2 * k + 1 := ⟨A / 2, by omega⟩
           ring_nf; omega
         omega
     apply W0 (t := A) (e := eB + 2) (by omega)
     rcases hB_pm with hBp | hBn
     · left; rw [← hD_pos1, hBp, pow_add]; ring
     · right; rw [← hD_pos1, hBn, pow_add]; ring
   ·
     have heB0 : eB = 0 := by omega
     have heD9 : 9 ≤ eD := by omega
     have hB_pm1 : B = 1 ∨ B = -1 := by rw [heB0, pow_zero] at heB; omega
     have h2D : (4 : ℤ) ∣ (A ^ 2 - 4 * B) :=
       Int.natCast_dvd.mpr (by rw [heD]; exact pow_dvd_pow 2 (by omega : 2 ≤ eD))
     have h2A : (2 : ℤ) ∣ A := by
       have h2A2 : (2 : ℤ) ∣ A ^ 2 := by obtain ⟨k, hk⟩ := h2D; exact ⟨2 * k + 2 * B, by linarith⟩
       exact (Int.prime_two.dvd_or_dvd (by simpa [sq] using h2A2)).elim id id
     obtain ⟨A₁, rfl⟩ := h2A
     have hD_pm : (2 * A₁) ^ 2 - 4 * B = (2 : ℤ) ^ eD ∨ (2 * A₁) ^ 2 - 4 * B = -((2 : ℤ) ^ eD) := by
       have h1 := Int.natAbs_eq ((2 * A₁) ^ 2 - 4 * B); rw [heD] at h1; push_cast at h1; omega
     have hB1 : B = 1 := by
       rcases hB_pm1 with h1 | hm1
       · exact h1
       · exfalso
         have h4_div : (4 : ℤ) ∣ A₁ ^ 2 + 1 := by
           have h16D : (16 : ℤ) ∣ (2 * A₁) ^ 2 - 4 * B :=
             Int.natCast_dvd.mpr (by rw [heD]; exact pow_dvd_pow 2 (by omega : 4 ≤ eD))
           rw [hm1] at h16D; obtain ⟨k, hk⟩ := h16D; exact ⟨k, by linarith⟩
         have hA1sq : A₁ ^ 2 % 4 = 0 ∨ A₁ ^ 2 % 4 = 1 := by
           have : A₁ % 2 = 0 ∨ A₁ % 2 = 1 := by omega
           rcases this with h | h
           · obtain ⟨k, rfl⟩ : ∃ k, A₁ = 2 * k := ⟨A₁ / 2, by omega⟩; left; ring_nf; omega
           · obtain ⟨k, rfl⟩ : ∃ k, A₁ = 2 * k + 1 := ⟨A₁ / 2, by omega⟩; right; ring_nf; omega
         omega
     apply W0 (t := A₁) (e := eD - 2) (by omega)
     have hpow : (2 : ℤ) ^ eD = 4 * (2 : ℤ) ^ (eD - 2) := by
       rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (eD - 2) = eD by omega]
     rcases hD_pm with hp' | hn'
     · left; rw [hB1, hpow] at hp'; linarith
     · right; rw [hB1, hpow] at hn'; linarith
private lemma w00 {A₁ B : ℤ} {p a b kB kD : ℕ}
   (hp : p.Prime) (hp2 : p ≠ 2)
   (h17a1 : Finite (w0 (-15) (-16) 0).toAffine.Point)
   (hnot15 : ∀ k : ℕ, p ^ k ≠ 15)
   (hD_ne : (2 * A₁) ^ 2 - 4 * B ≠ 0)
   (hB_fac : B.natAbs = 2 ^ a * p ^ kB)
   (hD_fac : ((2 * A₁) ^ 2 - 4 * B).natAbs = 2 ^ b * p ^ kD)
   (hk_disj : kB = 0 ∨ kD = 0)
   (hk_pos : 1 ≤ kB ∨ 1 ≤ kD)
   (h2ab : 2 * a + b = 8)
   (hodd_c4 : ¬ (2 : ℤ) ∣ ((2 * A₁) ^ 2 - 3 * B))
   (hc6_mod4 : (-32 * (2 * A₁) * (2 * (2 * A₁) ^ 2 - 9 * B) / 64) % 4 = 3) :
   Finite (w0 (2 * A₁) B 0).toAffine.Point := by
 have hB_odd : ¬ (2 : ℤ) ∣ B := by
   intro hB2; apply hodd_c4
   exact dvd_sub (dvd_pow ⟨A₁, rfl⟩ (by norm_num)) (dvd_mul_of_dvd_right hB2 3)
 have ha0 : a = 0 := by
   by_contra hpos
   exact hB_odd (Int.natCast_dvd.mpr (by rw [hB_fac]; exact dvd_mul_of_dvd_left (dvd_pow_self 2 hpos) _))
 have hb8 : b = 8 := by omega
 have h64_diff : (64 : ℤ) ∣ (A₁ ^ 2 - B) := by
   have h256 : (256 : ℤ) ∣ ((2 * A₁) ^ 2 - 4 * B) :=
     Int.natCast_dvd.mpr (by rw [hD_fac, hb8]; exact dvd_mul_of_dvd_left (by norm_num) _)
   obtain ⟨k, hk⟩ := h256; exact ⟨k, by linarith⟩
 have hA1_odd : ¬ (2 : ℤ) ∣ A₁ := by
   intro ⟨k, hk⟩; rw [hk] at h64_diff; obtain ⟨m, hm⟩ := h64_diff
   exact hB_odd ⟨2 * k ^ 2 - 32 * m, by linarith⟩
 have hA1sq_mod8 : A₁ ^ 2 % 8 = 1 := by
   set q := A₁ / 4
   have h : A₁ = 4 * q + 1 ∨ A₁ = 4 * q + 3 := by omega
   rcases h with h | h <;> (rw [h]; ring_nf; omega)
 have hB_mod8 : B % 8 = 1 := by obtain ⟨k, hk⟩ := h64_diff; omega
 have hA1_mod4 : A₁ % 4 = 3 := by
   have hc6_eq : -32 * (2 * A₁) * (2 * (2 * A₁) ^ 2 - 9 * B) / 64 = -A₁ * (8 * A₁ ^ 2 - 9 * B) := by
     have : -32 * (2 * A₁) * (2 * (2 * A₁) ^ 2 - 9 * B) = 64 * (-A₁ * (8 * A₁ ^ 2 - 9 * B)) := by ring
     rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
   rw [hc6_eq] at hc6_mod4
   obtain ⟨kB', hB'⟩ : ∃ kB', B = 4 * kB' + 1 := ⟨B / 4, by omega⟩
   rw [hB'] at hc6_mod4
   have : (-A₁ * (8 * A₁ ^ 2 - 9 * (4 * kB' + 1))) % 4 = A₁ % 4 := by
     have : -A₁ * (8 * A₁ ^ 2 - 9 * (4 * kB' + 1)) = A₁ + 4 * (-2 * A₁ ^ 3 + 9 * A₁ * kB' + 2 * A₁) := by ring
     omega
   omega
 rcases hk_disj with hkB0 | hkD0
 · have hB1 : B = 1 := by
     rw [ha0, hkB0, pow_zero, pow_zero, mul_one] at hB_fac; omega
   have hA1_prod : (A₁ ^ 2 - 1).natAbs = 64 * p ^ kD := by
     rw [hB1, hb8] at hD_fac
     have h1 : (4 * (A₁ ^ 2 - 1)).natAbs = 256 * p ^ kD := by
       convert hD_fac using 2 <;> [ring; norm_num]
     rw [Int.natAbs_mul] at h1; norm_num at h1; omega
   obtain ⟨u, hu⟩ : (32 : ℤ) ∣ (A₁ + 1) := by
     have h32 : (32 : ℤ) ∣ (A₁ + 1) * ((A₁ - 1) / 2) := by
       obtain ⟨k, hk⟩ := h64_diff; rw [hB1] at hk
       have h2 : (A₁ - 1) = 2 * ((A₁ - 1) / 2) := by omega
       have hmul : (A₁ + 1) * (A₁ - 1) = 64 * k := by linarith
       rw [h2] at hmul; exact ⟨k, by linarith⟩
     have hodd : ¬ (2 : ℤ) ∣ ((A₁ - 1) / 2) := by omega
     have hcop : IsCoprime (32 : ℤ) ((A₁ - 1) / 2) := by
       have : Nat.Coprime 32 ((A₁ - 1) / 2).natAbs := by
         have h2 : Nat.Coprime 2 ((A₁ - 1) / 2).natAbs :=
           Nat.prime_two.coprime_iff_not_dvd.mpr (fun hd => hodd (Int.natCast_dvd.mpr hd))
         simpa using h2.pow_left 5
       exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using this)
     exact hcop.dvd_of_dvd_mul_right h32
   let v : ℤ := 16 * u - 1
   have hA1_eq : A₁ = 32 * u - 1 := by linarith
   have huv_prod : (u * v).natAbs = p ^ kD := by
     have h1 : (64 * (u * v)).natAbs = 64 * p ^ kD := by
       have : 64 * (u * v) = A₁ ^ 2 - 1 := by simp only [v, hA1_eq]; ring
       rw [this, hA1_prod]
     rw [Int.natAbs_mul] at h1; norm_num at h1; omega
   have hcop_uv : IsCoprime u v := ⟨16, -1, by simp only [v]; ring⟩
   have hA_m66 : A₁ = -33 := by
     rcases wc hp hcop_uv huv_prod with hu1 | hv1
     · rcases Int.natAbs_eq u with h | h <;> rw [hu1] at h
       · exfalso; have : p ^ kD = 15 := by rw [← huv_prod]; simp [v, h]
         exact hnot15 kD this
       · omega
     · exfalso
       have hu0 : u = 0 := by simp only [v] at hv1; omega
       have : A₁ ^ 2 - 1 = 0 := by rw [hA1_eq, hu0]; ring
       rw [hB1] at hD_ne; exact hD_ne (by linear_combination 4 * this)
   rw [hA_m66, hB1]; norm_num
   let C1 : VariableChange ℚ := ⟨1, -16, 0, 0⟩
   have hiso1 : w0 (-15) (-16) 0 = C1 • (w0 33 272 0) := by
     ext <;> simp [C1, w0, WeierstrassCurve.baseChange, variableChange_a₁, variableChange_a₂,
       variableChange_a₃, variableChange_a₄, variableChange_a₆] <;> norm_num
   have hfin_33 : Finite (w0 33 272 0).toAffine.Point := by
     have : Finite (C1 • (w0 33 272 0)).toAffine.Point := by rwa [← hiso1]
     exact Finite.of_equiv _ (w6 C1 (w0 33 272 0)).symm.toEquiv
   let C2 : VariableChange ℚ := ⟨Units.mk0 2 (by norm_num), 0, 0, 0⟩
   have hiso2 : w0 33 272 0 = C2 • (w0 132 4352 0) := by
     ext <;> simp [C2, w0, WeierstrassCurve.baseChange, variableChange_a₁, variableChange_a₂,
       variableChange_a₃, variableChange_a₄, variableChange_a₆] <;> norm_num
   have hfin_132 : Finite (w0 132 4352 0).toAffine.Point := by
     have : Finite (C2 • (w0 132 4352 0)).toAffine.Point := by rwa [← hiso2]
     exact Finite.of_equiv _ (w6 C2 (w0 132 4352 0)).symm.toEquiv
   have h132_ell : (w0 (-2 * (-66)) ((-66) ^ 2 - 4 * 1) 0).IsElliptic := by
     rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, shortCurve_Δ]; norm_num
   exact wN h132_ell (by simpa using hfin_132)
 · have hkB1 : 1 ≤ kB := by omega
   have hD256 : A₁ ^ 2 - B = 64 ∨ A₁ ^ 2 - B = -64 := by
     rw [hb8, hkD0, pow_zero, mul_one] at hD_fac
     have h1 : (4 * (A₁ ^ 2 - B)).natAbs = 256 := by convert hD_fac using 2 <;> [ring; norm_num]
     rw [Int.natAbs_mul] at h1; norm_num at h1; omega
   rcases hD256 with hpos64 | hneg64
   · have hcop8 : IsCoprime (A₁ - 8) (A₁ + 8) := by
       have : Nat.Coprime (A₁ - 8).natAbs (A₁ + 8).natAbs := by
         have hgcd : Nat.gcd (A₁ - 8).natAbs (A₁ + 8).natAbs ∣ 16 := by
           have h1 : (Nat.gcd (A₁ - 8).natAbs (A₁ + 8).natAbs : ℤ) ∣ (A₁ - 8) :=
             Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
           have h2 : (Nat.gcd (A₁ - 8).natAbs (A₁ + 8).natAbs : ℤ) ∣ (A₁ + 8) :=
             Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
           have h16 : (Nat.gcd (A₁ - 8).natAbs (A₁ + 8).natAbs : ℤ) ∣ 16 := by
             have : (16 : ℤ) = (A₁ + 8) - (A₁ - 8) := by ring
             rw [this]; exact dvd_sub h2 h1
           exact Int.natCast_dvd_natCast.mp h16
         have hodd_g : ¬ 2 ∣ Nat.gcd (A₁ - 8).natAbs (A₁ + 8).natAbs := by
           intro h2
           have h2_a : (2 : ℤ) ∣ (A₁ - 8) := Int.natCast_dvd.mpr (dvd_trans h2 (Nat.gcd_dvd_left _ _))
           exact hA1_odd (by obtain ⟨k, hk⟩ := h2_a; exact ⟨k + 4, by linarith⟩)
         obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show _ ∣ 2 ^ 4 from hgcd)
         by_cases he0 : e = 0
         · rw [Nat.Coprime, he, he0, pow_zero]
         · exfalso; exact hodd_g (by rw [he]; exact dvd_pow_self 2 he0)
       exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using this)
     have hprod8 : ((A₁ - 8) * (A₁ + 8)).natAbs = p ^ kB := by
       have : (A₁ - 8) * (A₁ + 8) = B := by linarith
       rw [this, hB_fac, ha0, pow_zero, one_mul]
     have hA1_m9 : A₁ = -9 := by
       rcases wc hp hcop8 hprod8 with h1 | h2
       · exfalso
         have hA1_7 : A₁ = 7 := by omega
         have : p ^ kB = 15 := by rw [← hprod8, hA1_7]; norm_num
         exact hnot15 kB this
       · omega
     have hB17 : B = 17 := by rw [hA1_m9] at hpos64; linarith
     rw [hA1_m9, hB17]; norm_num
     let C1 : VariableChange ℚ := ⟨1, 1, 0, 0⟩
     have hiso : w0 (-15) (-16) 0 = C1 • (w0 (-18) 17 0) := by
       ext <;> simp [C1, w0, WeierstrassCurve.baseChange, variableChange_a₁, variableChange_a₂,
         variableChange_a₃, variableChange_a₄, variableChange_a₆] <;> norm_num
     have : Finite (C1 • (w0 (-18) 17 0)).toAffine.Point := by rwa [← hiso]
     exact Finite.of_equiv _ (w6 C1 (w0 (-18) 17 0)).symm.toEquiv
   · let A₀ : ℤ := -A₁
     have hA₀ : A₀ % 4 = 1 := by simp only [A₀]; omega
     have hB_pos : 0 < B := by nlinarith [sq_nonneg A₁]
     have hB_pk : B = (p : ℤ) ^ kB := by
       have h1 : (B.natAbs : ℤ) = B := Int.natAbs_of_nonneg hB_pos.le
       rw [← h1, hB_fac, ha0, pow_zero, one_mul]; push_cast; rfl
     have hA₀_pk : A₀ ^ 2 + 64 = (p : ℤ) ^ kB := by simp only [A₀]; linarith
     have hfin_SN : Finite (w0 A₀ (-16) 0).toAffine.Point :=
       wM hp hp2 hkB1 hA₀ hA₀_pk
     let C2 : VariableChange ℚ := ⟨Units.mk0 2 (by norm_num), 0, 0, 0⟩
     have hiso : w0 A₀ (-16) 0 =
         C2 • (w0 (-2 * (2 * A₁)) ((2 * A₁) ^ 2 - 4 * B) 0) := by
       ext <;> simp only [C2, w0, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
         WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
         WeierstrassCurve.map_a₆, variableChange_a₁, variableChange_a₂, variableChange_a₃,
         variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val, Units.val_mk0,
         eq_intCast, zero_mul, mul_zero, add_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0)]
       · norm_num
       · simp only [A₀]; push_cast; ring
       · norm_num
       · have h1 : ((A₁ ^ 2 - B : ℤ) : ℚ) = -64 := by exact_mod_cast hneg64
         push_cast at h1 ⊢; linear_combination -h1 / 4
       · norm_num
     have hfin_dual : Finite (w0 (-2 * (2 * A₁)) ((2 * A₁) ^ 2 - 4 * B) 0).toAffine.Point := by
       have : Finite (C2 • (w0 (-2 * (2 * A₁)) ((2 * A₁) ^ 2 - 4 * B) 0)).toAffine.Point := by
         rwa [← hiso]
       exact Finite.of_equiv _ (w6 C2 _).symm.toEquiv
     have hdual_ell : (w0 (-2 * (2 * A₁)) ((2 * A₁) ^ 2 - 4 * B) 0).IsElliptic := by
       rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, shortCurve_Δ]
       have hcalc : (16 * ((2 * A₁) ^ 2 - 4 * B) ^ 2 * (16 * B) : ℤ) ≠ 0 := by
         have : (2 * A₁) ^ 2 - 4 * B = -256 := by linarith
         rw [this]; nlinarith
       have hq : ((16 * ((2 * A₁) ^ 2 - 4 * B) ^ 2 * (16 * B) : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hcalc
       convert hq using 1; push_cast; ring
     exact wN hdual_ell hfin_dual
private lemma w0a {A B : ℤ} {p a b kB kD : ℕ}
   (hp : p.Prime) (hp2 : p ≠ 2)
   (h17a1 : Finite (w0 (-15) (-16) 0).toAffine.Point)
   (hnot15 : ∀ k : ℕ, p ^ k ≠ 15)
   (hB_ne : B ≠ 0)
   (hA_odd : ¬ (2 : ℤ) ∣ A)
   (hB_fac : B.natAbs = 2 ^ a * p ^ kB)
   (hD_fac : (A ^ 2 - 4 * B).natAbs = 2 ^ b * p ^ kD)
   (hk_disj : kB = 0 ∨ kD = 0)
   (hk_pos : 1 ≤ kB ∨ 1 ≤ kD)
   (h2ab : 2 * a + b = 8)
   (hodd_c4 : ¬ (2 : ℤ) ∣ (A ^ 2 - 3 * B))
   (hc6_mod4 : (-32 * A * (2 * A ^ 2 - 9 * B) / 64) % 4 = 3) :
   Finite (w0 A B 0).toAffine.Point := by
 have hB_even : (2 : ℤ) ∣ B := by
   by_contra hB_odd; apply hodd_c4
   obtain ⟨ka, rfl⟩ : ∃ ka, A = 2 * ka + 1 := ⟨A / 2, by omega⟩
   obtain ⟨kb, rfl⟩ : ∃ kb, B = 2 * kb + 1 := ⟨B / 2, by omega⟩
   exact ⟨2 * ka ^ 2 + 2 * ka - 3 * kb - 1, by ring⟩
 have hb0 : b = 0 := by
   by_contra hpos
   have h2D : (2 : ℤ) ∣ (A ^ 2 - 4 * B) :=
     Int.natCast_dvd.mpr (by rw [hD_fac]; exact dvd_mul_of_dvd_left (dvd_pow_self 2 hpos) _)
   have h2A2 : (2 : ℤ) ∣ A ^ 2 := by obtain ⟨k, hk⟩ := h2D; exact ⟨k + 2 * B, by linarith⟩
   exact hA_odd ((Int.prime_two.dvd_or_dvd (by simpa [sq] using h2A2)).elim id id)
 have ha4 : a = 4 := by omega
 obtain ⟨B₁, rfl⟩ : (16 : ℤ) ∣ B :=
   Int.natCast_dvd.mpr (by rw [hB_fac, ha4]; exact dvd_mul_of_dvd_left (by norm_num) _)
 have hA_mod4 : A % 4 = 1 := by
   have hc6_eq : -32 * A * (2 * A ^ 2 - 9 * (16 * B₁)) / 64 = -A * (A ^ 2 - 72 * B₁) := by
     have : -32 * A * (2 * A ^ 2 - 9 * (16 * B₁)) = 64 * (-A * (A ^ 2 - 72 * B₁)) := by ring
     rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
   rw [hc6_eq] at hc6_mod4
   have hAsq : A ^ 2 % 4 = 1 := by
     obtain ⟨k, rfl⟩ : ∃ k, A = 2 * k + 1 := ⟨A / 2, by omega⟩
     ring_nf; omega
   obtain ⟨kA2, hkA2⟩ : ∃ kA2, A ^ 2 = 4 * kA2 + 1 := ⟨A ^ 2 / 4, by omega⟩
   rw [hkA2] at hc6_mod4
   have : (-A * (4 * kA2 + 1 - 72 * B₁)) % 4 = (-A) % 4 := by
     have : -A * (4 * kA2 + 1 - 72 * B₁) = -A + 4 * (-A * kA2 + 18 * A * B₁) := by ring
     omega
   omega
 rcases hk_disj with hkB0 | hkD0
 · have hkD1 : 1 ≤ kD := by omega
   have hB1_pm1 : B₁ = 1 ∨ B₁ = -1 := by
     rw [ha4, hkB0, pow_zero, mul_one] at hB_fac
     rw [Int.natAbs_mul] at hB_fac; norm_num at hB_fac; omega
   rcases hB1_pm1 with rfl | rfl
   · have hcop8 : IsCoprime (A - 8) (A + 8) := by
       have : Nat.Coprime (A - 8).natAbs (A + 8).natAbs := by
         have hgcd : Nat.gcd (A - 8).natAbs (A + 8).natAbs ∣ 16 := by
           have h1 : (Nat.gcd (A - 8).natAbs (A + 8).natAbs : ℤ) ∣ (A - 8) :=
             Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
           have h2 : (Nat.gcd (A - 8).natAbs (A + 8).natAbs : ℤ) ∣ (A + 8) :=
             Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
           have h16 : (Nat.gcd (A - 8).natAbs (A + 8).natAbs : ℤ) ∣ 16 := by
             have : (16 : ℤ) = (A + 8) - (A - 8) := by ring
             rw [this]; exact dvd_sub h2 h1
           exact Int.natCast_dvd_natCast.mp h16
         have hodd_g : ¬ 2 ∣ Nat.gcd (A - 8).natAbs (A + 8).natAbs := by
           intro h2
           have h2_a : (2 : ℤ) ∣ (A - 8) := Int.natCast_dvd.mpr (dvd_trans h2 (Nat.gcd_dvd_left _ _))
           exact hA_odd (by obtain ⟨k, hk⟩ := h2_a; exact ⟨k + 4, by linarith⟩)
         obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show _ ∣ 2 ^ 4 from hgcd)
         by_cases he0 : e = 0
         · rw [Nat.Coprime, he, he0, pow_zero]
         · exfalso; exact hodd_g (by rw [he]; exact dvd_pow_self 2 he0)
       exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using this)
     have hprod8 : ((A - 8) * (A + 8)).natAbs = p ^ kD := by
       have : (A - 8) * (A + 8) = A ^ 2 - 4 * (16 * 1) := by ring
       rw [this, hD_fac, hb0, pow_zero, one_mul]
     have hA9 : A = 9 := by
       rcases wc hp hcop8 hprod8 with h1 | h2
       · omega
       · exfalso
         have hA_m7 : A = -7 := by omega
         have : p ^ kD = 15 := by rw [← hprod8, hA_m7]; norm_num
         exact hnot15 kD this
     rw [hA9]; norm_num
     let C1 : VariableChange ℚ := ⟨1, 1, 0, 0⟩
     have hiso : w0 (-15) (-16) 0 = C1 • (w0 (-18) 17 0) := by
       ext <;> simp [C1, w0, WeierstrassCurve.baseChange, variableChange_a₁, variableChange_a₂,
         variableChange_a₃, variableChange_a₄, variableChange_a₆] <;> norm_num
     have hfin_m18 : Finite (w0 (-18) 17 0).toAffine.Point := by
       have : Finite (C1 • (w0 (-18) 17 0)).toAffine.Point := by rwa [← hiso]
       exact Finite.of_equiv _ (w6 C1 (w0 (-18) 17 0)).symm.toEquiv
     have hm18_ell : (w0 (-2 * 9) (9 ^ 2 - 4 * 16) 0).IsElliptic := by
       rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, shortCurve_Δ]; norm_num
     exact wN hm18_ell (by simpa using hfin_m18)
   · have hA_pk : A ^ 2 + 64 = (p : ℤ) ^ kD := by
       have h1 : (A ^ 2 + 64).natAbs = p ^ kD := by
         have : A ^ 2 + 64 = A ^ 2 - 4 * (16 * (-1)) := by ring
         rw [this, hD_fac, hb0, pow_zero, one_mul]
       have hpos : 0 ≤ A ^ 2 + 64 := by nlinarith [sq_nonneg A]
       have h2 : ((A ^ 2 + 64).natAbs : ℤ) = A ^ 2 + 64 := Int.natAbs_of_nonneg hpos
       rw [← h2, h1]; push_cast; rfl
     simpa using wM hp hp2 hkD1 hA_mod4 hA_pk
 · have hD_pm1 : A ^ 2 - 64 * B₁ = 1 ∨ A ^ 2 - 64 * B₁ = -1 := by
     rw [hb0, hkD0, pow_zero, pow_zero, mul_one] at hD_fac
     have : A ^ 2 - 4 * (16 * B₁) = A ^ 2 - 64 * B₁ := by ring
     rw [this] at hD_fac; omega
   have hD1 : A ^ 2 - 64 * B₁ = 1 := by
     rcases hD_pm1 with h1 | hm1
     · exact h1
     · exfalso
       have : A ^ 2 % 4 = 1 := by
         obtain ⟨k, rfl⟩ : ∃ k, A = 2 * k + 1 := ⟨A / 2, by omega⟩
         ring_nf; omega
       omega
   have hB1_prod : B₁.natAbs = p ^ kB := by
     rw [ha4, Int.natAbs_mul] at hB_fac; norm_num at hB_fac; omega
   obtain ⟨u, hu⟩ : (32 : ℤ) ∣ (A - 1) := by
     have h32 : (32 : ℤ) ∣ (A - 1) * ((A + 1) / 2) := by
       have h2 : A + 1 = 2 * ((A + 1) / 2) := by omega
       have hmul : (A - 1) * (A + 1) = 64 * B₁ := by linarith
       rw [h2] at hmul; exact ⟨B₁, by linarith⟩
     have hodd : ¬ (2 : ℤ) ∣ ((A + 1) / 2) := by omega
     have hcop : IsCoprime (32 : ℤ) ((A + 1) / 2) := by
       have : Nat.Coprime 32 ((A + 1) / 2).natAbs := by
         have h2 : Nat.Coprime 2 ((A + 1) / 2).natAbs :=
           Nat.prime_two.coprime_iff_not_dvd.mpr (fun hd => hodd (Int.natCast_dvd.mpr hd))
         simpa using h2.pow_left 5
       exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using this)
     exact hcop.dvd_of_dvd_mul_right h32
   let v : ℤ := 16 * u + 1
   have hA_eq : A = 32 * u + 1 := by linarith
   have huv_eq : u * v = B₁ := by
     have hmul : (A - 1) * (A + 1) = 64 * B₁ := by linarith
     rw [hA_eq] at hmul; simp only [v]; linarith
   have huv_prod : (u * v).natAbs = p ^ kB := by rw [huv_eq, hB1_prod]
   have hcop_uv : IsCoprime u v := ⟨-16, 1, by simp only [v]; ring⟩
   have hA33 : A = 33 ∧ B₁ = 17 := by
     rcases wc hp hcop_uv huv_prod with hu1 | hv1
     · rcases Int.natAbs_eq u with h | h <;> rw [hu1] at h
       · exact ⟨by omega, by rw [← huv_eq]; simp [v, h]⟩
       · exfalso
         have : p ^ kB = 15 := by rw [← huv_prod]; simp [v, h]
         exact hnot15 kB this
     · exfalso
       have hu0 : u = 0 := by simp only [v] at hv1; omega
       have : B₁ = 0 := by rw [← huv_eq, hu0, zero_mul]
       exact hB_ne (by rw [this]; ring)
   rw [hA33.1, hA33.2]; norm_num
   let C1 : VariableChange ℚ := ⟨1, -16, 0, 0⟩
   have hiso : w0 (-15) (-16) 0 = C1 • (w0 33 272 0) := by
     ext <;> simp [C1, w0, WeierstrassCurve.baseChange, variableChange_a₁, variableChange_a₂,
       variableChange_a₃, variableChange_a₄, variableChange_a₆] <;> norm_num
   have : Finite (C1 • (w0 33 272 0)).toAffine.Point := by rwa [← hiso]
   exact Finite.of_equiv _ (w6 C1 (w0 33 272 0)).symm.toEquiv
theorem w0B {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : ℕ}
   (hcond : w7 E p) {Q : E.toAffine.Point} (hQ : Q ≠ 0) (h2Q : 2 • Q = 0) :
   Finite E.toAffine.Point := by
 by_cases hp2 : p = 2
 · subst hp2; exact absurd (w0H hcond hQ h2Q) (by trivial)
 obtain ⟨A, B, C, hmin, hW⟩ := tate_l2 hQ h2Q
 have hmin' : ∀ q : ℕ, q.Prime → ¬ ((q : ℤ) ^ 2 ∣ A ∧ (q : ℤ) ^ 4 ∣ B) := fun q hq h => hmin ⟨q, hq, h⟩
 suffices hfin : Finite (w0 A B 0).toAffine.Point by
   have hCE : Finite (C • E).toAffine.Point := by
     have heq : w0 A B 0 = C • E := hW
     rwa [← heq]
   exact Finite.of_equiv (C • E).toAffine.Point (w6 C E).symm.toEquiv
 have h17a1 : Finite (w0 (-15) (-16) 0).toAffine.Point :=
   wM (p := 17) (k := 2) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
 let W : WeierstrassCurve ℤ := { a₁ := 0, a₂ := A, a₃ := 0, a₄ := B, a₆ := 0 }
 have hWΔ : W.Δ = 16 * B ^ 2 * (A ^ 2 - 4 * B) := by
   simp [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
     WeierstrassCurve.b₈]; ring
 have hWc4 : W.c₄ = 16 * (A ^ 2 - 3 * B) := by
   simp [W, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
 have hWc6 : W.c₆ = -32 * A * (2 * A ^ 2 - 9 * B) := by
   simp [W, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]; ring
 have hWΔ_ne : W.Δ ≠ 0 := by
   intro h0
   have hCE : (C • E).Δ ≠ 0 := (C • E).coe_Δ' ▸ (C • E).Δ'.ne_zero
   have h1 : (W.Δ : ℚ) = (C • E).Δ := by rw [← hW, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]; rfl
   rw [h0, Int.cast_zero] at h1; exact hCE h1.symm
 have hB_ne : B ≠ 0 := fun h0 => hWΔ_ne (by rw [hWΔ, h0]; ring)
 have hD_ne : A ^ 2 - 4 * B ≠ 0 := fun h0 => hWΔ_ne (by rw [hWΔ, h0]; ring)
 have hp : p.Prime := hcond.1
 have hno_other_odd : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ p → ¬ ((q : ℤ) ∣ W.Δ) := by
   intro q hq hq2 hqp hqΔ
   have : Fact q.Prime := ⟨hq⟩
   obtain ⟨m, hmΔ, hmc4, _⟩ := wa hcond hW q hqp
   have hm1 : 1 ≤ m := by
     have hpos : 1 ≤ padicValInt q W.Δ := by
       rw [padicValInt]
       exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr hWΔ_ne) (Int.natCast_dvd.mp hqΔ)
     change padicValInt q W.Δ = 12 * m at hmΔ; omega
   have hq_c4 : (q : ℤ) ∣ W.c₄ := dvd_trans (dvd_pow_self (q : ℤ) (by omega : 4 * m ≠ 0)) hmc4
   have hq_prime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
   have hq_cop16 : IsCoprime (q : ℤ) 16 := by
     have hcop2 : Nat.Coprime q 2 := hq.coprime_iff_not_dvd.mpr (fun hd =>
       hq2 (by rcases Nat.prime_two.eq_one_or_self_of_dvd q hd with h1 | h2; exact absurd h1 hq.ne_one; exact h2))
     exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hcop2.pow_right 4)
   have hq_A23B : (q : ℤ) ∣ (A ^ 2 - 3 * B) := hq_cop16.dvd_of_dvd_mul_left (by rwa [← hWc4])
   have hq_BD : (q : ℤ) ∣ B ^ 2 * (A ^ 2 - 4 * B) :=
     hq_cop16.dvd_of_dvd_mul_left (by rwa [← mul_assoc, ← hWΔ])
   rcases hq_prime.dvd_or_dvd hq_BD with hqB2 | hqD
   · have hqB : (q : ℤ) ∣ B := hq_prime.dvd_of_dvd_pow hqB2
     have hqD : (q : ℤ) ∣ (A ^ 2 - 4 * B) := by
       have : A ^ 2 - 4 * B = (A ^ 2 - 3 * B) - B := by ring
       rw [this]; exact dvd_sub hq_A23B hqB
     exact wl hcond hmin' hW hq hq2 hqB hqD
   · have hqB : (q : ℤ) ∣ B := by
       have : B = (A ^ 2 - 3 * B) - (A ^ 2 - 4 * B) := by ring
       rw [this]; exact dvd_sub hq_A23B hqD
     exact wl hcond hmin' hW hq hq2 hqB hqD
 obtain ⟨a, kB, hB_fac⟩ := wp hB_ne hp (fun q hq hqB => by
   by_cases hq2 : q = 2; · exact Or.inl hq2
   by_cases hqp : q = p; · exact Or.inr hqp
   exfalso; exact hno_other_odd q hq hq2 hqp (by
     rw [hWΔ]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hqB (by norm_num)) 16) _))
 obtain ⟨b, kD, hD_fac⟩ := wp hD_ne hp (fun q hq hqD => by
   by_cases hq2 : q = 2; · exact Or.inl hq2
   by_cases hqp : q = p; · exact Or.inr hqp
   exfalso; exact hno_other_odd q hq hq2 hqp (by rw [hWΔ]; exact dvd_mul_of_dvd_right hqD _))
 have hk_disj : kB = 0 ∨ kD = 0 := by
   by_contra hboth; push Not at hboth
   have hpB : (p : ℤ) ∣ B := Int.natCast_dvd.mpr (by rw [hB_fac]; exact dvd_mul_of_dvd_right (dvd_pow_self p hboth.1) _)
   have hpD : (p : ℤ) ∣ (A ^ 2 - 4 * B) := Int.natCast_dvd.mpr (by rw [hD_fac]; exact dvd_mul_of_dvd_right (dvd_pow_self p hboth.2) _)
   exact wl hcond hmin' hW hp hp2 hpB hpD
 have hk_pos : 1 ≤ kB ∨ 1 ≤ kD := by
   have : Fact p.Prime := ⟨hp⟩
   obtain ⟨m_p, hmΔ_p, _, _⟩ := ws hcond hW
   change 12 * m_p + 1 ≤ padicValInt p W.Δ at hmΔ_p
   have hpΔ : (p : ℤ) ∣ W.Δ :=
     dvd_trans (dvd_pow_self (p : ℤ) (by omega : 12 * m_p + 1 ≠ 0))
       (dvd_trans (pow_dvd_pow (p : ℤ) hmΔ_p) (padicValInt_dvd W.Δ))
   have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
   have hcop16 : IsCoprime (p : ℤ) 16 := by
     have hcop2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr (fun hd =>
       hp2 (by rcases Nat.prime_two.eq_one_or_self_of_dvd p hd with h1 | h2; exact absurd h1 hp.ne_one; exact h2))
     exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hcop2.pow_right 4)
   have hp_BD : (p : ℤ) ∣ B ^ 2 * (A ^ 2 - 4 * B) :=
     hcop16.dvd_of_dvd_mul_left (by rwa [← mul_assoc, ← hWΔ])
   rcases hp_prime.dvd_or_dvd hp_BD with hpB2 | hpD
   · left
     have hpB : p ∣ B.natAbs := Int.natCast_dvd.mp (hp_prime.dvd_of_dvd_pow hpB2)
     by_contra h0; have hkB0 : kB = 0 := by omega
     rw [hB_fac, hkB0, pow_zero, mul_one] at hpB
     exact hp2 (Nat.prime_two.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow hpB) |>.resolve_left hp.ne_one)
   · right
     have hpD' : p ∣ (A ^ 2 - 4 * B).natAbs := Int.natCast_dvd.mp hpD
     by_contra h0; have hkD0 : kD = 0 := by omega
     rw [hD_fac, hkD0, pow_zero, mul_one] at hpD'
     exact hp2 (Nat.prime_two.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow hpD') |>.resolve_left hp.ne_one)
 obtain ⟨m, c4', c6', hmΔ, hc4', hc6', htype⟩ := Wq hcond hp2 hW
 change padicValInt 2 W.Δ = 12 * m at hmΔ
 have hmc4 : (2 : ℤ) ^ (4 * m) ∣ W.c₄ := ⟨c4', hc4'⟩
 have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
 have hm_eq1 : m = 1 := by
   have hm_pos : 1 ≤ m := by
     have h4 : 4 ≤ padicValInt 2 W.Δ := by
       rw [padicValInt]
       have hd16 : 2 ^ 4 ∣ W.Δ.natAbs := by
         have : (16 : ℤ) ∣ W.Δ := by rw [hWΔ, mul_assoc]; exact dvd_mul_right 16 _
         simpa using Int.natAbs_dvd_natAbs.mpr this
       exact (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hWΔ_ne)).mp hd16
     omega
   by_contra hne
   have hm2 : 2 ≤ m := by omega
   have h2_8 : (2 : ℤ) ^ 8 ∣ W.c₄ := dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) hmc4
   have h16 : (16 : ℤ) ∣ (A ^ 2 - 3 * B) := by
     rw [hWc4] at h2_8; obtain ⟨k, hk⟩ := h2_8; exact ⟨k, by linarith⟩
   have hle10 := ww (hmin' 2 Nat.prime_two) h16 (by rwa [← hWΔ])
   rw [← hWΔ] at hle10; omega
 subst hm_eq1
 have hc4'_eq : c4' = A ^ 2 - 3 * B := by
   have h1 : 16 * c4' = 16 * (A ^ 2 - 3 * B) := by rw [← hWc4, hc4']; norm_num
   linarith
 have hc6'_eq : W.c₆ / 64 = c6' := by
   rw [hc6']; norm_num
 have htype1 : ¬ (2 : ℤ) ∣ (W.c₄ / 16) ∧ (W.c₆ / 64) % 4 = 3 := by
   rcases htype with hI | hII
   · rw [hc4'_eq] at hI
     rw [hc6'_eq, hWc4, Int.mul_ediv_cancel_left _ (by norm_num)]
     exact hI
   · exfalso
     have h16 : (16 : ℤ) ∣ (A ^ 2 - 3 * B) := by rwa [← hc4'_eq]
     have hle10 := ww (hmin' 2 Nat.prime_two) h16 (by rwa [← hWΔ])
     rw [← hWΔ] at hle10; omega
 have h2ab : 2 * a + b = 8 := by
   have hΔ_val : padicValInt 2 W.Δ = 4 + 2 * a + b := by
     rw [padicValInt, hWΔ, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, hB_fac, hD_fac]
     have h16 : (16 : ℤ).natAbs = 2 ^ 4 := by norm_num
     rw [h16]
     have hmul : 2 ^ 4 * (2 ^ a * p ^ kB) ^ 2 * (2 ^ b * p ^ kD) =
         2 ^ (4 + 2 * a + b) * p ^ (2 * kB + kD) := by ring
     have hp_ndvd2 : ¬ 2 ∣ p ^ (2 * kB + kD) := fun hd =>
       hp2 ((hp.eq_one_or_self_of_dvd 2 (Nat.prime_two.dvd_of_dvd_pow hd)).resolve_left (by norm_num)).symm
     rw [hmul, padicValNat.mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hp.ne_zero),
       padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hp_ndvd2, add_zero]
   omega
 have hodd_c4 : ¬ (2 : ℤ) ∣ (A ^ 2 - 3 * B) := by
   have h1 : W.c₄ / 16 = A ^ 2 - 3 * B := by rw [hWc4]; exact Int.mul_ediv_cancel_left _ (by norm_num)
   rw [← h1]; exact htype1.1
 have hc6_mod4 : (-32 * A * (2 * A ^ 2 - 9 * B) / 64) % 4 = 3 := by rw [← hWc6]; exact htype1.2
 have hnot15 : ∀ k : ℕ, p ^ k ≠ 15 := by
   intro k h15
   have h3 : 3 ∣ p ^ k := by rw [h15]; norm_num
   have h5 : 5 ∣ p ^ k := by rw [h15]; norm_num
   have hp3 : p = 3 := (hp.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow h3)).resolve_left (by norm_num) |>.symm
   have hp5 : p = 5 := (hp.eq_one_or_self_of_dvd 5 ((by decide : Nat.Prime 5).dvd_of_dvd_pow h5)).resolve_left (by norm_num) |>.symm
   omega
 by_cases hA_even : (2 : ℤ) ∣ A
 · obtain ⟨A₁, rfl⟩ := hA_even
   exact w00 hp hp2 h17a1 hnot15 hD_ne hB_fac hD_fac hk_disj hk_pos h2ab hodd_c4 hc6_mod4
 · exact w0a hp hp2 h17a1 hnot15 hB_ne hA_even hB_fac hD_fac hk_disj hk_pos h2ab hodd_c4 hc6_mod4
end L2Classification
end S5
section S6
section ExplicitMaps
def Wu : WeierstrassCurve ℚ := ({ a₁ := 0, a₂ := -1, a₃ := 1, a₄ := 0, a₆ := 0 } : WeierstrassCurve ℤ).baseChange ℚ
def WD : WeierstrassCurve ℚ := ({ a₁ := 0, a₂ := 1, a₃ := 1, a₄ := 1, a₆ := 0 } : WeierstrassCurve ℤ).baseChange ℚ
def WC : WeierstrassCurve ℚ := ({ a₁ := 0, a₂ := 1, a₃ := 1, a₄ := -3, a₆ := 1 } : WeierstrassCurve ℤ).baseChange ℚ
def w0c : WeierstrassCurve ℚ := ({ a₁ := -10, a₂ := -11, a₃ := -11, a₄ := 0, a₆ := 0 } : WeierstrassCurve ℤ).baseChange ℚ
def w0D : WeierstrassCurve ℚ := ({ a₁ := -8, a₂ := 0, a₃ := -19, a₄ := 0, a₆ := 0 } : WeierstrassCurve ℤ).baseChange ℚ
def w0C : WeierstrassCurve ℚ := ({ a₁ := 10, a₂ := 0, a₃ := 37, a₄ := 0, a₆ := 0 } : WeierstrassCurve ℤ).baseChange ℚ
lemma WX : Wu.IsElliptic := by
 rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
 simp [Wu, WeierstrassCurve.baseChange, WeierstrassCurve.Δ,
   WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
lemma WV : WD.IsElliptic := by
 rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
 simp [WD, WeierstrassCurve.baseChange, WeierstrassCurve.Δ,
   WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
lemma WT : WC.IsElliptic := by
 rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
 simp [WC, WeierstrassCurve.baseChange, WeierstrassCurve.Δ,
   WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
lemma WY : w0c.IsElliptic := by
 rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
 simp [w0c, WeierstrassCurve.baseChange, WeierstrassCurve.Δ,
   WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
lemma WW : w0D.IsElliptic := by
 rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
 simp [w0D, WeierstrassCurve.baseChange, WeierstrassCurve.Δ,
   WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
lemma WU : w0C.IsElliptic := by
 rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
 simp [w0C, WeierstrassCurve.baseChange, WeierstrassCurve.Δ,
   WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
lemma Wt (h : Finite (w0 (-4) 0 16).toAffine.Point) :
   Finite Wu.toAffine.Point := by
 let C : VariableChange ℚ := ⟨Units.mk0 (1 / 2) (by norm_num), 0, 0, -1 / 2⟩
 have hiso : w0 (-4) 0 16 = C • Wu := by
   ext <;> simp [w0, Wu, C, WeierstrassCurve.baseChange, variableChange_a₁,
     variableChange_a₂, variableChange_a₃, variableChange_a₄, variableChange_a₆] <;> norm_num
 have h1 : Finite (C • Wu).toAffine.Point := by rwa [← hiso]
 exact Finite.of_equiv _ (w6 C Wu).symm.toEquiv
lemma Ws (h : Finite (w0 4 16 16).toAffine.Point) :
   Finite WD.toAffine.Point := by
 let C : VariableChange ℚ := ⟨Units.mk0 (1 / 2) (by norm_num), 0, 0, -1 / 2⟩
 have hiso : w0 4 16 16 = C • WD := by
   ext <;> simp [w0, WD, C, WeierstrassCurve.baseChange, variableChange_a₁,
     variableChange_a₂, variableChange_a₃, variableChange_a₄, variableChange_a₆] <;> norm_num
 have h1 : Finite (C • WD).toAffine.Point := by rwa [← hiso]
 exact Finite.of_equiv _ (w6 C WD).symm.toEquiv
lemma Wr (h : Finite (w0 4 (-48) 80).toAffine.Point) :
   Finite WC.toAffine.Point := by
 let C : VariableChange ℚ := ⟨Units.mk0 (1 / 2) (by norm_num), 0, 0, -1 / 2⟩
 have hiso : w0 4 (-48) 80 = C • WC := by
   ext <;> simp [w0, WC, C, WeierstrassCurve.baseChange, variableChange_a₁,
     variableChange_a₂, variableChange_a₃, variableChange_a₄, variableChange_a₆] <;> norm_num
 have h1 : Finite (C • WC).toAffine.Point := by rwa [← hiso]
 exact Finite.of_equiv _ (w6 C WC).symm.toEquiv
lemma W5 (hfin : Finite WD.toAffine.Point) :
   Finite w0D.toAffine.Point := by
 have := WV
 have := WW
 have hmap : ∀ x y : ℚ, 3 * x + 19 ≠ 0 → w0D.toAffine.Equation x y →
     WD.toAffine.Equation
       ((x ^ 3 + 15 * x ^ 2 + 57 * x) / (3 * x + 19) ^ 2)
       ((-4 * x ^ 4 + (y - 99) * x ^ 3 + (19 * y - 969) * x ^ 2 + (133 * y - 4332) * x +
         (361 * y - 6859)) / (3 * x + 19) ^ 3) := by
   intro x y hh heq
   rw [equation_iff] at heq ⊢
   simp only [w0D, WD, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
     WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
     WeierstrassCurve.map_a₆, eq_intCast, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
     zero_mul, one_mul, add_zero] at heq ⊢
   set D : ℚ := 3 * x + 19
   set N : ℚ := x ^ 3 + 15 * x ^ 2 + 57 * x
   set M : ℚ := -4 * x ^ 4 + (y - 99) * x ^ 3 + (19 * y - 969) * x ^ 2 + (133 * y - 4332) * x + (361 * y - 6859)
   have hD : D ≠ 0 := hh
   have hclear : (M / D ^ 3) ^ 2 + M / D ^ 3 = (N / D ^ 2) ^ 3 + (N / D ^ 2) ^ 2 + N / D ^ 2 ↔
       M ^ 2 + M * D ^ 3 = N ^ 3 + N ^ 2 * D ^ 2 + N * D ^ 4 := by
     field_simp [hD]
   rw [hclear]
   simp only [M, N, D]
   linear_combination (x ^ 3 + 19 * x ^ 2 + 133 * x + 361) ^ 2 * heq
 let f : w0D.toAffine.Point → WD.toAffine.Point
   | .zero => .zero
   | .some x y h =>
     if hh : 3 * x + 19 = 0 then .zero
     else .some
       ((x ^ 3 + 15 * x ^ 2 + 57 * x) / (3 * x + 19) ^ 2)
       ((-4 * x ^ 4 + (y - 99) * x ^ 3 + (19 * y - 969) * x ^ 2 + (133 * y - 4332) * x +
         (361 * y - 6859)) / (3 * x + 19) ^ 3)
       ((equation_iff_nonsingular (W := WD.toAffine)).mp (hmap x y hh h.1))
 refine wx hfin f ?_
 intro Q'
 rcases Q' with _ | ⟨x', y', _⟩
 · refine (Set.finite_singleton (-19 / 3 : ℚ)).subset ?_
   rintro x ⟨y, _, hfx⟩
   dsimp only [f] at hfx
   by_cases hh : 3 * x + 19 = 0
   · exact Set.mem_singleton_iff.mpr (by linarith)
   · rw [dif_neg hh] at hfx; cases hfx
 · let P : Polynomial ℚ :=
     Polynomial.X ^ 3 + Polynomial.C 15 * Polynomial.X ^ 2 + Polynomial.C 57 * Polynomial.X -
     Polynomial.C x' * (Polynomial.C 3 * Polynomial.X + Polynomial.C 19) ^ 2
   have hP_ne : P ≠ 0 := by
     intro h0
     have hc3 := congr_arg (fun p => p.coeff 3) h0
     have hPexp : P = Polynomial.X ^ 3 + Polynomial.C (15 - 9 * x') * Polynomial.X ^ 2 +
         Polynomial.C (57 - 114 * x') * Polynomial.X + Polynomial.C (-361 * x') := by
       simp only [P, map_sub, map_mul, map_neg, map_ofNat]; ring
     rw [hPexp] at hc3
     simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
       Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero] at hc3
     norm_num at hc3
   refine P.roots.toFinset.finite_toSet.subset ?_
   rintro x ⟨y, _, hfx⟩
   dsimp only [f] at hfx
   by_cases hh : 3 * x + 19 = 0
   · rw [dif_pos hh] at hfx; cases hfx
   rw [dif_neg hh] at hfx
   have hxe := (Point.some.inj hfx).1
   have hroot : (x ^ 3 + 15 * x ^ 2 + 57 * x) - x' * (3 * x + 19) ^ 2 = 0 := by
     have h1 := (div_eq_iff (pow_ne_zero 2 hh)).mp hxe
     linear_combination h1
   rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
   simp only [P, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
     Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
   exact hroot
lemma W4 (hfin : Finite WC.toAffine.Point) :
   Finite w0C.toAffine.Point := by
 have := WT
 have := WU
 have hmap : ∀ x y : ℚ, 3 * x + 37 ≠ 0 → w0C.toAffine.Equation x y →
     WC.toAffine.Equation
       ((x ^ 3 + 30 * x ^ 2 + 333 * x + 1369) / (3 * x + 37) ^ 2)
       ((5 * x ^ 4 + (y + 190) * x ^ 3 + (37 * y + 2220) * x ^ 2 + (407 * y + 8214) * x +
         1369 * y) / (3 * x + 37) ^ 3) := by
   intro x y hh heq
   rw [equation_iff] at heq ⊢
   simp only [w0C, WC, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
     WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
     WeierstrassCurve.map_a₆, eq_intCast, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
     zero_mul, one_mul, add_zero] at heq ⊢
   set D : ℚ := 3 * x + 37
   set N : ℚ := x ^ 3 + 30 * x ^ 2 + 333 * x + 1369
   set M : ℚ := 5 * x ^ 4 + (y + 190) * x ^ 3 + (37 * y + 2220) * x ^ 2 + (407 * y + 8214) * x + 1369 * y
   have hD : D ≠ 0 := hh
   have hclear : (M / D ^ 3) ^ 2 + M / D ^ 3 = (N / D ^ 2) ^ 3 + (N / D ^ 2) ^ 2 + -3 * (N / D ^ 2) + 1 ↔
       M ^ 2 + M * D ^ 3 = N ^ 3 + N ^ 2 * D ^ 2 - 3 * N * D ^ 4 + D ^ 6 := by
     field_simp [hD]; constructor <;> intro h <;> linear_combination h
   rw [hclear]
   simp only [M, N, D]
   linear_combination (x ^ 3 + 37 * x ^ 2 + 407 * x + 1369) ^ 2 * heq
 let f : w0C.toAffine.Point → WC.toAffine.Point
   | .zero => .zero
   | .some x y h =>
     if hh : 3 * x + 37 = 0 then .zero
     else .some
       ((x ^ 3 + 30 * x ^ 2 + 333 * x + 1369) / (3 * x + 37) ^ 2)
       ((5 * x ^ 4 + (y + 190) * x ^ 3 + (37 * y + 2220) * x ^ 2 + (407 * y + 8214) * x +
         1369 * y) / (3 * x + 37) ^ 3)
       ((equation_iff_nonsingular (W := WC.toAffine)).mp (hmap x y hh h.1))
 refine wx hfin f ?_
 intro Q'
 rcases Q' with _ | ⟨x', y', _⟩
 · refine (Set.finite_singleton (-37 / 3 : ℚ)).subset ?_
   rintro x ⟨y, _, hfx⟩
   dsimp only [f] at hfx
   by_cases hh : 3 * x + 37 = 0
   · exact Set.mem_singleton_iff.mpr (by linarith)
   · rw [dif_neg hh] at hfx; cases hfx
 · let P : Polynomial ℚ :=
     Polynomial.X ^ 3 + Polynomial.C 30 * Polynomial.X ^ 2 + Polynomial.C 333 * Polynomial.X +
     Polynomial.C 1369 - Polynomial.C x' * (Polynomial.C 3 * Polynomial.X + Polynomial.C 37) ^ 2
   have hP_ne : P ≠ 0 := by
     intro h0
     have hc3 := congr_arg (fun p => p.coeff 3) h0
     have hPexp : P = Polynomial.X ^ 3 + Polynomial.C (30 - 9 * x') * Polynomial.X ^ 2 +
         Polynomial.C (333 - 222 * x') * Polynomial.X + Polynomial.C (1369 - 1369 * x') := by
       simp only [P, map_sub, map_mul, map_ofNat]; ring
     rw [hPexp] at hc3
     simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
       Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero] at hc3
     norm_num at hc3
   refine P.roots.toFinset.finite_toSet.subset ?_
   rintro x ⟨y, _, hfx⟩
   dsimp only [f] at hfx
   by_cases hh : 3 * x + 37 = 0
   · rw [dif_pos hh] at hfx; cases hfx
   rw [dif_neg hh] at hfx
   have hxe := (Point.some.inj hfx).1
   have hroot : (x ^ 3 + 30 * x ^ 2 + 333 * x + 1369) - x' * (3 * x + 37) ^ 2 = 0 := by
     have h1 := (div_eq_iff (pow_ne_zero 2 hh)).mp hxe
     linear_combination h1
   rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
   simp only [P, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
     Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
   exact hroot
lemma WI (hfin : Finite Wu.toAffine.Point) :
   Finite w0c.toAffine.Point := by
 have := WX
 have := WY
 have hmap : ∀ x y : ℚ, 5 * x ^ 2 + 55 * x + 121 ≠ 0 → w0c.toAffine.Equation x y →
     Wu.toAffine.Equation
       ((x ^ 5 + 35 * x ^ 4 + 495 * x ^ 3 + 3025 * x ^ 2 + 6655 * x) / (5 * x ^ 2 + 55 * x + 121) ^ 2)
       ((-5 * x ^ 7 + (y - 233) * x ^ 6 + (33 * y - 4224) * x ^ 5 + (396 * y - 43318) * x ^ 4 +
         (2783 * y - 278179) * x ^ 3 + (15972 * y - 1112716) * x ^ 2 +
         (73205 * y - 2415765) * x + (161051 * y - 1771561)) / (5 * x ^ 2 + 55 * x + 121) ^ 3) := by
   intro x y hh heq
   rw [equation_iff] at heq ⊢
   simp only [w0c, Wu, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
     WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
     WeierstrassCurve.map_a₆, eq_intCast, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
     zero_mul, one_mul, add_zero] at heq ⊢
   set D : ℚ := 5 * x ^ 2 + 55 * x + 121
   set N : ℚ := x ^ 5 + 35 * x ^ 4 + 495 * x ^ 3 + 3025 * x ^ 2 + 6655 * x
   set M : ℚ := -5 * x ^ 7 + (y - 233) * x ^ 6 + (33 * y - 4224) * x ^ 5 + (396 * y - 43318) * x ^ 4 +
     (2783 * y - 278179) * x ^ 3 + (15972 * y - 1112716) * x ^ 2 +
     (73205 * y - 2415765) * x + (161051 * y - 1771561)
   have hD : D ≠ 0 := hh
   have hclear : (M / D ^ 3) ^ 2 + M / D ^ 3 = (N / D ^ 2) ^ 3 + -1 * (N / D ^ 2) ^ 2 ↔
       M ^ 2 + M * D ^ 3 = N ^ 3 - N ^ 2 * D ^ 2 := by
     field_simp [hD]; constructor <;> intro h <;> linear_combination h
   rw [hclear]
   simp only [M, N, D]
   linear_combination (x ^ 6 + 33 * x ^ 5 + 396 * x ^ 4 + 2783 * x ^ 3 +
     15972 * x ^ 2 + 73205 * x + 161051) ^ 2 * heq
 let f : w0c.toAffine.Point → Wu.toAffine.Point
   | .zero => .zero
   | .some x y h =>
     if hh : 5 * x ^ 2 + 55 * x + 121 = 0 then .zero
     else .some
       ((x ^ 5 + 35 * x ^ 4 + 495 * x ^ 3 + 3025 * x ^ 2 + 6655 * x) / (5 * x ^ 2 + 55 * x + 121) ^ 2)
       ((-5 * x ^ 7 + (y - 233) * x ^ 6 + (33 * y - 4224) * x ^ 5 + (396 * y - 43318) * x ^ 4 +
         (2783 * y - 278179) * x ^ 3 + (15972 * y - 1112716) * x ^ 2 +
         (73205 * y - 2415765) * x + (161051 * y - 1771561)) / (5 * x ^ 2 + 55 * x + 121) ^ 3)
       ((equation_iff_nonsingular (W := Wu.toAffine)).mp (hmap x y hh h.1))
 refine wx hfin f ?_
 intro Q'
 rcases Q' with _ | ⟨x', y', _⟩
 · let H : Polynomial ℚ :=
     Polynomial.C 5 * Polynomial.X ^ 2 + Polynomial.C 55 * Polynomial.X + Polynomial.C 121
   have hH_ne : H ≠ 0 := by
     intro h0
     have hc2 := congr_arg (fun p => p.coeff 2) h0
     simp [H, Polynomial.coeff_X_pow] at hc2
   refine H.roots.toFinset.finite_toSet.subset ?_
   rintro x ⟨y, _, hfx⟩
   dsimp only [f] at hfx
   by_cases hh : 5 * x ^ 2 + 55 * x + 121 = 0
   · rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hH_ne, Polynomial.IsRoot.def]
     simp [H, hh]
   · rw [dif_neg hh] at hfx; cases hfx
 · let P : Polynomial ℚ :=
     Polynomial.X ^ 5 + Polynomial.C 35 * Polynomial.X ^ 4 + Polynomial.C 495 * Polynomial.X ^ 3 +
     Polynomial.C 3025 * Polynomial.X ^ 2 + Polynomial.C 6655 * Polynomial.X -
     Polynomial.C x' * (Polynomial.C 5 * Polynomial.X ^ 2 + Polynomial.C 55 * Polynomial.X + Polynomial.C 121) ^ 2
   have hP_ne : P ≠ 0 := by
     intro h0
     have hc5 := congr_arg (fun p => p.coeff 5) h0
     have hPexp : P = Polynomial.X ^ 5 + Polynomial.C (35 - 25 * x') * Polynomial.X ^ 4 +
         Polynomial.C (495 - 550 * x') * Polynomial.X ^ 3 +
         Polynomial.C (3025 - 4235 * x') * Polynomial.X ^ 2 +
         Polynomial.C (6655 - 13310 * x') * Polynomial.X + Polynomial.C (-14641 * x') := by
       simp only [P, map_sub, map_mul, map_neg, map_ofNat]; ring
     rw [hPexp] at hc5
     simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
       Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero] at hc5
     norm_num at hc5
   refine P.roots.toFinset.finite_toSet.subset ?_
   rintro x ⟨y, _, hfx⟩
   dsimp only [f] at hfx
   by_cases hh : 5 * x ^ 2 + 55 * x + 121 = 0
   · rw [dif_pos hh] at hfx; cases hfx
   rw [dif_neg hh] at hfx
   have hxe := (Point.some.inj hfx).1
   have hroot : (x ^ 5 + 35 * x ^ 4 + 495 * x ^ 3 + 3025 * x ^ 2 + 6655 * x) -
       x' * (5 * x ^ 2 + 55 * x + 121) ^ 2 = 0 := by
     have h1 := (div_eq_iff (pow_ne_zero 2 hh)).mp hxe
     linear_combination h1
   rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
   simp only [P, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
     Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
   exact hroot
end ExplicitMaps
section L3L5Classification
lemma wd {n : ℤ} (hn : n ≠ 0) {p : ℕ} (_hp : p.Prime)
   (hdiv : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ n → q = p) :
   ∃ k : ℕ, n.natAbs = p ^ k := by
 suffices ∀ m : ℕ, 0 < m → (∀ q : ℕ, q.Prime → q ∣ m → q = p) → ∃ k : ℕ, m = p ^ k by
   exact this n.natAbs (Int.natAbs_pos.mpr hn) (fun q hq hd => hdiv q hq (Int.natCast_dvd.mpr hd))
 intro m
 induction m using Nat.strong_induction_on with
 | h m ih =>
   intro hm hq
   by_cases hm1 : m = 1
   · exact ⟨0, by simp [hm1]⟩
   obtain ⟨q, hqp, hqm⟩ := Nat.exists_prime_and_dvd hm1
   obtain ⟨m', rfl⟩ := hqm
   have hm'_pos : 0 < m' := by
     by_contra h0; have : m' = 0 := by omega
     rw [this, mul_zero] at hm; omega
   have hm'_lt : m' < q * m' := lt_mul_of_one_lt_left hm'_pos hqp.one_lt
   obtain ⟨k, hk⟩ := ih m' hm'_lt hm'_pos (fun r hr hr' => hq r hr (dvd_mul_of_dvd_right hr' q))
   have hqp_eq : q = p := hq q hqp (dvd_mul_right q m')
   exact ⟨k + 1, by rw [hqp_eq, hk]; ring⟩
private lemma WO {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : ℕ}
   (hcond : w7 E p) {u v : ℤ} {C : VariableChange ℚ}
   (hmin : ¬ ∃ q : ℕ, q.Prime ∧ (q : ℤ) ∣ u ∧ (q : ℤ) ^ 3 ∣ v)
   (hW : ({ a₁ := u, a₂ := 0, a₃ := v, a₄ := 0, a₆ := 0 } : WeierstrassCurve ℤ).baseChange ℚ = C • E) :
   (u = 2 ∧ v = 1) ∨ (u = -2 ∧ v = -1) ∨ (u = 4 ∧ v = 1) ∨ (u = -4 ∧ v = -1) ∨
   (u = 10 ∧ v = 37) ∨ (u = -10 ∧ v = -37) ∨ (u = -8 ∧ v = -19) ∨ (u = 8 ∧ v = 19) := by
 have hmin' : ∀ q : ℕ, q.Prime → ¬ ((q : ℤ) ∣ u ∧ (q : ℤ) ^ 3 ∣ v) := fun q hq h => hmin ⟨q, hq, h⟩
 let W : WeierstrassCurve ℤ := { a₁ := u, a₂ := 0, a₃ := v, a₄ := 0, a₆ := 0 }
 have hWΔ : W.Δ = v ^ 3 * (u ^ 3 - 27 * v) := by
   simp [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
     WeierstrassCurve.b₈]; ring
 have hWc4 : W.c₄ = u * (u ^ 3 - 24 * v) := by
   simp [W, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
 have hWΔ_ne : W.Δ ≠ 0 := by
   intro h0
   have hCE : (C • E).Δ ≠ 0 := (C • E).coe_Δ' ▸ (C • E).Δ'.ne_zero
   have h1 : (W.Δ : ℚ) = (C • E).Δ := by rw [← hW, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]; rfl
   rw [h0, Int.cast_zero] at h1; exact hCE h1.symm
 have hv_ne : v ≠ 0 := fun h0 => hWΔ_ne (by rw [hWΔ, h0]; ring)
 have hD_ne : u ^ 3 - 27 * v ≠ 0 := fun h0 => hWΔ_ne (by rw [hWΔ, h0, mul_zero])
 have hp : p.Prime := hcond.1
 have hq_good_or_mult : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ W.Δ → (q : ℤ) ∣ W.c₄ →
     (q : ℤ) ^ 12 ∣ W.Δ ∧ (q : ℤ) ^ 4 ∣ W.c₄ := by
   intro q hq hqΔ hqc4
   have : Fact q.Prime := ⟨hq⟩
   by_cases hqp : q = p
   · subst hqp
     obtain ⟨m, hmΔ, hc4_ne, hmc4⟩ := ws hcond hW
     change 12 * m + 1 ≤ padicValInt q W.Δ at hmΔ
     change padicValInt q W.c₄ = 4 * m at hmc4
     have hm1 : 1 ≤ m := by
       have hpos : 1 ≤ padicValInt q W.c₄ := by
         rw [padicValInt]
         exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr hc4_ne) (Int.natCast_dvd.mp hqc4)
       omega
     have h12 : 12 ≤ padicValInt q W.Δ := by omega
     have h4 : 4 ≤ 4 * m := by omega
     exact ⟨dvd_trans (pow_dvd_pow (q : ℤ) h12) (padicValInt_dvd W.Δ),
       dvd_trans (pow_dvd_pow (q : ℤ) h4) (by rw [← hmc4]; exact padicValInt_dvd W.c₄)⟩
   · obtain ⟨m, hmΔ, hmc4, _⟩ := wa hcond hW q hqp
     change padicValInt q W.Δ = 12 * m at hmΔ
     have hm1 : 1 ≤ m := by
       have hpos : 1 ≤ padicValInt q W.Δ := by
         rw [padicValInt]
         exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr hWΔ_ne) (Int.natCast_dvd.mp hqΔ)
       omega
     have h12 : 12 ≤ padicValInt q W.Δ := by omega
     have h4 : 4 ≤ 4 * m := by omega
     exact ⟨dvd_trans (pow_dvd_pow (q : ℤ) h12) (padicValInt_dvd W.Δ),
       dvd_trans (pow_dvd_pow (q : ℤ) h4) hmc4⟩
 have hno_uv : ∀ q : ℕ, q.Prime → ¬ ((q : ℤ) ∣ u ∧ (q : ℤ) ∣ v) := by
   rintro q hq ⟨hqu, hqv⟩
   have hq_prime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
   have hnot_q3v : ¬ ((q : ℤ) ^ 3 ∣ v) := fun h3 => hmin' q hq ⟨hqu, h3⟩
   have hqΔ : (q : ℤ) ∣ W.Δ := by rw [hWΔ]; exact dvd_mul_of_dvd_left (dvd_pow hqv (by norm_num)) _
   have hqc4 : (q : ℤ) ∣ W.c₄ := by rw [hWc4]; exact dvd_mul_of_dvd_left hqu _
   obtain ⟨hq12, _⟩ := hq_good_or_mult q hq hqΔ hqc4
   have : Fact q.Prime := ⟨hq⟩
   have hvv : padicValInt q v ≤ 2 := by
     by_contra hgt; push Not at hgt
     have h3 : 3 ≤ padicValInt q v := by omega
     exact hnot_q3v (dvd_trans (pow_dvd_pow (q : ℤ) h3) (padicValInt_dvd v))
   have hq6_D : (q : ℤ) ^ 6 ∣ (u ^ 3 - 27 * v) := by
     have h12 : 12 ≤ padicValInt q W.Δ := by
       rw [padicValInt]
       exact (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hWΔ_ne)).mp
         (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hq12)
     have hval_split : padicValInt q W.Δ = 3 * padicValInt q v + padicValInt q (u ^ 3 - 27 * v) := by
       have hv0 : v.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hv_ne
       rw [hWΔ, padicValInt, Int.natAbs_mul, Int.natAbs_pow,
         padicValNat.mul (pow_ne_zero 3 hv0) (Int.natAbs_ne_zero.mpr hD_ne),
         show v.natAbs ^ 3 = v.natAbs * (v.natAbs * v.natAbs) by ring,
         padicValNat.mul hv0 (mul_ne_zero hv0 hv0), padicValNat.mul hv0 hv0]
       change padicValInt q v + (padicValInt q v + padicValInt q v) + padicValInt q (u ^ 3 - 27 * v) = _
       omega
     have h6 : 6 ≤ padicValInt q (u ^ 3 - 27 * v) := by omega
     exact dvd_trans (pow_dvd_pow (q : ℤ) h6) (padicValInt_dvd _)
   by_cases hq3 : q = 3
   · subst hq3
     by_cases h9u : (9 : ℤ) ∣ u
     · obtain ⟨u₁, rfl⟩ := h9u
       obtain ⟨k, hk⟩ := hq6_D
       exact hnot_q3v ⟨u₁ ^ 3 - k, by norm_num at hk ⊢; ring_nf at hk ⊢; linarith⟩
     · obtain ⟨u₁, rfl⟩ := hqu
       obtain ⟨v₁, rfl⟩ := hqv
       have h3_ndvd_u1 : ¬ ((3 : ℤ) ∣ u₁) := fun ⟨k, hk⟩ => h9u ⟨k, by rw [hk]; ring⟩
       obtain ⟨k, hk⟩ := hq6_D
       have h3u1 : (3 : ℤ) ∣ u₁ ^ 3 := ⟨v₁ + 9 * k, by norm_num at hk ⊢; ring_nf at hk ⊢; linarith⟩
       exact h3_ndvd_u1 (hq_prime.dvd_of_dvd_pow h3u1)
   · have hq3_27v : (q : ℤ) ^ 3 ∣ 27 * v := by
       have h1 : (q : ℤ) ^ 3 ∣ u ^ 3 := pow_dvd_pow_of_dvd hqu 3
       have h2 : (q : ℤ) ^ 3 ∣ (u ^ 3 - 27 * v) := dvd_trans (pow_dvd_pow (q : ℤ) (by norm_num)) hq6_D
       have : 27 * v = u ^ 3 - (u ^ 3 - 27 * v) := by ring
       rw [this]; exact dvd_sub h1 h2
     have hcop27 : IsCoprime ((q : ℤ) ^ 3) (27 : ℤ) := by
       have h3 : Nat.Coprime q 3 := hq.coprime_iff_not_dvd.mpr (fun hd =>
         hq3 (by rcases Nat.prime_three.eq_one_or_self_of_dvd q hd with h1 | h3'; exact absurd h1 hq.ne_one; exact h3'))
       exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd, Int.natAbs_pow] using h3.pow 3 3)
     exact hnot_q3v (hcop27.dvd_of_dvd_mul_left hq3_27v)
 have h3_ndvd_u : ¬ ((3 : ℤ) ∣ u) := by
   intro h3u
   have h3_ndvd_v : ¬ ((3 : ℤ) ∣ v) := fun h3v => hno_uv 3 Nat.prime_three ⟨h3u, h3v⟩
   have h3Δ : (3 : ℤ) ∣ W.Δ := by
     rw [hWΔ]; exact dvd_mul_of_dvd_right (dvd_sub (dvd_pow h3u (by norm_num)) ⟨9 * v, by ring⟩) _
   have h3c4 : (3 : ℤ) ∣ W.c₄ := by rw [hWc4]; exact dvd_mul_of_dvd_left h3u _
   obtain ⟨h3_12, h3_4⟩ := hq_good_or_mult 3 Nat.prime_three h3Δ h3c4
   by_cases h9u : (9 : ℤ) ∣ u
   · obtain ⟨u₁, rfl⟩ := h9u
     have hcop_v : IsCoprime ((3 : ℤ) ^ 4) (v ^ 3) :=
       (((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp Nat.prime_three)).mpr h3_ndvd_v).pow_right).pow_left
     have h3_4_D : (3 : ℤ) ^ 4 ∣ ((9 * u₁) ^ 3 - 27 * v) :=
       hcop_v.dvd_of_dvd_mul_left (dvd_trans (pow_dvd_pow (3 : ℤ) (by norm_num : 4 ≤ 12)) (by rwa [← hWΔ]))
     obtain ⟨k, hk⟩ := h3_4_D
     exact h3_ndvd_v ⟨9 * u₁ ^ 3 - k, by ring_nf at hk ⊢; linarith⟩
   · obtain ⟨u₁, rfl⟩ := h3u
     have h3_ndvd_u1 : ¬ ((3 : ℤ) ∣ u₁) := fun ⟨k, hk⟩ => h9u ⟨k, by rw [hk]; ring⟩
     rw [hWc4] at h3_4
     obtain ⟨k, hk⟩ := h3_4
     have h3_prod : (3 : ℤ) ∣ u₁ * (9 * u₁ ^ 3 - 8 * v) := ⟨3 * k, by norm_num at hk ⊢; ring_nf at hk ⊢; linarith⟩
     rcases (Nat.prime_iff_prime_int.mp Nat.prime_three).dvd_or_dvd h3_prod with h1 | h2
     · exact h3_ndvd_u1 h1
     · have h3_8v : (3 : ℤ) ∣ 8 * v := by obtain ⟨m, hm⟩ := h2; exact ⟨3 * u₁ ^ 3 - m, by norm_num at hm; linarith⟩
       rcases (Nat.prime_iff_prime_int.mp Nat.prime_three).dvd_or_dvd h3_8v with h8 | hv
       · omega
       · exact h3_ndvd_v hv
 have hno_other : ∀ q : ℕ, q.Prime → q ≠ p → ¬ ((q : ℤ) ∣ W.Δ) := by
   intro q hq hqp hqΔ
   have : Fact q.Prime := ⟨hq⟩
   obtain ⟨m, hmΔ, hmc4, _⟩ := wa hcond hW q hqp
   change padicValInt q W.Δ = 12 * m at hmΔ
   have hm1 : 1 ≤ m := by
     have hpos : 1 ≤ padicValInt q W.Δ := by
       rw [padicValInt]
       exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr hWΔ_ne) (Int.natCast_dvd.mp hqΔ)
     omega
   have hqc4 : (q : ℤ) ∣ W.c₄ := dvd_trans (dvd_pow_self (q : ℤ) (by omega : 4 * m ≠ 0)) hmc4
   have hq_prime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
   rw [hWΔ] at hqΔ; rw [hWc4] at hqc4
   rcases hq_prime.dvd_or_dvd hqΔ with hqv3 | hqD
   · have hqv : (q : ℤ) ∣ v := hq_prime.dvd_of_dvd_pow hqv3
     rcases hq_prime.dvd_or_dvd hqc4 with hqu | hq24
     · exact hno_uv q hq ⟨hqu, hqv⟩
     · have hqu3 : (q : ℤ) ∣ u ^ 3 := by
         have : u ^ 3 = (u ^ 3 - 24 * v) + 24 * v := by ring
         rw [this]; exact dvd_add hq24 (dvd_mul_of_dvd_right hqv 24)
       exact hno_uv q hq ⟨hq_prime.dvd_of_dvd_pow hqu3, hqv⟩
   · rcases hq_prime.dvd_or_dvd hqc4 with hqu | hq24
     · have hq27v : (q : ℤ) ∣ 27 * v := by
         have : 27 * v = u ^ 3 - (u ^ 3 - 27 * v) := by ring
         rw [this]; exact dvd_sub (dvd_pow hqu (by norm_num)) hqD
       have hq3 : q ≠ 3 := fun h => h3_ndvd_u (by rwa [h] at hqu)
       rcases hq_prime.dvd_or_dvd hq27v with h27 | hqv
       · have : (q : ℤ) ∣ 3 := hq_prime.dvd_of_dvd_pow (show (q : ℤ) ∣ 3 ^ 3 from h27)
         exact hq3 (by rcases Nat.prime_three.eq_one_or_self_of_dvd q (Int.natCast_dvd.mp this) with h1 | h3'; exact absurd h1 hq.ne_one; exact h3')
       · exact hno_uv q hq ⟨hqu, hqv⟩
     · have hq3v : (q : ℤ) ∣ 3 * v := by
         have : 3 * v = (u ^ 3 - 24 * v) - (u ^ 3 - 27 * v) := by ring
         rw [this]; exact dvd_sub hq24 hqD
       rcases hq_prime.dvd_or_dvd hq3v with hq3' | hqv
       · have hq_eq3 : q = 3 :=
           (Nat.prime_three.eq_one_or_self_of_dvd q (Int.natCast_dvd.mp hq3')).resolve_left hq.ne_one
         subst hq_eq3
         have h3u3 : (3 : ℤ) ∣ u ^ 3 := by
           have : u ^ 3 = (u ^ 3 - 27 * v) + 27 * v := by ring
           rw [this]; exact dvd_add hqD ⟨9 * v, by ring⟩
         exact h3_ndvd_u (hq_prime.dvd_of_dvd_pow h3u3)
       · have hqu3 : (q : ℤ) ∣ u ^ 3 := by
           have : u ^ 3 = (u ^ 3 - 27 * v) + 27 * v := by ring
           rw [this]; exact dvd_add hqD (dvd_mul_of_dvd_right hqv 27)
         exact hno_uv q hq ⟨hq_prime.dvd_of_dvd_pow hqu3, hqv⟩
 obtain ⟨k1, hk1⟩ := wd hv_ne hp (fun q hq hqv => by
   by_contra hne; exact hno_other q hq hne (by rw [hWΔ]; exact dvd_mul_of_dvd_left (dvd_pow hqv (by norm_num)) _))
 obtain ⟨k2, hk2⟩ := wd hD_ne hp (fun q hq hqD => by
   by_contra hne; exact hno_other q hq hne (by rw [hWΔ]; exact dvd_mul_of_dvd_right hqD _))
 have hk_disj : k1 = 0 ∨ k2 = 0 := by
   by_contra hboth; push Not at hboth
   have hpv : (p : ℤ) ∣ v := Int.natCast_dvd.mpr (by rw [hk1]; exact dvd_pow_self p hboth.1)
   have hpD : (p : ℤ) ∣ (u ^ 3 - 27 * v) := Int.natCast_dvd.mpr (by rw [hk2]; exact dvd_pow_self p hboth.2)
   have hpu3 : (p : ℤ) ∣ u ^ 3 := by
     have : u ^ 3 = (u ^ 3 - 27 * v) + 27 * v := by ring
     rw [this]; exact dvd_add hpD (dvd_mul_of_dvd_right hpv 27)
   exact hno_uv p hp ⟨(Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpu3, hpv⟩
 rcases hk_disj with hk1_0 | hk2_0
 ·
   have hv_pm1 : v = 1 ∨ v = -1 := by rw [hk1_0, pow_zero] at hk1; omega
   have hsolve_v1 : ∀ u₀ : ℤ, ¬ ((3 : ℤ) ∣ u₀) → (u₀ ^ 3 - 27).natAbs = p ^ k2 →
       u₀ = 2 ∨ u₀ = 4 := by
     intro u₀ h3u₀ hprod
     have hfac : ((u₀ - 3) * (u₀ ^ 2 + 3 * u₀ + 9)).natAbs = p ^ k2 := by
       convert hprod using 2; ring
     have hcop : IsCoprime (u₀ - 3) (u₀ ^ 2 + 3 * u₀ + 9) := by
       have hgcd_dvd : Nat.gcd (u₀ - 3).natAbs (u₀ ^ 2 + 3 * u₀ + 9).natAbs ∣ 27 := by
         have h1 : (Nat.gcd (u₀ - 3).natAbs (u₀ ^ 2 + 3 * u₀ + 9).natAbs : ℤ) ∣ (u₀ - 3) :=
           Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
         have h2 : (Nat.gcd (u₀ - 3).natAbs (u₀ ^ 2 + 3 * u₀ + 9).natAbs : ℤ) ∣ (u₀ ^ 2 + 3 * u₀ + 9) :=
           Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
         have h27 : (Nat.gcd (u₀ - 3).natAbs (u₀ ^ 2 + 3 * u₀ + 9).natAbs : ℤ) ∣ 27 := by
           have : (27 : ℤ) = (u₀ ^ 2 + 3 * u₀ + 9) - (u₀ - 3) * (u₀ + 6) := by ring
           rw [this]; exact dvd_sub h2 (dvd_mul_of_dvd_left h1 _)
         exact Int.natCast_dvd_natCast.mp h27
       obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (show _ ∣ 3 ^ 3 from hgcd_dvd)
       by_cases he0 : e = 0
       · exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using (by rw [he, he0, pow_zero] : Nat.gcd _ _ = 1))
       · exfalso
         have h3_sub : (3 : ℤ) ∣ (u₀ - 3) :=
           Int.natCast_dvd.mpr (dvd_trans (by rw [he]; exact dvd_pow_self 3 he0) (Nat.gcd_dvd_left _ _))
         exact h3u₀ (by obtain ⟨k, hk⟩ := h3_sub; exact ⟨k + 1, by linarith⟩)
     have hquad_gt : 2 ≤ (u₀ ^ 2 + 3 * u₀ + 9).natAbs := by
       have : 4 * (u₀ ^ 2 + 3 * u₀ + 9) = (2 * u₀ + 3) ^ 2 + 27 := by ring
       have : 7 ≤ u₀ ^ 2 + 3 * u₀ + 9 := by nlinarith [sq_nonneg (2 * u₀ + 3)]
       omega
     rcases wc hp hcop hfac with h1 | h2 <;> omega
   rcases hv_pm1 with hv1 | hvm1
   · rcases hsolve_v1 u h3_ndvd_u (by simpa [hv1] using hk2) with hu2 | hu4
     · exact Or.inl ⟨hu2, hv1⟩
     · exact Or.inr (Or.inr (Or.inl ⟨hu4, hv1⟩))
   · have h3neg : ¬ ((3 : ℤ) ∣ -u) := fun h => h3_ndvd_u (dvd_neg.mp h)
     have hprod_neg : ((-u) ^ 3 - 27).natAbs = p ^ k2 := by
       have : (-u) ^ 3 - 27 = -(u ^ 3 - 27 * v) := by rw [hvm1]; ring
       rw [this, Int.natAbs_neg]; exact hk2
     rcases hsolve_v1 (-u) h3neg hprod_neg with hu2 | hu4
     · exact Or.inr (Or.inl ⟨by omega, hvm1⟩)
     · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hvm1⟩)))
 ·
   have hD_pm1 : u ^ 3 - 27 * v = 1 ∨ u ^ 3 - 27 * v = -1 := by rw [hk2_0, pow_zero] at hk2; omega
   have hsolve_D1 : ∀ u₀ v₀ : ℤ, v₀ ≠ 0 → u₀ ^ 3 - 27 * v₀ = 1 → v₀.natAbs = p ^ k1 →
       (u₀ = 10 ∧ v₀ = 37) ∨ (u₀ = -8 ∧ v₀ = -19) := by
     intro u₀ v₀ hv₀ hD1 hv_pk
     have h9 : (9 : ℤ) ∣ (u₀ - 1) := by
       have h27 : (27 : ℤ) ∣ (u₀ - 1) * (u₀ ^ 2 + u₀ + 1) := ⟨v₀, by linarith⟩
       have h3_u1 : (3 : ℤ) ∣ (u₀ - 1) := by
         have : u₀ % 3 = 0 ∨ u₀ % 3 = 1 ∨ u₀ % 3 = 2 := by omega
         rcases this with h | h | h
         · exfalso; obtain ⟨k, rfl⟩ : ∃ k, u₀ = 3 * k := ⟨u₀ / 3, by omega⟩
           have : (3 * k) ^ 3 = 27 * k ^ 3 := by ring
           omega
         · omega
         · exfalso; obtain ⟨k, rfl⟩ : ∃ k, u₀ = 3 * k + 2 := ⟨u₀ / 3, by omega⟩
           have : (3 * k + 2) ^ 3 % 3 = 2 := by ring_nf; omega
           omega
       obtain ⟨t, ht⟩ := h3_u1
       have hu₀ : u₀ = 3 * t + 1 := by linarith
       have h3_fac : (3 : ℤ) ∣ t * (3 * t ^ 2 + 3 * t + 1) := by
         rw [hu₀] at hD1; exact ⟨v₀, by ring_nf at hD1 ⊢; linarith⟩
       have hcop3 : IsCoprime (3 : ℤ) (3 * t ^ 2 + 3 * t + 1) :=
         ⟨-(t ^ 2 + t), 1, by ring⟩
       have h3t : (3 : ℤ) ∣ t := hcop3.dvd_of_dvd_mul_right h3_fac
       obtain ⟨a, rfl⟩ := h3t
       exact ⟨a, by linarith⟩
     obtain ⟨a, ha⟩ := h9
     have hu₀ : u₀ = 9 * a + 1 := by linarith
     let b : ℤ := 27 * a ^ 2 + 9 * a + 1
     have hv_eq : v₀ = a * b := by
       simp only [b]; rw [hu₀] at hD1; ring_nf at hD1 ⊢; linarith
     have hcop_ab : IsCoprime a b := ⟨-(27 * a + 9), 1, by simp only [b]; ring⟩
     have hab_pk : (a * b).natAbs = p ^ k1 := by rwa [← hv_eq]
     have ha_pm1 : a = 1 ∨ a = -1 := by
       rcases wc hp hcop_ab hab_pk with ha1 | hb1
       · omega
       · exfalso
         have hb_pos : 1 ≤ b := by
           have : 4 * b = 3 * (6 * a + 1) ^ 2 + 1 := by simp only [b]; ring
           nlinarith [sq_nonneg (6 * a + 1)]
         have hb_eq1 : b = 1 := by omega
         have ha0 : a = 0 := by
           have : 9 * a * (3 * a + 1) = 0 := by simp only [b] at hb_eq1; linarith
           rcases mul_eq_zero.mp this with h1 | h2 <;> omega
         exact hv₀ (by rw [hv_eq, ha0, zero_mul])
     rcases ha_pm1 with rfl | rfl
     · exact Or.inl ⟨by omega, by simp [hv_eq, b]⟩
     · exact Or.inr ⟨by omega, by simp [hv_eq, b]⟩
   rcases hD_pm1 with hD1 | hDm1
   · rcases hsolve_D1 u v hv_ne hD1 hk1 with ⟨hu, hv⟩ | ⟨hu, hv⟩
     · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, hv⟩))))
     · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, hv⟩))))))
   · rcases hsolve_D1 (-u) (-v) (neg_ne_zero.mpr hv_ne) (by linarith) (by simpa using hk1) with ⟨hu, hv⟩ | ⟨hu, hv⟩
     · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
     · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))))
theorem w0A {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : ℕ}
   (hcond : w7 E p) {Q : E.toAffine.Point} (hQ : Q ≠ 0) (h3Q : 3 • Q = 0)
   (h19a3 : Finite WD.toAffine.Point) (h37b3 : Finite WC.toAffine.Point) :
   Finite E.toAffine.Point := by
 obtain ⟨u, v, C, hmin, hW⟩ := tate_l3 hQ h3Q
 have hneg_iso : ∀ u' v' : ℤ,
     Finite (({ a₁ := -u', a₂ := 0, a₃ := -v', a₄ := 0, a₆ := 0 } : WeierstrassCurve ℤ).baseChange ℚ).toAffine.Point →
     Finite (({ a₁ := u', a₂ := 0, a₃ := v', a₄ := 0, a₆ := 0 } : WeierstrassCurve ℤ).baseChange ℚ).toAffine.Point := by
   intro u' v' hfin
   let Cneg : VariableChange ℚ := ⟨-1, 0, 0, 0⟩
   have hiso : ({ a₁ := -u', a₂ := 0, a₃ := -v', a₄ := 0, a₆ := 0 } : WeierstrassCurve ℤ).baseChange ℚ =
       Cneg • ({ a₁ := u', a₂ := 0, a₃ := v', a₄ := 0, a₆ := 0 } : WeierstrassCurve ℤ).baseChange ℚ := by
     ext <;> simp [Cneg, WeierstrassCurve.baseChange, variableChange_a₁, variableChange_a₂,
       variableChange_a₃, variableChange_a₄, variableChange_a₆]; ring
   have h1 : Finite (Cneg • ({ a₁ := u', a₂ := 0, a₃ := v', a₄ := 0, a₆ := 0 } : WeierstrassCurve ℤ).baseChange ℚ).toAffine.Point := by
     rwa [← hiso]
   exact Finite.of_equiv _ (w6 Cneg _).symm.toEquiv
 have h2_1 : Finite (({ a₁ := 2, a₂ := 0, a₃ := 1, a₄ := 0, a₆ := 0 } : WeierstrassCurve ℤ).baseChange ℚ).toAffine.Point := by
   let C19 : VariableChange ℚ := ⟨1, 0, -1, 0⟩
   have hiso : WD = C19 • ({ a₁ := 2, a₂ := 0, a₃ := 1, a₄ := 0, a₆ := 0 } : WeierstrassCurve ℤ).baseChange ℚ := by
     ext <;> simp [WD, C19, WeierstrassCurve.baseChange, variableChange_a₁, variableChange_a₂,
       variableChange_a₃, variableChange_a₄, variableChange_a₆]; norm_num
   have h1 : Finite (C19 • ({ a₁ := 2, a₂ := 0, a₃ := 1, a₄ := 0, a₆ := 0 } : WeierstrassCurve ℤ).baseChange ℚ).toAffine.Point := by
     rwa [← hiso]
   exact Finite.of_equiv _ (w6 C19 _).symm.toEquiv
 have h4_1 : Finite (({ a₁ := 4, a₂ := 0, a₃ := 1, a₄ := 0, a₆ := 0 } : WeierstrassCurve ℤ).baseChange ℚ).toAffine.Point := by
   let C37 : VariableChange ℚ := ⟨1, -1, -2, 2⟩
   have hiso : WC = C37 • ({ a₁ := 4, a₂ := 0, a₃ := 1, a₄ := 0, a₆ := 0 } : WeierstrassCurve ℤ).baseChange ℚ := by
     ext <;> simp [WC, C37, WeierstrassCurve.baseChange, variableChange_a₁, variableChange_a₂,
       variableChange_a₃, variableChange_a₄, variableChange_a₆] <;> norm_num
   have h1 : Finite (C37 • ({ a₁ := 4, a₂ := 0, a₃ := 1, a₄ := 0, a₆ := 0 } : WeierstrassCurve ℤ).baseChange ℚ).toAffine.Point := by
     rwa [← hiso]
   exact Finite.of_equiv _ (w6 C37 _).symm.toEquiv
 have hWfin : Finite (({ a₁ := u, a₂ := 0, a₃ := v, a₄ := 0, a₆ := 0 } : WeierstrassCurve ℤ).baseChange ℚ).toAffine.Point := by
   rcases WO hcond hmin hW with
     ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
     ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
   · exact h2_1
   · exact hneg_iso (-2) (-1) (by simpa using h2_1)
   · exact h4_1
   · exact hneg_iso (-4) (-1) (by simpa using h4_1)
   · exact W4 h37b3
   · exact hneg_iso (-10) (-37) (by simpa [w0C] using W4 h37b3)
   · exact W5 h19a3
   · exact hneg_iso 8 19 (by simpa [w0D] using W5 h19a3)
 have hCE : Finite (C • E).toAffine.Point := by rwa [← hW]
 exact Finite.of_equiv _ (w6 C E).symm.toEquiv
private lemma WN {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : ℕ}
   (hcond : w7 E p) {r s : ℤ} {C : VariableChange ℚ}
   (hcop : IsCoprime r s) (hs_pos : 0 < s) (hr_ne : r ≠ 0)
   (hW : ({ a₁ := s - r, a₂ := -r * s, a₃ := -r * s ^ 2, a₄ := 0, a₆ := 0 } : WeierstrassCurve ℤ).baseChange ℚ = C • E) :
   (r = 1 ∧ s = 1) ∨ (r = -1 ∧ s = 1) ∨ (r = 11 ∧ s = 1) ∨ (r = -1 ∧ s = 11) := by
 let W : WeierstrassCurve ℤ := { a₁ := s - r, a₂ := -r * s, a₃ := -r * s ^ 2, a₄ := 0, a₆ := 0 }
 set P5 : ℤ := r ^ 2 - 11 * r * s - s ^ 2
 have hWΔ : W.Δ = r ^ 5 * s ^ 5 * P5 := by
   simp [W, P5, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
     WeierstrassCurve.b₈]; ring
 have hWc4 : W.c₄ = r ^ 4 - 12 * r ^ 3 * s + 14 * r ^ 2 * s ^ 2 + 12 * r * s ^ 3 + s ^ 4 := by
   simp [W, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
 have hWΔ_ne : W.Δ ≠ 0 := by
   intro h0
   have hCE : (C • E).Δ ≠ 0 := (C • E).coe_Δ' ▸ (C • E).Δ'.ne_zero
   have h1 : (W.Δ : ℚ) = (C • E).Δ := by rw [← hW, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]; rfl
   rw [h0, Int.cast_zero] at h1; exact hCE h1.symm
 have hP5_ne : P5 ≠ 0 := fun h0 => hWΔ_ne (by rw [hWΔ, h0, mul_zero])
 have hp : p.Prime := hcond.1
 have hno_both_Δc4 : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ W.Δ → (q : ℤ) ∣ W.c₄ → False := by
   intro q hq hqΔ hqc4
   have hq_prime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
   have hnot_rs : ¬ ((q : ℤ) ∣ r ∧ (q : ℤ) ∣ s) := by
     rintro ⟨h1, h2⟩
     obtain ⟨a, b, hab⟩ := hcop
     have hq1 : (q : ℤ) ∣ 1 := by rw [← hab]; exact dvd_add (dvd_mul_of_dvd_right h1 a) (dvd_mul_of_dvd_right h2 b)
     exact hq_prime.not_isUnit (isUnit_of_dvd_one hq1)
   have hnot_r : ¬ ((q : ℤ) ∣ r) := by
     intro hqr
     have hqs4 : (q : ℤ) ∣ s ^ 4 := by
       have : s ^ 4 = W.c₄ - r * (r ^ 3 - 12 * r ^ 2 * s + 14 * r * s ^ 2 + 12 * s ^ 3) := by
         rw [hWc4]; ring
       rw [this]; exact dvd_sub hqc4 (dvd_mul_of_dvd_left hqr _)
     exact hnot_rs ⟨hqr, hq_prime.dvd_of_dvd_pow hqs4⟩
   have hnot_s : ¬ ((q : ℤ) ∣ s) := by
     intro hqs
     have hqr4 : (q : ℤ) ∣ r ^ 4 := by
       have : r ^ 4 = W.c₄ - s * (-12 * r ^ 3 + 14 * r ^ 2 * s + 12 * r * s ^ 2 + s ^ 3) := by
         rw [hWc4]; ring
       rw [this]; exact dvd_sub hqc4 (dvd_mul_of_dvd_left hqs _)
     exact hnot_rs ⟨hq_prime.dvd_of_dvd_pow hqr4, hqs⟩
   have hqP5 : (q : ℤ) ∣ P5 := by
     rw [hWΔ] at hqΔ
     rcases hq_prime.dvd_or_dvd hqΔ with hrs | hP
     · exfalso
       rcases hq_prime.dvd_or_dvd hrs with hr5 | hs5
       · exact hnot_r (hq_prime.dvd_of_dvd_pow hr5)
       · exact hnot_s (hq_prime.dvd_of_dvd_pow hs5)
     · exact hP
   have hbez : (11 * r ^ 3 - 133 * r ^ 2 * s + 166 * r * s ^ 2 + 117 * s ^ 3) * P5 +
       (-11 * r + 122 * s) * W.c₄ = 5 * s ^ 5 := by
     simp only [P5, hWc4]; ring
   have hq5s : (q : ℤ) ∣ 5 * s ^ 5 := by
     rw [← hbez]; exact dvd_add (dvd_mul_of_dvd_right hqP5 _) (dvd_mul_of_dvd_right hqc4 _)
   have hq5 : q = 5 := by
     rcases hq_prime.dvd_or_dvd hq5s with h5 | hs5
     · exact ((by decide : Nat.Prime 5).eq_one_or_self_of_dvd q (Int.natCast_dvd.mp h5)).resolve_left hq.ne_one
     · exact absurd (hq_prime.dvd_of_dvd_pow hs5) hnot_s
   subst hq5
   have : Fact (Nat.Prime 5) := ⟨by decide⟩
   have h5_12 : (5 : ℤ) ^ 12 ∣ W.Δ := by
     by_cases h5p : 5 = p
     · subst h5p
       obtain ⟨m, hmΔ, hc4_ne, hmc4⟩ := ws hcond hW
       change 12 * m + 1 ≤ padicValInt 5 W.Δ at hmΔ
       change padicValInt 5 W.c₄ = 4 * m at hmc4
       have hm1 : 1 ≤ m := by
         have hpos : 1 ≤ padicValInt 5 W.c₄ := by
           rw [padicValInt]
           exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr hc4_ne) (Int.natCast_dvd.mp hqc4)
         omega
       have h12 : 12 ≤ padicValInt 5 W.Δ := by omega
       exact dvd_trans (pow_dvd_pow (5 : ℤ) h12) (padicValInt_dvd (p := 5) W.Δ)
     · obtain ⟨m, hmΔ, _, _⟩ := wa hcond hW 5 h5p
       change padicValInt 5 W.Δ = 12 * m at hmΔ
       have hm1 : 1 ≤ m := by
         have hpos : 1 ≤ padicValInt 5 W.Δ := by
           rw [padicValInt]
           exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr hWΔ_ne) (Int.natCast_dvd.mp hqΔ)
         omega
       have h12 : 12 ≤ padicValInt 5 W.Δ := by omega
       exact dvd_trans (pow_dvd_pow (5 : ℤ) h12) (padicValInt_dvd (p := 5) W.Δ)
   have hcop5rs : IsCoprime ((5 : ℤ) ^ 4) (r ^ 5 * s ^ 5) := by
     have h5r : IsCoprime (5 : ℤ) r := (Prime.coprime_iff_not_dvd hq_prime).mpr hnot_r
     have h5s : IsCoprime (5 : ℤ) s := (Prime.coprime_iff_not_dvd hq_prime).mpr hnot_s
     exact ((h5r.pow_right).mul_right (h5s.pow_right)).pow_left
   have h5_4_P5 : (5 : ℤ) ^ 4 ∣ P5 :=
     hcop5rs.dvd_of_dvd_mul_left (dvd_trans (pow_dvd_pow (5 : ℤ) (by norm_num : 4 ≤ 12)) (by rwa [← hWΔ]))
   have h4P5 : (625 : ℤ) ∣ (2 * r - 11 * s) ^ 2 - 125 * s ^ 2 := by
     have : (2 * r - 11 * s) ^ 2 - 125 * s ^ 2 = 4 * P5 := by simp only [P5]; ring
     rw [this]; exact dvd_mul_of_dvd_right h5_4_P5 4
   have h5_lin : (5 : ℤ) ∣ (2 * r - 11 * s) := by
     have hsq : (5 : ℤ) ∣ (2 * r - 11 * s) ^ 2 := by
       obtain ⟨k, hk⟩ := h4P5; exact ⟨25 * s ^ 2 + 125 * k, by linarith⟩
     exact hq_prime.dvd_of_dvd_pow hsq
   obtain ⟨t, ht⟩ := h5_lin
   rw [ht] at h4P5
   have h5_t : (5 : ℤ) ∣ t := by
     have hsq : (5 : ℤ) ∣ t ^ 2 := by obtain ⟨k, hk⟩ := h4P5; exact ⟨s ^ 2 + 5 * k, by linarith⟩
     exact hq_prime.dvd_of_dvd_pow hsq
   obtain ⟨t₁, rfl⟩ := h5_t
   have h5_s2 : (5 : ℤ) ∣ s ^ 2 := by obtain ⟨k, hk⟩ := h4P5; exact ⟨t₁ ^ 2 - k, by ring_nf at hk ⊢; linarith⟩
   exact hnot_s (hq_prime.dvd_of_dvd_pow h5_s2)
 have hno_other : ∀ q : ℕ, q.Prime → q ≠ p → ¬ ((q : ℤ) ∣ W.Δ) := by
   intro q hq hqp hqΔ
   have : Fact q.Prime := ⟨hq⟩
   obtain ⟨m, hmΔ, hmc4, _⟩ := wa hcond hW q hqp
   change padicValInt q W.Δ = 12 * m at hmΔ
   have hm1 : 1 ≤ m := by
     have hpos : 1 ≤ padicValInt q W.Δ := by
       rw [padicValInt]
       exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr hWΔ_ne) (Int.natCast_dvd.mp hqΔ)
     omega
   exact hno_both_Δc4 q hq hqΔ (dvd_trans (dvd_pow_self (q : ℤ) (by omega : 4 * m ≠ 0)) hmc4)
 obtain ⟨kr, hkr⟩ := wd hr_ne hp (fun q hq hqr => by
   by_contra hne; exact hno_other q hq hne (by rw [hWΔ]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow hqr (by norm_num)) _) _))
 obtain ⟨ks, hks⟩ := wd hs_pos.ne' hp (fun q hq hqs => by
   by_contra hne; exact hno_other q hq hne (by rw [hWΔ]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hqs (by norm_num)) _) _))
 obtain ⟨kP, hkP⟩ := wd hP5_ne hp (fun q hq hqP => by
   by_contra hne; exact hno_other q hq hne (by rw [hWΔ]; exact dvd_mul_of_dvd_right hqP _))
 have hcop_rP : IsCoprime r P5 := by
   obtain ⟨a, b, hab⟩ := hcop.pow_right (n := 2)
   exact ⟨a + b * (r - 11 * s), -b, by simp only [P5]; linear_combination hab⟩
 have hcop_sP : IsCoprime s P5 := by
   obtain ⟨a, b, hab⟩ := hcop.symm.pow_right (n := 2)
   exact ⟨a + b * (11 * r + s), b, by simp only [P5]; linear_combination hab⟩
 have hnot_two : ∀ {x y : ℤ} {a b : ℕ}, IsCoprime x y → x.natAbs = p ^ a → y.natAbs = p ^ b →
     a = 0 ∨ b = 0 := by
   intro x y a b hxy ha hb
   by_contra hboth; push Not at hboth
   have hpx : (p : ℤ) ∣ x := Int.natCast_dvd.mpr (by rw [ha]; exact dvd_pow_self p hboth.1)
   have hpy : (p : ℤ) ∣ y := Int.natCast_dvd.mpr (by rw [hb]; exact dvd_pow_self p hboth.2)
   obtain ⟨u, v, huv⟩ := hxy
   have hp1 : (p : ℤ) ∣ 1 := by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hpx u) (dvd_mul_of_dvd_right hpy v)
   exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_one hp1)
 have hcases : (r.natAbs = 1 ∧ s = 1) ∨ (P5.natAbs = 1 ∧ s = 1) ∨ (P5.natAbs = 1 ∧ r.natAbs = 1) := by
   rcases hnot_two hcop hkr hks with hkr0 | hks0
   · rcases hnot_two hcop_sP hks hkP with hks0' | hkP0
     · left; exact ⟨by rw [hkr, hkr0, pow_zero], by rw [hks0', pow_zero] at hks; omega⟩
     · right; right; exact ⟨by rw [hkP, hkP0, pow_zero], by rw [hkr, hkr0, pow_zero]⟩
   · rcases hnot_two hcop_rP hkr hkP with hkr0' | hkP0
     · left; exact ⟨by rw [hkr, hkr0', pow_zero], by rw [hks0, pow_zero] at hks; omega⟩
     · right; left; exact ⟨by rw [hkP, hkP0, pow_zero], by rw [hks0, pow_zero] at hks; omega⟩
 have hno129 : ∀ z : ℤ, z ^ 2 - 11 * z - 2 ≠ 0 := by
   intro z h
   have h129 : (2 * z - 11) ^ 2 = 129 := by linear_combination 4 * h
   have hge : 12 ≤ (2 * z - 11).natAbs ∨ (2 * z - 11).natAbs ≤ 11 := by omega
   rcases hge with h1 | h2
   · have h1' : (12 : ℤ) ≤ ((2 * z - 11).natAbs : ℤ) := by exact_mod_cast h1
     have : 144 ≤ (2 * z - 11) ^ 2 := by nlinarith [Int.natAbs_sq (2 * z - 11)]
     omega
   · have h2' : ((2 * z - 11).natAbs : ℤ) ≤ 11 := by exact_mod_cast h2
     have : (2 * z - 11) ^ 2 ≤ 121 := by nlinarith [Int.natAbs_sq (2 * z - 11)]
     omega
 rcases hcases with ⟨hr1, hs1⟩ | ⟨hP1, hs1⟩ | ⟨hP1, hr1⟩
 · have : r = 1 ∨ r = -1 := by omega
   rcases this with hr | hr
   · exact Or.inl ⟨hr, hs1⟩
   · exact Or.inr (Or.inl ⟨hr, hs1⟩)
 · have hpm : r ^ 2 - 11 * r - 1 = 1 ∨ r ^ 2 - 11 * r - 1 = -1 := by
     simp only [P5, hs1] at hP1; omega
   rcases hpm with h1 | hm1
   · exact absurd (by linarith : r ^ 2 - 11 * r - 2 = 0) (hno129 r)
   · have : r * (r - 11) = 0 := by linarith
     rcases mul_eq_zero.mp this with hr0 | hr11
     · exact absurd hr0 hr_ne
     · exact Or.inr (Or.inr (Or.inl ⟨by linarith, hs1⟩))
 · have : r = 1 ∨ r = -1 := by omega
   rcases this with hr | hr
   · exfalso
     have : 1 - 11 * s - s ^ 2 = 1 ∨ 1 - 11 * s - s ^ 2 = -1 := by
       simp only [P5, hr] at hP1; omega
     rcases this with h | h <;> nlinarith
   · have hpm : 1 + 11 * s - s ^ 2 = 1 ∨ 1 + 11 * s - s ^ 2 = -1 := by
       simp only [P5, hr] at hP1; omega
     rcases hpm with h1 | hm1
     · have : s * (11 - s) = 0 := by linarith
       rcases mul_eq_zero.mp this with hs0 | hs11
       · omega
       · exact Or.inr (Or.inr (Or.inr ⟨hr, by linarith⟩))
     · exact absurd (by linarith : s ^ 2 - 11 * s - 2 = 0) (hno129 s)
theorem w0z {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : ℕ}
   (hcond : w7 E p) {Q : E.toAffine.Point} (hQ : Q ≠ 0) (h5Q : 5 • Q = 0)
   (h11a3 : Finite Wu.toAffine.Point) :
   Finite E.toAffine.Point := by
 obtain ⟨r, s, C, hcop, hs_pos, hr_ne, hW⟩ := tate_l5 hQ h5Q
 have h11a1 : Finite w0c.toAffine.Point := WI h11a3
 have hWfin : Finite (({ a₁ := s - r, a₂ := -r * s, a₃ := -r * s ^ 2, a₄ := 0, a₆ := 0 } : WeierstrassCurve ℤ).baseChange ℚ).toAffine.Point := by
   rcases WN hcond hcop hs_pos hr_ne hW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
   · let C1 : VariableChange ℚ := ⟨1, 0, 0, 1⟩
     have hiso : Wu = C1 • ({ a₁ := 1 - 1, a₂ := -1 * 1, a₃ := -1 * 1 ^ 2, a₄ := 0, a₆ := 0 } : WeierstrassCurve ℤ).baseChange ℚ := by
       ext <;> simp [Wu, C1, WeierstrassCurve.baseChange, variableChange_a₁, variableChange_a₂,
         variableChange_a₃, variableChange_a₄, variableChange_a₆]; norm_num
     have h1 : Finite (C1 • ({ a₁ := 1 - 1, a₂ := -1 * 1, a₃ := -1 * 1 ^ 2, a₄ := 0, a₆ := 0 } : WeierstrassCurve ℤ).baseChange ℚ).toAffine.Point := by
       rwa [← hiso]
     exact Finite.of_equiv _ (w6 C1 _).symm.toEquiv
   · let C2 : VariableChange ℚ := ⟨1, -1, -1, 1⟩
     have hiso : Wu = C2 • ({ a₁ := 1 - -1, a₂ := - -1 * 1, a₃ := - -1 * 1 ^ 2, a₄ := 0, a₆ := 0 } : WeierstrassCurve ℤ).baseChange ℚ := by
       ext <;> simp [Wu, C2, WeierstrassCurve.baseChange, variableChange_a₁, variableChange_a₂,
         variableChange_a₃, variableChange_a₄, variableChange_a₆] <;> norm_num
     have h1 : Finite (C2 • ({ a₁ := 1 - -1, a₂ := - -1 * 1, a₃ := - -1 * 1 ^ 2, a₄ := 0, a₆ := 0 } : WeierstrassCurve ℤ).baseChange ℚ).toAffine.Point := by
       rwa [← hiso]
     exact Finite.of_equiv _ (w6 C2 _).symm.toEquiv
   · have heq : ({ a₁ := 1 - 11, a₂ := -11 * 1, a₃ := -11 * 1 ^ 2, a₄ := 0, a₆ := 0 } : WeierstrassCurve ℤ).baseChange ℚ = w0c := by
       ext <;> simp [w0c, WeierstrassCurve.baseChange]
     rwa [heq]
   · let C4 : VariableChange ℚ := ⟨1, -11, -11, 0⟩
     have hiso : w0c = C4 • ({ a₁ := 11 - -1, a₂ := - -1 * 11, a₃ := - -1 * 11 ^ 2, a₄ := 0, a₆ := 0 } : WeierstrassCurve ℤ).baseChange ℚ := by
       ext <;> simp [w0c, C4, WeierstrassCurve.baseChange, variableChange_a₁, variableChange_a₂,
         variableChange_a₃, variableChange_a₄, variableChange_a₆] <;> norm_num
     have h1 : Finite (C4 • ({ a₁ := 11 - -1, a₂ := - -1 * 11, a₃ := - -1 * 11 ^ 2, a₄ := 0, a₆ := 0 } : WeierstrassCurve ℤ).baseChange ℚ).toAffine.Point := by
       rwa [← hiso]
     exact Finite.of_equiv _ (w6 C4 _).symm.toEquiv
 have hCE : Finite (C • E).toAffine.Point := by rwa [← hW]
 exact Finite.of_equiv _ (w6 C E).symm.toEquiv
end L3L5Classification
end S6
section S7
structure CR (c₂ c₁ c₀ : ℤ) where
 a : ℤ
 b : ℤ
 c : ℤ
namespace CR
variable {c₂ c₁ c₀ : ℤ}
lemma ext {x y : CR c₂ c₁ c₀} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) :
   x = y := by
 cases x; cases y; congr
instance : DecidableEq (CR c₂ c₁ c₀) := fun x y =>
 if h : x.a = y.a ∧ x.b = y.b ∧ x.c = y.c then
   isTrue (CR.ext h.1 h.2.1 h.2.2)
 else
   isFalse (fun hxy => h ⟨congr_arg CR.a hxy, congr_arg CR.b hxy, congr_arg CR.c hxy⟩)
def zero : CR c₂ c₁ c₀ := ⟨0, 0, 0⟩
def one : CR c₂ c₁ c₀ := ⟨1, 0, 0⟩
def add (x y : CR c₂ c₁ c₀) : CR c₂ c₁ c₀ := ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩
def neg (x : CR c₂ c₁ c₀) : CR c₂ c₁ c₀ := ⟨-x.a, -x.b, -x.c⟩
def sub (x y : CR c₂ c₁ c₀) : CR c₂ c₁ c₀ := ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩
def mul (x y : CR c₂ c₁ c₀) : CR c₂ c₁ c₀ :=
 let d0 := x.a * y.a
 let d1 := x.a * y.b + x.b * y.a
 let d2 := x.a * y.c + x.b * y.b + x.c * y.a
 let d3 := x.b * y.c + x.c * y.b
 let d4 := x.c * y.c
 ⟨d0 - c₀ * d3 + c₀ * c₂ * d4,
  d1 - c₁ * d3 + (c₁ * c₂ - c₀) * d4,
  d2 - c₂ * d3 + (c₂ * c₂ - c₁) * d4⟩
instance : Zero (CR c₂ c₁ c₀) := ⟨CR.zero⟩
instance : One (CR c₂ c₁ c₀) := ⟨CR.one⟩
instance : Add (CR c₂ c₁ c₀) := ⟨CR.add⟩
instance : Neg (CR c₂ c₁ c₀) := ⟨CR.neg⟩
instance : Sub (CR c₂ c₁ c₀) := ⟨CR.sub⟩
instance : Mul (CR c₂ c₁ c₀) := ⟨CR.mul⟩
@[simp] lemma zero_a : (0 : CR c₂ c₁ c₀).a = 0 := rfl
@[simp] lemma zero_b : (0 : CR c₂ c₁ c₀).b = 0 := rfl
@[simp] lemma zero_c : (0 : CR c₂ c₁ c₀).c = 0 := rfl
@[simp] lemma one_a : (1 : CR c₂ c₁ c₀).a = 1 := rfl
@[simp] lemma one_b : (1 : CR c₂ c₁ c₀).b = 0 := rfl
@[simp] lemma one_c : (1 : CR c₂ c₁ c₀).c = 0 := rfl
@[simp] lemma add_a (x y : CR c₂ c₁ c₀) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : CR c₂ c₁ c₀) : (x + y).b = x.b + y.b := rfl
@[simp] lemma add_c (x y : CR c₂ c₁ c₀) : (x + y).c = x.c + y.c := rfl
@[simp] lemma neg_a (x : CR c₂ c₁ c₀) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : CR c₂ c₁ c₀) : (-x).b = -x.b := rfl
@[simp] lemma neg_c (x : CR c₂ c₁ c₀) : (-x).c = -x.c := rfl
@[simp] lemma sub_a (x y : CR c₂ c₁ c₀) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_b (x y : CR c₂ c₁ c₀) : (x - y).b = x.b - y.b := rfl
@[simp] lemma sub_c (x y : CR c₂ c₁ c₀) : (x - y).c = x.c - y.c := rfl
@[simp] lemma mul_a (x y : CR c₂ c₁ c₀) :
   (x * y).a = x.a * y.a - c₀ * (x.b * y.c + x.c * y.b) + c₀ * c₂ * (x.c * y.c) := rfl
@[simp] lemma mul_b (x y : CR c₂ c₁ c₀) :
   (x * y).b = (x.a * y.b + x.b * y.a) - c₁ * (x.b * y.c + x.c * y.b) +
     (c₁ * c₂ - c₀) * (x.c * y.c) := rfl
@[simp] lemma mul_c (x y : CR c₂ c₁ c₀) :
   (x * y).c = (x.a * y.c + x.b * y.b + x.c * y.a) - c₂ * (x.b * y.c + x.c * y.b) +
     (c₂ * c₂ - c₁) * (x.c * y.c) := rfl
instance : CommRing (CR c₂ c₁ c₀) where
 add_assoc x y z := CR.ext (by simp [add_assoc]) (by simp [add_assoc]) (by simp [add_assoc])
 zero_add x := CR.ext (by simp) (by simp) (by simp)
 add_zero x := CR.ext (by simp) (by simp) (by simp)
 add_comm x y := CR.ext (by simp [add_comm]) (by simp [add_comm]) (by simp [add_comm])
 nsmul := nsmulRec
 zsmul := zsmulRec
 neg_add_cancel x := CR.ext (by simp) (by simp) (by simp)
 sub_eq_add_neg x y := CR.ext (by simp [sub_eq_add_neg]) (by simp [sub_eq_add_neg]) (by simp [sub_eq_add_neg])
 mul_assoc x y z := CR.ext (by simp; ring) (by simp; ring) (by simp; ring)
 one_mul x := CR.ext (by simp) (by simp) (by simp)
 mul_one x := CR.ext (by simp) (by simp) (by simp)
 mul_comm x y := CR.ext (by simp; ring) (by simp; ring) (by simp; ring)
 left_distrib x y z := CR.ext (by simp; ring) (by simp; ring) (by simp; ring)
 right_distrib x y z := CR.ext (by simp; ring) (by simp; ring) (by simp; ring)
 zero_mul x := CR.ext (by simp) (by simp) (by simp)
 mul_zero x := CR.ext (by simp) (by simp) (by simp)
 natCast n := ⟨(n : ℤ), 0, 0⟩
 natCast_zero := rfl
 natCast_succ n := CR.ext (by simp) (by simp) (by simp)
 intCast n := ⟨n, 0, 0⟩
 intCast_ofNat _ := rfl
 intCast_negSucc n := CR.ext (by change Int.negSucc n = -((n + 1 : ℕ) : ℤ); omega) rfl rfl
instance : Nontrivial (CR c₂ c₁ c₀) :=
 ⟨⟨1, 0, fun h => by have := congr_arg CR.a h; norm_num at this⟩⟩
@[simp] lemma intCast_a (n : ℤ) : ((n : CR c₂ c₁ c₀)).a = n := rfl
@[simp] lemma intCast_b (n : ℤ) : ((n : CR c₂ c₁ c₀)).b = 0 := rfl
@[simp] lemma intCast_c (n : ℤ) : ((n : CR c₂ c₁ c₀)).c = 0 := rfl
@[simp] lemma natCast_a (n : ℕ) : ((n : CR c₂ c₁ c₀)).a = (n : ℤ) := rfl
@[simp] lemma natCast_b (n : ℕ) : ((n : CR c₂ c₁ c₀)).b = 0 := rfl
@[simp] lemma natCast_c (n : ℕ) : ((n : CR c₂ c₁ c₀)).c = 0 := rfl
@[simp] lemma ofNat_a (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : CR c₂ c₁ c₀).a = OfNat.ofNat n := rfl
@[simp] lemma ofNat_b (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : CR c₂ c₁ c₀).b = 0 := rfl
@[simp] lemma ofNat_c (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : CR c₂ c₁ c₀).c = 0 := rfl
def norm (x : CR c₂ c₁ c₀) : ℤ :=
 x.a * x.a * x.a - x.a * x.a * x.b * c₂ - 2 * x.a * x.a * x.c * c₁ + x.a * x.a * x.c * (c₂ * c₂) +
 x.a * (x.b * x.b) * c₁ + 3 * x.a * x.b * x.c * c₀ - x.a * x.b * x.c * c₁ * c₂ -
 2 * x.a * (x.c * x.c) * c₀ * c₂ + x.a * (x.c * x.c) * (c₁ * c₁) - x.b * x.b * x.b * c₀ +
 x.b * x.b * x.c * c₀ * c₂ - x.b * (x.c * x.c) * c₀ * c₁ + x.c * x.c * x.c * (c₀ * c₀)
def adj (x : CR c₂ c₁ c₀) : CR c₂ c₁ c₀ :=
 ⟨x.a ^ 2 - x.a * x.b * c₂ - 2 * x.a * x.c * c₁ + x.a * x.c * c₂ ^ 2 +
    x.b ^ 2 * c₁ + x.b * x.c * c₀ - x.b * x.c * c₁ * c₂ - x.c ^ 2 * c₀ * c₂ + x.c ^ 2 * c₁ ^ 2,
  -x.a * x.b + x.b ^ 2 * c₂ - x.b * x.c * c₂ ^ 2 - x.c ^ 2 * c₀ + x.c ^ 2 * c₁ * c₂,
  -x.a * x.c + x.b ^ 2 - x.b * x.c * c₂ + x.c ^ 2 * c₁⟩
lemma norm_zero : (0 : CR c₂ c₁ c₀).norm = 0 := by simp [norm]
lemma norm_one : (1 : CR c₂ c₁ c₀).norm = 1 := by simp [norm]
lemma norm_neg (x : CR c₂ c₁ c₀) : (-x).norm = -x.norm := by simp [norm]; ring
lemma norm_intCast (n : ℤ) : ((n : CR c₂ c₁ c₀)).norm = n ^ 3 := by simp [norm]; ring
private def mulMat (x : CR c₂ c₁ c₀) : Matrix (Fin 3) (Fin 3) ℤ :=
 Matrix.of ![
   ![x.a, -c₀ * x.c, -c₀ * x.b + c₀ * c₂ * x.c],
   ![x.b, x.a - c₁ * x.c, -c₁ * x.b + (c₁ * c₂ - c₀) * x.c],
   ![x.c, x.b - c₂ * x.c, x.a - c₂ * x.b + (c₂ * c₂ - c₁) * x.c]
 ]
private lemma mulMat_det (x : CR c₂ c₁ c₀) : (mulMat x).det = x.norm := by
 simp [mulMat, Matrix.det_fin_three, norm]; ring
private lemma mulMat_mul (x y : CR c₂ c₁ c₀) : mulMat (x * y) = mulMat x * mulMat y := by
 ext i j
 fin_cases i <;> fin_cases j <;>
   (simp [mulMat, Matrix.mul_apply, Fin.sum_univ_three, mul_a, mul_b, mul_c]; ring)
lemma norm_mul (x y : CR c₂ c₁ c₀) : (x * y).norm = x.norm * y.norm := by
 rw [← mulMat_det, ← mulMat_det, ← mulMat_det, mulMat_mul, Matrix.det_mul]
lemma norm_pow (x : CR c₂ c₁ c₀) (n : ℕ) : (x ^ n).norm = x.norm ^ n := by
 induction n with
 | zero => simp [norm_one]
 | succ n ih => rw [pow_succ, pow_succ, norm_mul, ih]
lemma mul_adj (x : CR c₂ c₁ c₀) : x * x.adj = (x.norm : CR c₂ c₁ c₀) := by
 apply CR.ext <;> simp only [adj, norm, mul_a, mul_b, mul_c, intCast_a, intCast_b, intCast_c] <;> ring
lemma isUnit_iff (x : CR c₂ c₁ c₀) : IsUnit x ↔ x.norm = 1 ∨ x.norm = -1 := by
 constructor
 · rintro ⟨⟨u, v, huv, _⟩, rfl⟩
   have h := congr_arg CR.norm huv
   rw [norm_mul, norm_one] at h
   rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
   · exact Or.inl h1
   · exact Or.inr h1
 · rintro (h | h)
   · refine ⟨⟨x, x.adj, ?_, ?_⟩, rfl⟩
     · rw [mul_adj, h]; rfl
     · rw [mul_comm, mul_adj, h]; rfl
   · refine ⟨⟨x, -x.adj, ?_, ?_⟩, rfl⟩
     · rw [mul_neg, mul_adj, h]; apply CR.ext <;> simp
     · rw [neg_mul, mul_comm, mul_adj, h]; apply CR.ext <;> simp
def eR (r : ℝ) (x : CR c₂ c₁ c₀) : ℝ :=
 (x.a : ℝ) + (x.b : ℝ) * r + (x.c : ℝ) * r ^ 2
@[simp] lemma evalR_zero (r : ℝ) : eR r (0 : CR c₂ c₁ c₀) = 0 := by simp [eR]
@[simp] lemma eR1 (r : ℝ) : eR r (1 : CR c₂ c₁ c₀) = 1 := by simp [eR]
@[simp] lemma eRi (r : ℝ) (n : ℤ) : eR r (n : CR c₂ c₁ c₀) = (n : ℝ) := by simp [eR]
@[simp] lemma evalR_add (r : ℝ) (x y : CR c₂ c₁ c₀) :
   eR r (x + y) = eR r x + eR r y := by simp [eR]; ring
@[simp] lemma evalR_neg (r : ℝ) (x : CR c₂ c₁ c₀) :
   eR r (-x) = -eR r x := by simp [eR]; ring
@[simp] lemma eRs (r : ℝ) (x y : CR c₂ c₁ c₀) :
   eR r (x - y) = eR r x - eR r y := by simp [eR]; ring
lemma eRm {r : ℝ} (hr : r ^ 3 + (c₂ : ℝ) * r ^ 2 + (c₁ : ℝ) * r + (c₀ : ℝ) = 0)
   (x y : CR c₂ c₁ c₀) :
   eR r (x * y) = eR r x * eR r y := by
 simp only [eR, mul_a, mul_b, mul_c]
 push_cast
 linear_combination -((x.b : ℝ) * (y.c : ℝ) + (x.c : ℝ) * (y.b : ℝ) +
   (x.c : ℝ) * (y.c : ℝ) * (r - (c₂ : ℝ))) * hr
lemma eRp {r : ℝ} (hr : r ^ 3 + (c₂ : ℝ) * r ^ 2 + (c₁ : ℝ) * r + (c₀ : ℝ) = 0)
   (x : CR c₂ c₁ c₀) (n : ℕ) :
   eR r (x ^ n) = eR r x ^ n := by
 induction n with
 | zero => simp
 | succ n ih => rw [pow_succ, pow_succ, eRm hr, ih]
def uP (u u_inv : CR c₂ c₁ c₀) : ℤ → CR c₂ c₁ c₀
 | Int.ofNat n => u ^ n
 | Int.negSucc n => u_inv ^ (n + 1)
@[simp] lemma unitZPow_ofNat (u u_inv : CR c₂ c₁ c₀) (n : ℕ) :
   uP u u_inv (n : ℤ) = u ^ n := rfl
@[simp] lemma unitZPow_negSucc (u u_inv : CR c₂ c₁ c₀) (n : ℕ) :
   uP u u_inv (Int.negSucc n) = u_inv ^ (n + 1) := rfl
lemma uPa {u u_inv : CR c₂ c₁ c₀} (hinv : u * u_inv = 1) (m n : ℤ) :
   uP u u_inv (m + n) = uP u u_inv m * uP u u_inv n := by
 have h1 : ∀ a b : ℕ, u ^ a * u_inv ^ b = uP u u_inv ((a : ℤ) - (b : ℤ)) := by
   intro a b
   induction a generalizing b with
   | zero =>
     cases b with
     | zero => simp [uP]
     | succ b =>
       have h : ((0 : ℕ) : ℤ) - ((b + 1 : ℕ) : ℤ) = Int.negSucc b := by rw [Int.negSucc_eq]; omega
       rw [h]; simp
   | succ a ih =>
     cases b with
     | zero =>
       rw [Nat.cast_zero, sub_zero, unitZPow_ofNat, pow_zero, mul_one]
     | succ b =>
       have hstep : u ^ (a + 1) * u_inv ^ (b + 1) = u ^ a * u_inv ^ b := by
         calc u ^ (a + 1) * u_inv ^ (b + 1)
             = (u ^ a * u_inv ^ b) * (u * u_inv) := by ring
           _ = u ^ a * u_inv ^ b := by rw [hinv, mul_one]
       rw [hstep, ih b]
       congr 1; omega
 have h2 : ∀ a b : ℕ, u_inv ^ a * u ^ b = uP u u_inv ((b : ℤ) - (a : ℤ)) := by
   intro a b; rw [mul_comm, h1]
 cases m with
 | ofNat a =>
   cases n with
   | ofNat b =>
     change uP u u_inv ((a : ℤ) + (b : ℤ)) = u ^ a * u ^ b
     rw [← Nat.cast_add, unitZPow_ofNat, pow_add]
   | negSucc b =>
     change uP u u_inv ((a : ℤ) + Int.negSucc b) = u ^ a * u_inv ^ (b + 1)
     rw [Int.negSucc_eq, ← Nat.cast_succ, ← sub_eq_add_neg]
     exact (h1 a (b + 1)).symm
 | negSucc a =>
   cases n with
   | ofNat b =>
     change uP u u_inv (Int.negSucc a + (b : ℤ)) = u_inv ^ (a + 1) * u ^ b
     rw [Int.negSucc_eq, ← Nat.cast_succ, add_comm, ← sub_eq_add_neg]
     exact (h2 (a + 1) b).symm
   | negSucc b =>
     have h : Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) := by
       rw [Int.negSucc_eq, Int.negSucc_eq, Int.negSucc_eq]; omega
     rw [h]; simp only [unitZPow_negSucc, ← pow_add]; congr 1; omega
lemma uPz (u u_inv : CR c₂ c₁ c₀) : uP u u_inv 0 = 1 := rfl
lemma nU {u u_inv : CR c₂ c₁ c₀} (hinv : u * u_inv = 1) (k : ℤ) :
   (uP u u_inv k).norm = 1 ∨ (uP u u_inv k).norm = -1 := by
 have hprod : u.norm * u_inv.norm = 1 := by rw [← norm_mul, hinv, norm_one]
 rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
 · cases k with
   | ofNat n => left; simp [uP, norm_pow, h1]
   | negSucc n => left; simp [uP, norm_pow, h2]
 · cases k with
   | ofNat n =>
     simp only [uP, norm_pow, h1]
     rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
     · left; rw [← two_mul, pow_mul]; norm_num
     · right; rw [pow_succ, pow_mul]; norm_num
   | negSucc n =>
     simp only [uP, norm_pow, h2]
     rcases Nat.even_or_odd (n + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
     · left; rw [hm, ← two_mul, pow_mul]; norm_num
     · right; rw [hm, pow_succ, pow_mul]; norm_num
lemma eRu {r : ℝ} (hr : r ^ 3 + (c₂ : ℝ) * r ^ 2 + (c₁ : ℝ) * r + (c₀ : ℝ) = 0)
   {u u_inv : CR c₂ c₁ c₀} (hinv : u * u_inv = 1) (k : ℤ) :
   |eR r (uP u u_inv k)| = |eR r u| ^ k := by
 have h1 : eR r u * eR r u_inv = 1 := by
   rw [← eRm hr, hinv, eR1]
 have hu_ne : eR r u ≠ 0 := left_ne_zero_of_mul_eq_one h1
 have hinv_eq : eR r u_inv = (eR r u)⁻¹ := eq_inv_of_mul_eq_one_right h1
 cases k with
 | ofNat n =>
   simp [uP, eRp hr, abs_pow]
 | negSucc n =>
   rw [unitZPow_negSucc, eRp hr, hinv_eq, abs_pow, abs_inv, inv_pow,
     Int.negSucc_eq, ← Nat.cast_succ, zpow_neg, zpow_natCast]
lemma nZ (p : ℕ) (hp : 1 < p)
   (hcheck : ∀ a b c : Fin p,
     (CR.norm (c₂ := c₂) (c₁ := c₁) (c₀ := c₀) ⟨a.val, b.val, c.val⟩) % (p : ℤ) = 0 →
     a.val = 0 ∧ b.val = 0 ∧ c.val = 0) :
   ∀ x : CR c₂ c₁ c₀, x.norm = 0 → x = 0 := by
 suffices ∀ s : ℕ, ∀ x : CR c₂ c₁ c₀,
     x.a.natAbs + x.b.natAbs + x.c.natAbs = s → x.norm = 0 → x = 0 from
   fun x hx => this _ x rfl hx
 intro s
 induction s using Nat.strong_induction_on with
 | h s ih =>
   intro x hs hx
   by_cases hx0 : x = 0
   · exact hx0
   have hp_pos : (0 : ℤ) < (p : ℤ) := by omega
   let ra : ℤ := x.a % (p : ℤ)
   let rb : ℤ := x.b % (p : ℤ)
   let rc : ℤ := x.c % (p : ℤ)
   have hra0 : 0 ≤ ra := Int.emod_nonneg x.a hp_pos.ne'
   have hrb0 : 0 ≤ rb := Int.emod_nonneg x.b hp_pos.ne'
   have hrc0 : 0 ≤ rc := Int.emod_nonneg x.c hp_pos.ne'
   have hra_lt : ra.toNat < p := by have := Int.emod_lt_of_pos x.a hp_pos; omega
   have hrb_lt : rb.toNat < p := by have := Int.emod_lt_of_pos x.b hp_pos; omega
   have hrc_lt : rc.toNat < p := by have := Int.emod_lt_of_pos x.c hp_pos; omega
   let fa : Fin p := ⟨ra.toNat, hra_lt⟩
   let fb : Fin p := ⟨rb.toNat, hrb_lt⟩
   let fc : Fin p := ⟨rc.toNat, hrc_lt⟩
   have hxa : x.a = (p : ℤ) * (x.a / (p : ℤ)) + (fa.val : ℤ) := by
     have : (fa.val : ℤ) = ra := by simp only [fa]; omega
     rw [this]; exact (Int.mul_ediv_add_emod x.a (p : ℤ)).symm
   have hxb : x.b = (p : ℤ) * (x.b / (p : ℤ)) + (fb.val : ℤ) := by
     have : (fb.val : ℤ) = rb := by simp only [fb]; omega
     rw [this]; exact (Int.mul_ediv_add_emod x.b (p : ℤ)).symm
   have hxc : x.c = (p : ℤ) * (x.c / (p : ℤ)) + (fc.val : ℤ) := by
     have : (fc.val : ℤ) = rc := by simp only [fc]; omega
     rw [this]; exact (Int.mul_ediv_add_emod x.c (p : ℤ)).symm
   have hdiv_norm : (p : ℤ) ∣ CR.norm (c₂ := c₂) (c₁ := c₁) (c₀ := c₀) ⟨fa.val, fb.val, fc.val⟩ := by
     have hdiff : (p : ℤ) ∣ (x.norm - CR.norm (c₂ := c₂) (c₁ := c₁) (c₀ := c₀) ⟨fa.val, fb.val, fc.val⟩) := by
       set qa := x.a / (p : ℤ)
       set qb := x.b / (p : ℤ)
       set qc := x.c / (p : ℤ)
       have : x = ⟨(p : ℤ) * qa + fa.val, (p : ℤ) * qb + fb.val, (p : ℤ) * qc + fc.val⟩ :=
         CR.ext hxa hxb hxc
       rw [this]
       simp only [norm]
       refine ⟨(qa ^ 3 * (p : ℤ) ^ 2 + 3 * qa ^ 2 * (p : ℤ) * fa.val + 3 * qa * (fa.val : ℤ) ^ 2) -
         (qa ^ 2 * qb * (p : ℤ) ^ 2 + 2 * qa * qb * (p : ℤ) * fa.val + qa ^ 2 * (p : ℤ) * fb.val +
           qb * (fa.val : ℤ) ^ 2 + 2 * qa * fa.val * fb.val) * c₂ -
         2 * (qa ^ 2 * qc * (p : ℤ) ^ 2 + 2 * qa * qc * (p : ℤ) * fa.val + qa ^ 2 * (p : ℤ) * fc.val +
           qc * (fa.val : ℤ) ^ 2 + 2 * qa * fa.val * fc.val) * c₁ +
         (qa ^ 2 * qc * (p : ℤ) ^ 2 + 2 * qa * qc * (p : ℤ) * fa.val + qa ^ 2 * (p : ℤ) * fc.val +
           qc * (fa.val : ℤ) ^ 2 + 2 * qa * fa.val * fc.val) * c₂ ^ 2 +
         (qa * qb ^ 2 * (p : ℤ) ^ 2 + 2 * qa * qb * (p : ℤ) * fb.val + qb ^ 2 * (p : ℤ) * fa.val +
           qa * (fb.val : ℤ) ^ 2 + 2 * qb * fa.val * fb.val) * c₁ +
         3 * (qa * qb * qc * (p : ℤ) ^ 2 + qa * qb * (p : ℤ) * fc.val + qa * qc * (p : ℤ) * fb.val +
           qb * qc * (p : ℤ) * fa.val + qa * fb.val * fc.val + qb * fa.val * fc.val + qc * fa.val * fb.val) * c₀ -
         (qa * qb * qc * (p : ℤ) ^ 2 + qa * qb * (p : ℤ) * fc.val + qa * qc * (p : ℤ) * fb.val +
           qb * qc * (p : ℤ) * fa.val + qa * fb.val * fc.val + qb * fa.val * fc.val + qc * fa.val * fb.val) * c₁ * c₂ -
         2 * (qa * qc ^ 2 * (p : ℤ) ^ 2 + 2 * qa * qc * (p : ℤ) * fc.val + qc ^ 2 * (p : ℤ) * fa.val +
           qa * (fc.val : ℤ) ^ 2 + 2 * qc * fa.val * fc.val) * c₀ * c₂ +
         (qa * qc ^ 2 * (p : ℤ) ^ 2 + 2 * qa * qc * (p : ℤ) * fc.val + qc ^ 2 * (p : ℤ) * fa.val +
           qa * (fc.val : ℤ) ^ 2 + 2 * qc * fa.val * fc.val) * c₁ ^ 2 -
         (qb ^ 3 * (p : ℤ) ^ 2 + 3 * qb ^ 2 * (p : ℤ) * fb.val + 3 * qb * (fb.val : ℤ) ^ 2) * c₀ +
         (qb ^ 2 * qc * (p : ℤ) ^ 2 + 2 * qb * qc * (p : ℤ) * fb.val + qb ^ 2 * (p : ℤ) * fc.val +
           qc * (fb.val : ℤ) ^ 2 + 2 * qb * fb.val * fc.val) * c₀ * c₂ -
         (qb * qc ^ 2 * (p : ℤ) ^ 2 + 2 * qb * qc * (p : ℤ) * fc.val + qc ^ 2 * (p : ℤ) * fb.val +
           qb * (fc.val : ℤ) ^ 2 + 2 * qc * fb.val * fc.val) * c₀ * c₁ +
         (qc ^ 3 * (p : ℤ) ^ 2 + 3 * qc ^ 2 * (p : ℤ) * fc.val + 3 * qc * (fc.val : ℤ) ^ 2) * c₀ ^ 2, by ring⟩
     rw [hx, zero_sub] at hdiff
     exact dvd_neg.mp hdiff
   obtain ⟨hfa0, hfb0, hfc0⟩ := hcheck fa fb fc (Int.emod_eq_zero_of_dvd hdiv_norm)
   let y : CR c₂ c₁ c₀ := ⟨x.a / (p : ℤ), x.b / (p : ℤ), x.c / (p : ℤ)⟩
   have hxy : x = ((p : ℤ) : CR c₂ c₁ c₀) * y := by
     apply CR.ext <;> simp only [y, mul_a, mul_b, mul_c, intCast_a, intCast_b, intCast_c,
       zero_mul, mul_zero, add_zero, sub_zero] <;> omega
   have hyn : y.norm = 0 := by
     have h1 := congr_arg CR.norm hxy
     rw [hx, norm_mul, norm_intCast] at h1
     exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero 3 hp_pos.ne')
   have hlt : y.a.natAbs + y.b.natAbs + y.c.natAbs < s := by
     have ha_eq : x.a = (p : ℤ) * y.a := by simp [y]; omega
     have hb_eq : x.b = (p : ℤ) * y.b := by simp [y]; omega
     have hc_eq : x.c = (p : ℤ) * y.c := by simp [y]; omega
     have hsum : x.a.natAbs + x.b.natAbs + x.c.natAbs = p * (y.a.natAbs + y.b.natAbs + y.c.natAbs) := by
       rw [ha_eq, hb_eq, hc_eq, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
       ring
     have hs_pos : 0 < s := by
       by_contra h0
       have h0' : s = 0 := by omega
       apply hx0; apply CR.ext <;> simp only [zero_a, zero_b, zero_c] <;> omega
     rw [← hs, hsum]
     nlinarith
   have hy0 : y = 0 := ih _ hlt y rfl hyn
   rw [hxy, hy0, mul_zero]
def normR (c₂ c₁ c₀ : ℤ) (x y z : ℝ) : ℝ :=
 x ^ 3 - x ^ 2 * y * (c₂ : ℝ) - 2 * x ^ 2 * z * (c₁ : ℝ) + x ^ 2 * z * (c₂ : ℝ) ^ 2 +
 x * y ^ 2 * (c₁ : ℝ) + 3 * x * y * z * (c₀ : ℝ) - x * y * z * (c₁ : ℝ) * (c₂ : ℝ) -
 2 * x * z ^ 2 * (c₀ : ℝ) * (c₂ : ℝ) + x * z ^ 2 * (c₁ : ℝ) ^ 2 - y ^ 3 * (c₀ : ℝ) +
 y ^ 2 * z * (c₀ : ℝ) * (c₂ : ℝ) - y * z ^ 2 * (c₀ : ℝ) * (c₁ : ℝ) + z ^ 3 * (c₀ : ℝ) ^ 2
lemma normR_scale (c₂ c₁ c₀ : ℤ) (t x y z : ℝ) :
   normR c₂ c₁ c₀ (t * x) (t * y) (t * z) = t ^ 3 * normR c₂ c₁ c₀ x y z := by
 simp only [normR]; ring
lemma normR_cast (x : CR c₂ c₁ c₀) :
   normR c₂ c₁ c₀ (x.a : ℝ) (x.b : ℝ) (x.c : ℝ) = (x.norm : ℝ) := by
 simp only [normR, norm]; push_cast; ring
def exactBound (c₂ c₁ c₀ A B C : ℤ) : ℕ :=
 let n0 := A * A * A - A * A * B * c₂ - 2 * A * A * C * c₁ + A * A * C * (c₂ * c₂) +
   A * (B * B) * c₁ + 3 * A * B * C * c₀ - A * B * C * c₁ * c₂ -
   2 * A * (C * C) * c₀ * c₂ + A * (C * C) * (c₁ * c₁) - B * B * B * c₀ +
   B * B * C * c₀ * c₂ - B * (C * C) * c₀ * c₁ + C * C * C * (c₀ * c₀)
 let g100 := 3 * (A * A) - 2 * A * B * c₂ - 4 * A * C * c₁ + 2 * A * C * (c₂ * c₂) +
   B * B * c₁ + 3 * B * C * c₀ - B * C * c₁ * c₂ - 2 * (C * C) * c₀ * c₂ + C * C * (c₁ * c₁)
 let g010 := -(A * A) * c₂ + 2 * A * B * c₁ + 3 * A * C * c₀ - A * C * c₁ * c₂ -
   3 * (B * B) * c₀ + 2 * B * C * c₀ * c₂ - C * C * c₀ * c₁
 let g001 := -2 * (A * A) * c₁ + A * A * (c₂ * c₂) + 3 * A * B * c₀ - A * B * c₁ * c₂ -
   4 * A * C * c₀ * c₂ + 2 * A * C * (c₁ * c₁) + B * B * c₀ * c₂ - 2 * B * C * c₀ * c₁ + 3 * (C * C) * (c₀ * c₀)
 let h200 := 3 * A - B * c₂ - 2 * C * c₁ + C * (c₂ * c₂)
 let h110 := -2 * A * c₂ + 2 * B * c₁ + 3 * C * c₀ - C * c₁ * c₂
 let h101 := -4 * A * c₁ + 2 * A * (c₂ * c₂) + 3 * B * c₀ - B * c₁ * c₂ - 4 * C * c₀ * c₂ + 2 * C * (c₁ * c₁)
 let h020 := A * c₁ - 3 * B * c₀ + C * c₀ * c₂
 let h011 := 3 * A * c₀ - A * c₁ * c₂ + 2 * B * c₀ * c₂ - 2 * C * c₀ * c₁
 let h002 := -2 * A * c₀ * c₂ + A * (c₁ * c₁) - B * c₀ * c₁ + 3 * C * (c₀ * c₀)
 let c3 := (1 : ℕ) + (-c₂).natAbs + (-2 * c₁ + c₂ * c₂).natAbs + c₁.natAbs + (3 * c₀ - c₁ * c₂).natAbs +
   (-2 * c₀ * c₂ + c₁ * c₁).natAbs + (-c₀).natAbs + (c₀ * c₂).natAbs + (-c₀ * c₁).natAbs + (c₀ * c₀).natAbs
 n0.natAbs + g100.natAbs + g010.natAbs + g001.natAbs + h200.natAbs + h110.natAbs +
   h101.natAbs + h020.natAbs + h011.natAbs + h002.natAbs + c3
def g64 (c₂ c₁ c₀ : ℤ) (w : ℤ → ℤ → ℤ → ℤ × ℤ × ℤ) : Bool :=
 ([0, 1, 2, 3] : List ℤ).all fun i =>
 ([0, 1, 2, 3] : List ℤ).all fun j =>
 ([0, 1, 2, 3] : List ℤ).all fun k =>
   let s := w i j k
   decide (exactBound c₂ c₁ c₀ (2 * i - 3 - 8 * s.1) (2 * j - 3 - 8 * s.2.1) (2 * k - 3 - 8 * s.2.2) < 512)
private lemma natAbs_cast_R (z : ℤ) : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
 rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
private lemma abs_mul_le_abs_of_le_one {a b : ℝ} (hb : |b| ≤ 1) : |a * b| ≤ |a| := by
 rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg a) hb
private lemma abs_add10_le (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : ℝ)
   (h0 : |x0| ≤ b0) (h1 : |x1| ≤ b1) (h2 : |x2| ≤ b2) (h3 : |x3| ≤ b3) (h4 : |x4| ≤ b4)
   (h5 : |x5| ≤ b5) (h6 : |x6| ≤ b6) (h7 : |x7| ≤ b7) (h8 : |x8| ≤ b8) (h9 : |x9| ≤ b9) :
   |x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9| ≤
     b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 := by
 have t1 := abs_add_le x0 x1
 have t2 := abs_add_le (x0 + x1) x2
 have t3 := abs_add_le (x0 + x1 + x2) x3
 have t4 := abs_add_le (x0 + x1 + x2 + x3) x4
 have t5 := abs_add_le (x0 + x1 + x2 + x3 + x4) x5
 have t6 := abs_add_le (x0 + x1 + x2 + x3 + x4 + x5) x6
 have t7 := abs_add_le (x0 + x1 + x2 + x3 + x4 + x5 + x6) x7
 have t8 := abs_add_le (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7) x8
 have t9 := abs_add_le (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8) x9
 linarith
lemma normR_taylor_bound (c₂ c₁ c₀ A B C : ℤ) (dA dB dC : ℝ)
   (hA : |dA| ≤ 1) (hB : |dB| ≤ 1) (hC : |dC| ≤ 1) :
   |normR c₂ c₁ c₀ ((A : ℝ) + dA) ((B : ℝ) + dB) ((C : ℝ) + dC)| ≤
     (exactBound c₂ c₁ c₀ A B C : ℝ) := by
 set n0 : ℤ := A * A * A - A * A * B * c₂ - 2 * A * A * C * c₁ + A * A * C * (c₂ * c₂) +
   A * (B * B) * c₁ + 3 * A * B * C * c₀ - A * B * C * c₁ * c₂ -
   2 * A * (C * C) * c₀ * c₂ + A * (C * C) * (c₁ * c₁) - B * B * B * c₀ +
   B * B * C * c₀ * c₂ - B * (C * C) * c₀ * c₁ + C * C * C * (c₀ * c₀)
 set g100 : ℤ := 3 * (A * A) - 2 * A * B * c₂ - 4 * A * C * c₁ + 2 * A * C * (c₂ * c₂) +
   B * B * c₁ + 3 * B * C * c₀ - B * C * c₁ * c₂ - 2 * (C * C) * c₀ * c₂ + C * C * (c₁ * c₁)
 set g010 : ℤ := -(A * A) * c₂ + 2 * A * B * c₁ + 3 * A * C * c₀ - A * C * c₁ * c₂ -
   3 * (B * B) * c₀ + 2 * B * C * c₀ * c₂ - C * C * c₀ * c₁
 set g001 : ℤ := -2 * (A * A) * c₁ + A * A * (c₂ * c₂) + 3 * A * B * c₀ - A * B * c₁ * c₂ -
   4 * A * C * c₀ * c₂ + 2 * A * C * (c₁ * c₁) + B * B * c₀ * c₂ - 2 * B * C * c₀ * c₁ + 3 * (C * C) * (c₀ * c₀)
 set h200 : ℤ := 3 * A - B * c₂ - 2 * C * c₁ + C * (c₂ * c₂)
 set h110 : ℤ := -2 * A * c₂ + 2 * B * c₁ + 3 * C * c₀ - C * c₁ * c₂
 set h101 : ℤ := -4 * A * c₁ + 2 * A * (c₂ * c₂) + 3 * B * c₀ - B * c₁ * c₂ - 4 * C * c₀ * c₂ + 2 * C * (c₁ * c₁)
 set h020 : ℤ := A * c₁ - 3 * B * c₀ + C * c₀ * c₂
 set h011 : ℤ := 3 * A * c₀ - A * c₁ * c₂ + 2 * B * c₀ * c₂ - 2 * C * c₀ * c₁
 set h002 : ℤ := -2 * A * c₀ * c₂ + A * (c₁ * c₁) - B * c₀ * c₁ + 3 * C * (c₀ * c₀)
 have hexp : normR c₂ c₁ c₀ ((A : ℝ) + dA) ((B : ℝ) + dB) ((C : ℝ) + dC) =
     ((n0 : ℝ) + (g100 : ℝ) * dA + (g010 : ℝ) * dB + (g001 : ℝ) * dC +
       (h200 : ℝ) * (dA ^ 2) + (h110 : ℝ) * (dA * dB) + (h101 : ℝ) * (dA * dC) +
       (h020 : ℝ) * (dB ^ 2) + (h011 : ℝ) * (dB * dC) + (h002 : ℝ) * (dC ^ 2)) +
     (((1 : ℤ) : ℝ) * (dA ^ 3) + ((-c₂ : ℤ) : ℝ) * (dA ^ 2 * dB) +
       ((-2 * c₁ + c₂ * c₂ : ℤ) : ℝ) * (dA ^ 2 * dC) + ((c₁ : ℤ) : ℝ) * (dA * dB ^ 2) +
       ((3 * c₀ - c₁ * c₂ : ℤ) : ℝ) * (dA * dB * dC) +
       ((-2 * c₀ * c₂ + c₁ * c₁ : ℤ) : ℝ) * (dA * dC ^ 2) +
       ((-c₀ : ℤ) : ℝ) * (dB ^ 3) + ((c₀ * c₂ : ℤ) : ℝ) * (dB ^ 2 * dC) +
       ((-c₀ * c₁ : ℤ) : ℝ) * (dB * dC ^ 2) + ((c₀ * c₀ : ℤ) : ℝ) * (dC ^ 3)) := by
   simp only [normR, n0, g100, g010, g001, h200, h110, h101, h020, h011, h002]
   push_cast; ring
 have hAA : |dA ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hA
 have hBB : |dB ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hB
 have hCC : |dC ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hC
 have hAB : |dA * dB| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ hA (abs_nonneg _) hB
 have hAC : |dA * dC| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ hA (abs_nonneg _) hC
 have hBC : |dB * dC| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ hB (abs_nonneg _) hC
 have hAAA : |dA ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hA
 have hBBB : |dB ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hB
 have hCCC : |dC ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hC
 have hAAB : |dA ^ 2 * dB| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ hAA (abs_nonneg _) hB
 have hAAC : |dA ^ 2 * dC| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ hAA (abs_nonneg _) hC
 have hABB : |dA * dB ^ 2| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ hA (abs_nonneg _) hBB
 have hABC : |dA * dB * dC| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ hAB (abs_nonneg _) hC
 have hACC : |dA * dC ^ 2| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ hA (abs_nonneg _) hCC
 have hBBC : |dB ^ 2 * dC| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ hBB (abs_nonneg _) hC
 have hBCC : |dB * dC ^ 2| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ hB (abs_nonneg _) hCC
 have hpart1 :
     |(n0 : ℝ) + (g100 : ℝ) * dA + (g010 : ℝ) * dB + (g001 : ℝ) * dC +
       (h200 : ℝ) * (dA ^ 2) + (h110 : ℝ) * (dA * dB) + (h101 : ℝ) * (dA * dC) +
       (h020 : ℝ) * (dB ^ 2) + (h011 : ℝ) * (dB * dC) + (h002 : ℝ) * (dC ^ 2)| ≤
     |(n0 : ℝ)| + |(g100 : ℝ)| + |(g010 : ℝ)| + |(g001 : ℝ)| +
       |(h200 : ℝ)| + |(h110 : ℝ)| + |(h101 : ℝ)| + |(h020 : ℝ)| + |(h011 : ℝ)| + |(h002 : ℝ)| :=
   abs_add10_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ le_rfl
     (abs_mul_le_abs_of_le_one hA) (abs_mul_le_abs_of_le_one hB) (abs_mul_le_abs_of_le_one hC)
     (abs_mul_le_abs_of_le_one hAA) (abs_mul_le_abs_of_le_one hAB) (abs_mul_le_abs_of_le_one hAC)
     (abs_mul_le_abs_of_le_one hBB) (abs_mul_le_abs_of_le_one hBC) (abs_mul_le_abs_of_le_one hCC)
 have hpart2 :
     |((1 : ℤ) : ℝ) * (dA ^ 3) + ((-c₂ : ℤ) : ℝ) * (dA ^ 2 * dB) +
       ((-2 * c₁ + c₂ * c₂ : ℤ) : ℝ) * (dA ^ 2 * dC) + ((c₁ : ℤ) : ℝ) * (dA * dB ^ 2) +
       ((3 * c₀ - c₁ * c₂ : ℤ) : ℝ) * (dA * dB * dC) +
       ((-2 * c₀ * c₂ + c₁ * c₁ : ℤ) : ℝ) * (dA * dC ^ 2) +
       ((-c₀ : ℤ) : ℝ) * (dB ^ 3) + ((c₀ * c₂ : ℤ) : ℝ) * (dB ^ 2 * dC) +
       ((-c₀ * c₁ : ℤ) : ℝ) * (dB * dC ^ 2) + ((c₀ * c₀ : ℤ) : ℝ) * (dC ^ 3)| ≤
     (1 : ℝ) + |((-c₂ : ℤ) : ℝ)| + |((-2 * c₁ + c₂ * c₂ : ℤ) : ℝ)| + |((c₁ : ℤ) : ℝ)| +
       |((3 * c₀ - c₁ * c₂ : ℤ) : ℝ)| + |((-2 * c₀ * c₂ + c₁ * c₁ : ℤ) : ℝ)| +
       |((-c₀ : ℤ) : ℝ)| + |((c₀ * c₂ : ℤ) : ℝ)| + |((-c₀ * c₁ : ℤ) : ℝ)| + |((c₀ * c₀ : ℤ) : ℝ)| :=
   abs_add10_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by simpa using hAAA)
     (abs_mul_le_abs_of_le_one hAAB) (abs_mul_le_abs_of_le_one hAAC) (abs_mul_le_abs_of_le_one hABB)
     (abs_mul_le_abs_of_le_one hABC) (abs_mul_le_abs_of_le_one hACC) (abs_mul_le_abs_of_le_one hBBB)
     (abs_mul_le_abs_of_le_one hBBC) (abs_mul_le_abs_of_le_one hBCC) (abs_mul_le_abs_of_le_one hCCC)
 rw [hexp]
 have hsum := (abs_add_le _ _).trans (add_le_add hpart1 hpart2)
 refine hsum.trans_eq ?_
 simp only [exactBound, Nat.cast_add, Nat.cast_one, natAbs_cast_R,
   n0, g100, g010, g001, h200, h110, h101, h020, h011, h002]
private lemma exists_quarter_bin (x : ℝ) (hlo : -(1 / 2 : ℝ) ≤ x) (hhi : x ≤ 1 / 2) :
   ∃ i ∈ ([0, 1, 2, 3] : List ℤ), |8 * x - ((2 * i - 3 : ℤ) : ℝ)| ≤ 1 := by
 by_cases h1 : x ≤ -(1 / 4 : ℝ)
 · exact ⟨0, by decide, by rw [abs_le]; constructor <;> push_cast <;> linarith⟩
 by_cases h2 : x ≤ 0
 · exact ⟨1, by decide, by rw [abs_le]; constructor <;> push_cast <;> linarith⟩
 by_cases h3 : x ≤ (1 / 4 : ℝ)
 · exact ⟨2, by decide, by rw [abs_le]; constructor <;> push_cast <;> linarith⟩
 exact ⟨3, by decide, by rw [abs_le]; constructor <;> push_cast <;> linarith⟩
lemma normR_shift_bound {w : ℤ → ℤ → ℤ → ℤ × ℤ × ℤ} (hgrid : g64 c₂ c₁ c₀ w = true) (x y z : ℝ) :
   ∃ q0 q1 q2 : ℤ, |normR c₂ c₁ c₀ (x - (q0 : ℝ)) (y - (q1 : ℝ)) (z - (q2 : ℝ))| < 1 := by
 let r0 : ℤ := round x
 let r1 : ℤ := round y
 let r2 : ℤ := round z
 have hx' : -(1 / 2 : ℝ) ≤ x - (r0 : ℝ) ∧ x - (r0 : ℝ) ≤ 1 / 2 := abs_le.mp (abs_sub_round x)
 have hy' : -(1 / 2 : ℝ) ≤ y - (r1 : ℝ) ∧ y - (r1 : ℝ) ≤ 1 / 2 := abs_le.mp (abs_sub_round y)
 have hz' : -(1 / 2 : ℝ) ≤ z - (r2 : ℝ) ∧ z - (r2 : ℝ) ≤ 1 / 2 := abs_le.mp (abs_sub_round z)
 obtain ⟨i, hi, hix⟩ := exists_quarter_bin (x - (r0 : ℝ)) hx'.1 hx'.2
 obtain ⟨j, hj, hjy⟩ := exists_quarter_bin (y - (r1 : ℝ)) hy'.1 hy'.2
 obtain ⟨k, hk, hkz⟩ := exists_quarter_bin (z - (r2 : ℝ)) hz'.1 hz'.2
 simp only [g64, List.all_eq_true, decide_eq_true_eq] at hgrid
 have hlt512 := hgrid i hi j hj k hk
 set s := w i j k
 set s0 := s.1; set s1 := s.2.1; set s2 := s.2.2
 refine ⟨r0 + s0, r1 + s1, r2 + s2, ?_⟩
 set A : ℤ := 2 * i - 3 - 8 * s0
 set B : ℤ := 2 * j - 3 - 8 * s1
 set C : ℤ := 2 * k - 3 - 8 * s2
 set dA : ℝ := 8 * (x - ((r0 + s0 : ℤ) : ℝ)) - (A : ℝ)
 set dB : ℝ := 8 * (y - ((r1 + s1 : ℤ) : ℝ)) - (B : ℝ)
 set dC : ℝ := 8 * (z - ((r2 + s2 : ℤ) : ℝ)) - (C : ℝ)
 have hdA : |dA| ≤ 1 := by
   have : dA = 8 * (x - (r0 : ℝ)) - ((2 * i - 3 : ℤ) : ℝ) := by simp only [dA, A]; push_cast; ring
   rwa [this]
 have hdB : |dB| ≤ 1 := by
   have : dB = 8 * (y - (r1 : ℝ)) - ((2 * j - 3 : ℤ) : ℝ) := by simp only [dB, B]; push_cast; ring
   rwa [this]
 have hdC : |dC| ≤ 1 := by
   have : dC = 8 * (z - (r2 : ℝ)) - ((2 * k - 3 : ℤ) : ℝ) := by simp only [dC, C]; push_cast; ring
   rwa [this]
 have h512 : 512 * |normR c₂ c₁ c₀ (x - ((r0 + s0 : ℤ) : ℝ)) (y - ((r1 + s1 : ℤ) : ℝ))
     (z - ((r2 + s2 : ℤ) : ℝ))| ≤ (exactBound c₂ c₁ c₀ A B C : ℝ) := by
   have hsc := normR_scale c₂ c₁ c₀ 8 (x - ((r0 + s0 : ℤ) : ℝ)) (y - ((r1 + s1 : ℤ) : ℝ))
     (z - ((r2 + s2 : ℤ) : ℝ))
   have h512_eq : 512 * |normR c₂ c₁ c₀ (x - ((r0 + s0 : ℤ) : ℝ)) (y - ((r1 + s1 : ℤ) : ℝ))
       (z - ((r2 + s2 : ℤ) : ℝ))| =
       |normR c₂ c₁ c₀ ((A : ℝ) + dA) ((B : ℝ) + dB) ((C : ℝ) + dC)| := by
     have ha : 8 * (x - ((r0 + s0 : ℤ) : ℝ)) = (A : ℝ) + dA := by simp only [dA]; ring
     have hb : 8 * (y - ((r1 + s1 : ℤ) : ℝ)) = (B : ℝ) + dB := by simp only [dB]; ring
     have hc : 8 * (z - ((r2 + s2 : ℤ) : ℝ)) = (C : ℝ) + dC := by simp only [dC]; ring
     rw [← ha, ← hb, ← hc, hsc, abs_mul]
     norm_num
   rw [h512_eq]
   exact normR_taylor_bound c₂ c₁ c₀ A B C dA dB dC hdA hdB hdC
 have hltR : (exactBound c₂ c₁ c₀ A B C : ℝ) < 512 := by exact_mod_cast hlt512
 linarith
lemma exists_quot_rem_of_grid64 {w : ℤ → ℤ → ℤ → ℤ × ℤ × ℤ}
   (hzero : ∀ x : CR c₂ c₁ c₀, x.norm = 0 → x = 0)
   (hgrid : g64 c₂ c₁ c₀ w = true)
   (x y : CR c₂ c₁ c₀) (hy : y ≠ 0) :
   ∃ q r : CR c₂ c₁ c₀, x = y * q + r ∧ r.norm.natAbs < y.norm.natAbs := by
 have hyN_ne : y.norm ≠ 0 := fun h => hy (hzero y h)
 have hyN_neR : (y.norm : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hyN_ne
 set z : CR c₂ c₁ c₀ := x * y.adj
 obtain ⟨q0, q1, q2, hlt⟩ := normR_shift_bound hgrid
   ((z.a : ℝ) / (y.norm : ℝ)) ((z.b : ℝ) / (y.norm : ℝ)) ((z.c : ℝ) / (y.norm : ℝ))
 let q : CR c₂ c₁ c₀ := ⟨q0, q1, q2⟩
 let r : CR c₂ c₁ c₀ := x - y * q
 refine ⟨q, r, by simp only [r]; ring, ?_⟩
 have hry : r * y.adj = z - (y.norm : CR c₂ c₁ c₀) * q := by
   simp only [r, z]
   calc (x - y * q) * y.adj = x * y.adj - (y * y.adj) * q := by ring
     _ = x * y.adj - (y.norm : CR c₂ c₁ c₀) * q := by rw [mul_adj]
 have hadj_norm : y.adj.norm = y.norm ^ 2 := by
   have h1 := congr_arg CR.norm (mul_adj y)
   rw [norm_mul, norm_intCast] at h1
   have : y.norm * y.adj.norm = y.norm * y.norm ^ 2 := by rw [h1]; ring
   exact mul_left_cancel₀ hyN_ne this
 have hr_norm_eq : (r.norm : ℝ) * (y.norm : ℝ) ^ 2 =
     (y.norm : ℝ) ^ 3 * normR c₂ c₁ c₀ ((z.a : ℝ) / (y.norm : ℝ) - (q0 : ℝ))
       ((z.b : ℝ) / (y.norm : ℝ) - (q1 : ℝ)) ((z.c : ℝ) / (y.norm : ℝ) - (q2 : ℝ)) := by
   have h1 := congr_arg (fun w => (w.norm : ℝ)) hry
   rw [norm_mul, hadj_norm, ← normR_cast] at h1
   push_cast at h1
   rw [h1]
   have hsc := normR_scale c₂ c₁ c₀ (y.norm : ℝ)
     ((z.a : ℝ) / (y.norm : ℝ) - (q0 : ℝ)) ((z.b : ℝ) / (y.norm : ℝ) - (q1 : ℝ))
     ((z.c : ℝ) / (y.norm : ℝ) - (q2 : ℝ))
   rw [← hsc]
   congr 1 <;> simp [q] <;> field_simp [hyN_neR]
 have habs_lt : |(r.norm : ℝ)| < |(y.norm : ℝ)| := by
   have h2 : |(r.norm : ℝ)| * |(y.norm : ℝ)| ^ 2 =
       |(y.norm : ℝ)| ^ 3 * |normR c₂ c₁ c₀ ((z.a : ℝ) / (y.norm : ℝ) - (q0 : ℝ))
         ((z.b : ℝ) / (y.norm : ℝ) - (q1 : ℝ)) ((z.c : ℝ) / (y.norm : ℝ) - (q2 : ℝ))| := by
     have := congr_arg abs hr_norm_eq
     simpa only [abs_mul, abs_pow] using this
   have hypos : 0 < |(y.norm : ℝ)| := abs_pos.mpr hyN_neR
   have h3 : |(r.norm : ℝ)| * |(y.norm : ℝ)| ^ 2 < |(y.norm : ℝ)| * |(y.norm : ℝ)| ^ 2 := by
     rw [h2, show |(y.norm : ℝ)| ^ 3 = |(y.norm : ℝ)| * |(y.norm : ℝ)| ^ 2 by ring, mul_assoc]
     have hpos3 : 0 < |(y.norm : ℝ)| ^ 3 := pow_pos hypos 3
     nlinarith
   nlinarith [sq_pos_of_pos hypos]
 have habs_int : |r.norm| < |y.norm| := by exact_mod_cast habs_lt
 rw [← Int.natCast_natAbs r.norm, ← Int.natCast_natAbs y.norm] at habs_int
 exact_mod_cast habs_int
noncomputable abbrev mkE {w : ℤ → ℤ → ℤ → ℤ × ℤ × ℤ}
   (hzero : ∀ x : CR c₂ c₁ c₀, x.norm = 0 → x = 0)
   (hgrid : g64 c₂ c₁ c₀ w = true) :
   EuclideanDomain (CR c₂ c₁ c₀) where
 quotient x y :=
   if hy : y = 0 then 0 else (exists_quot_rem_of_grid64 hzero hgrid x y hy).choose
 quotient_zero x := by simp
 remainder x y :=
   if hy : y = 0 then x else (exists_quot_rem_of_grid64 hzero hgrid x y hy).choose_spec.choose
 quotient_mul_add_remainder_eq x y := by
   by_cases hy : y = 0
   · simp [hy]
   · simp only [dif_neg hy]
     exact (exists_quot_rem_of_grid64 hzero hgrid x y hy).choose_spec.choose_spec.1.symm
 r x y := x.norm.natAbs < y.norm.natAbs
 r_wellFounded := InvImage.wf (fun x : CR c₂ c₁ c₀ => x.norm.natAbs) wellFounded_lt
 remainder_lt x {y} hy := by
   simp only [dif_neg hy]
   exact (exists_quot_rem_of_grid64 hzero hgrid x y hy).choose_spec.choose_spec.2
 mul_left_not_lt x {y} hy := by
   have hyN : y.norm ≠ 0 := fun h => hy (hzero y h)
   have hy1 : 1 ≤ y.norm.natAbs := Int.natAbs_pos.mpr hyN
   intro hlt
   rw [norm_mul, Int.natAbs_mul] at hlt
   have hge : x.norm.natAbs ≤ x.norm.natAbs * y.norm.natAbs := Nat.le_mul_of_pos_right _ hy1
   omega
def det3 (v0 v1 v2 : CR c₂ c₁ c₀) : ℤ :=
 v0.a * (v1.b * v2.c - v1.c * v2.b) +
 v1.a * (v2.b * v0.c - v2.c * v0.b) +
 v2.a * (v0.b * v1.c - v0.c * v1.b)
lemma det3_mul_left (π v0 v1 v2 : CR c₂ c₁ c₀) :
   det3 (π * v0) (π * v1) (π * v2) = π.norm * det3 v0 v1 v2 := by
 let V : Matrix (Fin 3) (Fin 3) ℤ :=
   Matrix.of ![![v0.a, v1.a, v2.a], ![v0.b, v1.b, v2.b], ![v0.c, v1.c, v2.c]]
 let PV : Matrix (Fin 3) (Fin 3) ℤ :=
   Matrix.of ![![(π * v0).a, (π * v1).a, (π * v2).a],
               ![(π * v0).b, (π * v1).b, (π * v2).b],
               ![(π * v0).c, (π * v1).c, (π * v2).c]]
 have hPV : PV = mulMat π * V := by
   ext i j
   fin_cases i <;> fin_cases j <;>
     (simp [PV, V, mulMat, Matrix.mul_apply, Fin.sum_univ_three, mul_a, mul_b, mul_c]; ring)
 have hdetV : V.det = det3 v0 v1 v2 := by
   simp [V, det3, Matrix.det_fin_three]; ring
 have hdetPV : PV.det = det3 (π * v0) (π * v1) (π * v2) := by
   simp [PV, det3, Matrix.det_fin_three]; ring
 rw [← hdetPV, ← hdetV, ← mulMat_det, hPV, Matrix.det_mul]
lemma det3_cramer (v0 v1 v2 : CR c₂ c₁ c₀) :
   ((v1.b * v2.c - v1.c * v2.b : ℤ) : CR c₂ c₁ c₀) * v0 +
   ((v2.b * v0.c - v2.c * v0.b : ℤ) : CR c₂ c₁ c₀) * v1 +
   ((v0.b * v1.c - v0.c * v1.b : ℤ) : CR c₂ c₁ c₀) * v2 =
   (det3 v0 v1 v2 : CR c₂ c₁ c₀) := by
 apply CR.ext <;> simp only [det3, add_a, add_b, add_c, mul_a, mul_b, mul_c,
   intCast_a, intCast_b, intCast_c] <;> ring
lemma det3_shift (α : CR c₂ c₁ c₀) (q r₀ : ℤ) :
   det3 (q : CR c₂ c₁ c₀) (α - (r₀ : CR c₂ c₁ c₀))
     ((α - (r₀ : CR c₂ c₁ c₀)) ^ 2) =
   q * det3 (1 : CR c₂ c₁ c₀) α (α ^ 2) := by
 simp only [det3, sq, sub_a, sub_b, sub_c, mul_a, mul_b, mul_c, intCast_a, intCast_b, intCast_c,
   one_a, one_b, one_c]; ring
lemma irred_dvd_linear_alpha_spec [EuclideanDomain (CR c₂ c₁ c₀)]
   [UniqueFactorizationMonoid (CR c₂ c₁ c₀)]
   (hzero : ∀ x : CR c₂ c₁ c₀, x.norm = 0 → x = 0)
   {α : CR c₂ c₁ c₀}
   (hidx : det3 (1 : CR c₂ c₁ c₀) α (α ^ 2) = 1 ∨
           det3 (1 : CR c₂ c₁ c₀) α (α ^ 2) = -1)
   {s t : ℤ} (hcop : IsCoprime s t)
   {π : CR c₂ c₁ c₀} (hπ : Irreducible π)
   (hπ_dvd : π ∣ ((s : CR c₂ c₁ c₀) - (t : CR c₂ c₁ c₀) * α)) :
   Nat.Prime π.norm.natAbs ∧
   ∀ π' : CR c₂ c₁ c₀, Irreducible π' →
     π' ∣ ((s : CR c₂ c₁ c₀) - (t : CR c₂ c₁ c₀) * α) →
     π'.norm.natAbs = π.norm.natAbs → Associated π' π := by
 have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ
 have hπ_ne : π ≠ 0 := hπ.ne_zero
 have hN_ne : π.norm ≠ 0 := fun h => hπ_ne (hzero π h)
 have hN_ge2 : 2 ≤ π.norm.natAbs := by
   have hnu : ¬ IsUnit π := hπ.not_isUnit
   rw [isUnit_iff] at hnu
   have hpos : 1 ≤ π.norm.natAbs := Int.natAbs_pos.mpr hN_ne
   omega
 have hex_q : ∃ q : ℕ, q.Prime ∧ (q : ℕ) ∣ π.norm.natAbs ∧ π ∣ ((q : ℤ) : CR c₂ c₁ c₀) := by
   have hπ_dvd_N : π ∣ (π.norm : CR c₂ c₁ c₀) := ⟨π.adj, (mul_adj π).symm⟩
   have hπ_dvd_abs : π ∣ ((π.norm.natAbs : ℤ) : CR c₂ c₁ c₀) := by
     rcases Int.natAbs_eq π.norm with h | h
     · rw [← h]; exact hπ_dvd_N
     · rw [← dvd_neg, ← Int.cast_neg, ← h]; exact hπ_dvd_N
   suffices ∀ m : ℕ, 1 ≤ m → π ∣ ((m : ℤ) : CR c₂ c₁ c₀) →
       ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ π ∣ ((q : ℤ) : CR c₂ c₁ c₀) by
     exact this π.norm.natAbs (by omega) hπ_dvd_abs
   intro m
   induction m using Nat.strong_induction_on with
   | h m ih =>
     intro hm hdiv
     by_cases hm1 : m = 1
     · exfalso; subst hm1
       exact hπ.not_isUnit (isUnit_of_dvd_one (by simpa using hdiv))
     let q := m.minFac
     have hq : q.Prime := Nat.minFac_prime hm1
     have hqm : q ∣ m := Nat.minFac_dvd m
     obtain ⟨k, hk⟩ := hqm
     have hdiv' : π ∣ ((q : ℤ) : CR c₂ c₁ c₀) * ((k : ℤ) : CR c₂ c₁ c₀) := by
       simpa [hk] using hdiv
     rcases hπ_prime.dvd_or_dvd hdiv' with hq_dvd | hk_dvd
     · exact ⟨q, hq, ⟨k, hk⟩, hq_dvd⟩
     · have hk_pos : 1 ≤ k := by
         by_contra hk0; have : k = 0 := by omega
         rw [this, mul_zero] at hk; omega
       have hk_lt : k < m := by
         have := hq.two_le; nlinarith
       obtain ⟨q', hq', hq'k, hq'd⟩ := ih k hk_lt hk_pos hk_dvd
       exact ⟨q', hq', dvd_trans hq'k ⟨q, by linarith⟩, hq'd⟩
 obtain ⟨q, hq, _, hπ_dvd_q⟩ := hex_q
 have hq_ndvd_t : ¬ ((q : ℤ) ∣ t) := by
   intro hqt
   obtain ⟨k, hk⟩ := hqt
   have hπt : π ∣ (t : CR c₂ c₁ c₀) := by
     have : (t : CR c₂ c₁ c₀) = ((q : ℤ) : CR c₂ c₁ c₀) * (k : CR c₂ c₁ c₀) := by
       rw [hk]; push_cast; rfl
     rw [this]; exact dvd_mul_of_dvd_left hπ_dvd_q _
   have hπs : π ∣ (s : CR c₂ c₁ c₀) := by
     have : (s : CR c₂ c₁ c₀) = ((s : CR c₂ c₁ c₀) - (t : CR c₂ c₁ c₀) * α) +
         (t : CR c₂ c₁ c₀) * α := by ring
     rw [this]; exact dvd_add hπ_dvd (dvd_mul_of_dvd_left hπt _)
   obtain ⟨a, b, hab⟩ := hcop
   have h1 : π ∣ (1 : CR c₂ c₁ c₀) := by
     have : (1 : CR c₂ c₁ c₀) = (a : CR c₂ c₁ c₀) * (s : CR c₂ c₁ c₀) +
         (b : CR c₂ c₁ c₀) * (t : CR c₂ c₁ c₀) := by
       have := congr_arg (fun z : ℤ => (z : CR c₂ c₁ c₀)) hab
       simpa using this.symm
     rw [this]; exact dvd_add (dvd_mul_of_dvd_right hπs _) (dvd_mul_of_dvd_right hπt _)
   exact hπ.not_isUnit (isUnit_of_dvd_one h1)
 have hcop_qt : IsCoprime (q : ℤ) t := by
   have hnc : Nat.Coprime q t.natAbs := hq.coprime_iff_not_dvd.mpr (fun h => hq_ndvd_t (Int.natCast_dvd.mpr h))
   exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hnc)
 obtain ⟨aq, bt, hqbt⟩ := hcop_qt
 let r₀ : ℤ := bt * s
 have hq_sub : (q : ℤ) ∣ (s - t * r₀) := ⟨aq * s, by simp only [r₀]; linear_combination -s * hqbt⟩
 have hdvd_alpha_sub : ∀ σ : CR c₂ c₁ c₀, Irreducible σ →
     σ ∣ ((s : CR c₂ c₁ c₀) - (t : CR c₂ c₁ c₀) * α) →
     σ ∣ ((q : ℤ) : CR c₂ c₁ c₀) → σ ∣ (α - (r₀ : CR c₂ c₁ c₀)) := by
   intro σ hσ hσ_lin hσ_q
   have hσ_prime : Prime σ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hσ
   have hσ_ndvd_t : ¬ (σ ∣ (t : CR c₂ c₁ c₀)) := by
     intro hσt
     have hσs : σ ∣ (s : CR c₂ c₁ c₀) := by
       have : (s : CR c₂ c₁ c₀) = ((s : CR c₂ c₁ c₀) - (t : CR c₂ c₁ c₀) * α) +
           (t : CR c₂ c₁ c₀) * α := by ring
       rw [this]; exact dvd_add hσ_lin (dvd_mul_of_dvd_left hσt _)
     obtain ⟨a, b, hab⟩ := hcop
     have h1 : σ ∣ (1 : CR c₂ c₁ c₀) := by
       have : (1 : CR c₂ c₁ c₀) = (a : CR c₂ c₁ c₀) * (s : CR c₂ c₁ c₀) +
           (b : CR c₂ c₁ c₀) * (t : CR c₂ c₁ c₀) := by
         have := congr_arg (fun z : ℤ => (z : CR c₂ c₁ c₀)) hab
         simpa using this.symm
       rw [this]; exact dvd_add (dvd_mul_of_dvd_right hσs _) (dvd_mul_of_dvd_right hσt _)
     exact hσ.not_isUnit (isUnit_of_dvd_one h1)
   obtain ⟨m, hm⟩ := hq_sub
   have hσ_tr : σ ∣ ((t : CR c₂ c₁ c₀) * (α - (r₀ : CR c₂ c₁ c₀))) := by
     have h1 : (t : CR c₂ c₁ c₀) * (α - (r₀ : CR c₂ c₁ c₀)) =
         ((q : ℤ) : CR c₂ c₁ c₀) * (m : CR c₂ c₁ c₀) -
           ((s : CR c₂ c₁ c₀) - (t : CR c₂ c₁ c₀) * α) := by
       have hm' : ((s : CR c₂ c₁ c₀) - (t : CR c₂ c₁ c₀) * (r₀ : CR c₂ c₁ c₀)) =
           ((q : ℤ) : CR c₂ c₁ c₀) * (m : CR c₂ c₁ c₀) := by
         have := congr_arg (fun z : ℤ => (z : CR c₂ c₁ c₀)) hm
         simpa using this
       linear_combination hm'
     rw [h1]; exact dvd_sub (dvd_mul_of_dvd_left hσ_q _) hσ_lin
   exact (hσ_prime.dvd_or_dvd hσ_tr).resolve_left hσ_ndvd_t
 have ⟨v0, hv0⟩ := hπ_dvd_q
 obtain ⟨v1, hv1⟩ := hdvd_alpha_sub π hπ hπ_dvd hπ_dvd_q
 have hv2 : (α - (r₀ : CR c₂ c₁ c₀)) ^ 2 = π * ((α - (r₀ : CR c₂ c₁ c₀)) * v1) := by
   rw [sq, hv1]; ring
 set v2 := (α - (r₀ : CR c₂ c₁ c₀)) * v1
 have hdet_eq : (q : ℤ) * det3 (1 : CR c₂ c₁ c₀) α (α ^ 2) = π.norm * det3 v0 v1 v2 := by
   rw [← det3_shift α (q : ℤ) r₀, hv2, hv1, hv0, det3_mul_left]
 have habs_eq : q = π.norm.natAbs * (det3 v0 v1 v2).natAbs := by
   have h := congr_arg Int.natAbs hdet_eq
   rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at h
   have hidx1 : (det3 (1 : CR c₂ c₁ c₀) α (α ^ 2)).natAbs = 1 := by
     rcases hidx with h1 | h1 <;> simp [h1]
   rwa [hidx1, mul_one] at h
 have hN_eq_q : π.norm.natAbs = q := by
   rcases (Nat.dvd_prime hq).mp ⟨(det3 v0 v1 v2).natAbs, habs_eq⟩ with h1 | hq'
   · omega
   · exact hq'
 have hdetV_abs : (det3 v0 v1 v2).natAbs = 1 := by
   rw [hN_eq_q] at habs_eq
   have hqpos : 0 < q := hq.pos
   nlinarith
 have hdetV_pm1 : det3 v0 v1 v2 = 1 ∨ det3 v0 v1 v2 = -1 := by omega
 refine ⟨hN_eq_q ▸ hq, ?_⟩
 intro π' hπ' hπ'_lin hπ'_norm
 rw [hN_eq_q] at hπ'_norm
 have hπ'_q : π' ∣ ((q : ℤ) : CR c₂ c₁ c₀) := by
   have h1 : π' ∣ (π'.norm : CR c₂ c₁ c₀) := ⟨π'.adj, (mul_adj π').symm⟩
   have hpm : π'.norm = (q : ℤ) ∨ π'.norm = -(q : ℤ) := by omega
   rcases hpm with h | h
   · rwa [h] at h1
   · rw [h, Int.cast_neg, dvd_neg] at h1; exact h1
 have hπ'_ar : π' ∣ (α - (r₀ : CR c₂ c₁ c₀)) := hdvd_alpha_sub π' hπ' hπ'_lin hπ'_q
 have hπ'_dvd_π : π' ∣ π := by
   have hcr := congr_arg (fun w => π * w) (det3_cramer v0 v1 v2)
   have hrhs : π * ((det3 v0 v1 v2 : ℤ) : CR c₂ c₁ c₀) = π ∨
       π * ((det3 v0 v1 v2 : ℤ) : CR c₂ c₁ c₀) = -π := by
     rcases hdetV_pm1 with h | h
     · left; simp [h]
     · right; simp [h]
   have hlhs : π * (((v1.b * v2.c - v1.c * v2.b : ℤ) : CR c₂ c₁ c₀) * v0 +
       ((v2.b * v0.c - v2.c * v0.b : ℤ) : CR c₂ c₁ c₀) * v1 +
       ((v0.b * v1.c - v0.c * v1.b : ℤ) : CR c₂ c₁ c₀) * v2) =
       ((v1.b * v2.c - v1.c * v2.b : ℤ) : CR c₂ c₁ c₀) * ((q : ℤ) : CR c₂ c₁ c₀) +
       ((v2.b * v0.c - v2.c * v0.b : ℤ) : CR c₂ c₁ c₀) * (α - (r₀ : CR c₂ c₁ c₀)) +
       ((v0.b * v1.c - v0.c * v1.b : ℤ) : CR c₂ c₁ c₀) * ((α - (r₀ : CR c₂ c₁ c₀)) ^ 2) := by
     rw [hv2, hv1, hv0]; ring
   have hdvd_lhs : π' ∣ (((v1.b * v2.c - v1.c * v2.b : ℤ) : CR c₂ c₁ c₀) * ((q : ℤ) : CR c₂ c₁ c₀) +
       ((v2.b * v0.c - v2.c * v0.b : ℤ) : CR c₂ c₁ c₀) * (α - (r₀ : CR c₂ c₁ c₀)) +
       ((v0.b * v1.c - v0.c * v1.b : ℤ) : CR c₂ c₁ c₀) * ((α - (r₀ : CR c₂ c₁ c₀)) ^ 2)) := by
     refine dvd_add (dvd_add (dvd_mul_of_dvd_right hπ'_q _) (dvd_mul_of_dvd_right hπ'_ar _)) ?_
     rw [sq]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hπ'_ar _) _
   rw [← hlhs, hcr] at hdvd_lhs
   rcases hrhs with h | h
   · rwa [h] at hdvd_lhs
   · rw [h, dvd_neg] at hdvd_lhs; exact hdvd_lhs
 obtain ⟨u, hu⟩ := hπ'_dvd_π
 rcases hπ.isUnit_or_isUnit hu with hu' | hu'
 · exact absurd hu' hπ'.not_isUnit
 · exact ⟨hu'.unit, hu.symm⟩
private lemma multiset_prod_eq_unit_mul_sq [EuclideanDomain (CR c₂ c₁ c₀)]
   (S : Multiset (CR c₂ c₁ c₀))
   (hassoc : ∀ π₁ ∈ S, ∀ π₂ ∈ S, π₁.norm.natAbs = π₂.norm.natAbs → Associated π₁ π₂)
   (heven : ∀ q : ℕ, Even (S.filter (fun π => π.norm.natAbs = q)).card) :
   ∃ u β : CR c₂ c₁ c₀, IsUnit u ∧ S.prod = u * β ^ 2 := by
 suffices ∀ n : ℕ, ∀ S : Multiset (CR c₂ c₁ c₀), S.card = n →
     (∀ π₁ ∈ S, ∀ π₂ ∈ S, π₁.norm.natAbs = π₂.norm.natAbs → Associated π₁ π₂) →
     (∀ q : ℕ, Even (S.filter (fun π => π.norm.natAbs = q)).card) →
     ∃ u β : CR c₂ c₁ c₀, IsUnit u ∧ S.prod = u * β ^ 2 from
   this S.card S rfl hassoc heven
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
   intro S hcard hassoc heven
   by_cases h0 : S = 0
   · exact ⟨1, 1, isUnit_one, by simp [h0]⟩
   obtain ⟨π, hπ⟩ := Multiset.exists_mem_of_ne_zero h0
   let q := π.norm.natAbs
   let Fq := S.filter (fun σ => σ.norm.natAbs = q)
   have hπ_Fq : π ∈ Fq := Multiset.mem_filter.mpr ⟨hπ, rfl⟩
   have hFq_ge2 : 2 ≤ Fq.card := by
     have hpos : 1 ≤ Fq.card := Multiset.card_pos.mpr (fun h => by rw [h] at hπ_Fq; exact Multiset.notMem_zero _ hπ_Fq)
     obtain ⟨k, hk⟩ := heven q
     have hk' : Fq.card = k + k := hk
     omega
   have hFq_er : 0 < (Fq.erase π).card := by
     have h1 := congr_arg Multiset.card (Multiset.cons_erase hπ_Fq)
     rw [Multiset.card_cons] at h1; omega
   obtain ⟨π₂, hπ₂_er⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hFq_er)
   have hπ₂_Fq : π₂ ∈ Fq := Multiset.mem_of_mem_erase hπ₂_er
   have hπ₂_S : π₂ ∈ S := (Multiset.mem_filter.mp hπ₂_Fq).1
   have hπ₂_q : π₂.norm.natAbs = q := (Multiset.mem_filter.mp hπ₂_Fq).2
   have hπ₂_erS : π₂ ∈ S.erase π := by
     have h1 : Fq.erase π = (S.erase π).filter (fun σ => σ.norm.natAbs = q) := by
       have hS1 : S = π ::ₘ S.erase π := (Multiset.cons_erase hπ).symm
       have hF1 : Fq = π ::ₘ (S.erase π).filter (fun σ => σ.norm.natAbs = q) := by
         conv_lhs => dsimp only [Fq]; rw [hS1, Multiset.filter_cons, if_pos rfl, Multiset.singleton_add]
       rw [hF1, Multiset.erase_cons_head]
     rw [h1] at hπ₂_er
     exact (Multiset.mem_filter.mp hπ₂_er).1
   obtain ⟨u₁, hu₁⟩ := hassoc π hπ π₂ hπ₂_S hπ₂_q.symm
   let S' := (S.erase π).erase π₂
   have hS_eq : S = π ::ₘ π₂ ::ₘ S' := by
     have h1 : π₂ ::ₘ S' = S.erase π := Multiset.cons_erase hπ₂_erS
     rw [h1, Multiset.cons_erase hπ]
   have hS'_card : S'.card < n := by
     rw [← hcard, hS_eq, Multiset.card_cons, Multiset.card_cons]; omega
   have hS'_assoc : ∀ σ₁ ∈ S', ∀ σ₂ ∈ S', σ₁.norm.natAbs = σ₂.norm.natAbs → Associated σ₁ σ₂ := by
     intro σ₁ h1 σ₂ h2 heq
     exact hassoc σ₁ (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase h1))
       σ₂ (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase h2)) heq
   have hS'_even : ∀ q' : ℕ, Even (S'.filter (fun σ => σ.norm.natAbs = q')).card := by
     intro q'
     have hf := heven q'
     rw [hS_eq, Multiset.filter_cons, Multiset.filter_cons] at hf
     by_cases hqq' : q = q'
     · simp only [show π.norm.natAbs = q' from hqq', show π₂.norm.natAbs = q' from hπ₂_q.trans hqq',
         if_true, Multiset.card_add, Multiset.card_singleton] at hf
       obtain ⟨k, hk⟩ := hf
       exact ⟨k - 1, by omega⟩
     · simp only [show ¬(π.norm.natAbs = q') from hqq',
         show ¬(π₂.norm.natAbs = q') from fun h => hqq' (hπ₂_q.symm.trans h), if_false, zero_add] at hf
       exact hf
   obtain ⟨u', β', hu'_unit, hS'_prod⟩ := ih S'.card hS'_card S' rfl hS'_assoc hS'_even
   refine ⟨(u₁ : CR c₂ c₁ c₀) * u', π * β', u₁.isUnit.mul hu'_unit, ?_⟩
   rw [hS_eq, Multiset.prod_cons, Multiset.prod_cons, hS'_prod, ← hu₁]
   ring
private lemma prod_norm_natAbs_eq_prime_pow [EuclideanDomain (CR c₂ c₁ c₀)]
   (S : Multiset (CR c₂ c₁ c₀))
   (hprime : ∀ π ∈ S, Nat.Prime π.norm.natAbs)
   (q : ℕ) (hq : q.Prime) :
   padicValNat q (S.prod.norm.natAbs) = (S.filter (fun π => π.norm.natAbs = q)).card := by
 have : Fact q.Prime := ⟨hq⟩
 induction S using Multiset.induction_on with
 | empty => simp [norm_one]
 | cons π S ih =>
   have hπ_p : Nat.Prime π.norm.natAbs := hprime π (Multiset.mem_cons_self _ _)
   have hS_p : ∀ σ ∈ S, Nat.Prime σ.norm.natAbs := fun σ hσ => hprime σ (Multiset.mem_cons_of_mem hσ)
   have hπ_ne : π.norm.natAbs ≠ 0 := hπ_p.ne_zero
   have hS_ne : S.prod.norm.natAbs ≠ 0 := by
     clear ih hprime hπ_p hπ_ne
     induction S using Multiset.induction_on with
     | empty => simp [norm_one]
     | cons σ T ihT =>
       rw [Multiset.prod_cons, norm_mul, Int.natAbs_mul]
       exact mul_ne_zero (hS_p σ (Multiset.mem_cons_self _ _)).ne_zero
         (ihT (fun τ hτ => hS_p τ (Multiset.mem_cons_of_mem hτ)))
   rw [Multiset.prod_cons, norm_mul, Int.natAbs_mul, padicValNat.mul hπ_ne hS_ne, ih hS_p,
     Multiset.filter_cons]
   by_cases hπq : π.norm.natAbs = q
   · rw [if_pos hπq, Multiset.card_add, Multiset.card_singleton, hπq, padicValNat.self hq.one_lt]
   · rw [if_neg hπq, zero_add]
     have hndvd : ¬ (q ∣ π.norm.natAbs) := fun hd => hπq (((Nat.dvd_prime hπ_p).mp hd).resolve_left hq.ne_one).symm
     rw [padicValNat.eq_zero_of_not_dvd hndvd, zero_add]
theorem crF [EuclideanDomain (CR c₂ c₁ c₀)]
   [UniqueFactorizationMonoid (CR c₂ c₁ c₀)]
   (hzero : ∀ x : CR c₂ c₁ c₀, x.norm = 0 → x = 0)
   {α : CR c₂ c₁ c₀}
   (hidx : det3 (1 : CR c₂ c₁ c₀) α (α ^ 2) = 1 ∨
           det3 (1 : CR c₂ c₁ c₀) α (α ^ 2) = -1)
   {s t : ℤ} (hcop : IsCoprime s t)
   {z : CR c₂ c₁ c₀} (hz_dvd : z ∣ ((s : CR c₂ c₁ c₀) - (t : CR c₂ c₁ c₀) * α))
   {y : ℤ} (hy : y ≠ 0) (hnorm : z.norm = y ^ 2) :
   ∃ u β : CR c₂ c₁ c₀, u.norm = 1 ∧ z = u * β ^ 2 := by
 have hz_ne : z ≠ 0 := by
   intro h0; rw [h0, norm_zero] at hnorm; exact hy (sq_eq_zero_iff.mp hnorm.symm)
 let S := UniqueFactorizationMonoid.factors z
 have hS_irred : ∀ π ∈ S, Irreducible π := fun π hπ =>
   UniqueFactorizationMonoid.irreducible_of_factor π hπ
 have hS_prod : Associated S.prod z := UniqueFactorizationMonoid.factors_prod hz_ne
 obtain ⟨u₀, hu₀⟩ := hS_prod
 have hS_dvd : ∀ π ∈ S, π ∣ ((s : CR c₂ c₁ c₀) - (t : CR c₂ c₁ c₀) * α) := by
   intro π hπ
   have h1 : π ∣ S.prod := Multiset.dvd_prod hπ
   exact dvd_trans h1 (dvd_trans ⟨(u₀ : CR c₂ c₁ c₀), hu₀.symm⟩ hz_dvd)
 have hS_prime : ∀ π ∈ S, Nat.Prime π.norm.natAbs := fun π hπ =>
   (irred_dvd_linear_alpha_spec hzero hidx hcop (hS_irred π hπ) (hS_dvd π hπ)).1
 have hS_assoc : ∀ π₁ ∈ S, ∀ π₂ ∈ S, π₁.norm.natAbs = π₂.norm.natAbs → Associated π₁ π₂ := by
   intro π₁ h1 π₂ h2 heq
   exact (irred_dvd_linear_alpha_spec hzero hidx hcop (hS_irred π₂ h2) (hS_dvd π₂ h2)).2
     π₁ (hS_irred π₁ h1) (hS_dvd π₁ h1) heq
 have hS_norm_abs : S.prod.norm.natAbs = y.natAbs ^ 2 := by
   have h1 := congr_arg (fun w => w.norm.natAbs) hu₀
   rw [norm_mul, Int.natAbs_mul, hnorm, Int.natAbs_pow] at h1
   have hu0_abs : (u₀ : CR c₂ c₁ c₀).norm.natAbs = 1 := by
     rcases (isUnit_iff _).mp u₀.isUnit with h | h <;> simp [h]
   rwa [hu0_abs, mul_one] at h1
 have hS_even : ∀ q : ℕ, Even (S.filter (fun π => π.norm.natAbs = q)).card := by
   intro q
   by_cases hq : q.Prime
   · have : Fact q.Prime := ⟨hq⟩
     rw [← prod_norm_natAbs_eq_prime_pow S hS_prime q hq, hS_norm_abs, sq,
       padicValNat.mul (Int.natAbs_ne_zero.mpr hy) (Int.natAbs_ne_zero.mpr hy)]
     exact ⟨padicValNat q y.natAbs, by ring⟩
   · have hfilt : S.filter (fun π => π.norm.natAbs = q) = 0 := by
       rw [Multiset.filter_eq_nil]
       intro π hπ heq
       exact hq (heq ▸ hS_prime π hπ)
     rw [hfilt]; exact ⟨0, rfl⟩
 obtain ⟨u₁, β, hu₁_unit, hS_sq⟩ := multiset_prod_eq_unit_mul_sq S hS_assoc hS_even
 refine ⟨(u₀ : CR c₂ c₁ c₀) * u₁, β, ?_, ?_⟩
 · have hz_eq : z = ((u₀ : CR c₂ c₁ c₀) * u₁) * β ^ 2 := by
     rw [← hu₀, hS_sq]; ring
   have hN := congr_arg CR.norm hz_eq
   rw [hnorm, norm_mul, norm_pow] at hN
   have hu_pm1 : ((u₀ : CR c₂ c₁ c₀) * u₁).norm = 1 ∨
       ((u₀ : CR c₂ c₁ c₀) * u₁).norm = -1 :=
     (isUnit_iff _).mp (u₀.isUnit.mul hu₁_unit)
   rcases hu_pm1 with h | h
   · exact h
   · exfalso
     rw [h] at hN
     have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
     nlinarith [sq_nonneg β.norm]
 · rw [← hu₀, hS_sq]; ring
end CR
section S6CR
open CR (nU nZ g64 mkE eR eRm eRs eRp eRi eR1 eRu uP uPa uPz crF det3 add_a add_b add_c sub_a sub_b sub_c mul_a mul_b mul_c intCast_a intCast_b intCast_c zero_c)
structure CRQ (A B C : ℤ) where
 u0 : ℚ
 u1 : ℚ
 u2 : ℚ
namespace CRQ
variable {A B C : ℤ}
lemma ext {x y : CRQ A B C} (h0 : x.u0 = y.u0) (h1 : x.u1 = y.u1) (h2 : x.u2 = y.u2) :
   x = y := by
 cases x; cases y; congr
def mul (x y : CRQ A B C) : CRQ A B C :=
 let d0 := x.u0 * y.u0
 let d1 := x.u0 * y.u1 + x.u1 * y.u0
 let d2 := x.u0 * y.u2 + x.u1 * y.u1 + x.u2 * y.u0
 let d3 := x.u1 * y.u2 + x.u2 * y.u1
 let d4 := x.u2 * y.u2
 ⟨d0 - (C : ℚ) * d3 + (C : ℚ) * (A : ℚ) * d4,
  d1 - (B : ℚ) * d3 + ((B : ℚ) * (A : ℚ) - (C : ℚ)) * d4,
  d2 - (A : ℚ) * d3 + ((A : ℚ) ^ 2 - (B : ℚ)) * d4⟩
instance : Mul (CRQ A B C) := ⟨CRQ.mul⟩
@[simp] lemma mul_u0 (x y : CRQ A B C) :
   (x * y).u0 = x.u0 * y.u0 - (C : ℚ) * (x.u1 * y.u2 + x.u2 * y.u1) +
     (C : ℚ) * (A : ℚ) * (x.u2 * y.u2) := rfl
@[simp] lemma mul_u1 (x y : CRQ A B C) :
   (x * y).u1 = (x.u0 * y.u1 + x.u1 * y.u0) - (B : ℚ) * (x.u1 * y.u2 + x.u2 * y.u1) +
     ((B : ℚ) * (A : ℚ) - (C : ℚ)) * (x.u2 * y.u2) := rfl
@[simp] lemma mul_u2 (x y : CRQ A B C) :
   (x * y).u2 = (x.u0 * y.u2 + x.u1 * y.u1 + x.u2 * y.u0) - (A : ℚ) * (x.u1 * y.u2 + x.u2 * y.u1) +
     ((A : ℚ) ^ 2 - (B : ℚ)) * (x.u2 * y.u2) := rfl
lemma mul_assoc (x y z : CRQ A B C) : x * y * z = x * (y * z) := by
 apply CRQ.ext <;> simp <;> ring
lemma mul_comm (x y : CRQ A B C) : x * y = y * x := by
 apply CRQ.ext <;> simp <;> ring
end CRQ
theorem wQ {A B C : ℤ}
   (hD3 : A ^ 2 * B ^ 2 - 4 * B ^ 3 - 4 * A ^ 3 * C - 27 * C ^ 2 + 18 * A * B * C ≠ 0)
   {X₀ Y₀ : ℚ} (hns : (w0 A B C).toAffine.Nonsingular X₀ Y₀)
   (γ : CRQ A B C) (hsq : γ * γ = ⟨X₀, -1, 0⟩) :
   ∃ Q : (w0 A B C).toAffine.Point, 2 • Q = .some X₀ Y₀ hns := by
 have hu2_ne : γ.u2 ≠ 0 := by
   intro h0
   have h2 := congr_arg CRQ.u2 hsq
   have h1 := congr_arg CRQ.u1 hsq
   simp only [CRQ.mul_u2, CRQ.mul_u1, h0, mul_zero, zero_mul, add_zero, sub_zero] at h2 h1
   have hu1 : γ.u1 = 0 := by nlinarith
   rw [hu1] at h1; norm_num at h1
 set x₁ : ℚ := γ.u1 / γ.u2 - (A : ℚ)
 set m : ℚ := γ.u0 - x₁ * γ.u1 - (B : ℚ) * γ.u2
 set k : ℚ := -x₁ * γ.u0 - (C : ℚ) * γ.u2
 have hlin : (⟨-x₁, 1, 0⟩ : CRQ A B C) * γ = ⟨k, m, 0⟩ := by
   apply CRQ.ext
   · simp only [CRQ.mul_u0, k]; ring
   · simp only [CRQ.mul_u1, m]; ring
   · simp only [CRQ.mul_u2, x₁]; field_simp [hu2_ne]; ring
 have hlin_sq : (⟨k, m, 0⟩ : CRQ A B C) * ⟨k, m, 0⟩ =
     ((⟨-x₁, 1, 0⟩ : CRQ A B C) * ⟨-x₁, 1, 0⟩) * ⟨X₀, -1, 0⟩ := by
   rw [← hlin, ← hsq]
   calc (⟨-x₁, 1, 0⟩ * γ) * (⟨-x₁, 1, 0⟩ * γ)
       = (⟨-x₁, 1, 0⟩ * (γ * ⟨-x₁, 1, 0⟩)) * γ := by simp only [CRQ.mul_assoc]
     _ = (⟨-x₁, 1, 0⟩ * (⟨-x₁, 1, 0⟩ * γ)) * γ := by rw [CRQ.mul_comm γ _]
     _ = (⟨-x₁, 1, 0⟩ * ⟨-x₁, 1, 0⟩) * (γ * γ) := by simp only [CRQ.mul_assoc]
 have hk2 : k ^ 2 = x₁ ^ 2 * X₀ + (C : ℚ) := by
   have h := congr_arg CRQ.u0 hlin_sq; simp only [CRQ.mul_u0, CRQ.mul_u1, CRQ.mul_u2] at h; linear_combination h
 have h2mk : 2 * m * k = -x₁ ^ 2 - 2 * x₁ * X₀ + (B : ℚ) := by
   have h := congr_arg CRQ.u1 hlin_sq; simp only [CRQ.mul_u0, CRQ.mul_u1, CRQ.mul_u2] at h; linear_combination h
 have hm2 : m ^ 2 = 2 * x₁ + X₀ + (A : ℚ) := by
   have h := congr_arg CRQ.u2 hlin_sq; simp only [CRQ.mul_u0, CRQ.mul_u1, CRQ.mul_u2] at h; linear_combination h
 have hpoly : ∀ t : ℚ,
     (m * t + k) ^ 2 - (t ^ 3 + (A : ℚ) * t ^ 2 + (B : ℚ) * t + (C : ℚ)) =
     -(t - x₁) ^ 2 * (t - X₀) := by
   intro t
   linear_combination t ^ 2 * hm2 + t * h2mk + hk2
 set y₁ : ℚ := m * x₁ + k
 have heq1 : y₁ ^ 2 = x₁ ^ 3 + (A : ℚ) * x₁ ^ 2 + (B : ℚ) * x₁ + (C : ℚ) := by
   have h := hpoly x₁; simp only [y₁]; linear_combination h
 have hderiv : 2 * y₁ * m = 3 * x₁ ^ 2 + 2 * (A : ℚ) * x₁ + (B : ℚ) := by
   simp only [y₁]; linear_combination 2 * x₁ * hm2 + h2mk
 have hy1_ne : y₁ ≠ 0 := by
   intro hy0
   have hf0 : x₁ ^ 3 + (A : ℚ) * x₁ ^ 2 + (B : ℚ) * x₁ + (C : ℚ) = 0 := by
     rw [hy0] at heq1; linear_combination -heq1
   have hfp0 : 3 * x₁ ^ 2 + 2 * (A : ℚ) * x₁ + (B : ℚ) = 0 := by
     rw [hy0] at hderiv; linear_combination -hderiv
   have hbez : (-6 * ((A : ℚ) ^ 2 - 3 * (B : ℚ)) * x₁ + (-4 * (A : ℚ) ^ 3 + 15 * (A : ℚ) * (B : ℚ) - 27 * (C : ℚ))) *
       (x₁ ^ 3 + (A : ℚ) * x₁ ^ 2 + (B : ℚ) * x₁ + (C : ℚ)) +
       (2 * ((A : ℚ) ^ 2 - 3 * (B : ℚ)) * x₁ ^ 2 + (2 * (A : ℚ) ^ 3 - 7 * (A : ℚ) * (B : ℚ) + 9 * (C : ℚ)) * x₁ +
         ((A : ℚ) ^ 2 * (B : ℚ) + 3 * (A : ℚ) * (C : ℚ) - 4 * (B : ℚ) ^ 2)) *
       (3 * x₁ ^ 2 + 2 * (A : ℚ) * x₁ + (B : ℚ)) =
       ((A : ℚ) ^ 2 * (B : ℚ) ^ 2 - 4 * (B : ℚ) ^ 3 - 4 * (A : ℚ) ^ 3 * (C : ℚ) -
         27 * (C : ℚ) ^ 2 + 18 * (A : ℚ) * (B : ℚ) * (C : ℚ)) := by ring
   rw [hf0, hfp0, mul_zero, mul_zero, add_zero] at hbez
   have hD3q : ((A : ℚ) ^ 2 * (B : ℚ) ^ 2 - 4 * (B : ℚ) ^ 3 - 4 * (A : ℚ) ^ 3 * (C : ℚ) -
       27 * (C : ℚ) ^ 2 + 18 * (A : ℚ) * (B : ℚ) * (C : ℚ)) ≠ 0 := by exact_mod_cast hD3
   exact hD3q hbez.symm
 have hY0_sq : (m * X₀ + k) ^ 2 = Y₀ ^ 2 := by
   have h0 := (equation_iff X₀ Y₀).mp hns.1
   simp only [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆,
     zero_mul, add_zero] at h0
   have hp := hpoly X₀
   linear_combination hp - h0
 have hcheck_double : ∀ (y' m' : ℚ), y' ≠ 0 →
     y' ^ 2 = x₁ ^ 3 + (A : ℚ) * x₁ ^ 2 + (B : ℚ) * x₁ + (C : ℚ) →
     2 * y' * m' = 3 * x₁ ^ 2 + 2 * (A : ℚ) * x₁ + (B : ℚ) →
     m' ^ 2 = 2 * x₁ + X₀ + (A : ℚ) →
     -(m' * (X₀ - x₁) + y') = Y₀ →
     ∃ Q : (w0 A B C).toAffine.Point, 2 • Q = .some X₀ Y₀ hns := by
   intro y' m' hy' heq' hder' hm2' hY'
   have hE' : (w0 A B C).toAffine.Equation x₁ y' := by
     rw [equation_iff]
     simpa [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆] using heq'
   have hns' : (w0 A B C).toAffine.Nonsingular x₁ y' := by
     rw [nonsingular_iff]
     refine ⟨hE', Or.inr ?_⟩
     simp only [shortCurve_a₁, shortCurve_a₃, zero_mul]
     intro h0; exact hy' (by linear_combination h0 / 2)
   have hny' : y' ≠ (w0 A B C).toAffine.negY x₁ y' := by
     simp only [negY, shortCurve_a₁, shortCurve_a₃, zero_mul, sub_zero]
     intro h0; exact hy' (by linear_combination h0 / 2)
   have hsl : (w0 A B C).toAffine.slope x₁ x₁ y' y' = m' := by
     rw [slope_of_Y_ne rfl hny']
     simp only [negY, shortCurve_a₁, shortCurve_a₂, shortCurve_a₃,
       shortCurve_a₄, zero_mul, sub_zero, sub_neg_eq_add]
     have h2y : y' + y' ≠ 0 := fun h0 => hy' (by linear_combination h0 / 2)
     rw [div_eq_iff h2y]; linear_combination -hder'
   refine ⟨.some x₁ y' hns', ?_⟩
   rw [two_nsmul, Point.add_of_Y_ne hny']
   congr 1
   · rw [hsl, addX]
     simp only [shortCurve_a₁, shortCurve_a₂, zero_mul, add_zero]
     linear_combination hm2'
   · rw [hsl, addY, negY, negAddY,
       addX]
     simp only [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, zero_mul, add_zero, sub_zero]
     have hXeq : m' ^ 2 - (A : ℚ) - x₁ - x₁ = X₀ := by linear_combination hm2'
     rw [hXeq]; exact hY'
 rcases sq_eq_sq_iff_eq_or_eq_neg.mp hY0_sq with hpos | hneg
 · exact hcheck_double (-y₁) (-m) (neg_ne_zero.mpr hy1_ne) (by linear_combination heq1)
     (by linear_combination hderiv) (by linear_combination hm2) (by simp only [y₁]; linear_combination hpos)
 · exact hcheck_double y₁ m hy1_ne heq1 hderiv hm2 (by simp only [y₁]; linear_combination -hneg)
lemma wu {A B C : ℤ} {X₀ Y₀ : ℚ}
   (heq : (w0 A B C).toAffine.Equation X₀ Y₀) :
   ∃ m d ynum : ℤ, 0 < d ∧ IsCoprime m d ∧
     X₀ = (m : ℚ) / (d : ℚ) ^ 2 ∧
     ynum ^ 2 = m ^ 3 + A * m ^ 2 * d ^ 2 + B * m * d ^ 4 + C * d ^ 6 := by
 have hcur : Y₀ ^ 2 = X₀ ^ 3 + (A : ℚ) * X₀ ^ 2 + (B : ℚ) * X₀ + (C : ℚ) := by
   have h := (equation_iff X₀ Y₀).mp heq
   simpa [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆] using h
 let u : ℤ := X₀.num
 let v : ℕ := X₀.den
 let p : ℤ := Y₀.num
 let q : ℕ := Y₀.den
 have hv_pos : 0 < v := X₀.den_pos
 have hq_pos : 0 < q := Y₀.den_pos
 have hv_q : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hv_pos.ne'
 have hq_q : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
 have hX : X₀ = (u : ℚ) / (v : ℚ) := (Rat.num_div_den X₀).symm
 have hY : Y₀ = (p : ℚ) / (q : ℚ) := (Rat.num_div_den Y₀).symm
 rw [hX, hY] at hcur
 have hint_q : ((p ^ 2 * (v : ℤ) ^ 3 : ℤ) : ℚ) =
     (((q : ℤ) ^ 2 * (u ^ 3 + A * u ^ 2 * (v : ℤ) + B * u * (v : ℤ) ^ 2 + C * (v : ℤ) ^ 3) : ℤ) : ℚ) := by
   push_cast; field_simp [hv_q, hq_q] at hcur; linear_combination hcur
 have hint : p ^ 2 * (v : ℤ) ^ 3 =
     (q : ℤ) ^ 2 * (u ^ 3 + A * u ^ 2 * (v : ℤ) + B * u * (v : ℤ) ^ 2 + C * (v : ℤ) ^ 3) := by
   exact_mod_cast hint_q
 have hcop_pq : Nat.Coprime p.natAbs q := Y₀.reduced
 have hcop_uv : Nat.Coprime u.natAbs v := X₀.reduced
 have hcop_v_rhs : Nat.Coprime v (u ^ 3 + A * u ^ 2 * (v : ℤ) + B * u * (v : ℤ) ^ 2 + C * (v : ℤ) ^ 3).natAbs := by
   have h1 : IsCoprime (v : ℤ) (u ^ 3) := (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hcop_uv.symm)).pow_right
   obtain ⟨r, s, hrs⟩ := h1
   have h2 : IsCoprime (v : ℤ) (u ^ 3 + A * u ^ 2 * (v : ℤ) + B * u * (v : ℤ) ^ 2 + C * (v : ℤ) ^ 3) :=
     ⟨r - s * (A * u ^ 2 + B * u * (v : ℤ) + C * (v : ℤ) ^ 2), s, by linear_combination hrs⟩
   simpa [Nat.Coprime, Int.gcd] using Int.isCoprime_iff_gcd_eq_one.mp h2
 have hv3_eq_q2 : v ^ 3 = q ^ 2 := by
   have hnat : p.natAbs ^ 2 * v ^ 3 =
       q ^ 2 * (u ^ 3 + A * u ^ 2 * (v : ℤ) + B * u * (v : ℤ) ^ 2 + C * (v : ℤ) ^ 3).natAbs := by
     have h := congr_arg Int.natAbs hint
     simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using h
   have hd1 : v ^ 3 ∣ q ^ 2 := by
     have hcop3 : Nat.Coprime (v ^ 3) (u ^ 3 + A * u ^ 2 * (v : ℤ) + B * u * (v : ℤ) ^ 2 + C * (v : ℤ) ^ 3).natAbs :=
       hcop_v_rhs.pow_left 3
     exact hcop3.dvd_of_dvd_mul_right ⟨p.natAbs ^ 2, by linarith⟩
   have hd2 : q ^ 2 ∣ v ^ 3 := by
     have hcop2 : Nat.Coprime (q ^ 2) (p.natAbs ^ 2) := (hcop_pq.symm).pow 2 2
     exact hcop2.dvd_of_dvd_mul_left ⟨(u ^ 3 + A * u ^ 2 * (v : ℤ) + B * u * (v : ℤ) ^ 2 + C * (v : ℤ) ^ 3).natAbs, by linarith⟩
   exact Nat.dvd_antisymm hd1 hd2
 have hv_dvd_q : v ∣ q := by
   have hsq : v ^ 2 ∣ q ^ 2 := ⟨v, by linarith [hv3_eq_q2]⟩
   exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hsq
 obtain ⟨dn, hdn⟩ := hv_dvd_q
 have hv_eq_d2 : v = dn ^ 2 := by
   have h1 : v ^ 2 * v = v ^ 2 * dn ^ 2 := by rw [← pow_succ, hv3_eq_q2, hdn]; ring
   exact Nat.eq_of_mul_eq_mul_left (pow_pos hv_pos 2) h1
 have hdn_pos : 0 < dn := by
   by_contra h0; have : dn = 0 := by omega
   rw [this, zero_pow (by norm_num : 2 ≠ 0)] at hv_eq_d2; omega
 have hcop_ud : IsCoprime u (dn : ℤ) := by
   have h1 : Nat.Coprime u.natAbs (dn ^ 2) := hv_eq_d2 ▸ hcop_uv
   have h2 : Nat.Coprime u.natAbs dn := h1.coprime_dvd_right (dvd_pow_self dn (by norm_num : 2 ≠ 0))
   exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using h2)
 refine ⟨u, (dn : ℤ), p, Nat.cast_pos.mpr hdn_pos, hcop_ud, ?_, ?_⟩
 · rw [hX, hv_eq_d2]; push_cast; rfl
 · have hq2_eq : (q : ℤ) ^ 2 = (v : ℤ) ^ 3 := by exact_mod_cast hv3_eq_q2.symm
   rw [hq2_eq] at hint
   have hv3_ne : (v : ℤ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr hv_pos.ne')
   have hp2 : p ^ 2 = u ^ 3 + A * u ^ 2 * (v : ℤ) + B * u * (v : ℤ) ^ 2 + C * (v : ℤ) ^ 3 :=
     mul_right_cancel₀ hv3_ne (by linear_combination hint)
   rw [hp2, hv_eq_d2]; push_cast; ring
private lemma wj (c₂ c₁ c₀ lo hi : ℝ) (hle : lo ≤ hi)
   (hsign : (lo ^ 3 + c₂ * lo ^ 2 + c₁ * lo + c₀ ≤ 0 ∧ 0 ≤ hi ^ 3 + c₂ * hi ^ 2 + c₁ * hi + c₀) ∨
            (hi ^ 3 + c₂ * hi ^ 2 + c₁ * hi + c₀ ≤ 0 ∧ 0 ≤ lo ^ 3 + c₂ * lo ^ 2 + c₁ * lo + c₀)) :
   ∃ r : ℝ, lo ≤ r ∧ r ≤ hi ∧ r ^ 3 + c₂ * r ^ 2 + c₁ * r + c₀ = 0 := by
 let f : ℝ → ℝ := fun t => t ^ 3 + c₂ * t ^ 2 + c₁ * t + c₀
 have hcont : ContinuousOn f (Set.Icc lo hi) := by
   have : Continuous f := by
     simp only [f]; fun_prop
   exact this.continuousOn
 rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
 · have h0 : (0 : ℝ) ∈ Set.Icc (f lo) (f hi) := ⟨h1, h2⟩
   obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Icc hle hcont h0
   exact ⟨r, hr_mem.1, hr_mem.2, hr0⟩
 · have h0 : (0 : ℝ) ∈ Set.Icc (f hi) (f lo) := ⟨h1, h2⟩
   obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Icc' hle hcont h0
   exact ⟨r, hr_mem.1, hr_mem.2, hr0⟩
private lemma wP {c₂ c₁ c₀ : ℤ} {r : ℝ}
   (hr : r ^ 3 + (c₂ : ℝ) * r ^ 2 + (c₁ : ℝ) * r + (c₀ : ℝ) = 0)
   (x : CR c₂ c₁ c₀) :
   let u1 : ℝ := (c₂ : ℝ) + r
   let u0 : ℝ := (c₁ : ℝ) + (c₂ : ℝ) * r + r ^ 2
   let L1 : ℝ := x.eR r
   let L2 : ℝ := 2 * (x.a : ℝ) - u1 * (x.b : ℝ) + (u1 ^ 2 - 2 * u0) * (x.c : ℝ)
   let L3 : ℝ := (x.b : ℝ) - u1 * (x.c : ℝ)
   L1 * (L2 ^ 2 + (4 * u0 - u1 ^ 2) * L3 ^ 2) = 4 * (x.norm : ℝ) := by
 simp only [eR, CR.norm]
 push_cast
 have hc0 : (c₀ : ℝ) = -(r ^ 3 + (c₂ : ℝ) * r ^ 2 + (c₁ : ℝ) * r) := by linear_combination hr
 rw [hc0]; ring
private lemma W3 {c₂ c₁ c₀ : ℤ} (r : ℝ) (x : CR c₂ c₁ c₀) :
   let u1 : ℝ := (c₂ : ℝ) + r
   let u0 : ℝ := (c₁ : ℝ) + (c₂ : ℝ) * r + r ^ 2
   let L1 : ℝ := x.eR r
   let L2 : ℝ := 2 * (x.a : ℝ) - u1 * (x.b : ℝ) + (u1 ^ 2 - 2 * u0) * (x.c : ℝ)
   let L3 : ℝ := (x.b : ℝ) - u1 * (x.c : ℝ)
   let det : ℝ := 2 * ((c₁ : ℝ) + 2 * (c₂ : ℝ) * r + 3 * r ^ 2)
   det * (x.a : ℝ) = (2 * (c₁ : ℝ) + 2 * (c₂ : ℝ) * r + 2 * r ^ 2) * L1 +
       ((c₂ : ℝ) * r + 2 * r ^ 2) * L2 + (-2 * (c₁ : ℝ) * r + (c₂ : ℝ) ^ 2 * r + (c₂ : ℝ) * r ^ 2) * L3 ∧
   det * (x.b : ℝ) = (2 * (c₂ : ℝ) + 2 * r) * L1 + (-(c₂ : ℝ) - r) * L2 +
       (2 * (c₁ : ℝ) - (c₂ : ℝ) ^ 2 + 3 * r ^ 2) * L3 ∧
   det * (x.c : ℝ) = 2 * L1 + (-1) * L2 + (-(c₂ : ℝ) - 3 * r) * L3 := by
 refine ⟨?_, ?_, ?_⟩ <;> simp only [eR] <;> ring
private lemma Wp {c₂ c₁ c₀ : ℤ} {r : ℝ}
   (hr : r ^ 3 + (c₂ : ℝ) * r ^ 2 + (c₁ : ℝ) * r + (c₀ : ℝ) = 0)
   {u u_inv : CR c₂ c₁ c₀} (hinv : u * u_inv = 1)
   (hu_ne1 : |u.eR r| ≠ 1)
   {e : CR c₂ c₁ c₀} (he : e.norm = 1 ∨ e.norm = -1) :
   let R := max |u.eR r| |u.eR r|⁻¹
   ∃ k : ℤ,
     let e' := e * uP u u_inv (-k)
     (e'.norm = 1 ∨ e'.norm = -1) ∧
     R⁻¹ ≤ (e'.eR r) ^ 2 ∧ (e'.eR r) ^ 2 ≤ R := by
 have hu_pos : 0 < |u.eR r| := by
   have h1 : u.eR r * u_inv.eR r = 1 := by rw [← eRm hr, hinv, eR1]
   exact abs_pos.mpr (left_ne_zero_of_mul_eq_one h1)
 have he_pos : 0 < |e.eR r| := by
   have h1 := wP hr e
   have hne : e.eR r ≠ 0 := by
     intro h0; dsimp only at h1; rw [h0, zero_mul] at h1
     rcases he with h | h <;> (rw [h] at h1; norm_num at h1)
   exact abs_pos.mpr hne
 have hlog_u_ne : Real.log |u.eR r| ≠ 0 := by
   intro h0
   have := Real.exp_log hu_pos
   rw [h0, Real.exp_zero] at this
   exact hu_ne1 this.symm
 let x : ℝ := Real.log |e.eR r| / Real.log |u.eR r|
 let k : ℤ := round x
 have hs : |x - (k : ℝ)| ≤ 1 / 2 := abs_sub_round x
 set e' := e * uP u u_inv (-k)
 have he'_abs : |e'.eR r| = |e.eR r| * |u.eR r| ^ (-k) := by
   simp only [e', eRm hr, abs_mul, eRu hr hinv]
 have he'_pos : 0 < |e'.eR r| := by
   rw [he'_abs]; exact mul_pos he_pos (zpow_pos hu_pos _)
 have hlog_e' : Real.log |e'.eR r| = (x - (k : ℝ)) * Real.log |u.eR r| := by
   rw [he'_abs, Real.log_mul he_pos.ne' (zpow_pos hu_pos _).ne', Real.log_zpow]
   have hx_mul : x * Real.log |u.eR r| = Real.log |e.eR r| := div_mul_cancel₀ _ hlog_u_ne
   push_cast; linear_combination -hx_mul
 have hR_pos : 0 < max |u.eR r| |u.eR r|⁻¹ := lt_of_lt_of_le hu_pos (le_max_left _ _)
 have hlogR : |Real.log (|u.eR r|)| = Real.log (max |u.eR r| |u.eR r|⁻¹) := by
   rcases le_or_gt 1 |u.eR r| with hge | hlt
   · have hinv_le : |u.eR r|⁻¹ ≤ |u.eR r| := (inv_le_one_of_one_le₀ hge).trans hge
     rw [max_eq_left hinv_le, abs_of_nonneg (Real.log_nonneg hge)]
   · have hle_inv : |u.eR r| ≤ |u.eR r|⁻¹ := hlt.le.trans ((one_le_inv₀ hu_pos).mpr hlt.le)
     rw [max_eq_right hle_inv, Real.log_inv, abs_of_neg (Real.log_neg hu_pos hlt)]
 have h2log_abs : |2 * Real.log (|e'.eR r|)| ≤ Real.log (max |u.eR r| |u.eR r|⁻¹) := by
   rw [← hlogR, hlog_e', show 2 * ((x - (k : ℝ)) * Real.log |u.eR r|) =
     (2 * (x - (k : ℝ))) * Real.log |u.eR r| by ring, abs_mul]
   have h2s : |2 * (x - (k : ℝ))| ≤ 1 := by
     rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
   exact mul_le_of_le_one_left (abs_nonneg _) h2s
 have hlog_sq : 2 * Real.log |e'.eR r| = Real.log (|e'.eR r| ^ 2) := by
   rw [Real.log_pow]; ring
 refine ⟨k, ?_, ?_, ?_⟩
 · rw [CR.norm_mul]
   rcases he with h1 | h1 <;> rcases nU hinv (-k) with h2 | h2 <;>
     simp [h1, h2]
 · have hge : Real.log (max |u.eR r| |u.eR r|⁻¹)⁻¹ ≤ 2 * Real.log |e'.eR r| := by
     rw [Real.log_inv]; linarith [(abs_le.mp h2log_abs).1]
   have hexp := Real.exp_le_exp.mpr hge
   rwa [Real.exp_log (inv_pos.mpr hR_pos), hlog_sq, Real.exp_log (sq_pos_of_pos he'_pos), sq_abs] at hexp
 · have hle : 2 * Real.log |e'.eR r| ≤ Real.log (max |u.eR r| |u.eR r|⁻¹) := (abs_le.mp h2log_abs).2
   have hexp := Real.exp_le_exp.mpr hle
   rwa [Real.exp_log hR_pos, hlog_sq, Real.exp_log (sq_pos_of_pos he'_pos), sq_abs] at hexp
abbrev R11 := CR (-1) 1 1
lemma wI (x : R11) (hx : x.norm = 0) : x = 0 :=
 nZ 3 (by norm_num) (by decide) x hx
private def w11 (i j k : ℤ) : ℤ × ℤ × ℤ :=
 match i, j, k with
 | 0, 3, 3 => (0, 0, 1)
 | 3, 0, 0 => (0, 0, -1)
 | _, _, _ => (0, 0, 0)
lemma w0P : g64 (-1) 1 1 w11 = true := by decide
noncomputable instance instEuclideanDomainR11 : EuclideanDomain R11 :=
 mkE wI w0P
noncomputable instance instUFM_R11 : UniqueFactorizationMonoid R11 :=
 PrincipalIdealRing.to_uniqueFactorizationMonoid
def u11 : R11 := ⟨0, 1, 0⟩
def wV : R11 := ⟨-1, 1, -1⟩
lemma Wd : u11 * wV = 1 := by apply CR.ext <;> decide
private def w0L : List (ℤ × ℤ × R11) :=
 [(-1, -1, ⟨1, -1, 1⟩), (-1, 0, ⟨-1, 0, 0⟩), (-1, 1, ⟨0, -1, 0⟩), (-1, 2, ⟨0, 0, -1⟩),
  (-1, 3, ⟨1, 1, -1⟩), (1, -1, ⟨-1, 1, -1⟩), (1, 0, ⟨1, 0, 0⟩), (1, 1, ⟨0, 1, 0⟩),
  (1, 2, ⟨0, 0, 1⟩), (1, 3, ⟨-1, -1, 1⟩)]
private lemma w0u : ∀ t ∈ w0L,
   (t.1 = -1 ∨ t.1 = 1) ∧ t.2.2 = (t.1 : R11) * uP u11 wV t.2.1 := by
 intro t ht
 simp only [w0L, List.mem_cons, List.not_mem_nil, or_false] at ht
 rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
   exact ⟨by decide, by apply CR.ext <;> decide⟩
private def w0y : Bool :=
 ([-1, 0, 1] : List ℤ).all fun a =>
 ([-1, 0, 1] : List ℤ).all fun b =>
 ([-1, 0, 1] : List ℤ).all fun c =>
   let x : R11 := ⟨a, b, c⟩
   !(x.norm == 1 || x.norm == -1) ||
   w0L.any fun t => t.2.2.a == a && t.2.2.b == b && t.2.2.c == c
private lemma w0l : w0y = true := by decide
private lemma wT {c₂ c₁ c₀ : ℤ} {u uinv : CR c₂ c₁ c₀}
   (hinv : u * uinv = 1) (m : ℤ) :
   uP u uinv (2 * m + 1) = u * uP u uinv m ^ 2 := by
 calc uP u uinv (2 * m + 1)
     = uP u uinv (1 + (m + m)) := by rw [two_mul, add_comm]
   _ = uP u uinv 1 * uP u uinv (m + m) :=
       uPa hinv 1 (m + m)
   _ = u * (uP u uinv m * uP u uinv m) := by
       rw [uPa hinv m m]; simp [uP]
   _ = u * uP u uinv m ^ 2 := by rw [sq]
private lemma wK {a b c A B C D : ℝ}
   (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) (hsum : A + B + C < D) :
   |a + b + c| < D := by
 have t1 := abs_add_le a b
 have t2 := abs_add_le (a + b) c
 linarith
private lemma Wo (r L1 L2 L3 : ℝ) (a b c : ℤ)
   (hr_lo : -55 / 100 ≤ r) (hr_hi : r ≤ -54 / 100)
   (hL1_bd : |L1| ≤ 7 / 5) (hL2_bd : |L2| ≤ 12 / 5) (hL3_bd : |L3| ≤ 11 / 10)
   (ha_eq : 2 * (1 + 2 * (-1 : ℝ) * r + 3 * r ^ 2) * (a : ℝ) =
     (2 * (1 : ℝ) + 2 * (-1 : ℝ) * r + 2 * r ^ 2) * L1 + ((-1 : ℝ) * r + 2 * r ^ 2) * L2 +
     (-2 * (1 : ℝ) * r + (-1 : ℝ) ^ 2 * r + (-1 : ℝ) * r ^ 2) * L3)
   (hb_eq : 2 * (1 + 2 * (-1 : ℝ) * r + 3 * r ^ 2) * (b : ℝ) =
     (2 * (-1 : ℝ) + 2 * r) * L1 + (-(-1 : ℝ) - r) * L2 +
     (2 * (1 : ℝ) - (-1 : ℝ) ^ 2 + 3 * r ^ 2) * L3)
   (hc_eq : 2 * (1 + 2 * (-1 : ℝ) * r + 3 * r ^ 2) * (c : ℝ) =
     2 * L1 + (-1) * L2 + (-(-1 : ℝ) - 3 * r) * L3) :
   |(a : ℝ)| < 2 ∧ |(b : ℝ)| < 2 ∧ |(c : ℝ)| < 2 := by
 set det : ℝ := 2 * (1 + 2 * (-1 : ℝ) * r + 3 * r ^ 2)
 have hdet_ge : (59 / 10 : ℝ) ≤ det := by simp only [det]; nlinarith only [hr_lo, hr_hi]
 have hdet_pos : 0 < det := by linarith only [hdet_ge]
 refine ⟨?_, ?_, ?_⟩
 · have hc1 : |2 * (1 : ℝ) + 2 * (-1 : ℝ) * r + 2 * r ^ 2| ≤ 38 / 10 := by rw [abs_le]; constructor <;> nlinarith only [hr_lo, hr_hi]
   have hc2 : |(-1 : ℝ) * r + 2 * r ^ 2| ≤ 12 / 10 := by rw [abs_le]; constructor <;> nlinarith only [hr_lo, hr_hi]
   have hc3 : |-2 * (1 : ℝ) * r + (-1 : ℝ) ^ 2 * r + (-1 : ℝ) * r ^ 2| ≤ 9 / 10 := by rw [abs_le]; constructor <;> nlinarith only [hr_lo, hr_hi]
   have m1 : |(2 * (1 : ℝ) + 2 * (-1 : ℝ) * r + 2 * r ^ 2) * L1| ≤ 532 / 100 := by
     rw [abs_mul]; exact (mul_le_mul hc1 hL1_bd (abs_nonneg _) (by norm_num)).trans (by norm_num)
   have m2 : |((-1 : ℝ) * r + 2 * r ^ 2) * L2| ≤ 288 / 100 := by
     rw [abs_mul]; exact (mul_le_mul hc2 hL2_bd (abs_nonneg _) (by norm_num)).trans (by norm_num)
   have m3 : |(-2 * (1 : ℝ) * r + (-1 : ℝ) ^ 2 * r + (-1 : ℝ) * r ^ 2) * L3| ≤ 99 / 100 := by
     rw [abs_mul]; exact (mul_le_mul hc3 hL3_bd (abs_nonneg _) (by norm_num)).trans (by norm_num)
   have hmul : |det * (a : ℝ)| < det * 2 := by rw [ha_eq]; exact wK m1 m2 m3 (by linarith only [hdet_ge])
   rw [abs_mul, abs_of_pos hdet_pos] at hmul
   exact lt_of_mul_lt_mul_left hmul hdet_pos.le
 · have hc1 : |2 * (-1 : ℝ) + 2 * r| ≤ 32 / 10 := by rw [abs_le]; constructor <;> nlinarith only [hr_lo, hr_hi]
   have hc2 : |-(-1 : ℝ) - r| ≤ 16 / 10 := by rw [abs_le]; constructor <;> nlinarith only [hr_lo, hr_hi]
   have hc3 : |2 * (1 : ℝ) - (-1 : ℝ) ^ 2 + 3 * r ^ 2| ≤ 2 := by rw [abs_le]; constructor <;> nlinarith only [hr_lo, hr_hi]
   have m1 : |(2 * (-1 : ℝ) + 2 * r) * L1| ≤ 448 / 100 := by
     rw [abs_mul]; exact (mul_le_mul hc1 hL1_bd (abs_nonneg _) (by norm_num)).trans (by norm_num)
   have m2 : |(-(-1 : ℝ) - r) * L2| ≤ 384 / 100 := by
     rw [abs_mul]; exact (mul_le_mul hc2 hL2_bd (abs_nonneg _) (by norm_num)).trans (by norm_num)
   have m3 : |(2 * (1 : ℝ) - (-1 : ℝ) ^ 2 + 3 * r ^ 2) * L3| ≤ 22 / 10 := by
     rw [abs_mul]; exact (mul_le_mul hc3 hL3_bd (abs_nonneg _) (by norm_num)).trans (by norm_num)
   have hmul : |det * (b : ℝ)| < det * 2 := by rw [hb_eq]; exact wK m1 m2 m3 (by linarith only [hdet_ge])
   rw [abs_mul, abs_of_pos hdet_pos] at hmul
   exact lt_of_mul_lt_mul_left hmul hdet_pos.le
 · have hc3 : |-(-1 : ℝ) - 3 * r| ≤ 27 / 10 := by rw [abs_le]; constructor <;> nlinarith only [hr_lo, hr_hi]
   have m1 : |2 * L1| ≤ 14 / 5 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hL1_bd]
   have m2 : |(-1 : ℝ) * L2| ≤ 12 / 5 := by simpa using hL2_bd
   have m3 : |(-(-1 : ℝ) - 3 * r) * L3| ≤ 297 / 100 := by
     rw [abs_mul]; exact (mul_le_mul hc3 hL3_bd (abs_nonneg _) (by norm_num)).trans (by norm_num)
   have hmul : |det * (c : ℝ)| < det * 2 := by rw [hc_eq]; exact wK m1 m2 m3 (by linarith only [hdet_ge])
   rw [abs_mul, abs_of_pos hdet_pos] at hmul
   exact lt_of_mul_lt_mul_left hmul hdet_pos.le
private lemma Wh (r L1 L2 L3 R : ℝ)
   (hr_lo : -55 / 100 ≤ r) (hr_hi : r ≤ -54 / 100)
   (hR_le : R ≤ 50 / 27) (hR_pos : 0 < R)
   (hlo_sq : R⁻¹ ≤ L1 ^ 2) (hhi_sq : L1 ^ 2 ≤ R)
   (hsq16 : L1 ^ 2 * (L2 ^ 2 + (4 * (1 + (-1 : ℝ) * r + r ^ 2) - ((-1 : ℝ) + r) ^ 2) * L3 ^ 2) ^ 2 = 16) :
   |L1| ≤ 7 / 5 ∧ |L2| ≤ 12 / 5 ∧ |L3| ≤ 11 / 10 := by
 set D : ℝ := 4 * (1 + (-1 : ℝ) * r + r ^ 2) - ((-1 : ℝ) + r) ^ 2
 have hDr_ge : (49 / 10 : ℝ) ≤ D := by simp only [D]; nlinarith only [hr_lo, hr_hi]
 have hL1_bd : |L1| ≤ 7 / 5 := by
   have h1 : L1 ^ 2 ≤ (7 / 5 : ℝ) ^ 2 := by linarith only [hhi_sq, hR_le]
   nlinarith only [h1, sq_abs L1, abs_nonneg L1]
 have hQ_sq : (L2 ^ 2 + D * L3 ^ 2) ^ 2 ≤ 800 / 27 := by
   have hL1_ge : (27 / 50 : ℝ) ≤ L1 ^ 2 := by
     have h := (inv_le_inv₀ (by norm_num) hR_pos).mpr hR_le
     norm_num at h
     exact h.trans hlo_sq
   nlinarith only [hsq16, hL1_ge, sq_nonneg (L2 ^ 2 + D * L3 ^ 2)]
 have hL2_bd : |L2| ≤ 12 / 5 := by
   have hle : L2 ^ 2 ≤ L2 ^ 2 + D * L3 ^ 2 := by nlinarith only [hDr_ge, sq_nonneg L3]
   have hsq : (L2 ^ 2) ^ 2 ≤ (L2 ^ 2 + D * L3 ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hle 2
   have h1 : L2 ^ 4 ≤ (12 / 5 : ℝ) ^ 4 := by nlinarith only [hsq, hQ_sq]
   have h2 : L2 ^ 2 ≤ (12 / 5 : ℝ) ^ 2 := by nlinarith only [h1, sq_nonneg (L2 ^ 2 - (12 / 5 : ℝ) ^ 2)]
   nlinarith only [h2, sq_abs L2, abs_nonneg L2]
 have hL3_bd : |L3| ≤ 11 / 10 := by
   have hle : (49 / 10 : ℝ) * L3 ^ 2 ≤ L2 ^ 2 + D * L3 ^ 2 := by nlinarith only [hDr_ge, sq_nonneg L2, sq_nonneg L3]
   have hsq : ((49 / 10 : ℝ) * L3 ^ 2) ^ 2 ≤ (L2 ^ 2 + D * L3 ^ 2) ^ 2 :=
     pow_le_pow_left₀ (by nlinarith only [sq_nonneg L3]) hle 2
   have h1 : (49 / 10 : ℝ) ^ 2 * L3 ^ 4 ≤ 800 / 27 := by nlinarith only [hsq, hQ_sq]
   have h2 : L3 ^ 2 ≤ (11 / 10 : ℝ) ^ 2 := by nlinarith only [h1, sq_nonneg (L3 ^ 2 - (11 / 10 : ℝ) ^ 2)]
   nlinarith only [h2, sq_abs L3, abs_nonneg L3]
 exact ⟨hL1_bd, hL2_bd, hL3_bd⟩
private lemma w0q (e' : R11) (he'_norm : e'.norm = 1 ∨ e'.norm = -1)
   (ha_lt2 : |(e'.a : ℝ)| < 2) (hb_lt2 : |(e'.b : ℝ)| < 2) (hc_lt2 : |(e'.c : ℝ)| < 2) :
   ∃ sgn e : ℤ, (sgn = -1 ∨ sgn = 1) ∧ e' = (sgn : R11) * uP u11 wV e := by
 have hmem : ∀ z : ℤ, |(z : ℝ)| < 2 → z ∈ ([-1, 0, 1] : List ℤ) := by
   intro z hz
   have h1 : -2 < z ∧ z < 2 := abs_lt.mp (by exact_mod_cast hz)
   have : z = -1 ∨ z = 0 ∨ z = 1 := by omega
   rcases this with h | h | h <;> simp [h]
 have hbox := w0l
 simp only [w0y, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
   Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.any_eq_true, Bool.and_eq_true,
   beq_iff_eq] at hbox
 have hbox_e' := hbox e'.a (hmem _ ha_lt2) e'.b (hmem _ hb_lt2) e'.c (hmem _ hc_lt2)
 have hnorm_true : ¬ (e'.norm ≠ 1 ∧ e'.norm ≠ -1) := fun h => he'_norm.elim h.1 h.2
 rcases hbox_e' with hfalse | ⟨⟨sgn, e, val⟩, ht_mem, ⟨⟨hta, htb⟩, htc⟩⟩
 · exact absurd hfalse hnorm_true
 obtain ⟨hsgn_pm, ht_eq⟩ := w0u (sgn, e, val) ht_mem
 dsimp only at hsgn_pm ht_eq
 exact ⟨sgn, e, hsgn_pm, (CR.ext hta.symm htb.symm htc.symm).trans ht_eq⟩
lemma Wy (u : R11) (hu : u.norm = 1) :
   ∃ v : R11, u = v ^ 2 ∨ u = (⟨0, -1, 0⟩ : R11) * v ^ 2 := by
 obtain ⟨r, hr_lo, hr_hi, hr0⟩ := wj (-1) 1 1 (-55 / 100) (-54 / 100)
   (by norm_num) (Or.inl ⟨by norm_num, by norm_num⟩)
 have hr0' : r ^ 3 + ((-1 : ℤ) : ℝ) * r ^ 2 + ((1 : ℤ) : ℝ) * r + ((1 : ℤ) : ℝ) = 0 := by
   push_cast; exact hr0
 have hu_r : |u11.eR r| = -r := by
   simp only [u11, eR]; push_cast; rw [abs_of_neg (by linarith)]; ring
 have hu_ne1 : |u11.eR r| ≠ 1 := by rw [hu_r]; linarith
 obtain ⟨k, he'_norm, hlo_sq, hhi_sq⟩ := Wp hr0' Wd hu_ne1 (Or.inl hu)
 set e' : R11 := u * uP u11 wV (-k)
 have hR_le : max |u11.eR r| |u11.eR r|⁻¹ ≤ 50 / 27 := by
   rw [hu_r]; refine max_le (by linarith) ?_
   rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
 have hR_pos : 0 < max |u11.eR r| |u11.eR r|⁻¹ := by
   rw [hu_r]; exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
 set u1 : ℝ := (-1 : ℝ) + r
 set u0 : ℝ := (1 : ℝ) + (-1 : ℝ) * r + r ^ 2
 set L1 : ℝ := e'.eR r
 set L2 : ℝ := 2 * (e'.a : ℝ) - u1 * (e'.b : ℝ) + (u1 ^ 2 - 2 * u0) * (e'.c : ℝ)
 set L3 : ℝ := (e'.b : ℝ) - u1 * (e'.c : ℝ)
 have hsq16 : L1 ^ 2 * (L2 ^ 2 + (4 * u0 - u1 ^ 2) * L3 ^ 2) ^ 2 = 16 := by
   have hid := wP hr0' e'
   have hsq := congr_arg (fun z : ℝ => z ^ 2) hid
   rcases he'_norm with h | h <;> (rw [h] at hsq; push_cast at hsq; linear_combination hsq)
 obtain ⟨hL1_bd, hL2_bd, hL3_bd⟩ :=
   Wh r L1 L2 L3 _ hr_lo hr_hi hR_le hR_pos hlo_sq hhi_sq hsq16
 obtain ⟨ha_eq, hb_eq, hc_eq⟩ := W3 r e'
 have ha_eq' : 2 * (1 + 2 * (-1 : ℝ) * r + 3 * r ^ 2) * (e'.a : ℝ) =
     (2 * (1 : ℝ) + 2 * (-1 : ℝ) * r + 2 * r ^ 2) * L1 + ((-1 : ℝ) * r + 2 * r ^ 2) * L2 +
     (-2 * (1 : ℝ) * r + (-1 : ℝ) ^ 2 * r + (-1 : ℝ) * r ^ 2) * L3 := by
   simpa only [Int.cast_one, Int.cast_neg] using ha_eq
 have hb_eq' : 2 * (1 + 2 * (-1 : ℝ) * r + 3 * r ^ 2) * (e'.b : ℝ) =
     (2 * (-1 : ℝ) + 2 * r) * L1 + (-(-1 : ℝ) - r) * L2 +
     (2 * (1 : ℝ) - (-1 : ℝ) ^ 2 + 3 * r ^ 2) * L3 := by
   simpa only [Int.cast_one, Int.cast_neg] using hb_eq
 have hc_eq' : 2 * (1 + 2 * (-1 : ℝ) * r + 3 * r ^ 2) * (e'.c : ℝ) =
     2 * L1 + (-1) * L2 + (-(-1 : ℝ) - 3 * r) * L3 := by
   simpa only [Int.cast_one, Int.cast_neg] using hc_eq
 obtain ⟨ha_lt2, hb_lt2, hc_lt2⟩ :=
   Wo r L1 L2 L3 e'.a e'.b e'.c hr_lo hr_hi hL1_bd hL2_bd hL3_bd ha_eq' hb_eq' hc_eq'
 obtain ⟨sgn, e, hsgn_pm, heq'⟩ := w0q e' he'_norm ha_lt2 hb_lt2 hc_lt2
 have hu_eq : u = (sgn : R11) * uP u11 wV (e + k) := by
   calc u = e' * uP u11 wV k := by
         simp only [e', mul_assoc, ← uPa Wd, neg_add_cancel,
           uPz, mul_one]
     _ = ((sgn : R11) * uP u11 wV e) * uP u11 wV k := by rw [heq']
     _ = (sgn : R11) * uP u11 wV (e + k) := by
         rw [mul_assoc, ← uPa Wd]
 have hpow_even_odd : ∃ m : ℤ, (e + k = 2 * m) ∨ (e + k = 2 * m + 1) := by
   refine ⟨(e + k) / 2, ?_⟩; omega
 obtain ⟨m, hm | hm⟩ := hpow_even_odd
 ·
   have hsq : uP u11 wV (2 * m) = uP u11 wV m ^ 2 := by
     rw [sq, ← uPa Wd, two_mul]
   rw [hm, hsq] at hu_eq
   have hN := congr_arg CR.norm hu_eq
   rw [hu, CR.norm_mul, CR.norm_intCast, CR.norm_pow] at hN
   rcases hsgn_pm with rfl | rfl
   · exfalso; nlinarith only [hN, sq_nonneg (uP u11 wV m).norm]
   · exact ⟨uP u11 wV m, Or.inl (by simpa using hu_eq)⟩
 ·
   have hsq : uP u11 wV (2 * m + 1) = u11 * uP u11 wV m ^ 2 :=
     wT Wd m
   rw [hm, hsq] at hu_eq
   have hN := congr_arg CR.norm hu_eq
   rw [hu, CR.norm_mul, CR.norm_mul, CR.norm_intCast, CR.norm_pow] at hN
   have hu11N : u11.norm = -1 := by decide
   rw [hu11N] at hN
   rcases hsgn_pm with rfl | rfl
   · refine ⟨uP u11 wV m, Or.inr ?_⟩
     rw [hu_eq, ← mul_assoc]; congr 1
   · exfalso; nlinarith only [hN, sq_nonneg (uP u11 wV m).norm]
private def WA : Bool :=
 ([0, 1, 2, 3] : List ℤ).all fun b0 =>
 ([0, 1, 2, 3] : List ℤ).all fun b1 =>
 ([0, 1, 2, 3] : List ℤ).all fun b2 =>
   let b : R11 := ⟨b0, b1, b2⟩
   let rhs : R11 := (⟨0, -1, 0⟩ : R11) * (⟨0, -1, 1⟩ : R11) * (b * b)
   !(rhs.b % 8 == 7 && rhs.c % 8 == 1)
private def WH : Bool :=
 ([0, 1, 2, 3] : List ℤ).all fun b0 =>
 ([0, 1, 2, 3] : List ℤ).all fun b1 =>
 ([0, 1, 2, 3] : List ℤ).all fun b2 =>
   let b : R11 := ⟨b0, b1, b2⟩
   let rhs : R11 := (⟨0, -1, 0⟩ : R11) * (b * b)
   let ra := rhs.a % 8
   let rb := rhs.b % 8
   let rc := rhs.c % 8
   !((ra == 1 && rb == 0 && rc == 0) || (ra == 5 && rb == 6 && rc == 2))
private lemma WS : WA = true := by decide
private lemma w08 : WH = true := by decide
private lemma wt {c₂ c₁ c₀ : ℤ} (s t : ℤ) (α : CR c₂ c₁ c₀) :
   ((s : CR c₂ c₁ c₀) - (t : CR c₂ c₁ c₀) * α).a = s - t * α.a ∧
   ((s : CR c₂ c₁ c₀) - (t : CR c₂ c₁ c₀) * α).b = -t * α.b ∧
   ((s : CR c₂ c₁ c₀) - (t : CR c₂ c₁ c₀) * α).c = -t * α.c := by
 refine ⟨?_, ?_, ?_⟩ <;> simp only [sub_a, sub_b, sub_c,
   mul_a, mul_b, mul_c, intCast_a,
   intCast_b, intCast_c] <;> ring
private lemma WB (x : ℤ) : x % 4 ∈ ([0, 1, 2, 3] : List ℤ) := by
 have : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
 rcases this with h | h | h | h <;> simp [h]
private lemma int_mod8_mem (x : ℤ) : x % 8 ∈ ([0, 1, 2, 3, 4, 5, 6, 7] : List ℤ) := by
 have : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
        x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
 rcases this with h | h | h | h | h | h | h | h <;> simp [h]
private lemma W2 {x : ℤ} (hx : ¬ (2 : ℤ) ∣ x) : x % 8 ∈ ([1, 3, 5, 7] : List ℤ) := by
 have : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
 rcases this with h | h | h | h <;> simp [h]
private lemma wO (x : ℤ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
 set q := x / 4
 have h : x = 4 * q ∨ x = 4 * q + 1 ∨ x = 4 * q + 2 ∨ x = 4 * q + 3 := by omega
 rcases h with h | h | h | h
 · left; rw [h]; ring_nf; omega
 · right; left; rw [h]; ring_nf; omega
 · right; right; rw [h]; ring_nf; omega
 · right; left; rw [h]; ring_nf; omega
private lemma W8 (x : ℤ) : x ^ 2 % 8 ∈ ([0, 1, 4] : List ℤ) := by
 rcases wO x with h | h | h <;> simp [h]
private lemma W9 {x : ℤ} (hx : ¬ (2 : ℤ) ∣ x) : x ^ 2 % 8 = 1 := by
 set q := x / 4
 have h : x = 4 * q + 1 ∨ x = 4 * q + 3 := by omega
 rcases h with h | h <;> (rw [h]; ring_nf; omega)
private lemma wr {x : ℤ} (h8 : (8 : ℤ) ∣ x ^ 2) : (4 : ℤ) ∣ x := by
 obtain ⟨k, hk⟩ := h8
 set q := x / 4
 have h : x = 4 * q ∨ x = 4 * q + 1 ∨ x = 4 * q + 2 ∨ x = 4 * q + 3 := by omega
 rcases h with h | h | h | h
 · exact ⟨q, h⟩
 · rw [h] at hk; ring_nf at hk; omega
 · rw [h] at hk; ring_nf at hk; omega
 · rw [h] at hk; ring_nf at hk; omega
private lemma wA {a b c : ℤ} (h : 2 * b = a ^ 3 + 2 * c) : (2 : ℤ) ∣ a := by
 set q := a / 2
 have ha : a = 2 * q ∨ a = 2 * q + 1 := by omega
 rcases ha with ha | ha
 · exact ⟨q, ha⟩
 · rw [ha] at h; ring_nf at h; omega
private lemma wi {a d : ℤ} (hcop : IsCoprime (2 * a) d) : ¬ (2 : ℤ) ∣ d := by
 intro ⟨k, hk⟩
 obtain ⟨r, s, hrs⟩ := hcop
 have : (2 : ℤ) ∣ 1 := by rw [← hrs, hk]; exact ⟨r * a + s * k, by ring⟩
 omega
private lemma wk {a d : ℤ} (hcop : IsCoprime (2 * a) d) : IsCoprime a (d ^ 2) := by
 obtain ⟨r, s, hrs⟩ := hcop
 have h1 : IsCoprime a d := ⟨2 * r, s, by linear_combination hrs⟩
 exact h1.pow_right
private lemma Wg {c₂ c₁ c₀ : ℤ} (b : CR c₂ c₁ c₀) :
   ∃ b0 ∈ ([0, 1, 2, 3] : List ℤ), ∃ b1 ∈ ([0, 1, 2, 3] : List ℤ), ∃ b2 ∈ ([0, 1, 2, 3] : List ℤ),
   ∀ w : CR c₂ c₁ c₀,
     (w * b ^ 2).a % 8 = (w * (⟨b0, b1, b2⟩ * ⟨b0, b1, b2⟩)).a % 8 ∧
     (w * b ^ 2).b % 8 = (w * (⟨b0, b1, b2⟩ * ⟨b0, b1, b2⟩)).b % 8 ∧
     (w * b ^ 2).c % 8 = (w * (⟨b0, b1, b2⟩ * ⟨b0, b1, b2⟩)).c % 8 := by
 refine ⟨b.a % 4, WB b.a, b.b % 4, WB b.b, b.c % 4, WB b.c, fun w => ?_⟩
 let b' : CR c₂ c₁ c₀ := ⟨b.a % 4, b.b % 4, b.c % 4⟩
 let k : CR c₂ c₁ c₀ := ⟨b.a / 4, b.b / 4, b.c / 4⟩
 have hb_eq : b = b' + ((4 : ℤ) : CR c₂ c₁ c₀) * k := by
   apply CR.ext <;> simp only [b', k, add_a, add_b, add_c,
     mul_a, mul_b, mul_c, intCast_a, intCast_b,
     intCast_c, zero_mul, mul_zero, add_zero, sub_zero] <;> omega
 have hdiff : w * b ^ 2 - w * (b' * b') =
     ((8 : ℤ) : CR c₂ c₁ c₀) * (w * k * (b' + ((2 : ℤ) : CR c₂ c₁ c₀) * k)) := by
   have h4 : ((4 : ℤ) : CR c₂ c₁ c₀) * ((4 : ℤ) : CR c₂ c₁ c₀) =
       ((8 : ℤ) : CR c₂ c₁ c₀) * ((2 : ℤ) : CR c₂ c₁ c₀) := by
     rw [← Int.cast_mul, ← Int.cast_mul]; rfl
   have h24 : ((2 : ℤ) : CR c₂ c₁ c₀) * ((4 : ℤ) : CR c₂ c₁ c₀) =
       ((8 : ℤ) : CR c₂ c₁ c₀) := by rw [← Int.cast_mul]; rfl
   have h2 : (2 : CR c₂ c₁ c₀) = ((2 : ℤ) : CR c₂ c₁ c₀) := (Int.cast_ofNat 2).symm
   rw [hb_eq]
   calc w * (b' + ((4 : ℤ) : CR c₂ c₁ c₀) * k) ^ 2 - w * (b' * b')
       = (2 : CR c₂ c₁ c₀) * ((4 : ℤ) : CR c₂ c₁ c₀) * (w * k * b') +
         (((4 : ℤ) : CR c₂ c₁ c₀) * ((4 : ℤ) : CR c₂ c₁ c₀)) * (w * k * k) := by ring
     _ = ((8 : ℤ) : CR c₂ c₁ c₀) * (w * k * b') +
         ((8 : ℤ) : CR c₂ c₁ c₀) * ((2 : ℤ) : CR c₂ c₁ c₀) * (w * k * k) := by rw [h2, h24, h4]
     _ = ((8 : ℤ) : CR c₂ c₁ c₀) * (w * k * (b' + ((2 : ℤ) : CR c₂ c₁ c₀) * k)) := by ring
 set d := w * k * (b' + ((2 : ℤ) : CR c₂ c₁ c₀) * k)
 have ha : (w * b ^ 2).a - (w * (b' * b')).a = 8 * d.a := by
   have := congr_arg CR.a hdiff
   simpa only [sub_a, mul_a, intCast_a, intCast_b,
     intCast_c, zero_mul, mul_zero, add_zero, sub_zero] using this
 have hb : (w * b ^ 2).b - (w * (b' * b')).b = 8 * d.b := by
   have := congr_arg CR.b hdiff
   simpa only [sub_b, mul_b, intCast_a, intCast_b,
     intCast_c, zero_mul, mul_zero, add_zero, sub_zero] using this
 have hc : (w * b ^ 2).c - (w * (b' * b')).c = 8 * d.c := by
   have := congr_arg CR.c hdiff
   simpa only [sub_c, mul_c, intCast_a, intCast_b,
     intCast_c, zero_mul, mul_zero, add_zero, sub_zero] using this
 dsimp only [b'] at ha hb hc
 exact ⟨by omega, by omega, by omega⟩
private def phi11 (x : R11) : CRQ (-4) 0 16 :=
 ⟨(x.a : ℚ) + (x.b : ℚ) + (x.c : ℚ), (x.b : ℚ) / 2, -(x.b : ℚ) / 4 - (x.c : ℚ) / 4⟩
private lemma w0S (x y : R11) : phi11 (x * y) = phi11 x * phi11 y := by
 apply CRQ.ext <;> simp [phi11] <;> ring
theorem w03 : Finite (w0 (-4) 0 16).toAffine.Point := by
 have hD3 : (-4 : ℤ) ^ 2 * 0 ^ 2 - 4 * 0 ^ 3 - 4 * (-4) ^ 3 * 16 - 27 * 16 ^ 2 + 18 * (-4) * 0 * 16 ≠ 0 := by norm_num
 refine w8 (-4) 0 16 hD3 ({0})
   (by intro t ht; simp at ht; exact Or.inl ht) ?_
 intro P
 rcases P with _ | ⟨X₀, Y₀, hns⟩
 · exact ⟨0, by simp, 0, by rw [nsmul_zero, add_zero]; rfl⟩
 refine ⟨0, by simp, ?_⟩
 simp only [zero_add]
 obtain ⟨m, d, ynum, hd_pos, hcop_md, hX₀, hynum⟩ := wu hns.1
 let α : R11 := ⟨0, 1, -1⟩
 let pi2 : R11 := ⟨0, -1, 1⟩
 let sq2 : R11 := ⟨1, -1, 0⟩
 have hidx : det3 (1 : R11) α (α ^ 2) = 1 ∨ det3 (1 : R11) α (α ^ 2) = -1 := by decide
 have hex_sq : ∃ γ : R11, (m : R11) - ((2 * d ^ 2 : ℤ) : R11) * α = γ ^ 2 := by
   by_cases hm2 : (2 : ℤ) ∣ m
   · obtain ⟨a, rfl⟩ := hm2
     have hd_odd : ¬ ((2 : ℤ) ∣ d) := wi hcop_md
     have hcop_ad : IsCoprime a (d ^ 2) := wk hcop_md
     have hy4 : (4 : ℤ) ∣ ynum :=
       wr ⟨a ^ 3 - 2 * a ^ 2 * d ^ 2 + 2 * d ^ 6, by linarith⟩
     obtain ⟨b, rfl⟩ := hy4
     have hb_eq : 2 * b ^ 2 = a ^ 3 - 2 * a ^ 2 * d ^ 2 + 2 * d ^ 6 := by linarith
     have ha_even : (2 : ℤ) ∣ a :=
       wA (b := b ^ 2) (c := -a ^ 2 * d ^ 2 + d ^ 6) (by linarith)
     obtain ⟨a', ha'⟩ := ha_even
     have h2_eq : (2 : R11) = pi2 * sq2 ^ 2 := by apply CR.ext <;> decide
     have hpi2_dvd : pi2 ∣ ((a : R11) - ((d ^ 2 : ℤ) : R11) * α) := by
       refine ⟨(a' : R11) * sq2 ^ 2 + ((d ^ 2 : ℤ) : R11), ?_⟩
       have hα_pi2 : α = -pi2 := by apply CR.ext <;> decide
       have ha_cast : (a : R11) = (2 : R11) * (a' : R11) := by rw [ha']; push_cast; rfl
       rw [ha_cast, h2_eq, hα_pi2]; ring
     obtain ⟨z, hz⟩ := hpi2_dvd
     have hnorm_lin : ((a : R11) - ((d ^ 2 : ℤ) : R11) * α).norm = 2 * b ^ 2 := by
       have h1 : ((a : R11) - ((d ^ 2 : ℤ) : R11) * α).norm = a ^ 3 - 2 * a ^ 2 * d ^ 2 + 2 * d ^ 6 := by
         simp only [α, CR.norm, sub_a, sub_b, sub_c,
           mul_a, mul_b, mul_c, intCast_a,
           intCast_b, intCast_c]; ring
       rw [h1, ← hb_eq]
     have hz_norm : z.norm = b ^ 2 := by
       have h1 := congr_arg CR.norm hz
       rw [hnorm_lin, CR.norm_mul] at h1
       have hpiN : pi2.norm = 2 := by decide
       rw [hpiN] at h1; linarith
     have hb_ne : b ≠ 0 := by
       intro hb0
       have hz0 : z = 0 := wI z (by rw [hz_norm, hb0]; norm_num)
       rw [hz0, mul_zero] at hz
       have hc := congr_arg CR.c hz
       simp only [α, sub_c, mul_c, intCast_a, intCast_b,
         intCast_c, zero_c] at hc
       nlinarith
     obtain ⟨u, β, hu_norm, hz_eq⟩ := crF wI
       hidx hcop_ad ⟨pi2, by rw [hz, mul_comm]⟩ hb_ne hz_norm
     rcases Wy u hu_norm with ⟨v, rfl | rfl⟩
     · refine ⟨pi2 * sq2 * v * β, ?_⟩
       have h1 : ((2 * a : ℤ) : R11) - ((2 * d ^ 2 : ℤ) : R11) * α =
           (2 : R11) * ((a : R11) - ((d ^ 2 : ℤ) : R11) * α) := by push_cast; ring
       rw [h1, hz, hz_eq, h2_eq]; ring
     · exfalso
       obtain ⟨b0, hb0, b1, hb1, b2, hb2, hmod⟩ := Wg (v * β)
       have hchk := WS
       simp only [WA, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
         beq_eq_false_iff_ne] at hchk
       have hbad := hchk b0 hb0 b1 hb1 b2 hb2
       have hmain : (a : R11) - ((d ^ 2 : ℤ) : R11) * α =
           ((⟨0, -1, 0⟩ : R11) * pi2) * (v * β) ^ 2 := by rw [hz, hz_eq]; ring
       have hmod' := hmod ((⟨0, -1, 0⟩ : R11) * pi2)
       rw [← hmain] at hmod'
       obtain ⟨_, hb_lhs, hc_lhs⟩ := wt a (d ^ 2) α
       dsimp only [α] at hb_lhs hc_lhs
       dsimp only [pi2] at hmod'
       rw [hb_lhs, hc_lhs] at hmod'
       have hd2_mod8 : d ^ 2 % 8 = 1 := W9 hd_odd
       rcases hbad with h1 | h2 <;> omega
   · have hcop_m2d : IsCoprime m (2 * d ^ 2) := by
       have h2m : IsCoprime m 2 := ⟨1, -(m / 2), by omega⟩
       exact h2m.mul_right hcop_md.pow_right
     have hnorm_lin : ((m : R11) - ((2 * d ^ 2 : ℤ) : R11) * α).norm = ynum ^ 2 := by
       have h1 : ((m : R11) - ((2 * d ^ 2 : ℤ) : R11) * α).norm =
           m ^ 3 - 4 * m ^ 2 * d ^ 2 + 16 * d ^ 6 := by
         simp only [α, CR.norm, sub_a, sub_b, sub_c,
           mul_a, mul_b, mul_c, intCast_a,
           intCast_b, intCast_c]; ring
       rw [h1]; linarith [hynum]
     have hy_ne : ynum ≠ 0 := by
       intro h0
       have hz0 : ((m : R11) - ((2 * d ^ 2 : ℤ) : R11) * α) = 0 :=
         wI _ (by rw [hnorm_lin, h0]; norm_num)
       have hc := congr_arg CR.c hz0
       simp only [α, sub_c, mul_c, intCast_a, intCast_b,
         intCast_c, zero_c] at hc
       nlinarith
     obtain ⟨u, β, hu_norm, hz_eq⟩ := crF wI
       hidx hcop_m2d dvd_rfl hy_ne hnorm_lin
     rcases Wy u hu_norm with ⟨v, rfl | rfl⟩
     · exact ⟨v * β, by rw [hz_eq]; ring⟩
     · exfalso
       obtain ⟨b0, hb0, b1, hb1, b2, hb2, hmod⟩ := Wg (v * β)
       have hchk := w08
       simp only [WH, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
         Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hchk
       have hbad := hchk b0 hb0 b1 hb1 b2 hb2
       have hval_sq : ((m % 8) ^ 3 - 4 * (m % 8) ^ 2 * (d ^ 2 % 8)) % 8 = 0 ∨
           ((m % 8) ^ 3 - 4 * (m % 8) ^ 2 * (d ^ 2 % 8)) % 8 = 1 ∨
           ((m % 8) ^ 3 - 4 * (m % 8) ^ 2 * (d ^ 2 % 8)) % 8 = 4 := by
         have hcon : ((m % 8) ^ 3 - 4 * (m % 8) ^ 2 * (d ^ 2 % 8)) % 8 = ynum ^ 2 % 8 := by
           have h1 : (m ^ 3 - 4 * m ^ 2 * d ^ 2) % 8 = ynum ^ 2 % 8 := by
             have : ynum ^ 2 = (m ^ 3 - 4 * m ^ 2 * d ^ 2) + 8 * (2 * d ^ 6) := by linarith
             omega
           rw [← h1]
           set qm := m / 8; set rm := m % 8
           set qd := d ^ 2 / 8; set rd := d ^ 2 % 8
           have hm_q : m = 8 * qm + rm := (Int.mul_ediv_add_emod m 8).symm
           have hd_q : d ^ 2 = 8 * qd + rd := (Int.mul_ediv_add_emod (d ^ 2) 8).symm
           rw [hm_q, hd_q]; ring_nf; omega
         rw [hcon]; exact wO ynum
       have hmain : (m : R11) - ((2 * d ^ 2 : ℤ) : R11) * α =
           (⟨0, -1, 0⟩ : R11) * (v * β) ^ 2 := by rw [hz_eq]; ring
       have hmod' := hmod (⟨0, -1, 0⟩ : R11)
       rw [← hmain] at hmod'
       obtain ⟨ha_lhs, hb_lhs, hc_lhs⟩ := wt m (2 * d ^ 2) α
       dsimp only [α] at ha_lhs hb_lhs hc_lhs
       rw [ha_lhs, hb_lhs, hc_lhs] at hmod'
       have hm_cases : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by
         have := W2 hm2; simpa using this
       have hd_cases : d ^ 2 % 8 = 0 ∨ d ^ 2 % 8 = 1 ∨ d ^ 2 % 8 = 4 := by
         have := W8 d; simpa using this
       have htri : (m % 8 = 1 ∧ (-(2 * d ^ 2)) % 8 = 0 ∧ (2 * d ^ 2) % 8 = 0) ∨
           (m % 8 = 5 ∧ (-(2 * d ^ 2)) % 8 = 6 ∧ (2 * d ^ 2) % 8 = 2) := by
         rcases hm_cases with hm' | hm' | hm' | hm' <;> rcases hd_cases with hd' | hd' | hd' <;>
           rw [hm', hd'] at hval_sq <;> norm_num at hval_sq
         · left; omega
         · left; omega
         · right; omega
       rcases htri with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
       · rcases hbad.1 with (h | h) | h <;> omega
       · rcases hbad.2 with (h | h) | h <;> omega
 obtain ⟨γ, hγ⟩ := hex_sq
 have hd_ne : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd_pos.ne'
 let γQ : CRQ (-4) 0 16 :=
   ⟨(phi11 γ).u0 / (d : ℚ), (phi11 γ).u1 / (d : ℚ), (phi11 γ).u2 / (d : ℚ)⟩
 have hγQ_sq : γQ * γQ = ⟨X₀, -1, 0⟩ := by
   have h1 := congr_arg phi11 hγ
   rw [show γ ^ 2 = γ * γ from sq γ, w0S] at h1
   have h_lhs : phi11 ((m : R11) - ((2 * d ^ 2 : ℤ) : R11) * α) = ⟨(m : ℚ), -(d : ℚ) ^ 2, 0⟩ := by
     apply CRQ.ext <;>
       (simp only [phi11, α, sub_a, sub_b, sub_c,
         mul_a, mul_b, mul_c, intCast_a,
         intCast_b, intCast_c]; push_cast; ring)
   rw [h_lhs] at h1
   have h0 := congr_arg CRQ.u0 h1; simp only [CRQ.mul_u0] at h0
   have h1' := congr_arg CRQ.u1 h1; simp only [CRQ.mul_u1] at h1'
   have h2 := congr_arg CRQ.u2 h1; simp only [CRQ.mul_u2] at h2
   apply CRQ.ext
   · simp only [γQ, CRQ.mul_u0, hX₀]; field_simp [hd_ne]; linear_combination -h0
   · simp only [γQ, CRQ.mul_u1]; field_simp [hd_ne]; linear_combination -h1'
   · simp only [γQ, CRQ.mul_u2]; field_simp [hd_ne]; linear_combination -h2
 obtain ⟨Q, hQ⟩ := wQ hD3 hns γQ hγQ_sq
 exact ⟨Q, hQ.symm⟩
abbrev R19 := CR 0 (-2) (-2)
lemma wH (x : R19) (hx : x.norm = 0) : x = 0 :=
 nZ 5 (by norm_num) (by decide) x hx
private def w19 (i j k : ℤ) : ℤ × ℤ × ℤ :=
 match i, j, k with
 | 0, 1, 0 => (-1, 0, 0) | 0, 2, 0 => (-1, 0, 0) | 1, 2, 0 => (-1, 0, 0)
 | 0, 3, 0 => (0, 1, 0)  | 0, 3, 3 => (0, 1, 0)  | 1, 3, 0 => (0, 1, 0)
 | 2, 0, 3 => (0, -1, 0) | 3, 0, 0 => (0, -1, 0) | 3, 0, 3 => (0, -1, 0)
 | 2, 1, 3 => (1, 0, 0)  | 3, 1, 3 => (1, 0, 0)  | 3, 2, 3 => (1, 0, 0)
 | _, _, _ => (0, 0, 0)
lemma w0O : g64 0 (-2) (-2) w19 = true := by decide
noncomputable instance instEuclideanDomainR19 : EuclideanDomain R19 :=
 mkE wH w0O
noncomputable instance instUFM_R19 : UniqueFactorizationMonoid R19 :=
 PrincipalIdealRing.to_uniqueFactorizationMonoid
def u19 : R19 := ⟨1, 1, 0⟩
def Wc : R19 := ⟨-1, -1, 1⟩
lemma Wb : u19 * Wc = 1 := by apply CR.ext <;> decide
private def w0K : List (ℤ × ℤ × R19) :=
 [(-1, -1, ⟨1, 1, -1⟩), (-1, 0, ⟨-1, 0, 0⟩), (-1, 1, ⟨-1, -1, 0⟩),
  (1, -1, ⟨-1, -1, 1⟩), (1, 0, ⟨1, 0, 0⟩), (1, 1, ⟨1, 1, 0⟩)]
private lemma w0t : ∀ t ∈ w0K,
   (t.1 = -1 ∨ t.1 = 1) ∧ t.2.2 = (t.1 : R19) * uP u19 Wc t.2.1 := by
 intro t ht
 simp only [w0K, List.mem_cons, List.not_mem_nil, or_false] at ht
 rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
   exact ⟨by decide, by apply CR.ext <;> decide⟩
private def w0x : Bool :=
 ([-2, -1, 0, 1, 2] : List ℤ).all fun a =>
 ([-1, 0, 1] : List ℤ).all fun b =>
 ([-1, 0, 1] : List ℤ).all fun c =>
   let x : R19 := ⟨a, b, c⟩
   !(x.norm == 1 || x.norm == -1) ||
   w0K.any fun t => t.2.2.a == a && t.2.2.b == b && t.2.2.c == c
private lemma w0k : w0x = true := by decide
private lemma Wn (r L1 L2 L3 : ℝ) (a b c : ℤ)
   (hr_lo : 176 / 100 ≤ r) (hr_hi : r ≤ 177 / 100)
   (hL1_bd : |L1| ≤ 17 / 10) (hL2_bd : |L2| ≤ 26 / 10) (hL3_bd : |L3| ≤ 23 / 10)
   (ha_eq : 2 * ((-2 : ℝ) + 2 * (0 : ℝ) * r + 3 * r ^ 2) * (a : ℝ) =
     (2 * (-2 : ℝ) + 2 * (0 : ℝ) * r + 2 * r ^ 2) * L1 + ((0 : ℝ) * r + 2 * r ^ 2) * L2 +
     (-2 * (-2 : ℝ) * r + (0 : ℝ) ^ 2 * r + (0 : ℝ) * r ^ 2) * L3)
   (hb_eq : 2 * ((-2 : ℝ) + 2 * (0 : ℝ) * r + 3 * r ^ 2) * (b : ℝ) =
     (2 * (0 : ℝ) + 2 * r) * L1 + (-(0 : ℝ) - r) * L2 +
     (2 * (-2 : ℝ) - (0 : ℝ) ^ 2 + 3 * r ^ 2) * L3)
   (hc_eq : 2 * ((-2 : ℝ) + 2 * (0 : ℝ) * r + 3 * r ^ 2) * (c : ℝ) =
     2 * L1 + (-1) * L2 + (-(0 : ℝ) - 3 * r) * L3) :
   |(a : ℝ)| < 3 ∧ |(b : ℝ)| < 2 ∧ |(c : ℝ)| < 2 := by
 set det : ℝ := 2 * ((-2 : ℝ) + 2 * (0 : ℝ) * r + 3 * r ^ 2)
 have hdet_ge : (145 / 10 : ℝ) ≤ det := by simp only [det]; nlinarith only [hr_lo, hr_hi]
 have hdet_pos : 0 < det := by linarith only [hdet_ge]
 refine ⟨?_, ?_, ?_⟩
 · have hc1 : |2 * (-2 : ℝ) + 2 * (0 : ℝ) * r + 2 * r ^ 2| ≤ 23 / 10 := by rw [abs_le]; constructor <;> nlinarith only [hr_lo, hr_hi]
   have hc2 : |(0 : ℝ) * r + 2 * r ^ 2| ≤ 63 / 10 := by rw [abs_le]; constructor <;> nlinarith only [hr_lo, hr_hi]
   have hc3 : |-2 * (-2 : ℝ) * r + (0 : ℝ) ^ 2 * r + (0 : ℝ) * r ^ 2| ≤ 71 / 10 := by rw [abs_le]; constructor <;> nlinarith only [hr_lo, hr_hi]
   have m1 : |(2 * (-2 : ℝ) + 2 * (0 : ℝ) * r + 2 * r ^ 2) * L1| ≤ 391 / 100 := by
     rw [abs_mul]; exact (mul_le_mul hc1 hL1_bd (abs_nonneg _) (by norm_num)).trans (by norm_num)
   have m2 : |((0 : ℝ) * r + 2 * r ^ 2) * L2| ≤ 1638 / 100 := by
     rw [abs_mul]; exact (mul_le_mul hc2 hL2_bd (abs_nonneg _) (by norm_num)).trans (by norm_num)
   have m3 : |(-2 * (-2 : ℝ) * r + (0 : ℝ) ^ 2 * r + (0 : ℝ) * r ^ 2) * L3| ≤ 1633 / 100 := by
     rw [abs_mul]; exact (mul_le_mul hc3 hL3_bd (abs_nonneg _) (by norm_num)).trans (by norm_num)
   have hmul : |det * (a : ℝ)| < det * 3 := by rw [ha_eq]; exact wK m1 m2 m3 (by linarith only [hdet_ge])
   rw [abs_mul, abs_of_pos hdet_pos] at hmul
   exact lt_of_mul_lt_mul_left hmul hdet_pos.le
 · have hc1 : |2 * (0 : ℝ) + 2 * r| ≤ 36 / 10 := by rw [abs_le]; constructor <;> nlinarith only [hr_lo, hr_hi]
   have hc2 : |-(0 : ℝ) - r| ≤ 18 / 10 := by rw [abs_le]; constructor <;> nlinarith only [hr_lo, hr_hi]
   have hc3 : |2 * (-2 : ℝ) - (0 : ℝ) ^ 2 + 3 * r ^ 2| ≤ 54 / 10 := by rw [abs_le]; constructor <;> nlinarith only [hr_lo, hr_hi]
   have m1 : |(2 * (0 : ℝ) + 2 * r) * L1| ≤ 612 / 100 := by
     rw [abs_mul]; exact (mul_le_mul hc1 hL1_bd (abs_nonneg _) (by norm_num)).trans (by norm_num)
   have m2 : |(-(0 : ℝ) - r) * L2| ≤ 468 / 100 := by
     rw [abs_mul]; exact (mul_le_mul hc2 hL2_bd (abs_nonneg _) (by norm_num)).trans (by norm_num)
   have m3 : |(2 * (-2 : ℝ) - (0 : ℝ) ^ 2 + 3 * r ^ 2) * L3| ≤ 1242 / 100 := by
     rw [abs_mul]; exact (mul_le_mul hc3 hL3_bd (abs_nonneg _) (by norm_num)).trans (by norm_num)
   have hmul : |det * (b : ℝ)| < det * 2 := by rw [hb_eq]; exact wK m1 m2 m3 (by linarith only [hdet_ge])
   rw [abs_mul, abs_of_pos hdet_pos] at hmul
   exact lt_of_mul_lt_mul_left hmul hdet_pos.le
 · have hc3 : |-(0 : ℝ) - 3 * r| ≤ 54 / 10 := by rw [abs_le]; constructor <;> nlinarith only [hr_lo, hr_hi]
   have m1 : |2 * L1| ≤ 34 / 10 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hL1_bd]
   have m2 : |(-1 : ℝ) * L2| ≤ 26 / 10 := by simpa using hL2_bd
   have m3 : |(-(0 : ℝ) - 3 * r) * L3| ≤ 1242 / 100 := by
     rw [abs_mul]; exact (mul_le_mul hc3 hL3_bd (abs_nonneg _) (by norm_num)).trans (by norm_num)
   have hmul : |det * (c : ℝ)| < det * 2 := by rw [hc_eq]; exact wK m1 m2 m3 (by linarith only [hdet_ge])
   rw [abs_mul, abs_of_pos hdet_pos] at hmul
   exact lt_of_mul_lt_mul_left hmul hdet_pos.le
lemma Wx (u : R19) (hu : u.norm = 1) :
   ∃ v : R19, u = v ^ 2 ∨ u = u19 * v ^ 2 := by
 obtain ⟨r, hr_lo, hr_hi, hr0⟩ := wj 0 (-2) (-2) (176 / 100) (177 / 100)
   (by norm_num) (Or.inl ⟨by norm_num, by norm_num⟩)
 have hr0' : r ^ 3 + ((0 : ℤ) : ℝ) * r ^ 2 + ((-2 : ℤ) : ℝ) * r + ((-2 : ℤ) : ℝ) = 0 := by
   push_cast; exact hr0
 have hu_r : |u19.eR r| = 1 + r := by
   simp only [u19, eR]; push_cast; rw [abs_of_pos (by linarith)]; ring
 have hu_ne1 : |u19.eR r| ≠ 1 := by rw [hu_r]; linarith
 obtain ⟨k, he'_norm, hlo_sq, hhi_sq⟩ := Wp hr0' Wb hu_ne1 (Or.inl hu)
 set e' : R19 := u * uP u19 Wc (-k)
 have hR_le : max |u19.eR r| |u19.eR r|⁻¹ ≤ 277 / 100 := by
   rw [hu_r]; refine max_le (by linarith) ?_
   exact (inv_le_one_of_one_le₀ (by linarith)).trans (by norm_num)
 have hR_pos : 0 < max |u19.eR r| |u19.eR r|⁻¹ := by
   rw [hu_r]; exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
 set u1 : ℝ := (0 : ℝ) + r
 set u0 : ℝ := (-2 : ℝ) + (0 : ℝ) * r + r ^ 2
 set L1 : ℝ := e'.eR r
 set L2 : ℝ := 2 * (e'.a : ℝ) - u1 * (e'.b : ℝ) + (u1 ^ 2 - 2 * u0) * (e'.c : ℝ)
 set L3 : ℝ := (e'.b : ℝ) - u1 * (e'.c : ℝ)
 have hDr_ge : (129 / 100 : ℝ) ≤ 4 * u0 - u1 ^ 2 := by simp only [u0, u1]; nlinarith only [hr_lo, hr_hi]
 have hL1_bd : |L1| ≤ 17 / 10 := by
   have h1 : L1 ^ 2 ≤ (17 / 10 : ℝ) ^ 2 := by
     have : L1 ^ 2 ≤ 277 / 100 := hhi_sq.trans hR_le
     linarith
   nlinarith only [h1, sq_abs L1, abs_nonneg L1]
 have hQ_sq : (L2 ^ 2 + (4 * u0 - u1 ^ 2) * L3 ^ 2) ^ 2 ≤ 4432 / 100 := by
   have hid := wP hr0' e'
   have hsq16 : L1 ^ 2 * (L2 ^ 2 + (4 * u0 - u1 ^ 2) * L3 ^ 2) ^ 2 = 16 := by
     have hsq := congr_arg (fun z : ℝ => z ^ 2) hid
     rcases he'_norm with h | h <;> (rw [h] at hsq; push_cast at hsq; linear_combination hsq)
   have hL1_ge : (100 / 277 : ℝ) ≤ L1 ^ 2 := by
     have h := (inv_le_inv₀ (by norm_num) hR_pos).mpr hR_le
     norm_num at h
     exact h.trans hlo_sq
   nlinarith only [hsq16, hL1_ge, sq_nonneg (L2 ^ 2 + (4 * u0 - u1 ^ 2) * L3 ^ 2)]
 have hL2_bd : |L2| ≤ 26 / 10 := by
   have h1 : L2 ^ 4 ≤ (26 / 10 : ℝ) ^ 4 := by
     have hle : L2 ^ 2 ≤ L2 ^ 2 + (4 * u0 - u1 ^ 2) * L3 ^ 2 := by nlinarith only [hDr_ge, sq_nonneg L3]
     have hsq : (L2 ^ 2) ^ 2 ≤ (L2 ^ 2 + (4 * u0 - u1 ^ 2) * L3 ^ 2) ^ 2 :=
       pow_le_pow_left₀ (sq_nonneg _) hle 2
     nlinarith only [hsq, hQ_sq]
   have h2 : L2 ^ 2 ≤ (26 / 10 : ℝ) ^ 2 := by nlinarith only [h1, sq_nonneg (L2 ^ 2 - (26 / 10 : ℝ) ^ 2)]
   nlinarith only [h2, sq_abs L2, abs_nonneg L2]
 have hL3_bd : |L3| ≤ 23 / 10 := by
   have h1 : (129 / 100 : ℝ) ^ 2 * L3 ^ 4 ≤ 4432 / 100 := by
     have hle : (129 / 100 : ℝ) * L3 ^ 2 ≤ L2 ^ 2 + (4 * u0 - u1 ^ 2) * L3 ^ 2 := by
       nlinarith only [hDr_ge, sq_nonneg L2, sq_nonneg L3]
     have hsq : ((129 / 100 : ℝ) * L3 ^ 2) ^ 2 ≤ (L2 ^ 2 + (4 * u0 - u1 ^ 2) * L3 ^ 2) ^ 2 :=
       pow_le_pow_left₀ (by nlinarith only [sq_nonneg L3]) hle 2
     nlinarith only [hsq, hQ_sq]
   have h2 : L3 ^ 2 ≤ (23 / 10 : ℝ) ^ 2 := by nlinarith only [h1, sq_nonneg (L3 ^ 2 - (23 / 10 : ℝ) ^ 2)]
   nlinarith only [h2, sq_abs L3, abs_nonneg L3]
 obtain ⟨ha_eq, hb_eq, hc_eq⟩ := W3 r e'
 have ha_eq' : 2 * ((-2 : ℝ) + 2 * (0 : ℝ) * r + 3 * r ^ 2) * (e'.a : ℝ) =
     (2 * (-2 : ℝ) + 2 * (0 : ℝ) * r + 2 * r ^ 2) * L1 + ((0 : ℝ) * r + 2 * r ^ 2) * L2 +
     (-2 * (-2 : ℝ) * r + (0 : ℝ) ^ 2 * r + (0 : ℝ) * r ^ 2) * L3 := by
   simpa only [Int.cast_zero, Int.cast_neg, Int.cast_ofNat] using ha_eq
 have hb_eq' : 2 * ((-2 : ℝ) + 2 * (0 : ℝ) * r + 3 * r ^ 2) * (e'.b : ℝ) =
     (2 * (0 : ℝ) + 2 * r) * L1 + (-(0 : ℝ) - r) * L2 +
     (2 * (-2 : ℝ) - (0 : ℝ) ^ 2 + 3 * r ^ 2) * L3 := by
   simpa only [Int.cast_zero, Int.cast_neg, Int.cast_ofNat] using hb_eq
 have hc_eq' : 2 * ((-2 : ℝ) + 2 * (0 : ℝ) * r + 3 * r ^ 2) * (e'.c : ℝ) =
     2 * L1 + (-1) * L2 + (-(0 : ℝ) - 3 * r) * L3 := by
   simpa only [Int.cast_zero, Int.cast_neg, Int.cast_ofNat] using hc_eq
 obtain ⟨ha_lt3, hb_lt2, hc_lt2⟩ :=
   Wn r L1 L2 L3 e'.a e'.b e'.c hr_lo hr_hi hL1_bd hL2_bd hL3_bd ha_eq' hb_eq' hc_eq'
 have ha_mem : e'.a ∈ ([-2, -1, 0, 1, 2] : List ℤ) := by
   have h1 : -3 < e'.a ∧ e'.a < 3 := abs_lt.mp (by exact_mod_cast ha_lt3)
   have : e'.a = -2 ∨ e'.a = -1 ∨ e'.a = 0 ∨ e'.a = 1 ∨ e'.a = 2 := by omega
   rcases this with h | h | h | h | h <;> simp [h]
 have hb_mem : e'.b ∈ ([-1, 0, 1] : List ℤ) := by
   have h1 : -2 < e'.b ∧ e'.b < 2 := abs_lt.mp (by exact_mod_cast hb_lt2)
   have : e'.b = -1 ∨ e'.b = 0 ∨ e'.b = 1 := by omega
   rcases this with h | h | h <;> simp [h]
 have hc_mem : e'.c ∈ ([-1, 0, 1] : List ℤ) := by
   have h1 : -2 < e'.c ∧ e'.c < 2 := abs_lt.mp (by exact_mod_cast hc_lt2)
   have : e'.c = -1 ∨ e'.c = 0 ∨ e'.c = 1 := by omega
   rcases this with h | h | h <;> simp [h]
 have hbox := w0k
 simp only [w0x, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
   Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.any_eq_true, Bool.and_eq_true,
   beq_iff_eq] at hbox
 have hbox_e' := hbox e'.a ha_mem e'.b hb_mem e'.c hc_mem
 have hnorm_true : ¬ (e'.norm ≠ 1 ∧ e'.norm ≠ -1) := fun h => he'_norm.elim h.1 h.2
 rcases hbox_e' with hfalse | ⟨⟨sgn, e, val⟩, ht_mem, ⟨⟨hta, htb⟩, htc⟩⟩
 · exact absurd hfalse hnorm_true
 obtain ⟨hsgn_pm, ht_eq⟩ := w0t (sgn, e, val) ht_mem
 dsimp only at hsgn_pm ht_eq
 have heq' : e' = (sgn : R19) * uP u19 Wc e :=
   (CR.ext hta.symm htb.symm htc.symm).trans ht_eq
 have hu_eq : u = (sgn : R19) * uP u19 Wc (e + k) := by
   calc u = e' * uP u19 Wc k := by
         simp only [e', mul_assoc, ← uPa Wb, neg_add_cancel,
           uPz, mul_one]
     _ = ((sgn : R19) * uP u19 Wc e) * uP u19 Wc k := by rw [heq']
     _ = (sgn : R19) * uP u19 Wc (e + k) := by
         rw [mul_assoc, ← uPa Wb]
 have hu19N : ∀ n : ℤ, (uP u19 Wc n).norm = 1 := by
   intro n
   have h1 : u19.norm = 1 := by decide
   have h2 : Wc.norm = 1 := by decide
   cases n with
   | ofNat m => simp [uP, CR.norm_pow, h1]
   | negSucc m => simp [uP, CR.norm_pow, h2]
 have hsgn1 : sgn = 1 := by
   have hN := congr_arg CR.norm hu_eq
   rw [hu, CR.norm_mul, CR.norm_intCast, hu19N] at hN
   rcases hsgn_pm with h | h
   · rw [h] at hN; norm_num at hN
   · exact h
 rw [hsgn1] at hu_eq; simp only [Int.cast_one, one_mul] at hu_eq
 have hpow_even_odd : ∃ m : ℤ, (e + k = 2 * m) ∨ (e + k = 2 * m + 1) := ⟨(e + k) / 2, by omega⟩
 obtain ⟨m, hm | hm⟩ := hpow_even_odd
 · refine ⟨uP u19 Wc m, Or.inl ?_⟩
   rw [hu_eq, hm, sq, ← uPa Wb, two_mul]
 · refine ⟨uP u19 Wc m, Or.inr ?_⟩
   rw [hu_eq, hm, wT Wb m]
private def Wz : Bool :=
 ([0, 1, 2, 3] : List ℤ).all fun b0 =>
 ([0, 1, 2, 3] : List ℤ).all fun b1 =>
 ([0, 1, 2, 3] : List ℤ).all fun b2 =>
   let b : R19 := ⟨b0, b1, b2⟩
   let rhs : R19 := u19 * (⟨2, 1, -1⟩ : R19) * (b * b)
   !(rhs.b % 8 == 1 && rhs.c % 8 == 7)
private def WG : Bool :=
 ([0, 1, 2, 3] : List ℤ).all fun b0 =>
 ([0, 1, 2, 3] : List ℤ).all fun b1 =>
 ([0, 1, 2, 3] : List ℤ).all fun b2 =>
   let b : R19 := ⟨b0, b1, b2⟩
   let rhs : R19 := u19 * (b * b)
   let ra := rhs.a % 8
   let rb := rhs.b % 8
   let rc := rhs.c % 8
   !((ra == 1 && rb == 0 && rc == 0) || (ra == 1 && rb == 2 && rc == 6))
private lemma WR : Wz = true := by decide
private lemma w07 : WG = true := by decide
private def phi19 (x : R19) : CRQ 4 16 16 :=
 ⟨(x.a : ℚ) + 2 * (x.b : ℚ) + 4 * (x.c : ℚ), (x.b : ℚ) / 2 + (x.c : ℚ),
   (x.b : ℚ) / 4 + (x.c : ℚ) / 4⟩
private lemma w0R (x y : R19) : phi19 (x * y) = phi19 x * phi19 y := by
 apply CRQ.ext <;> simp [phi19] <;> ring
theorem w02 : Finite (w0 4 16 16).toAffine.Point := by
 have hD3 : (4 : ℤ) ^ 2 * 16 ^ 2 - 4 * 16 ^ 3 - 4 * 4 ^ 3 * 16 - 27 * 16 ^ 2 + 18 * 4 * 16 * 16 ≠ 0 := by norm_num
 refine w8 4 16 16 hD3 ({0})
   (by intro t ht; simp at ht; exact Or.inl ht) ?_
 intro P
 rcases P with _ | ⟨X₀, Y₀, hns⟩
 · exact ⟨0, by simp, 0, by rw [nsmul_zero, add_zero]; rfl⟩
 refine ⟨0, by simp, ?_⟩
 simp only [zero_add]
 obtain ⟨m, d, ynum, hd_pos, hcop_md, hX₀, hynum⟩ := wu hns.1
 let α : R19 := ⟨-2, -1, 1⟩
 let pi2 : R19 := ⟨2, 1, -1⟩
 let sq2 : R19 := ⟨0, 1, 0⟩
 have hidx : det3 (1 : R19) α (α ^ 2) = 1 ∨ det3 (1 : R19) α (α ^ 2) = -1 := by decide
 have hex_sq : ∃ γ : R19, (m : R19) - ((2 * d ^ 2 : ℤ) : R19) * α = γ ^ 2 := by
   by_cases hm2 : (2 : ℤ) ∣ m
   · obtain ⟨a, rfl⟩ := hm2
     have hd_odd : ¬ ((2 : ℤ) ∣ d) := wi hcop_md
     have hcop_ad : IsCoprime a (d ^ 2) := wk hcop_md
     have hy4 : (4 : ℤ) ∣ ynum :=
       wr ⟨a ^ 3 + 2 * a ^ 2 * d ^ 2 + 4 * a * d ^ 4 + 2 * d ^ 6, by linarith⟩
     obtain ⟨b, rfl⟩ := hy4
     have hb_eq : 2 * b ^ 2 = a ^ 3 + 2 * a ^ 2 * d ^ 2 + 4 * a * d ^ 4 + 2 * d ^ 6 := by linarith
     have ha_even : (2 : ℤ) ∣ a :=
       wA (b := b ^ 2) (c := a ^ 2 * d ^ 2 + 2 * a * d ^ 4 + d ^ 6) (by linarith)
     obtain ⟨a', ha'⟩ := ha_even
     have h2_eq : (2 : R19) = pi2 * sq2 ^ 2 := by apply CR.ext <;> decide
     have hpi2_dvd : pi2 ∣ ((a : R19) - ((d ^ 2 : ℤ) : R19) * α) := by
       refine ⟨(a' : R19) * sq2 ^ 2 + ((d ^ 2 : ℤ) : R19), ?_⟩
       have hα_pi2 : α = -pi2 := by apply CR.ext <;> decide
       have ha_cast : (a : R19) = (2 : R19) * (a' : R19) := by rw [ha']; push_cast; rfl
       rw [ha_cast, h2_eq, hα_pi2]; ring
     obtain ⟨z, hz⟩ := hpi2_dvd
     have hnorm_lin : ((a : R19) - ((d ^ 2 : ℤ) : R19) * α).norm = 2 * b ^ 2 := by
       have h1 : ((a : R19) - ((d ^ 2 : ℤ) : R19) * α).norm =
           a ^ 3 + 2 * a ^ 2 * d ^ 2 + 4 * a * d ^ 4 + 2 * d ^ 6 := by
         simp only [α, CR.norm, sub_a, sub_b, sub_c,
           mul_a, mul_b, mul_c, intCast_a,
           intCast_b, intCast_c]; ring
       rw [h1, ← hb_eq]
     have hz_norm : z.norm = b ^ 2 := by
       have h1 := congr_arg CR.norm hz
       rw [hnorm_lin, CR.norm_mul] at h1
       have hpiN : pi2.norm = 2 := by decide
       rw [hpiN] at h1; linarith
     have hb_ne : b ≠ 0 := by
       intro hb0
       have hz0 : z = 0 := wH z (by rw [hz_norm, hb0]; norm_num)
       rw [hz0, mul_zero] at hz
       have hc := congr_arg CR.c hz
       simp only [α, sub_c, mul_c, intCast_a, intCast_b,
         intCast_c, zero_c] at hc
       nlinarith
     obtain ⟨u, β, hu_norm, hz_eq⟩ := crF wH
       hidx hcop_ad ⟨pi2, by rw [hz, mul_comm]⟩ hb_ne hz_norm
     rcases Wx u hu_norm with ⟨v, rfl | rfl⟩
     · refine ⟨pi2 * sq2 * v * β, ?_⟩
       have h1 : ((2 * a : ℤ) : R19) - ((2 * d ^ 2 : ℤ) : R19) * α =
           (2 : R19) * ((a : R19) - ((d ^ 2 : ℤ) : R19) * α) := by push_cast; ring
       rw [h1, hz, hz_eq, h2_eq]; ring
     · exfalso
       obtain ⟨b0, hb0, b1, hb1, b2, hb2, hmod⟩ := Wg (v * β)
       have hchk := WR
       simp only [Wz, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
         beq_eq_false_iff_ne] at hchk
       have hbad := hchk b0 hb0 b1 hb1 b2 hb2
       have hmain : (a : R19) - ((d ^ 2 : ℤ) : R19) * α = (u19 * pi2) * (v * β) ^ 2 := by
         rw [hz, hz_eq]; ring
       have hmod' := hmod (u19 * pi2)
       rw [← hmain] at hmod'
       obtain ⟨_, hb_lhs, hc_lhs⟩ := wt a (d ^ 2) α
       dsimp only [α] at hb_lhs hc_lhs
       dsimp only [pi2] at hmod'
       rw [hb_lhs, hc_lhs] at hmod'
       have hd2_mod8 : d ^ 2 % 8 = 1 := W9 hd_odd
       rcases hbad with h1 | h2 <;> omega
   · have hcop_m2d : IsCoprime m (2 * d ^ 2) := by
       have h2m : IsCoprime m 2 := ⟨1, -(m / 2), by omega⟩
       exact h2m.mul_right hcop_md.pow_right
     have hnorm_lin : ((m : R19) - ((2 * d ^ 2 : ℤ) : R19) * α).norm = ynum ^ 2 := by
       have h1 : ((m : R19) - ((2 * d ^ 2 : ℤ) : R19) * α).norm =
           m ^ 3 + 4 * m ^ 2 * d ^ 2 + 16 * m * d ^ 4 + 16 * d ^ 6 := by
         simp only [α, CR.norm, sub_a, sub_b, sub_c,
           mul_a, mul_b, mul_c, intCast_a,
           intCast_b, intCast_c]; ring
       rw [h1]; linarith [hynum]
     have hy_ne : ynum ≠ 0 := by
       intro h0
       have hz0 := wH _ (by rw [hnorm_lin, h0]; norm_num)
       have hc := congr_arg CR.c hz0
       simp only [α, sub_c, mul_c, intCast_a, intCast_b,
         intCast_c, zero_c] at hc
       nlinarith
     obtain ⟨u, β, hu_norm, hz_eq⟩ := crF wH
       hidx hcop_m2d dvd_rfl hy_ne hnorm_lin
     rcases Wx u hu_norm with ⟨v, rfl | rfl⟩
     · exact ⟨v * β, by rw [hz_eq]; ring⟩
     · exfalso
       obtain ⟨b0, hb0, b1, hb1, b2, hb2, hmod⟩ := Wg (v * β)
       have hchk := w07
       simp only [WG, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
         Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hchk
       have hbad := hchk b0 hb0 b1 hb1 b2 hb2
       have hval_sq : ((m % 8) ^ 3 + 4 * (m % 8) ^ 2 * (d ^ 2 % 8)) % 8 = 0 ∨
           ((m % 8) ^ 3 + 4 * (m % 8) ^ 2 * (d ^ 2 % 8)) % 8 = 1 ∨
           ((m % 8) ^ 3 + 4 * (m % 8) ^ 2 * (d ^ 2 % 8)) % 8 = 4 := by
         have hcon : ((m % 8) ^ 3 + 4 * (m % 8) ^ 2 * (d ^ 2 % 8)) % 8 = ynum ^ 2 % 8 := by
           have h1 : (m ^ 3 + 4 * m ^ 2 * d ^ 2) % 8 = ynum ^ 2 % 8 := by
             have : ynum ^ 2 = (m ^ 3 + 4 * m ^ 2 * d ^ 2) + 8 * (2 * m * d ^ 4 + 2 * d ^ 6) := by linarith
             omega
           rw [← h1]
           set qm := m / 8; set rm := m % 8
           set qd := d ^ 2 / 8; set rd := d ^ 2 % 8
           have hm_q : m = 8 * qm + rm := (Int.mul_ediv_add_emod m 8).symm
           have hd_q : d ^ 2 = 8 * qd + rd := (Int.mul_ediv_add_emod (d ^ 2) 8).symm
           rw [hm_q, hd_q]; ring_nf; omega
         rw [hcon]; exact wO ynum
       have hmain : (m : R19) - ((2 * d ^ 2 : ℤ) : R19) * α = u19 * (v * β) ^ 2 := by rw [hz_eq]; ring
       have hmod' := hmod u19
       rw [← hmain] at hmod'
       obtain ⟨ha_lhs, hb_lhs, hc_lhs⟩ := wt m (2 * d ^ 2) α
       dsimp only [α] at ha_lhs hb_lhs hc_lhs
       rw [ha_lhs, hb_lhs, hc_lhs] at hmod'
       have hm_cases : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by
         have := W2 hm2; simpa using this
       have hd_cases : d ^ 2 % 8 = 0 ∨ d ^ 2 % 8 = 1 ∨ d ^ 2 % 8 = 4 := by
         have := W8 d; simpa using this
       have htri : ((m + 4 * d ^ 2) % 8 = 1 ∧ (2 * d ^ 2) % 8 = 0 ∧ (-(2 * d ^ 2)) % 8 = 0) ∨
           ((m + 4 * d ^ 2) % 8 = 1 ∧ (2 * d ^ 2) % 8 = 2 ∧ (-(2 * d ^ 2)) % 8 = 6) := by
         rcases hm_cases with hm' | hm' | hm' | hm' <;> rcases hd_cases with hd' | hd' | hd' <;>
           rw [hm', hd'] at hval_sq <;> norm_num at hval_sq
         · left; omega
         · left; omega
         · right; omega
       rcases htri with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
       · rcases hbad.1 with (h | h) | h <;> omega
       · rcases hbad.2 with (h | h) | h <;> omega
 obtain ⟨γ, hγ⟩ := hex_sq
 have hd_ne : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd_pos.ne'
 let γQ : CRQ 4 16 16 :=
   ⟨(phi19 γ).u0 / (d : ℚ), (phi19 γ).u1 / (d : ℚ), (phi19 γ).u2 / (d : ℚ)⟩
 have hγQ_sq : γQ * γQ = ⟨X₀, -1, 0⟩ := by
   have h1 := congr_arg phi19 hγ
   rw [show γ ^ 2 = γ * γ from sq γ, w0R] at h1
   have h_lhs : phi19 ((m : R19) - ((2 * d ^ 2 : ℤ) : R19) * α) = ⟨(m : ℚ), -(d : ℚ) ^ 2, 0⟩ := by
     apply CRQ.ext <;>
       (simp only [phi19, α, sub_a, sub_b, sub_c,
         mul_a, mul_b, mul_c, intCast_a,
         intCast_b, intCast_c]; push_cast; ring)
   rw [h_lhs] at h1
   have h0 := congr_arg CRQ.u0 h1; simp only [CRQ.mul_u0] at h0
   have h1' := congr_arg CRQ.u1 h1; simp only [CRQ.mul_u1] at h1'
   have h2 := congr_arg CRQ.u2 h1; simp only [CRQ.mul_u2] at h2
   apply CRQ.ext
   · simp only [γQ, CRQ.mul_u0, hX₀]; field_simp [hd_ne]; linear_combination -h0
   · simp only [γQ, CRQ.mul_u1]; field_simp [hd_ne]; linear_combination -h1'
   · simp only [γQ, CRQ.mul_u2]; field_simp [hd_ne]; linear_combination -h2
 obtain ⟨Q, hQ⟩ := wQ hD3 hns γQ hγQ_sq
 exact ⟨Q, hQ.symm⟩
abbrev R37 := CR (-1) (-3) 1
lemma wG (x : R37) (hx : x.norm = 0) : x = 0 :=
 nZ 3 (by norm_num) (by decide) x hx
private def w37 (i j k : ℤ) : ℤ × ℤ × ℤ :=
 match i, j, k with
 | 0, 0, 0 => (0, -1, -1) | 0, 1, 0 => (0, -1, -1)
 | 0, 0, 1 => (0, -1, 0)  | 0, 1, 1 => (0, -1, 0)  | 0, 2, 0 => (0, -1, 0)
 | 1, 0, 0 => (0, -1, 0)  | 1, 1, 0 => (0, -1, 0)
 | 0, 3, 0 => (-1, 0, 0)  | 1, 2, 0 => (-1, 0, 0)
 | 2, 1, 3 => (1, 0, 0)   | 3, 0, 3 => (1, 0, 0)
 | 2, 2, 3 => (0, 1, 0)   | 2, 3, 3 => (0, 1, 0)   | 3, 1, 3 => (0, 1, 0)
 | 3, 2, 2 => (0, 1, 0)   | 3, 3, 2 => (0, 1, 0)
 | 3, 2, 3 => (0, 1, 1)   | 3, 3, 3 => (0, 1, 1)
 | _, _, _ => (0, 0, 0)
lemma w0N : g64 (-1) (-3) 1 w37 = true := by decide
noncomputable instance instEuclideanDomainR37 : EuclideanDomain R37 :=
 mkE wG w0N
noncomputable instance instUFM_R37 : UniqueFactorizationMonoid R37 :=
 PrincipalIdealRing.to_uniqueFactorizationMonoid
def u37a : R37 := ⟨0, 1, 0⟩
def wh : R37 := ⟨3, 1, -1⟩
def u37b : R37 := ⟨-2, 1, 0⟩
def we : R37 := ⟨-1, 1, 1⟩
lemma wE : u37a * wh = 1 := by apply CR.ext <;> decide
lemma wD : u37b * we = 1 := by apply CR.ext <;> decide
private def w0J : List (ℤ × ℤ × ℤ × R37) :=
 [(-1, -1, -1, ⟨2, 0, -1⟩), (-1, 0, -1, ⟨1, -1, -1⟩), (-1, 0, 0, ⟨-1, 0, 0⟩),
  (-1, 0, 1, ⟨2, -1, 0⟩), (-1, 1, 0, ⟨0, -1, 0⟩), (-1, 1, 1, ⟨0, 2, -1⟩),
  (-1, 2, 0, ⟨0, 0, -1⟩), (1, -1, -1, ⟨-2, 0, 1⟩), (1, 0, -1, ⟨-1, 1, 1⟩),
  (1, 0, 0, ⟨1, 0, 0⟩), (1, 0, 1, ⟨-2, 1, 0⟩), (1, 1, 0, ⟨0, 1, 0⟩),
  (1, 1, 1, ⟨0, -2, 1⟩), (1, 2, 0, ⟨0, 0, 1⟩)]
private lemma w0s : ∀ t ∈ w0J,
   (t.1 = -1 ∨ t.1 = 1) ∧
   t.2.2.2 = (t.1 : R37) * uP u37a wh t.2.1 *
     uP u37b we t.2.2.1 := by
 intro t ht
 simp only [w0J, List.mem_cons, List.not_mem_nil, or_false] at ht
 rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
   exact ⟨by decide, by apply CR.ext <;> decide⟩
private def w0w : Bool :=
 ([-2, -1, 0, 1, 2] : List ℤ).all fun a =>
 ([-2, -1, 0, 1, 2] : List ℤ).all fun b =>
 ([-1, 0, 1] : List ℤ).all fun c =>
   let x : R37 := ⟨a, b, c⟩
   !(x.norm == 1 || x.norm == -1) ||
   w0J.any fun t => t.2.2.2.a == a && t.2.2.2.b == b && t.2.2.2.c == c
private lemma w0j : w0w = true := by decide
private lemma Wa :
   ∃ r₁ r₂ r₃ : ℝ,
     (-149 / 100 : ℝ) ≤ r₁ ∧ r₁ ≤ -148 / 100 ∧ r₁ ^ 3 - r₁ ^ 2 - 3 * r₁ + 1 = 0 ∧
     (31 / 100 : ℝ) ≤ r₂ ∧ r₂ ≤ 32 / 100 ∧ r₂ ^ 3 - r₂ ^ 2 - 3 * r₂ + 1 = 0 ∧
     (217 / 100 : ℝ) ≤ r₃ ∧ r₃ ≤ 218 / 100 ∧ r₃ ^ 3 - r₃ ^ 2 - 3 * r₃ + 1 = 0 := by
 obtain ⟨r₁, h1l, h1h, h1⟩ := wj (-1) (-3) 1 (-149 / 100) (-148 / 100)
   (by norm_num) (Or.inl ⟨by norm_num, by norm_num⟩)
 obtain ⟨r₂, h2l, h2h, h2⟩ := wj (-1) (-3) 1 (31 / 100) (32 / 100)
   (by norm_num) (Or.inr ⟨by norm_num, by norm_num⟩)
 obtain ⟨r₃, h3l, h3h, h3⟩ := wj (-1) (-3) 1 (217 / 100) (218 / 100)
   (by norm_num) (Or.inl ⟨by norm_num, by norm_num⟩)
 exact ⟨r₁, r₂, r₃, h1l, h1h, by linear_combination h1, h2l, h2h, by linear_combination h2,
   h3l, h3h, by linear_combination h3⟩
private lemma w0T {r₁ r₂ r₃ : ℝ} (h12 : r₁ < r₂) (h23 : r₂ < r₃)
   (h1 : r₁ ^ 3 - r₁ ^ 2 - 3 * r₁ + 1 = 0)
   (h2 : r₂ ^ 3 - r₂ ^ 2 - 3 * r₂ + 1 = 0)
   (h3 : r₃ ^ 3 - r₃ ^ 2 - 3 * r₃ + 1 = 0) :
   r₁ + r₂ + r₃ = 1 ∧ r₁ * r₂ + r₁ * r₃ + r₂ * r₃ = -3 ∧ r₁ * r₂ * r₃ = -1 := by
 have h12_ne : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr h12.ne
 have h13_ne : r₁ - r₃ ≠ 0 := sub_ne_zero.mpr (h12.trans h23).ne
 have h23_ne : r₂ - r₃ ≠ 0 := sub_ne_zero.mpr h23.ne
 have hd12 : r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 - (r₁ + r₂) - 3 = 0 := by
   apply mul_left_cancel₀ h12_ne; linear_combination h1 - h2
 have hd13 : r₁ ^ 2 + r₁ * r₃ + r₃ ^ 2 - (r₁ + r₃) - 3 = 0 := by
   apply mul_left_cancel₀ h13_ne; linear_combination h1 - h3
 have hs1 : r₁ + r₂ + r₃ = 1 := by
   have : (r₂ - r₃) * (r₁ + r₂ + r₃ - 1) = 0 := by linear_combination hd12 - hd13
   have h0 := (mul_eq_zero.mp this).resolve_left h23_ne
   linarith
 have hs2' : r₁ * r₂ + r₁ * r₃ + r₂ * r₃ = -3 := by
   have hr3 : r₃ = 1 - r₁ - r₂ := by linarith
   rw [hr3]; linear_combination -hd12
 have hs3 : r₁ * r₂ * r₃ = -1 := by
   have hr3 : r₃ = 1 - r₁ - r₂ := by linarith
   rw [hr3]
   linear_combination h1 - r₁ * hd12
 exact ⟨hs1, hs2', hs3⟩
private lemma w0r {r₁ r₂ r₃ : ℝ} (h12 : r₁ < r₂) (h23 : r₂ < r₃)
   (h1 : r₁ ^ 3 - r₁ ^ 2 - 3 * r₁ + 1 = 0)
   (h2 : r₂ ^ 3 - r₂ ^ 2 - 3 * r₂ + 1 = 0)
   (h3 : r₃ ^ 3 - r₃ ^ 2 - 3 * r₃ + 1 = 0) (x : R37) :
   x.eR r₁ * x.eR r₂ * x.eR r₃ = (x.norm : ℝ) := by
 obtain ⟨hs1, hs2, hs3⟩ := w0T h12 h23 h1 h2 h3
 have he1 : r₁ + r₂ + r₃ - 1 = 0 := by linarith
 have he2 : r₁ * r₂ + r₁ * r₃ + r₂ * r₃ + 3 = 0 := by linarith
 have he3 : r₁ * r₂ * r₃ + 1 = 0 := by linarith
 have hsq : r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 = 7 := by
   linear_combination (r₁ + r₂ + r₃ + 1) * he1 - 2 * he2
 have hp22 : r₁ ^ 2 * r₂ ^ 2 + r₁ ^ 2 * r₃ ^ 2 + r₂ ^ 2 * r₃ ^ 2 = 11 := by
   linear_combination (r₁ * r₂ + r₁ * r₃ + r₂ * r₃ - 3) * he2 - 2 * (r₁ + r₂ + r₃) * he3 + 2 * he1
 have hsym12 : r₁ ^ 2 * r₂ + r₁ * r₂ ^ 2 + r₁ ^ 2 * r₃ + r₁ * r₃ ^ 2 + r₂ ^ 2 * r₃ + r₂ * r₃ ^ 2 = 0 := by
   linear_combination (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * he1 + he2 - 3 * he3
 simp only [eR, CR.norm]
 push_cast
 linear_combination (x.a : ℝ) ^ 2 * (x.b : ℝ) * he1 + (x.a : ℝ) ^ 2 * (x.c : ℝ) * hsq +
   (x.a : ℝ) * (x.b : ℝ) ^ 2 * he2 + (x.a : ℝ) * (x.b : ℝ) * (x.c : ℝ) * hsym12 +
   (x.a : ℝ) * (x.c : ℝ) ^ 2 * hp22 + (x.b : ℝ) ^ 3 * he3 +
   (x.b : ℝ) ^ 2 * (x.c : ℝ) * ((r₁ + r₂ + r₃) * he3 - he1) +
   (x.b : ℝ) * (x.c : ℝ) ^ 2 * ((r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * he3 - he2) +
   (x.c : ℝ) ^ 3 * ((r₁ * r₂ * r₃ - 1) * he3)
private lemma wL (s t a b : ℝ) (hs : |s| ≤ 1 / 2) (ht : |t| ≤ 1 / 2)
   (ha : 0 < a) (hb : 0 < b) (v : ℝ) (hv : 0 < v)
   (hlog : Real.log v = s * Real.log a + t * Real.log b) :
   v ^ 2 ≤ max a a⁻¹ * max b b⁻¹ := by
 have hRa : 0 < max a a⁻¹ := lt_of_lt_of_le ha (le_max_left _ _)
 have hRb : 0 < max b b⁻¹ := lt_of_lt_of_le hb (le_max_left _ _)
 have hlog_max : ∀ u : ℝ, 0 < u → |Real.log u| = Real.log (max u u⁻¹) := by
   intro u hu
   rcases le_or_gt 1 u with hge | hlt
   · have : u⁻¹ ≤ u := (inv_le_one_of_one_le₀ hge).trans hge
     rw [max_eq_left this, abs_of_nonneg (Real.log_nonneg hge)]
   · have : u ≤ u⁻¹ := hlt.le.trans ((one_le_inv₀ hu).mpr hlt.le)
     rw [max_eq_right this, Real.log_inv, abs_of_neg (Real.log_neg hu hlt)]
 have h2s : |2 * s| ≤ 1 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
 have h2t : |2 * t| ≤ 1 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
 have h1 : 2 * s * Real.log a ≤ |Real.log a| :=
   (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h2s)
 have h2 : 2 * t * Real.log b ≤ |Real.log b| :=
   (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h2t)
 have hle : Real.log (v ^ 2) ≤ Real.log (max a a⁻¹ * max b b⁻¹) := by
   rw [Real.log_pow, Real.log_mul hRa.ne' hRb.ne', ← hlog_max a ha, ← hlog_max b hb]
   push_cast; linarith
 have hexp := Real.exp_le_exp.mpr hle
 rwa [Real.exp_log (sq_pos_of_pos hv), Real.exp_log (mul_pos hRa hRb)] at hexp
lemma Ww (u : R37) (hu : u.norm = 1) :
   ∃ v : R37, u = v ^ 2 ∨ u = (⟨0, -1, 0⟩ : R37) * v ^ 2 ∨
     u = u37b * v ^ 2 ∨ u = (⟨0, 2, -1⟩ : R37) * v ^ 2 := by
 obtain ⟨r₁, r₂, r₃, h1l, h1h, h1, h2l, h2h, h2, h3l, h3h, h3⟩ := Wa
 have h12 : r₁ < r₂ := by linarith
 have h23 : r₂ < r₃ := by linarith
 have hr1_eq : r₁ ^ 3 + ((-1 : ℤ) : ℝ) * r₁ ^ 2 + ((-3 : ℤ) : ℝ) * r₁ + ((1 : ℤ) : ℝ) = 0 := by push_cast; linarith
 have hr2_eq : r₂ ^ 3 + ((-1 : ℤ) : ℝ) * r₂ ^ 2 + ((-3 : ℤ) : ℝ) * r₂ + ((1 : ℤ) : ℝ) = 0 := by push_cast; linarith
 have hr3_eq : r₃ ^ 3 + ((-1 : ℤ) : ℝ) * r₃ ^ 2 + ((-3 : ℤ) : ℝ) * r₃ + ((1 : ℤ) : ℝ) = 0 := by push_cast; linarith
 have ha1 : |u37a.eR r₁| = -r₁ := by simp only [u37a, eR]; push_cast; rw [abs_of_neg (by linarith)]; ring
 have ha2 : |u37a.eR r₂| = r₂ := by simp only [u37a, eR]; push_cast; rw [abs_of_pos (by linarith)]; ring
 have ha3 : |u37a.eR r₃| = r₃ := by simp only [u37a, eR]; push_cast; rw [abs_of_pos (by linarith)]; ring
 have hb1 : |u37b.eR r₁| = 2 - r₁ := by simp only [u37b, eR]; push_cast; rw [abs_of_neg (by linarith)]; ring
 have hb2 : |u37b.eR r₂| = 2 - r₂ := by simp only [u37b, eR]; push_cast; rw [abs_of_neg (by linarith)]; ring
 have hb3 : |u37b.eR r₃| = r₃ - 2 := by simp only [u37b, eR]; push_cast; rw [abs_of_pos (by linarith)]; ring
 set l11 := Real.log |u37a.eR r₁|
 set l12 := Real.log |u37b.eR r₁|
 set l21 := Real.log |u37a.eR r₂|
 set l22 := Real.log |u37b.eR r₂|
 have hl11_pos : 0 < l11 := by simp only [l11, ha1]; exact Real.log_pos (by linarith)
 have hl12_pos : 0 < l12 := by simp only [l12, hb1]; exact Real.log_pos (by linarith)
 have hl21_neg : l21 < 0 := by simp only [l21, ha2]; exact Real.log_neg (by linarith) (by linarith)
 have hl22_pos : 0 < l22 := by simp only [l22, hb2]; exact Real.log_pos (by linarith)
 set detL := l11 * l22 - l12 * l21
 have hdetL_pos : 0 < detL := by simp only [detL]; nlinarith
 have hsum_log : ∀ x : R37, x.norm = 1 ∨ x.norm = -1 →
     0 < |x.eR r₁| ∧ 0 < |x.eR r₂| ∧ 0 < |x.eR r₃| ∧
     Real.log |x.eR r₁| + Real.log |x.eR r₂| + Real.log |x.eR r₃| = 0 := by
   intro x hx
   have hp := congr_arg abs (w0r h12 h23 h1 h2 h3 x)
   rw [abs_mul, abs_mul] at hp
   have h1eq : |x.eR r₁| * |x.eR r₂| * |x.eR r₃| = 1 := by
     rcases hx with h | h <;> (rw [h] at hp; push_cast at hp; simpa using hp)
   have hp1 : 0 < |x.eR r₁| := abs_pos.mpr (fun h0 => by rw [h0, abs_zero, zero_mul, zero_mul] at h1eq; norm_num at h1eq)
   have hp2 : 0 < |x.eR r₂| := abs_pos.mpr (fun h0 => by rw [h0, abs_zero, mul_zero, zero_mul] at h1eq; norm_num at h1eq)
   have hp3 : 0 < |x.eR r₃| := abs_pos.mpr (fun h0 => by rw [h0, abs_zero, mul_zero] at h1eq; norm_num at h1eq)
   refine ⟨hp1, hp2, hp3, ?_⟩
   have hlog := congr_arg Real.log h1eq
   rw [Real.log_mul (mul_pos hp1 hp2).ne' hp3.ne', Real.log_mul hp1.ne' hp2.ne', Real.log_one] at hlog
   exact hlog
 obtain ⟨hu1_pos, hu2_pos, hu3_pos, hu_sum⟩ := hsum_log u (Or.inl hu)
 obtain ⟨_, _, _, ha_sum⟩ := hsum_log u37a (Or.inr (by decide))
 obtain ⟨_, _, _, hb_sum⟩ := hsum_log u37b (Or.inl (by decide))
 have hdet_ne : l11 * l22 - l12 * l21 ≠ 0 := hdetL_pos.ne'
 set x := (Real.log |u.eR r₁| * l22 - Real.log |u.eR r₂| * l12) / detL
 set y := (l11 * Real.log |u.eR r₂| - l21 * Real.log |u.eR r₁|) / detL
 have hxy1 : x * l11 + y * l12 = Real.log |u.eR r₁| := by
   simp only [x, y]; field_simp [hdetL_pos.ne']; simp only [detL]; ring
 have hxy2 : x * l21 + y * l22 = Real.log |u.eR r₂| := by
   simp only [x, y]; field_simp [hdetL_pos.ne']; simp only [detL]; ring
 have hxy3 : x * Real.log |u37a.eR r₃| + y * Real.log |u37b.eR r₃| = Real.log |u.eR r₃| := by
   have hlin : ∀ a b : ℝ, a * l11 + b * l12 = Real.log |u.eR r₁| →
       a * l21 + b * l22 = Real.log |u.eR r₂| →
       a * Real.log |u37a.eR r₃| + b * Real.log |u37b.eR r₃| = Real.log |u.eR r₃| := by
     intro a b h1' h2'
     dsimp only [l11, l12, l21, l22] at h1' h2'
     linear_combination -h1' - h2' - hu_sum + a * ha_sum + b * hb_sum
   exact hlin x y hxy1 hxy2
 let k1 : ℤ := round x
 let k2 : ℤ := round y
 have hs : |x - (k1 : ℝ)| ≤ 1 / 2 := abs_sub_round x
 have ht : |y - (k2 : ℝ)| ≤ 1 / 2 := abs_sub_round y
 set e' : R37 := u * uP u37a wh (-k1) * uP u37b we (-k2)
 have he'_norm : e'.norm = 1 ∨ e'.norm = -1 := by
   simp only [e', CR.norm_mul, hu, one_mul]
   rcases nU wE (-k1) with h1' | h1' <;>
     rcases nU wD (-k2) with h2' | h2' <;> simp [h1', h2']
 obtain ⟨he'1_pos, he'2_pos, he'3_pos, _⟩ := hsum_log e' he'_norm
 have hlog_e' : ∀ (r : ℝ) (hr : r ^ 3 + ((-1 : ℤ) : ℝ) * r ^ 2 + ((-3 : ℤ) : ℝ) * r + ((1 : ℤ) : ℝ) = 0),
     0 < |u.eR r| → 0 < |u37a.eR r| → 0 < |u37b.eR r| →
     Real.log |e'.eR r| = Real.log |u.eR r| - (k1 : ℝ) * Real.log |u37a.eR r| -
       (k2 : ℝ) * Real.log |u37b.eR r| := by
   intro r hr hru hra hrb
   have heval : |e'.eR r| = |u.eR r| * |u37a.eR r| ^ (-k1) * |u37b.eR r| ^ (-k2) := by
     simp only [e', eRm hr, abs_mul,
       eRu hr wE, eRu hr wD]
   rw [heval, Real.log_mul (mul_pos hru (zpow_pos hra _)).ne' (zpow_pos hrb _).ne',
     Real.log_mul hru.ne' (zpow_pos hra _).ne', Real.log_zpow, Real.log_zpow]
   push_cast; ring
 have he1_bd : |e'.eR r₁| ≤ 229 / 100 := by
   have hlog1 : Real.log |e'.eR r₁| = (x - (k1 : ℝ)) * Real.log |u37a.eR r₁| +
       (y - (k2 : ℝ)) * Real.log |u37b.eR r₁| := by
     rw [hlog_e' r₁ hr1_eq hu1_pos (by rw [ha1]; linarith only [h1h]) (by rw [hb1]; linarith only [h1h])]
     have h1' : x * Real.log |u37a.eR r₁| + y * Real.log |u37b.eR r₁| = Real.log |u.eR r₁| := hxy1
     linear_combination -h1'
   have hsq := wL (x - k1) (y - k2) |u37a.eR r₁| |u37b.eR r₁| hs ht
     (by rw [ha1]; linarith only [h1h]) (by rw [hb1]; linarith only [h1h]) |e'.eR r₁| he'1_pos hlog1
   have hm1 : max |u37a.eR r₁| |u37a.eR r₁|⁻¹ ≤ 149 / 100 := by
     rw [ha1]; exact max_le (by linarith only [h1l]) ((inv_le_one_of_one_le₀ (by linarith only [h1h])).trans (by norm_num))
   have hm2 : max |u37b.eR r₁| |u37b.eR r₁|⁻¹ ≤ 349 / 100 := by
     rw [hb1]; exact max_le (by linarith only [h1l]) ((inv_le_one_of_one_le₀ (by linarith only [h1h])).trans (by norm_num))
   have hprod : max |u37a.eR r₁| |u37a.eR r₁|⁻¹ * max |u37b.eR r₁| |u37b.eR r₁|⁻¹ ≤ (229 / 100 : ℝ) ^ 2 := by
     have := mul_le_mul hm1 hm2 (le_trans (by rw [hb1]; linarith only [h1h]) (le_max_left _ _)) (by norm_num)
     linarith only [this]
   have hle := hsq.trans hprod
   nlinarith only [hle, abs_nonneg (e'.eR r₁)]
 have he2_bd : |e'.eR r₂| ≤ 234 / 100 := by
   have hlog2 : Real.log |e'.eR r₂| = (x - (k1 : ℝ)) * Real.log |u37a.eR r₂| +
       (y - (k2 : ℝ)) * Real.log |u37b.eR r₂| := by
     rw [hlog_e' r₂ hr2_eq hu2_pos (by rw [ha2]; linarith only [h2l]) (by rw [hb2]; linarith only [h2h])]
     have h2' : x * Real.log |u37a.eR r₂| + y * Real.log |u37b.eR r₂| = Real.log |u.eR r₂| := hxy2
     linear_combination -h2'
   have hsq := wL (x - k1) (y - k2) |u37a.eR r₂| |u37b.eR r₂| hs ht
     (by rw [ha2]; linarith only [h2l]) (by rw [hb2]; linarith only [h2h]) |e'.eR r₂| he'2_pos hlog2
   have hm1 : max |u37a.eR r₂| |u37a.eR r₂|⁻¹ ≤ 100 / 31 := by
     rw [ha2]; refine max_le (by linarith only [h2h]) ?_
     rw [inv_le_comm₀ (by linarith only [h2l]) (by norm_num)]; linarith only [h2l]
   have hm2 : max |u37b.eR r₂| |u37b.eR r₂|⁻¹ ≤ 169 / 100 := by
     rw [hb2]; exact max_le (by linarith only [h2l]) ((inv_le_one_of_one_le₀ (by linarith only [h2h])).trans (by norm_num))
   have hprod : max |u37a.eR r₂| |u37a.eR r₂|⁻¹ * max |u37b.eR r₂| |u37b.eR r₂|⁻¹ ≤ (234 / 100 : ℝ) ^ 2 := by
     have := mul_le_mul hm1 hm2 (le_trans (by rw [hb2]; linarith only [h2h]) (le_max_left _ _)) (by norm_num)
     linarith only [this]
   have hle := hsq.trans hprod
   nlinarith only [hle, abs_nonneg (e'.eR r₂)]
 have he3_bd : |e'.eR r₃| ≤ 359 / 100 := by
   have hlog3 : Real.log |e'.eR r₃| = (x - (k1 : ℝ)) * Real.log |u37a.eR r₃| +
       (y - (k2 : ℝ)) * Real.log |u37b.eR r₃| := by
     rw [hlog_e' r₃ hr3_eq hu3_pos (by rw [ha3]; linarith only [h3l]) (by rw [hb3]; linarith only [h3l])]
     linear_combination -hxy3
   have hsq := wL (x - k1) (y - k2) |u37a.eR r₃| |u37b.eR r₃| hs ht
     (by rw [ha3]; linarith only [h3l]) (by rw [hb3]; linarith only [h3l]) |e'.eR r₃| he'3_pos hlog3
   have hm1 : max |u37a.eR r₃| |u37a.eR r₃|⁻¹ ≤ 218 / 100 := by
     rw [ha3]; exact max_le (by linarith only [h3h]) ((inv_le_one_of_one_le₀ (by linarith only [h3l])).trans (by norm_num))
   have hm2 : max |u37b.eR r₃| |u37b.eR r₃|⁻¹ ≤ 100 / 17 := by
     rw [hb3]; refine max_le (by linarith only [h3h]) ?_
     rw [inv_le_comm₀ (by linarith only [h3l]) (by norm_num)]; linarith only [h3l]
   have hprod : max |u37a.eR r₃| |u37a.eR r₃|⁻¹ * max |u37b.eR r₃| |u37b.eR r₃|⁻¹ ≤ (359 / 100 : ℝ) ^ 2 := by
     have := mul_le_mul hm1 hm2 (le_trans (by rw [hb3]; linarith only [h3l]) (le_max_left _ _)) (by norm_num)
     linarith only [this]
   have hle := hsq.trans hprod
   nlinarith only [hle, abs_nonneg (e'.eR r₃)]
 set d1 := (r₂ - r₁) * (r₃ - r₁)
 set d2 := (r₂ - r₁) * (r₃ - r₂)
 set d3 := (r₃ - r₁) * (r₃ - r₂)
 have hd1_ge : (65 / 10 : ℝ) ≤ d1 := by simp only [d1]; nlinarith only [h1l, h1h, h2l, h2h, h3l, h3h]
 have hd2_ge : (33 / 10 : ℝ) ≤ d2 := by simp only [d2]; nlinarith only [h1l, h1h, h2l, h2h, h3l, h3h]
 have hd3_ge : (67 / 10 : ℝ) ≤ d3 := by simp only [d3]; nlinarith only [h1l, h1h, h2l, h2h, h3l, h3h]
 set v1 := e'.eR r₁
 set v2 := e'.eR r₂
 set v3 := e'.eR r₃
 have hlag_a : (e'.a : ℝ) = (r₂ * r₃) * v1 / d1 - (r₁ * r₃) * v2 / d2 + (r₁ * r₂) * v3 / d3 := by
   simp only [v1, v2, v3, eR, d1, d2, d3]
   field_simp [show r₂ - r₁ ≠ 0 by linarith only [h12], show r₃ - r₁ ≠ 0 by linarith only [h12, h23],
     show r₃ - r₂ ≠ 0 by linarith only [h23]]
   ring
 have hlag_b : (e'.b : ℝ) = -(r₂ + r₃) * v1 / d1 + (r₁ + r₃) * v2 / d2 - (r₁ + r₂) * v3 / d3 := by
   simp only [v1, v2, v3, eR, d1, d2, d3]
   field_simp [show r₂ - r₁ ≠ 0 by linarith only [h12], show r₃ - r₁ ≠ 0 by linarith only [h12, h23],
     show r₃ - r₂ ≠ 0 by linarith only [h23]]
   ring
 have hlag_c : (e'.c : ℝ) = v1 / d1 - v2 / d2 + v3 / d3 := by
   simp only [v1, v2, v3, eR, d1, d2, d3]
   field_simp [show r₂ - r₁ ≠ 0 by linarith only [h12], show r₃ - r₁ ≠ 0 by linarith only [h12, h23],
     show r₃ - r₂ ≠ 0 by linarith only [h23]]
   ring
 have hdiv_bd : ∀ (x y B D : ℝ), |x| ≤ B → 0 < D → D ≤ y → |x / y| ≤ B / D := by
   intro x y B D hx hD hy
   rw [abs_div, abs_of_pos (lt_of_lt_of_le hD hy)]
   exact div_le_div₀ (le_trans (abs_nonneg x) hx) hx hD hy
 have ha_lt3 : |(e'.a : ℝ)| < 3 := by
   have m1 : |(r₂ * r₃) * v1| ≤ (7 / 10) * (229 / 100) := by
     rw [abs_mul]; exact mul_le_mul (by rw [abs_le]; constructor <;> nlinarith only [h2l, h2h, h3l, h3h]) he1_bd (abs_nonneg _) (by norm_num)
   have m2 : |(r₁ * r₃) * v2| ≤ (33 / 10) * (234 / 100) := by
     rw [abs_mul]; exact mul_le_mul (by rw [abs_le]; constructor <;> nlinarith only [h1l, h1h, h3l, h3h]) he2_bd (abs_nonneg _) (by norm_num)
   have m3 : |(r₁ * r₂) * v3| ≤ (5 / 10) * (359 / 100) := by
     rw [abs_mul]; exact mul_le_mul (by rw [abs_le]; constructor <;> nlinarith only [h1l, h1h, h2l, h2h]) he3_bd (abs_nonneg _) (by norm_num)
   have b1 := hdiv_bd _ _ _ _ m1 (by norm_num) hd1_ge
   have b2 := hdiv_bd _ _ _ _ m2 (by norm_num) hd2_ge
   have b3 := hdiv_bd _ _ _ _ m3 (by norm_num) hd3_ge
   rw [hlag_a]
   have t1 := abs_sub ((r₂ * r₃) * v1 / d1) ((r₁ * r₃) * v2 / d2)
   have t2 := abs_add_le ((r₂ * r₃) * v1 / d1 - (r₁ * r₃) * v2 / d2) ((r₁ * r₂) * v3 / d3)
   linarith only [b1, b2, b3, t1, t2]
 have hb_lt3 : |(e'.b : ℝ)| < 3 := by
   have m1 : |-(r₂ + r₃) * v1| ≤ (25 / 10) * (229 / 100) := by
     rw [abs_mul]; exact mul_le_mul (by rw [abs_le]; constructor <;> linarith only [h2l, h2h, h3l, h3h]) he1_bd (abs_nonneg _) (by norm_num)
   have m2 : |(r₁ + r₃) * v2| ≤ (7 / 10) * (234 / 100) := by
     rw [abs_mul]; exact mul_le_mul (by rw [abs_le]; constructor <;> linarith only [h1l, h1h, h3l, h3h]) he2_bd (abs_nonneg _) (by norm_num)
   have m3 : |(r₁ + r₂) * v3| ≤ (12 / 10) * (359 / 100) := by
     rw [abs_mul]; exact mul_le_mul (by rw [abs_le]; constructor <;> linarith only [h1l, h1h, h2l, h2h]) he3_bd (abs_nonneg _) (by norm_num)
   have b1 := hdiv_bd _ _ _ _ m1 (by norm_num) hd1_ge
   have b2 := hdiv_bd _ _ _ _ m2 (by norm_num) hd2_ge
   have b3 := hdiv_bd _ _ _ _ m3 (by norm_num) hd3_ge
   rw [hlag_b]
   have t1 := abs_add_le (-(r₂ + r₃) * v1 / d1) ((r₁ + r₃) * v2 / d2)
   have t2 := abs_sub (-(r₂ + r₃) * v1 / d1 + (r₁ + r₃) * v2 / d2) ((r₁ + r₂) * v3 / d3)
   linarith only [b1, b2, b3, t1, t2]
 have hc_lt2 : |(e'.c : ℝ)| < 2 := by
   have b1 := hdiv_bd _ _ _ _ he1_bd (by norm_num) hd1_ge
   have b2 := hdiv_bd _ _ _ _ he2_bd (by norm_num) hd2_ge
   have b3 := hdiv_bd _ _ _ _ he3_bd (by norm_num) hd3_ge
   rw [hlag_c]
   have t1 := abs_sub (v1 / d1) (v2 / d2)
   have t2 := abs_add_le (v1 / d1 - v2 / d2) (v3 / d3)
   linarith only [b1, b2, b3, t1, t2]
 have ha_mem : e'.a ∈ ([-2, -1, 0, 1, 2] : List ℤ) := by
   have h1 : -3 < e'.a ∧ e'.a < 3 := abs_lt.mp (by exact_mod_cast ha_lt3)
   have : e'.a = -2 ∨ e'.a = -1 ∨ e'.a = 0 ∨ e'.a = 1 ∨ e'.a = 2 := by omega
   rcases this with h|h|h|h|h <;> simp [h]
 have hb_mem : e'.b ∈ ([-2, -1, 0, 1, 2] : List ℤ) := by
   have h1 : -3 < e'.b ∧ e'.b < 3 := abs_lt.mp (by exact_mod_cast hb_lt3)
   have : e'.b = -2 ∨ e'.b = -1 ∨ e'.b = 0 ∨ e'.b = 1 ∨ e'.b = 2 := by omega
   rcases this with h|h|h|h|h <;> simp [h]
 have hc_mem : e'.c ∈ ([-1, 0, 1] : List ℤ) := by
   have h1 : -2 < e'.c ∧ e'.c < 2 := abs_lt.mp (by exact_mod_cast hc_lt2)
   have : e'.c = -1 ∨ e'.c = 0 ∨ e'.c = 1 := by omega
   rcases this with h|h|h <;> simp [h]
 have hbox := w0j
 simp only [w0w, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
   Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.any_eq_true, Bool.and_eq_true,
   beq_iff_eq] at hbox
 have hbox_e' := hbox e'.a ha_mem e'.b hb_mem e'.c hc_mem
 have hnorm_true : ¬ (e'.norm ≠ 1 ∧ e'.norm ≠ -1) := fun h => he'_norm.elim h.1 h.2
 rcases hbox_e' with hfalse | ⟨⟨sgn, e1, e2, val⟩, ht_mem, ⟨⟨hta, htb⟩, htc⟩⟩
 · exact absurd hfalse hnorm_true
 obtain ⟨hsgn_pm, ht_eq⟩ := w0s (sgn, e1, e2, val) ht_mem
 have heq' : e' = (sgn : R37) * uP u37a wh e1 *
     uP u37b we e2 :=
   (CR.ext hta.symm htb.symm htc.symm).trans ht_eq
 have hu_eq : u = (sgn : R37) * uP u37a wh (e1 + k1) *
     uP u37b we (e2 + k2) := by
   have hmul : e' * uP u37a wh k1 * uP u37b we k2 = u := by
     simp only [e']
     calc u * uP u37a wh (-k1) * uP u37b we (-k2) *
           uP u37a wh k1 * uP u37b we k2
         = u * (uP u37a wh (-k1) * uP u37a wh k1) *
           (uP u37b we (-k2) * uP u37b we k2) := by ring
       _ = u := by
         rw [← uPa wE, ← uPa wD,
           neg_add_cancel, neg_add_cancel, uPz, uPz, mul_one, mul_one]
   rw [← hmul, heq']
   calc (sgn : R37) * uP u37a wh e1 * uP u37b we e2 *
         uP u37a wh k1 * uP u37b we k2
       = (sgn : R37) * (uP u37a wh e1 * uP u37a wh k1) *
         (uP u37b we e2 * uP u37b we k2) := by ring
     _ = _ := by rw [← uPa wE, ← uPa wD]
 have hu37bN : ∀ n : ℤ, (uP u37b we n).norm = 1 := by
   intro n
   have h1' : u37b.norm = 1 := by decide
   have h2' : we.norm = 1 := by decide
   cases n with
   | ofNat m => simp [uP, CR.norm_pow, h1']
   | negSucc m => simp [uP, CR.norm_pow, h2']
 obtain ⟨m1, hm1 | hm1⟩ : ∃ m : ℤ, e1 + k1 = 2 * m ∨ e1 + k1 = 2 * m + 1 := ⟨(e1 + k1) / 2, by omega⟩
 · obtain ⟨m2, hm2 | hm2⟩ : ∃ m : ℤ, e2 + k2 = 2 * m ∨ e2 + k2 = 2 * m + 1 := ⟨(e2 + k2) / 2, by omega⟩
   · have hsq1 : uP u37a wh (2 * m1) = uP u37a wh m1 ^ 2 := by
       rw [sq, ← uPa wE, two_mul]
     have hsq2 : uP u37b we (2 * m2) = uP u37b we m2 ^ 2 := by
       rw [sq, ← uPa wD, two_mul]
     rw [hm1, hm2, hsq1, hsq2] at hu_eq
     have hN := congr_arg CR.norm hu_eq
     rw [hu, CR.norm_mul, CR.norm_mul, CR.norm_intCast, CR.norm_pow, CR.norm_pow] at hN
     rcases hsgn_pm with rfl | rfl
     · exfalso; nlinarith only [hN, sq_nonneg ((uP u37a wh m1).norm * (uP u37b we m2).norm)]
     · exact ⟨uP u37a wh m1 * uP u37b we m2, Or.inl (by rw [hu_eq]; ring)⟩
   · have hsq1 : uP u37a wh (2 * m1) = uP u37a wh m1 ^ 2 := by
       rw [sq, ← uPa wE, two_mul]
     have hsq2 : uP u37b we (2 * m2 + 1) = u37b * uP u37b we m2 ^ 2 :=
       wT wD m2
     rw [hm1, hm2, hsq1, hsq2] at hu_eq
     have hN := congr_arg CR.norm hu_eq
     rw [hu, CR.norm_mul, CR.norm_mul, CR.norm_mul, CR.norm_intCast,
       CR.norm_pow, CR.norm_pow] at hN
     have hbN : u37b.norm = 1 := by decide
     rw [hbN] at hN
     rcases hsgn_pm with rfl | rfl
     · exfalso; nlinarith only [hN, sq_nonneg ((uP u37a wh m1).norm * (uP u37b we m2).norm)]
     · exact ⟨uP u37a wh m1 * uP u37b we m2,
         Or.inr (Or.inr (Or.inl (by rw [hu_eq]; ring)))⟩
 · obtain ⟨m2, hm2 | hm2⟩ : ∃ m : ℤ, e2 + k2 = 2 * m ∨ e2 + k2 = 2 * m + 1 := ⟨(e2 + k2) / 2, by omega⟩
   · have hsq1 : uP u37a wh (2 * m1 + 1) = u37a * uP u37a wh m1 ^ 2 :=
       wT wE m1
     have hsq2 : uP u37b we (2 * m2) = uP u37b we m2 ^ 2 := by
       rw [sq, ← uPa wD, two_mul]
     rw [hm1, hm2, hsq1, hsq2] at hu_eq
     have hN := congr_arg CR.norm hu_eq
     rw [hu, CR.norm_mul, CR.norm_mul, CR.norm_mul, CR.norm_intCast,
       CR.norm_pow, CR.norm_pow] at hN
     have haN : u37a.norm = -1 := by decide
     rw [haN] at hN
     rcases hsgn_pm with rfl | rfl
     · refine ⟨uP u37a wh m1 * uP u37b we m2, Or.inr (Or.inl ?_)⟩
       have hneg : ((-1 : ℤ) : R37) * u37a = ⟨0, -1, 0⟩ := by apply CR.ext <;> decide
       rw [hu_eq, ← hneg]; ring
     · exfalso; nlinarith only [hN, sq_nonneg ((uP u37a wh m1).norm * (uP u37b we m2).norm)]
   · have hsq1 : uP u37a wh (2 * m1 + 1) = u37a * uP u37a wh m1 ^ 2 :=
       wT wE m1
     have hsq2 : uP u37b we (2 * m2 + 1) = u37b * uP u37b we m2 ^ 2 :=
       wT wD m2
     rw [hm1, hm2, hsq1, hsq2] at hu_eq
     have hN := congr_arg CR.norm hu_eq
     rw [hu, CR.norm_mul, CR.norm_mul, CR.norm_mul, CR.norm_mul,
       CR.norm_intCast, CR.norm_pow, CR.norm_pow] at hN
     have haN : u37a.norm = -1 := by decide
     have hbN : u37b.norm = 1 := by decide
     rw [haN, hbN] at hN
     rcases hsgn_pm with rfl | rfl
     · refine ⟨uP u37a wh m1 * uP u37b we m2, Or.inr (Or.inr (Or.inr ?_))⟩
       have hprod : ((-1 : ℤ) : R37) * u37a * u37b = ⟨0, 2, -1⟩ := by apply CR.ext <;> decide
       rw [hu_eq, ← hprod]; ring
     · exfalso; nlinarith only [hN, sq_nonneg ((uP u37a wh m1).norm * (uP u37b we m2).norm)]
private def wU (u : R37) : Bool :=
 ([0, 1, 2, 3] : List ℤ).all fun b0 =>
 ([0, 1, 2, 3] : List ℤ).all fun b1 =>
 ([0, 1, 2, 3] : List ℤ).all fun b2 =>
   let b : R37 := ⟨b0, b1, b2⟩
   let rhs : R37 := u * (⟨0, 1, 1⟩ : R37) * (b * b)
   !(rhs.b % 8 == 1 && rhs.c % 8 == 1)
private def wY (u : R37) : Bool :=
 ([0, 1, 2, 3] : List ℤ).all fun b0 =>
 ([0, 1, 2, 3] : List ℤ).all fun b1 =>
 ([0, 1, 2, 3] : List ℤ).all fun b2 =>
   let b : R37 := ⟨b0, b1, b2⟩
   let rhs : R37 := u * (b * b)
   let ra := rhs.a % 8
   let rb := rhs.b % 8
   let rc := rhs.c % 8
   !((ra == 1 && rb == 0 && rc == 0) || (ra == 1 && rb == 2 && rc == 2))
private lemma w0g : wU ⟨0, -1, 0⟩ = true := by decide
private lemma w0f : wU u37b = true := by decide
private lemma w0p : wY ⟨0, -1, 0⟩ = true := by decide
private lemma w0o : wY u37b = true := by decide
private def phi37 (x : R37) : CRQ 4 (-48) 80 :=
 ⟨(x.a : ℚ) - 7 * (x.b : ℚ) + 9 * (x.c : ℚ), 3 * (x.b : ℚ) / 2 - 2 * (x.c : ℚ),
   (x.b : ℚ) / 4 - (x.c : ℚ) / 4⟩
private lemma w0Q (x y : R37) : phi37 (x * y) = phi37 x * phi37 y := by
 apply CRQ.ext <;> simp [phi37] <;> ring
theorem w01 : Finite (w0 4 (-48) 80).toAffine.Point := by
 have hD3 : (4 : ℤ) ^ 2 * (-48) ^ 2 - 4 * (-48) ^ 3 - 4 * 4 ^ 3 * 80 - 27 * 80 ^ 2 + 18 * 4 * (-48) * 80 ≠ 0 := by norm_num
 refine w8 4 (-48) 80 hD3 ({0})
   (by intro t ht; simp at ht; exact Or.inl ht) ?_
 intro P
 rcases P with _ | ⟨X₀, Y₀, hns⟩
 · exact ⟨0, by simp, 0, by rw [nsmul_zero, add_zero]; rfl⟩
 refine ⟨0, by simp, ?_⟩
 simp only [zero_add]
 obtain ⟨m, d, ynum, hd_pos, hcop_md, hX₀, hynum⟩ := wu hns.1
 let α : R37 := ⟨2, -1, -1⟩
 let pi2 : R37 := ⟨0, 1, 1⟩
 let sq2 : R37 := ⟨2, 1, -1⟩
 have hidx : det3 (1 : R37) α (α ^ 2) = 1 ∨ det3 (1 : R37) α (α ^ 2) = -1 := by decide
 have hex_sq : ∃ γ : R37, (m : R37) - ((2 * d ^ 2 : ℤ) : R37) * α = γ ^ 2 := by
   by_cases hm2 : (2 : ℤ) ∣ m
   · obtain ⟨a, rfl⟩ := hm2
     have hd_odd : ¬ ((2 : ℤ) ∣ d) := wi hcop_md
     have hcop_ad : IsCoprime a (d ^ 2) := wk hcop_md
     have hy4 : (4 : ℤ) ∣ ynum :=
       wr ⟨a ^ 3 + 2 * a ^ 2 * d ^ 2 - 12 * a * d ^ 4 + 10 * d ^ 6, by linarith⟩
     obtain ⟨b, rfl⟩ := hy4
     have hb_eq : 2 * b ^ 2 = a ^ 3 + 2 * a ^ 2 * d ^ 2 - 12 * a * d ^ 4 + 10 * d ^ 6 := by linarith
     have ha_even : (2 : ℤ) ∣ a :=
       wA (b := b ^ 2) (c := a ^ 2 * d ^ 2 - 6 * a * d ^ 4 + 5 * d ^ 6) (by linarith)
     obtain ⟨a', ha'⟩ := ha_even
     have h2_eq : (2 : R37) = pi2 * sq2 ^ 2 := by apply CR.ext <;> decide
     have hα_pi2 : α = pi2 * (⟨4, 0, -1⟩ : R37) := by apply CR.ext <;> decide
     have hpi2_dvd : pi2 ∣ ((a : R37) - ((d ^ 2 : ℤ) : R37) * α) := by
       refine ⟨(a' : R37) * sq2 ^ 2 - ((d ^ 2 : ℤ) : R37) * ⟨4, 0, -1⟩, ?_⟩
       have ha_cast : (a : R37) = (2 : R37) * (a' : R37) := by rw [ha']; push_cast; rfl
       rw [ha_cast, h2_eq, hα_pi2]; ring
     obtain ⟨z, hz⟩ := hpi2_dvd
     have hnorm_lin : ((a : R37) - ((d ^ 2 : ℤ) : R37) * α).norm = 2 * b ^ 2 := by
       have h1 : ((a : R37) - ((d ^ 2 : ℤ) : R37) * α).norm =
           a ^ 3 + 2 * a ^ 2 * d ^ 2 - 12 * a * d ^ 4 + 10 * d ^ 6 := by
         simp only [α, CR.norm, sub_a, sub_b, sub_c,
           mul_a, mul_b, mul_c, intCast_a,
           intCast_b, intCast_c]; ring
       rw [h1, ← hb_eq]
     have hz_norm : z.norm = b ^ 2 := by
       have h1 := congr_arg CR.norm hz
       rw [hnorm_lin, CR.norm_mul] at h1
       have hpiN : pi2.norm = 2 := by decide
       rw [hpiN] at h1; linarith
     have hb_ne : b ≠ 0 := by
       intro hb0
       have hz0 := wG z (by rw [hz_norm, hb0]; norm_num)
       rw [hz0, mul_zero] at hz
       have hc := congr_arg CR.c hz
       simp only [α, sub_c, mul_c, intCast_a, intCast_b,
         intCast_c, zero_c] at hc
       nlinarith
     obtain ⟨u, β, hu_norm, hz_eq⟩ := crF wG
       hidx hcop_ad ⟨pi2, by rw [hz, mul_comm]⟩ hb_ne hz_norm
     have hkill_even : ∀ u0 : R37, wU u0 = true →
         ∀ v : R37, u = u0 * v ^ 2 → False := by
       intro u0 hchk v hu_v
       obtain ⟨b0, hb0, b1, hb1, b2, hb2, hmod⟩ := Wg (v * β)
       simp only [wU, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
         beq_eq_false_iff_ne] at hchk
       have hbad := hchk b0 hb0 b1 hb1 b2 hb2
       have hmain : (a : R37) - ((d ^ 2 : ℤ) : R37) * α = (u0 * pi2) * (v * β) ^ 2 := by
         rw [hz, hz_eq, hu_v]; ring
       have hmod' := hmod (u0 * pi2)
       rw [← hmain] at hmod'
       obtain ⟨_, hb_lhs, hc_lhs⟩ := wt a (d ^ 2) α
       dsimp only [α] at hb_lhs hc_lhs
       dsimp only [pi2] at hmod'
       rw [hb_lhs, hc_lhs] at hmod'
       have hd2_mod8 : d ^ 2 % 8 = 1 := W9 hd_odd
       rcases hbad with h1 | h2 <;> omega
     rcases Ww u hu_norm with ⟨v, rfl | rfl | rfl | rfl⟩
     · refine ⟨pi2 * sq2 * v * β, ?_⟩
       have h1 : ((2 * a : ℤ) : R37) - ((2 * d ^ 2 : ℤ) : R37) * α =
           (2 : R37) * ((a : R37) - ((d ^ 2 : ℤ) : R37) * α) := by push_cast; ring
       rw [h1, hz, hz_eq, h2_eq]; ring
     · exact absurd rfl (hkill_even ⟨0, -1, 0⟩ w0g v)
     · exact absurd rfl (hkill_even u37b w0f v)
     · exfalso
       obtain ⟨r₁, r₂, _, h1l, h1h, h1, h2l, h2h, h2, _, _, _⟩ := Wa
       have hr1_eq : r₁ ^ 3 + ((-1 : ℤ) : ℝ) * r₁ ^ 2 + ((-3 : ℤ) : ℝ) * r₁ + ((1 : ℤ) : ℝ) = 0 := by push_cast; linarith only [h1]
       have hr2_eq : r₂ ^ 3 + ((-1 : ℤ) : ℝ) * r₂ ^ 2 + ((-3 : ℤ) : ℝ) * r₂ + ((1 : ℤ) : ℝ) = 0 := by push_cast; linarith only [h2]
       have hmain : (a : R37) - ((d ^ 2 : ℤ) : R37) * α = ((⟨0, 2, -1⟩ : R37) * pi2) * (v * β) ^ 2 := by
         rw [hz, hz_eq]; ring
       have hev1 := congr_arg (eR r₁) hmain
       have hev2 := congr_arg (eR r₂) hmain
       rw [eRs, eRm hr1_eq, eRm hr1_eq,
         eRp hr1_eq, eRi, eRi] at hev1
       rw [eRs, eRm hr2_eq, eRm hr2_eq,
         eRp hr2_eq, eRi, eRi] at hev2
       have hprod_el : (⟨0, 2, -1⟩ : R37) * pi2 = ⟨0, 1, -1⟩ := by apply CR.ext <;> decide
       rw [hprod_el] at hev1 hev2
       simp only [α, eR] at hev1 hev2
       push_cast at hev1 hev2
       have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 := sq_pos_of_pos (Int.cast_pos.mpr hd_pos)
       have h1neg : (0 : ℝ) + (1 : ℝ) * r₁ + (-1 : ℝ) * r₁ ^ 2 < 0 := by nlinarith only [h1l, h1h]
       have h2pos : 0 < (0 : ℝ) + (1 : ℝ) * r₂ + (-1 : ℝ) * r₂ ^ 2 := by nlinarith only [h2l, h2h]
       have hle1 : (a : ℝ) ≤ (d : ℝ) ^ 2 * (2 + (-1 : ℝ) * r₁ + (-1 : ℝ) * r₁ ^ 2) := by
         nlinarith only [hev1, h1neg, sq_nonneg ((v * β).eR r₁)]
       have hge2 : (d : ℝ) ^ 2 * (2 + (-1 : ℝ) * r₂ + (-1 : ℝ) * r₂ ^ 2) ≤ (a : ℝ) := by
         nlinarith only [hev2, h2pos, sq_nonneg ((v * β).eR r₂)]
       have hgap : (2 + (-1 : ℝ) * r₁ + (-1 : ℝ) * r₁ ^ 2) < (2 + (-1 : ℝ) * r₂ + (-1 : ℝ) * r₂ ^ 2) := by
         nlinarith only [h1l, h1h, h2l, h2h]
       nlinarith only [hd2_pos, hle1, hge2, hgap]
   · have hcop_m2d : IsCoprime m (2 * d ^ 2) := by
       have h2m : IsCoprime m 2 := ⟨1, -(m / 2), by omega⟩
       exact h2m.mul_right hcop_md.pow_right
     have hnorm_lin : ((m : R37) - ((2 * d ^ 2 : ℤ) : R37) * α).norm = ynum ^ 2 := by
       have h1 : ((m : R37) - ((2 * d ^ 2 : ℤ) : R37) * α).norm =
           m ^ 3 + 4 * m ^ 2 * d ^ 2 - 48 * m * d ^ 4 + 80 * d ^ 6 := by
         simp only [α, CR.norm, sub_a, sub_b, sub_c,
           mul_a, mul_b, mul_c, intCast_a,
           intCast_b, intCast_c]; ring
       rw [h1]; linarith [hynum]
     have hy_ne : ynum ≠ 0 := by
       intro h0
       have hz0 := wG _ (by rw [hnorm_lin, h0]; norm_num)
       have hc := congr_arg CR.c hz0
       simp only [α, sub_c, mul_c, intCast_a, intCast_b,
         intCast_c, zero_c] at hc
       nlinarith
     obtain ⟨u, β, hu_norm, hz_eq⟩ := crF wG
       hidx hcop_m2d dvd_rfl hy_ne hnorm_lin
     have hkill_odd : ∀ u0 : R37, wY u0 = true →
         ∀ v : R37, u = u0 * v ^ 2 → False := by
       intro u0 hchk v hu_v
       obtain ⟨b0, hb0, b1, hb1, b2, hb2, hmod⟩ := Wg (v * β)
       simp only [wY, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
         Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hchk
       have hbad := hchk b0 hb0 b1 hb1 b2 hb2
       have hval_sq : ((m % 8) ^ 3 + 4 * (m % 8) ^ 2 * (d ^ 2 % 8)) % 8 = 0 ∨
           ((m % 8) ^ 3 + 4 * (m % 8) ^ 2 * (d ^ 2 % 8)) % 8 = 1 ∨
           ((m % 8) ^ 3 + 4 * (m % 8) ^ 2 * (d ^ 2 % 8)) % 8 = 4 := by
         have hcon : ((m % 8) ^ 3 + 4 * (m % 8) ^ 2 * (d ^ 2 % 8)) % 8 = ynum ^ 2 % 8 := by
           have h1 : (m ^ 3 + 4 * m ^ 2 * d ^ 2) % 8 = ynum ^ 2 % 8 := by
             have : ynum ^ 2 = (m ^ 3 + 4 * m ^ 2 * d ^ 2) + 8 * (-6 * m * d ^ 4 + 10 * d ^ 6) := by linarith
             omega
           rw [← h1]
           set qm := m / 8; set rm := m % 8
           set qd := d ^ 2 / 8; set rd := d ^ 2 % 8
           have hm_q : m = 8 * qm + rm := (Int.mul_ediv_add_emod m 8).symm
           have hd_q : d ^ 2 = 8 * qd + rd := (Int.mul_ediv_add_emod (d ^ 2) 8).symm
           rw [hm_q, hd_q]; ring_nf; omega
         rw [hcon]; exact wO ynum
       have hmain : (m : R37) - ((2 * d ^ 2 : ℤ) : R37) * α = u0 * (v * β) ^ 2 := by
         rw [hz_eq, hu_v]; ring
       have hmod' := hmod u0
       rw [← hmain] at hmod'
       obtain ⟨ha_lhs, hb_lhs, hc_lhs⟩ := wt m (2 * d ^ 2) α
       dsimp only [α] at ha_lhs hb_lhs hc_lhs
       rw [ha_lhs, hb_lhs, hc_lhs] at hmod'
       have hm_cases : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by
         have := W2 hm2; simpa using this
       have hd_cases : d ^ 2 % 8 = 0 ∨ d ^ 2 % 8 = 1 ∨ d ^ 2 % 8 = 4 := by
         have := W8 d; simpa using this
       have htri : ((m - 4 * d ^ 2) % 8 = 1 ∧ (2 * d ^ 2) % 8 = 0) ∨
           ((m - 4 * d ^ 2) % 8 = 1 ∧ (2 * d ^ 2) % 8 = 2) := by
         rcases hm_cases with hm' | hm' | hm' | hm' <;> rcases hd_cases with hd' | hd' | hd' <;>
           rw [hm', hd'] at hval_sq <;> norm_num at hval_sq
         · left; omega
         · left; omega
         · right; omega
       rcases htri with ⟨h1, h2⟩ | ⟨h1, h2⟩
       · rcases hbad.1 with (h | h) | h <;> omega
       · rcases hbad.2 with (h | h) | h <;> omega
     rcases Ww u hu_norm with ⟨v, rfl | rfl | rfl | rfl⟩
     · exact ⟨v * β, by rw [hz_eq]; ring⟩
     · exact absurd rfl (hkill_odd ⟨0, -1, 0⟩ w0p v)
     · exact absurd rfl (hkill_odd u37b w0o v)
     · exfalso
       obtain ⟨r₁, r₂, _, h1l, h1h, h1, h2l, h2h, h2, _, _, _⟩ := Wa
       have hr1_eq : r₁ ^ 3 + ((-1 : ℤ) : ℝ) * r₁ ^ 2 + ((-3 : ℤ) : ℝ) * r₁ + ((1 : ℤ) : ℝ) = 0 := by push_cast; linarith only [h1]
       have hr2_eq : r₂ ^ 3 + ((-1 : ℤ) : ℝ) * r₂ ^ 2 + ((-3 : ℤ) : ℝ) * r₂ + ((1 : ℤ) : ℝ) = 0 := by push_cast; linarith only [h2]
       have hmain : (m : R37) - ((2 * d ^ 2 : ℤ) : R37) * α = (⟨0, 2, -1⟩ : R37) * (v * β) ^ 2 := by
         rw [hz_eq]; ring
       have hev1 := congr_arg (eR r₁) hmain
       have hev2 := congr_arg (eR r₂) hmain
       rw [eRs, eRm hr1_eq, eRm hr1_eq,
         eRp hr1_eq, eRi, eRi] at hev1
       rw [eRs, eRm hr2_eq, eRm hr2_eq,
         eRp hr2_eq, eRi, eRi] at hev2
       simp only [α, eR] at hev1 hev2
       push_cast at hev1 hev2
       have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 := sq_pos_of_pos (Int.cast_pos.mpr hd_pos)
       have h1neg : (0 : ℝ) + (2 : ℝ) * r₁ + (-1 : ℝ) * r₁ ^ 2 < 0 := by nlinarith only [h1l, h1h]
       have h2pos : 0 < (0 : ℝ) + (2 : ℝ) * r₂ + (-1 : ℝ) * r₂ ^ 2 := by nlinarith only [h2l, h2h]
       have hle1 : (m : ℝ) ≤ (2 * (d : ℝ) ^ 2) * (2 + (-1 : ℝ) * r₁ + (-1 : ℝ) * r₁ ^ 2) := by
         nlinarith only [hev1, h1neg, sq_nonneg ((v * β).eR r₁)]
       have hge2 : (2 * (d : ℝ) ^ 2) * (2 + (-1 : ℝ) * r₂ + (-1 : ℝ) * r₂ ^ 2) ≤ (m : ℝ) := by
         nlinarith only [hev2, h2pos, sq_nonneg ((v * β).eR r₂)]
       have hgap : (2 + (-1 : ℝ) * r₁ + (-1 : ℝ) * r₁ ^ 2) < (2 + (-1 : ℝ) * r₂ + (-1 : ℝ) * r₂ ^ 2) := by
         nlinarith only [h1l, h1h, h2l, h2h]
       nlinarith only [hd2_pos, hle1, hge2, hgap]
 obtain ⟨γ, hγ⟩ := hex_sq
 have hd_ne : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd_pos.ne'
 let γQ : CRQ 4 (-48) 80 :=
   ⟨(phi37 γ).u0 / (d : ℚ), (phi37 γ).u1 / (d : ℚ), (phi37 γ).u2 / (d : ℚ)⟩
 have hγQ_sq : γQ * γQ = ⟨X₀, -1, 0⟩ := by
   have h1 := congr_arg phi37 hγ
   rw [show γ ^ 2 = γ * γ from sq γ, w0Q] at h1
   have h_lhs : phi37 ((m : R37) - ((2 * d ^ 2 : ℤ) : R37) * α) = ⟨(m : ℚ), -(d : ℚ) ^ 2, 0⟩ := by
     apply CRQ.ext <;>
       (simp only [phi37, α, sub_a, sub_b, sub_c,
         mul_a, mul_b, mul_c, intCast_a,
         intCast_b, intCast_c]; push_cast; ring)
   rw [h_lhs] at h1
   have h0 := congr_arg CRQ.u0 h1; simp only [CRQ.mul_u0] at h0
   have h1' := congr_arg CRQ.u1 h1; simp only [CRQ.mul_u1] at h1'
   have h2 := congr_arg CRQ.u2 h1; simp only [CRQ.mul_u2] at h2
   apply CRQ.ext
   · simp only [γQ, CRQ.mul_u0, hX₀]; field_simp [hd_ne]; linear_combination -h0
   · simp only [γQ, CRQ.mul_u1]; field_simp [hd_ne]; linear_combination -h1'
   · simp only [γQ, CRQ.mul_u2]; field_simp [hd_ne]; linear_combination -h2
 obtain ⟨Q, hQ⟩ := wQ hD3 hns γQ hγQ_sq
 exact ⟨Q, hQ.symm⟩
end S6CR
end S7
section S8
theorem rank_one_prime_conductor_trivial_torsion
   (E : WeierstrassCurve ℚ) [E.IsElliptic]
   (hrank : Module.finrank ℤ E.toAffine.Point = 1)
   (hcond_ex : ∃ p : ℕ, w7 E p) :
   ∀ (P : E.toAffine.Point) (n : ℕ), 0 < n → n • P = 0 → P = 0 := by
 obtain ⟨p, hcond⟩ := hcond_ex
 intro P n hn hnP
 by_contra hP_ne
 have hord_pos : 0 < addOrderOf P :=
   addOrderOf_pos_iff.mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, hnP⟩)
 have hord_ne1 : addOrderOf P ≠ 1 := by
   intro h1
   have h0 := addOrderOf_nsmul_eq_zero (x := P)
   rw [h1, one_nsmul] at h0
   exact hP_ne h0
 let ℓ := (addOrderOf P).minFac
 have hℓ : ℓ.Prime := Nat.minFac_prime hord_ne1
 have hℓ_dvd : ℓ ∣ addOrderOf P := Nat.minFac_dvd (addOrderOf P)
 let m := addOrderOf P / ℓ
 have hlm : ℓ * m = addOrderOf P := Nat.mul_div_cancel' hℓ_dvd
 have hm_lt : m < addOrderOf P := Nat.div_lt_self hord_pos hℓ.one_lt
 have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hord_pos hℓ_dvd) hℓ.pos
 let Q : E.toAffine.Point := m • P
 have hQ_ne : Q ≠ 0 := by
   intro h0
   have hdvd := addOrderOf_dvd_of_nsmul_eq_zero h0
   have hle := Nat.le_of_dvd hm_pos hdvd
   omega
 have hℓQ : ℓ • Q = 0 := by
   dsimp only [Q]
   rw [← mul_nsmul', hlm]
   exact addOrderOf_nsmul_eq_zero P
 have hfin : Finite E.toAffine.Point := by
   rcases Wf hcond hℓ hQ_ne hℓQ with hℓ2 | hℓ3 | hℓ5 | ⟨hℓ7, hp2⟩
   · rw [hℓ2] at hℓQ; exact w0B hcond hQ_ne hℓQ
   · rw [hℓ3] at hℓQ
     exact w0A hcond hQ_ne hℓQ
       (Ws w02)
       (Wr w01)
   · rw [hℓ5] at hℓQ
     exact w0z hcond hQ_ne hℓQ
       (Wt w03)
   · rw [hℓ7] at hℓQ; rw [hp2] at hcond
     exact False.elim (w0G hcond hQ_ne hℓQ)
 exact wZ hrank hfin
end S8
end OMA426338
theorem OMA.solution : type_of% @OMA.S_mo_426338.main := by
 intro E _ hrank ⟨p, hp, hq⟩
 exact OMA426338.rank_one_prime_conductor_trivial_torsion E hrank ⟨p, hp, hq⟩
