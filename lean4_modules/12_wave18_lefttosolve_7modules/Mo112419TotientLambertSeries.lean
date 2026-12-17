import Mathlib

namespace Wave18LeftToSolve.Mo112419

open scoped BigOperators

private lemma summable_nat_mul_geom (r : ℝ) (hr : |r| < 1) :
    Summable (fun n : ℕ => (n : ℝ) * r ^ n) := by
  by_cases hr0 : r = 0
  · subst hr0
    refine summable_of_ne_finset_zero (s := {0}) (fun n hn => ?_)
    have hn0 : n ≠ 0 := by simpa using hn
    simp [zero_pow hn0]
  · have habs_pos : 0 < |r| := abs_pos.mpr hr0
    let q : ℝ := (1 + |r|) / 2
    have hq_gt : |r| < q := by dsimp only [q]; linarith
    have hq_lt : q < 1 := by dsimp only [q]; linarith
    have hq_nonneg : 0 ≤ q := by dsimp only [q]; linarith
    let t : ℝ := q / |r| - 1
    have ht_pos : 0 < t := by
      have : 1 < q / |r| := (one_lt_div habs_pos).mpr hq_gt
      dsimp only [t]; linarith
    have hq_eq : q = |r| * (1 + t) := by
      dsimp only [t]
      field_simp [habs_pos.ne']
      ring
    have hgeom : Summable (fun n : ℕ => (1 / t) * q ^ n) :=
      (summable_geometric_of_lt_one hq_nonneg hq_lt).mul_left (1 / t)
    refine Summable.of_norm_bounded hgeom (fun n => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    have hbern : 1 + (n : ℝ) * t ≤ (1 + t) ^ n := one_add_mul_le_pow (by linarith) n
    have hnt : (n : ℝ) * t ≤ (1 + t) ^ n := by linarith
    have h1 : (n : ℝ) * t * |r| ^ n ≤ q ^ n := by
      calc (n : ℝ) * t * |r| ^ n
          ≤ (1 + t) ^ n * |r| ^ n := mul_le_mul_of_nonneg_right hnt (by positivity)
        _ = (|r| * (1 + t)) ^ n := by rw [mul_pow]; ring
        _ = q ^ n := by rw [hq_eq]
    calc (n : ℝ) * |r| ^ n
        = (1 / t) * ((n : ℝ) * t * |r| ^ n) := by field_simp [ht_pos.ne']
      _ ≤ (1 / t) * q ^ n := mul_le_mul_of_nonneg_left h1 (by positivity)

private lemma tsum_pnat_geom (r : ℝ) (hr : |r| < 1) :
    ∑' k : ℕ+, r ^ (k : ℕ) = r / (1 - r) := by
  have hr_norm : ‖r‖ < 1 := by simpa [Real.norm_eq_abs] using hr
  have h1 : (∑' k : ℕ+, r ^ (k : ℕ)) = ∑' n : ℕ, r ^ (n + 1) := by
    let e : ℕ ≃ ℕ+ :=
      { toFun := fun n => ⟨n + 1, Nat.succ_pos n⟩
        invFun := fun k => (k : ℕ) - 1
        left_inv := fun n => by simp
        right_inv := fun k => Subtype.ext (Nat.sub_add_cancel k.pos) }
    rw [← e.tsum_eq]
    rfl
  rw [h1]
  have h2 : (∑' n : ℕ, r ^ (n + 1)) = r * ∑' n : ℕ, r ^ n := by
    simp_rw [pow_succ']
    exact tsum_mul_left
  rw [h2, tsum_geometric_of_norm_lt_one hr_norm]
  ring

private lemma summable_pnat_mul_geom (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ+ => (n : ℝ) * r ^ ((n : ℕ) - 1)) := by
  have hr_abs : |r| < 1 := by rw [abs_of_nonneg hr0]; exact hr1
  have hr_norm : ‖r‖ < 1 := by simpa [Real.norm_eq_abs] using hr_abs
  have hs0 : Summable (fun n : ℕ => (n : ℝ) * r ^ n) := summable_nat_mul_geom r hr_abs
  have hs1 : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_norm_lt_one hr_norm
  have hs_add : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * r ^ n) := by
    have hEq : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * r ^ n) =
        (fun n : ℕ => (n : ℝ) * r ^ n + r ^ n) := by
      ext n; push_cast; ring
    rw [hEq]
    exact hs0.add hs1
  let e : ℕ+ ≃ ℕ :=
    { toFun := fun k => (k : ℕ) - 1
      invFun := fun n => ⟨n + 1, Nat.succ_pos n⟩
      left_inv := fun k => Subtype.ext (Nat.sub_add_cancel k.pos)
      right_inv := fun n => by simp }
  have hcomp : (fun k : ℕ+ => (k : ℝ) * r ^ ((k : ℕ) - 1)) =
      (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * r ^ n) ∘ e := by
    ext k
    simp only [Function.comp_apply, e]
    change (k : ℝ) * r ^ ((k : ℕ) - 1) = (((k : ℕ) - 1 + 1 : ℕ) : ℝ) * r ^ ((k : ℕ) - 1)
    rw [Nat.sub_add_cancel k.pos]
  rw [hcomp]
  exact hs_add.comp_injective e.injective

private lemma summable_pnat_geom (r : ℝ) (hr : |r| < 1) :
    Summable (fun k : ℕ+ => r ^ (k : ℕ)) := by
  have hr_norm : ‖r‖ < 1 := by simpa [Real.norm_eq_abs] using hr
  have hs : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_norm_lt_one hr_norm
  exact hs.comp_injective PNat.coe_injective

private lemma tsum_pnat_mul_pow (x : ℝ) (hx : |x| < 1) :
    ∑' m : ℕ+, (m : ℝ) * x ^ (m : ℕ) = x / (1 - x) ^ 2 := by
  have h1mx : 1 - x ≠ 0 := by
    have hlt : x < 1 := (abs_lt.mp hx).2
    linarith
  have hs_n : Summable (fun n : ℕ => (n : ℝ) * x ^ n) := summable_nat_mul_geom x hx
  have hs_m : Summable (fun m : ℕ+ => (m : ℝ) * x ^ (m : ℕ)) :=
    hs_n.comp_injective PNat.coe_injective
  have hreindex : (∑' m : ℕ+, (m : ℝ) * x ^ ((m : ℕ) + 1)) =
      ∑' m : ℕ+, (((m : ℕ) - 1 : ℕ) : ℝ) * x ^ (m : ℕ) := by
    have h0 : (∑' n : ℕ, (n : ℝ) * x ^ (n + 1)) =
        ∑' m : ℕ+, (((m : ℕ) - 1 : ℕ) : ℝ) * x ^ (m : ℕ) := by
      let e : ℕ+ ≃ ℕ :=
        { toFun := fun k => (k : ℕ) - 1
          invFun := fun n => ⟨n + 1, Nat.succ_pos n⟩
          left_inv := fun k => Subtype.ext (Nat.sub_add_cancel k.pos)
          right_inv := fun n => by simp }
      rw [← e.tsum_eq]
      congr 1; ext m
      change (((m : ℕ) - 1 : ℕ) : ℝ) * x ^ (((m : ℕ) - 1) + 1) =
        (((m : ℕ) - 1 : ℕ) : ℝ) * x ^ (m : ℕ)
      rw [Nat.sub_add_cancel m.pos]
    rw [← h0]
    have hs_s : Summable (fun n : ℕ => (n : ℝ) * x ^ (n + 1)) := by
      have : (fun n : ℕ => (n : ℝ) * x ^ (n + 1)) =
          (fun n : ℕ => x * ((n : ℝ) * x ^ n)) := by
        ext n; rw [pow_succ']; ring
      rw [this]
      exact hs_n.mul_left x
    rw [hs_s.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    let e2 : ℕ ≃ ℕ+ :=
      { toFun := fun n => ⟨n + 1, Nat.succ_pos n⟩
        invFun := fun k => (k : ℕ) - 1
        left_inv := fun n => by simp
        right_inv := fun k => Subtype.ext (Nat.sub_add_cancel k.pos) }
    rw [← e2.tsum_eq]
    rfl
  have hs_prev : Summable (fun m : ℕ+ => (((m : ℕ) - 1 : ℕ) : ℝ) * x ^ (m : ℕ)) := by
    have hdiff : (fun m : ℕ+ => (((m : ℕ) - 1 : ℕ) : ℝ) * x ^ (m : ℕ)) =
        (fun m : ℕ+ => (m : ℝ) * x ^ (m : ℕ) - x ^ (m : ℕ)) := by
      ext m
      have hm : (1 : ℕ) ≤ (m : ℕ) := m.pos
      rw [Nat.cast_sub hm, Nat.cast_one]
      ring
    rw [hdiff]
    exact hs_m.sub (summable_pnat_geom x hx)
  have htele : (1 - x) * ∑' m : ℕ+, (m : ℝ) * x ^ (m : ℕ) = x / (1 - x) := by
    rw [sub_mul, one_mul, ← tsum_mul_left]
    have hEq : (∑' m : ℕ+, x * ((m : ℝ) * x ^ (m : ℕ))) =
        ∑' m : ℕ+, (m : ℝ) * x ^ ((m : ℕ) + 1) := by
      congr 1; ext m; rw [pow_succ']; ring
    rw [hEq, hreindex, ← hs_m.tsum_sub hs_prev]
    have hpt : (fun m : ℕ+ => (m : ℝ) * x ^ (m : ℕ) - (((m : ℕ) - 1 : ℕ) : ℝ) * x ^ (m : ℕ)) =
        (fun m : ℕ+ => x ^ (m : ℕ)) := by
      ext m
      have hm : (1 : ℕ) ≤ (m : ℕ) := m.pos
      rw [Nat.cast_sub hm, Nat.cast_one]
      ring
    rw [hpt, tsum_pnat_geom x hx]
  apply mul_left_cancel₀ h1mx
  rw [htele]
  field_simp [h1mx]

private lemma lambert_totient (x : ℝ) (hx : |x| < 1) :
    ∑' n : ℕ+, (Nat.totient n : ℝ) * x ^ (n : ℕ) / (1 - x ^ (n : ℕ)) = x / (1 - x) ^ 2 := by
  let f : ℕ+ × ℕ+ → ℝ := fun p => (Nat.totient p.1 : ℝ) * x ^ ((p.1 : ℕ) * (p.2 : ℕ))
  -- 1. Absolute summability of f on ℕ+ × ℕ+
  have hf_summable : Summable f := by
    let g1 : ℕ+ → ℝ := fun d => (d : ℝ) * |x| ^ ((d : ℕ) - 1)
    let g2 : ℕ+ → ℝ := fun k => |x| ^ (k : ℕ)
    have hg1 : Summable g1 := summable_pnat_mul_geom |x| (abs_nonneg x) hx
    have hg2 : Summable g2 := summable_pnat_geom |x| (by rwa [abs_abs])
    have hg_prod : Summable (fun p : ℕ+ × ℕ+ => g1 p.1 * g2 p.2) :=
      hg1.mul_of_nonneg hg2 (fun d => by positivity) (fun k => by positivity)
    refine Summable.of_norm_bounded hg_prod (fun p => ?_)
    simp only [f, g1, g2, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.totient p.1))]
    have hphi : (Nat.totient p.1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast Nat.totient_le (p.1 : ℕ)
    have hexp : ((p.1 : ℕ) - 1) + (p.2 : ℕ) ≤ (p.1 : ℕ) * (p.2 : ℕ) := by
      have hd : 1 ≤ (p.1 : ℕ) := p.1.pos
      have hk : 1 ≤ (p.2 : ℕ) := p.2.pos
      have hmul : (p.1 : ℕ) + (p.2 : ℕ) ≤ (p.1 : ℕ) * (p.2 : ℕ) + 1 := by nlinarith
      omega
    have hpow : |x| ^ ((p.1 : ℕ) * (p.2 : ℕ)) ≤ |x| ^ (((p.1 : ℕ) - 1) + (p.2 : ℕ)) :=
      pow_le_pow_of_le_one (abs_nonneg x) (le_of_lt hx) hexp
    rw [pow_add] at hpow
    calc (Nat.totient p.1 : ℝ) * |x| ^ ((p.1 : ℕ) * (p.2 : ℕ))
        ≤ (p.1 : ℝ) * (|x| ^ ((p.1 : ℕ) - 1) * |x| ^ (p.2 : ℕ)) :=
          mul_le_mul hphi hpow (by positivity) (by positivity)
      _ = (p.1 : ℝ) * |x| ^ ((p.1 : ℕ) - 1) * |x| ^ (p.2 : ℕ) := by ring
  -- 2. Sum by rows (d first, then k) = LHS
  have h_lhs : (∑' p : ℕ+ × ℕ+, f p) =
      ∑' n : ℕ+, (Nat.totient n : ℝ) * x ^ (n : ℕ) / (1 - x ^ (n : ℕ)) := by
    rw [hf_summable.tsum_prod]
    congr 1; ext n
    have hxn : |x ^ (n : ℕ)| < 1 := by
      rw [abs_pow]
      exact pow_lt_one₀ (abs_nonneg x) hx (Nat.ne_of_gt n.pos)
    have hrow : (∑' k : ℕ+, f (n, k)) =
        (Nat.totient n : ℝ) * ∑' k : ℕ+, (x ^ (n : ℕ)) ^ (k : ℕ) := by
      rw [← tsum_mul_left]
      congr 1; ext k
      simp only [f, pow_mul]
    rw [hrow, tsum_pnat_geom (x ^ (n : ℕ)) hxn]
    ring
  -- 3. Sum by fibers m = d * k using Sigma equivalence + `Summable.tsum_sigma`
  have h_rhs : (∑' p : ℕ+ × ℕ+, f p) = ∑' m : ℕ+, (m : ℝ) * x ^ (m : ℕ) := by
    let e : (Σ m : ℕ+, {d : ℕ // d ∈ (m : ℕ).divisors}) ≃ ℕ+ × ℕ+ :=
      { toFun := fun ⟨m, ⟨d, hd⟩⟩ =>
          have hmem := Nat.mem_divisors.mp hd
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hmem.1 m.pos
          have hq_pos : 0 < (m : ℕ) / d :=
            Nat.div_pos (Nat.le_of_dvd m.pos hmem.1) hd_pos
          (⟨d, hd_pos⟩, ⟨(m : ℕ) / d, hq_pos⟩)
        invFun := fun p =>
          ⟨p.1 * p.2, ⟨(p.1 : ℕ), Nat.mem_divisors.mpr
            ⟨⟨(p.2 : ℕ), rfl⟩, Nat.ne_of_gt (p.1 * p.2).pos⟩⟩⟩
        left_inv := fun ⟨m, ⟨d, hd⟩⟩ => by
          have hmem := Nat.mem_divisors.mp hd
          have hm : (⟨d, Nat.pos_of_dvd_of_pos hmem.1 m.pos⟩ : ℕ+) *
              ⟨(m : ℕ) / d, Nat.div_pos (Nat.le_of_dvd m.pos hmem.1)
                (Nat.pos_of_dvd_of_pos hmem.1 m.pos)⟩ = m :=
            Subtype.ext (Nat.mul_div_cancel' hmem.1)
          refine Sigma.ext hm ?_
          refine (Subtype.heq_iff_coe_eq (fun k => ?_)).mpr rfl
          change k ∈ (d * ((m : ℕ) / d)).divisors ↔ k ∈ (m : ℕ).divisors
          rw [Nat.mul_div_cancel' hmem.1]
        right_inv := fun ⟨d, k⟩ => by
          refine Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)
          exact Nat.mul_div_cancel_left (k : ℕ) d.pos }
    have hfs : Summable (fun s => f (e s)) := hf_summable.comp_injective e.injective
    rw [← e.tsum_eq, hfs.tsum_sigma]
    congr 1; ext m
    have hval_eq :
        (fun d : {d : ℕ // d ∈ (m : ℕ).divisors} => f (e ⟨m, d⟩)) =
        (fun d : {d : ℕ // d ∈ (m : ℕ).divisors} => (Nat.totient d.1 : ℝ) * x ^ (m : ℕ)) := by
      ext ⟨d, hd⟩
      have hmem := Nat.mem_divisors.mp hd
      simp only [f, e, Equiv.coe_fn_mk, PNat.mk_coe, Nat.mul_div_cancel' hmem.1]
    rw [hval_eq, tsum_fintype, Finset.univ_eq_attach]
    rw [Finset.sum_attach (m : ℕ).divisors (fun d => (Nat.totient d : ℝ) * x ^ (m : ℕ))]
    rw [← Finset.sum_mul]
    have htot : (∑ d ∈ (m : ℕ).divisors, (Nat.totient d : ℝ)) = (m : ℝ) := by
      exact_mod_cast Nat.sum_totient (m : ℕ)
    rw [htot]
  rw [← h_lhs, h_rhs, tsum_pnat_mul_pow x hx]

/-- Exact verbatim theorem `OMA.S_mo_112419.main` (Hardy & Wright Theorem 309 + `x = 1/2`). -/
theorem main :
    (∀ x : ℝ, |x| < 1 →
      ∑' n : ℕ+, (Nat.totient n : ℝ) * x ^ (n : ℕ) / (1 - x ^ (n : ℕ)) = x / (1 - x) ^ 2) ∧
    ∑' n : ℕ+, (Nat.totient n : ℝ) / (2 ^ (n : ℕ) - 1) = 2 := by
  refine ⟨lambert_totient, ?_⟩
  have hhalf := lambert_totient (1 / 2 : ℝ) (by norm_num)
  have hterm :
      (fun n : ℕ+ =>
        (Nat.totient n : ℝ) * (1 / 2 : ℝ) ^ (n : ℕ) / (1 - (1 / 2 : ℝ) ^ (n : ℕ))) =
      (fun n : ℕ+ => (Nat.totient n : ℝ) / (2 ^ (n : ℕ) - 1)) := by
    ext n
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n : ℕ) := by positivity
    have h2gt : (1 : ℝ) < (2 : ℝ) ^ (n : ℕ) := one_lt_pow₀ (by norm_num) (Nat.ne_of_gt n.pos)
    have hsub : (2 : ℝ) ^ (n : ℕ) - 1 ≠ 0 := by linarith
    rw [one_div, inv_pow]
    field_simp [h2pos.ne', hsub]
  rw [hterm] at hhalf
  linarith [hhalf]

#print axioms main

end Wave18LeftToSolve.Mo112419
