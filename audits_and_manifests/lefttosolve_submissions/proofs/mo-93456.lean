import OMAStatements.S_mo_93456
import Mathlib

/-!
# Analytic Extension of Harmonic Functions with Robin Boundary Data (`mo-93456`)

Author: Stylianos Iordanis, National Technical University of Athens (NTUA),
ORCID 0000-0002-1217-5591, stjordanis@mail.ntua.gr.
-/

namespace OMA.Mo93456
noncomputable section
abbrev P1 (m : ℕ):=OMA.S_mo_93456.Point (m + 1)
abbrev F1 (m : ℕ):=Fin (m + 1)
abbrev Pt:=OMA.S_mo_93456.Point
abbrev An:=@AnalyticAt
abbrev ePr:=@EuclideanSpace.proj
abbrev aM:=@MeasureTheory.AEStronglyMeasurable
abbrev CDO:=@ContDiffOn
abbrev COn:=@ContinuousOn
abbrev IOn:=@MeasureTheory.IntegrableOn
abbrev DAt:=@DifferentiableAt
abbrev HDA:=@HasDerivAt
abbrev mL:=@mul_le_mul_of_nonneg_left
abbrev mR:=@mul_le_mul_of_nonneg_right
abbrev mMM:=@mul_le_mul
abbrev mN:=@mul_nonneg
abbrev aNN:=@add_nonneg
abbrev sNN:=@sq_nonneg
abbrev pNN:=@pow_nonneg
abbrev pLL:=@pow_le_pow_left₀
abbrev pLR:=@pow_le_pow_right₀
abbrev sC:=@subset_closure
abbrev cM:=@closure_mono
abbrev aN:=@abs_nonneg
abbrev aAL:=@abs_add_le
abbrev aON:=@abs_of_nonneg
abbrev aOP:=@abs_of_pos
abbrev nAL:=@neg_abs_le
abbrev lAS:=@le_abs_self
abbrev aLA:=@add_le_add
abbrev lT:=@le_trans
abbrev lL:=@le_of_lt
abbrev lML:=@le_max_left
abbrev lMR:=@le_max_right
abbrev mLO:=@mul_le_of_le_one_right
abbrev fSC:=@Finset.sum_congr
abbrev fMU:=@Finset.mem_univ
abbrev fSLS:=@Finset.sum_le_sum
abbrev fAS:=@Finset.abs_sum_le_sum_abs
abbrev fSN:=@Finset.sum_nonneg
abbrev fSA:=@Finset.sum_add_distrib
abbrev fMF:=@Finset.mem_filter
abbrev fMR:=@Finset.mem_range
abbrev fMP:=@Fintype.mem_piFinset
abbrev ioS:=@Set.Ioo_subset_Icc_self
abbrev cC:=@continuous_const
abbrev cOC:=@continuousOn_const
abbrev sIC:=@MeasureTheory.setIntegral_congr_fun
abbrev sAE:=@MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
abbrev iAd:=@MeasureTheory.integral_add
abbrev iCM:=@MeasureTheory.integral_const_mul
abbrev iNN:=@MeasureTheory.integral_nonneg
abbrev sMO:=@MeasureTheory.setIntegral_mono_on
abbrev sMS:=@MeasureTheory.setIntegral_mono_set
abbrev aRM:=@MeasureTheory.ae_restrict_mem
abbrev nLS:=@Nat.le_of_succ_le
abbrev nCN:=@Nat.cast_nonneg
abbrev cS0:=@Classical.choose_spec
abbrev cCh:=@Classical.choose
abbrev mBS:=@Metric.mem_ball_self
abbrev mMB:=@Metric.mem_ball
abbrev mOB:=@Metric.isOpen_ball
abbrev mBB:=@Metric.ball_subset_ball
abbrev rSL:=@Real.sqrt_le_sqrt
abbrev rSN:=@Real.sqrt_nonneg
abbrev rNE:=@Real.norm_eq_abs
abbrev pSA:=@PiLp.smul_apply
abbrev pAA:=@PiLp.add_apply
abbrev pSB:=@PiLp.sub_apply
abbrev sEM:=@smul_eq_mul
abbrev cSn:=@Fin.castSucc_ne_last
abbrev fSU:=@Fin.sum_univ_castSucc
abbrev fAM:=@Finset.aestronglyMeasurable_fun_sum
abbrev iFS:=@MeasureTheory.integral_finset_sum
abbrev iFM:=@MeasureTheory.integrable_finset_sum
abbrev fSL:=@Finset.single_le_sum
abbrev pSE:=@Pi.single_eq_of_ne
abbrev fMS:=@Filter.mem_of_superset
abbrev fUS:=@Fin.sum_univ_succ
abbrev mZ:=@mul_zero

section Mod1a
open Filter MeasureTheory Set Topology BigOperators
open scoped ContDiff NNReal ENNReal InnerProductSpace Real
noncomputable section
def Zc {d:ℕ} (i:Fin d):Pt d:=EuclideanSpace.single i (1:ℝ)
@[simp] lemma Um {d:ℕ} (i j:Fin d):Zc i j=if j=i then 1 else 0:=by
 simp [Zc]
lemma Wb {d:ℕ} (i:Fin d):‖Zc i‖ = 1:=by
 simp [Zc]
lemma Xh {d:ℕ} (x:Pt d) (i:Fin d):inner ℝ x (Zc i)=x i:=by
 simp [Zc,EuclideanSpace.inner_single_right]
lemma Wc {d:ℕ} (x:Pt d):x=∑ i:Fin d,x i•Zc i:=by
 ext j
 simp [Finset.sum_apply]
def Z0 {d:ℕ} (i:Fin d) (f:Pt d->ℝ) (x:Pt d):ℝ :=
 fderiv ℝ f x (Zc i)
lemma Xe {d:ℕ} {f:Pt d->ℝ} {x:Pt d} (i:Fin d) (hf:DAt ℝ f x):Z0 i f x=deriv (fun t:ℝ=>f (x+t•Zc i)) 0:=by
 have hg:HDA (fun t:ℝ=>x+t•Zc i) (Zc i) 0:=by
  simpa using ((hasDerivAt_id (0:ℝ)).smul_const (Zc i)).const_add x
 have h0:x+(0:ℝ)•Zc i=x:=by simp
 have hf0:HasFDerivAt f (fderiv ℝ f x) (x+(0:ℝ)•Zc i):=by
  rw [h0];exact hf.hasFDerivAt
 have hfg:HDA (fun t:ℝ=>f (x+t•Zc i)) (fderiv ℝ f x (Zc i)) 0 :=
  hf0.comp_hasDerivAt (0:ℝ) hg
 exact hfg.deriv.symm
lemma Zr {d:ℕ} {f g:Pt d->ℝ} {x:Pt d} (i:Fin d) (h:f =ᶠ[𝓝 x] g):Z0 i f x=Z0 i g x:=by
 simp [Z0,h.fderiv_eq]
lemma U9 {d:ℕ} {f g:Pt d->ℝ} {x:Pt d} (i:Fin d) (hf:DAt ℝ f x) (hg:DAt ℝ g x):Z0 i (fun y=>f y+g y) x=Z0 i f x+Z0 i g x:=by
 simp [Z0,fderiv_fun_add hf hg]
lemma Vb {d:ℕ} {f:Pt d->ℝ} {x:Pt d} (i:Fin d) (c:ℝ) (hf:DAt ℝ f x):Z0 i (fun y=>c*f y) x=c*Z0 i f x:=by
 simp [Z0,fderiv_const_mul hf]
lemma Wa {d:ℕ} {f g:Pt d->ℝ} {x:Pt d} (i:Fin d) (hf:DAt ℝ f x) (hg:DAt ℝ g x):Z0 i (fun y=>f y*g y) x=Z0 i f x*g x+f x*Z0 i g x:=by
 simp only [Z0,fderiv_fun_mul hf hg,ContinuousLinearMap.coe_add',Pi.add_apply,ContinuousLinearMap.coe_smul',Pi.smul_apply,sEM]
 ring
lemma Wp {d:ℕ} {ι : Type*} (s:Finset ι) {F : ι -> Pt d->ℝ} {x:Pt d} (i:Fin d) (hF:∀ k∈s,DAt ℝ (F k) x):Z0 i (fun y=>∑ k∈s,F k y) x=∑ k∈s,Z0 i (F k) x:=by
 simp [Z0,fderiv_fun_sum hF]
lemma U0 {d:ℕ} {f:Pt d->ℝ} {x:Pt d} {n:ℕ∞} (i:Fin d) (hf:ContDiffAt ℝ (n+1) f x):ContDiffAt ℝ n (Z0 i f) x:=by
 have h1:ContDiffAt ℝ n (fderiv ℝ f) x:=hf.fderiv_right (by simp);exact (ContinuousLinearMap.apply ℝ ℝ (Zc i)).contDiff.contDiffAt.comp x h1
lemma Vz {d:ℕ} {f:Pt d->ℝ} {U:Set (Pt d)} {n:ℕ∞} (i:Fin d) (hU:IsOpen U) (hf:CDO ℝ (n+1) f U):CDO ℝ n (Z0 i f) U:=by
 intro x hx;exact (U0 i (hf.contDiffAt (hU.mem_nhds hx))).contDiffWithinAt
lemma Zd {d:ℕ} {f:Pt d->ℝ} {U:Set (Pt d)} (i:Fin d) (hU:IsOpen U) (hf:CDO ℝ (⊤ : ℕ∞) f U):CDO ℝ (⊤ : ℕ∞) (Z0 i f) U:=by
 have h1:CDO ℝ (((⊤ : ℕ∞)+1:ℕ∞)) f U:=by simpa using hf
 exact Vz i hU h1
lemma U6 {d:ℕ} {f:Pt d->ℝ} {x:Pt d} (i j:Fin d) (hf:ContDiffAt ℝ 2 f x):Z0 i (Z0 j f) x=Z0 j (Z0 i f) x:=by
 have hfd:DAt ℝ (fderiv ℝ f) x :=
  (hf.fderiv_right (by norm_num:(1:WithTop ℕ∞)+1 ≤ 2)).differentiableAt (by simp)
 have h1:Z0 i (Z0 j f) x=fderiv ℝ (fderiv ℝ f) x (Zc i) (Zc j):=by
  have h0:HasFDerivAt (fun y=>fderiv ℝ f y (Zc j)) ((ContinuousLinearMap.apply ℝ ℝ (Zc j)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
   (ContinuousLinearMap.apply ℝ ℝ (Zc j)).hasFDerivAt.comp x hfd.hasFDerivAt
  have h3:Z0 j f=fun y=>fderiv ℝ f y (Zc j):=rfl
  rw [Z0,h3,h0.fderiv];rfl
 have h2:Z0 j (Z0 i f) x=fderiv ℝ (fderiv ℝ f) x (Zc j) (Zc i):=by
  have h0:HasFDerivAt (fun y=>fderiv ℝ f y (Zc i)) ((ContinuousLinearMap.apply ℝ ℝ (Zc i)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
   (ContinuousLinearMap.apply ℝ ℝ (Zc i)).hasFDerivAt.comp x hfd.hasFDerivAt
  have h3:Z0 i f=fun y=>fderiv ℝ f y (Zc i):=rfl
  rw [Z0,h3,h0.fderiv];rfl
 rw [h1,h2];exact (hf.isSymmSndFDerivAt (by simp)).eq (Zc i) (Zc j)
def Zi {d:ℕ} (i:Fin d):ℕ->(Pt d->ℝ)->(Pt d->ℝ)
 | 0,f=>f
 | k+1,f=>Z0 i (Zi i k f)
lemma Y4 {d:ℕ} {f:Pt d->ℝ} {U:Set (Pt d)} (i:Fin d) (k:ℕ) (hU:IsOpen U) (hf:CDO ℝ (⊤ : ℕ∞) f U):CDO ℝ (⊤ : ℕ∞) (Zi i k f) U:=by
 induction k with
 | zero=>exact hf
 | succ k ih=>exact Zd i hU ih
lemma Yj {d:ℕ} {f g:Pt d->ℝ} {x:Pt d} (i:Fin d) (k:ℕ) (h:f =ᶠ[𝓝 x] g):Zi i k f x=Zi i k g x:=by
 induction k generalizing x with
 | zero=>exact h.self_of_nhds
 | succ k ih =>
  apply Zr i
  filter_upwards [h.eventually_nhds] with y hy
  exact ih hy
lemma Ve {d:ℕ} {f:Pt d->ℝ} {U:Set (Pt d)} (i j:Fin d) (k:ℕ) (hU:IsOpen U) (hf:CDO ℝ (⊤ : ℕ∞) f U):∀ x∈U,Z0 i (Zi j k f) x=Zi j k (Z0 i f) x:=by
 induction k with
 | zero=>intro x _;rfl
 | succ k ih =>
  intro x hx;have hsm:ContDiffAt ℝ 2 (Zi j k f) x :=
   ((Y4 j k hU hf).contDiffAt (hU.mem_nhds hx)).of_le (WithTop.coe_le_coe.mpr le_top)
  rw [Zi,U6 i j hsm,Zi]
  apply Zr j
  filter_upwards [hU.mem_nhds hx] with y hy
  exact ih y hy
def Y8 {d:ℕ}:{k:ℕ}->(Fin k->Fin d)->(Pt d->ℝ)->(Pt d->ℝ)
 | 0,_,f=>f
 | _+1,τ,f=>Z0 (τ 0) (Y8 (fun j => τ j.succ) f)
lemma Yw {d:ℕ} {U:Set (Pt d)} (hU:IsOpen U) :
 ∀ {k:ℕ} (τ : Fin k->Fin d) {f:Pt d->ℝ},CDO ℝ (⊤ : ℕ∞) f U->CDO ℝ (⊤ : ℕ∞) (Y8 τ f) U
 | 0,_,_,hf=>hf
 | _+1,τ,_,hf=>Zd (τ 0) hU (Yw hU _ hf)
def Zg {d:ℕ}:(m:ℕ)->m ≤ d->(Fin d->ℕ)->(Pt d->ℝ)->(Pt d->ℝ)
 | 0,_,_,f=>f
 | m+1,hm,α,f =>
  Zi ⟨m,hm⟩ (α ⟨m,hm⟩) (Zg m (nLS hm) α f)
def Z3 {d:ℕ} (α : Fin d->ℕ) (f:Pt d->ℝ):Pt d->ℝ :=
 Zg d le_rfl α f
def Z2 {d:ℕ} (α : Fin d->ℕ):ℕ:=∑ i:Fin d,α i
lemma Zs {d:ℕ} {U:Set (Pt d)} (hU:IsOpen U)
 (m:ℕ) (hm:m ≤ d) (α : Fin d->ℕ) {f:Pt d->ℝ} (hf:CDO ℝ (⊤ : ℕ∞) f U) :
 CDO ℝ (⊤ : ℕ∞) (Zg m hm α f) U:=by
 induction m with
 | zero=>exact hf
 | succ m ih =>
  exact Y4 ⟨m,hm⟩ (α ⟨m,hm⟩) hU (ih (nLS hm))
lemma Zn {d:ℕ} {U:Set (Pt d)} (hU:IsOpen U)
 (α : Fin d->ℕ) {f:Pt d->ℝ} (hf:CDO ℝ (⊤ : ℕ∞) f U) :
 CDO ℝ (⊤ : ℕ∞) (Z3 α f) U :=
 Zs hU d le_rfl α hf
lemma V3 {d:ℕ} (m:ℕ) (hm:m ≤ d) (α : Fin d->ℕ)
 {f g:Pt d->ℝ} {x:Pt d} (h:f =ᶠ[𝓝 x] g) :
 Zg m hm α f x=Zg m hm α g x:=by
 induction m generalizing x with
 | zero=>exact h.self_of_nhds
 | succ m ih =>
  apply Yj ⟨m,hm⟩ (α ⟨m,hm⟩)
  filter_upwards [h.eventually_nhds] with y hy
  exact ih (nLS hm) hy
lemma Y9 {d:ℕ} (α : Fin d->ℕ) {f g:Pt d->ℝ} {x:Pt d} (h:f =ᶠ[𝓝 x] g):Z3 α f x=Z3 α g x :=
 V3 d le_rfl α h
lemma X0 {d:ℕ} (m:ℕ) (hm:m ≤ d) {α β : Fin d->ℕ} (hαβ : ∀ j:Fin d,j.1 < m -> α j = β j) (f:Pt d->ℝ):Zg m hm α f=Zg m hm β f:=by
 induction m with
 | zero=>rfl
 | succ m ih =>
  simp only [Zg]
  rw [hαβ ⟨m,hm⟩ (Nat.lt_succ_self m),ih (nLS hm) (fun j hj=>hαβ j (Nat.lt_succ_of_lt hj))]
lemma Ya {d:ℕ} (f:Pt d->ℝ):Z3 (0:Fin d->ℕ) f=f:=by
 have h:∀ m (hm:m ≤ d),Zg m hm (0:Fin d->ℕ) f=f:=by
  intro m hm
  induction m with
  | zero=>rfl
  | succ m ih=>simp [Zg,Zi,ih (nLS hm)]
 exact h d le_rfl
lemma Vn {d:ℕ} {U:Set (Pt d)} (hU:IsOpen U) (m:ℕ) (hm:m ≤ d) (i:Fin d) (hi:i.1 < m) (α : Fin d->ℕ)
 {f:Pt d->ℝ} (hf:CDO ℝ (⊤ : ℕ∞) f U) :
 ∀ x∈U,Z0 i (Zg m hm α f) x=Zg m hm (α + Pi.single i (1:ℕ)) f x:=by
 induction m with
 | zero=>omega
 | succ m ih =>
  intro x hx;simp only [Zg]
  let fm:Fin d:=⟨m,hm⟩
  by_cases him:i.1=m
  · have h0:i=fm:=Fin.ext him
    subst h0
    have hα_upd:(α + (Pi.single fm (1:ℕ):Fin d->ℕ)) fm = α fm+1:=by
     simp [Pi.add_apply]
    rw [hα_upd,Zi]
    have h2:Zg m (nLS hm) (α + Pi.single fm (1:ℕ)) f=Zg m (nLS hm) α f:=by
     apply X0
     intro j hj
     have hne:j ≠ fm:=fun h=>by subst h;exact Nat.lt_irrefl _ hj
     simp [pSE hne]
    rw [h2]
  · have h1:i.1 < m:=by omega
    have hne:fm ≠ i:=fun h=>him (congrArg Fin.val h).symm
    have hα_same:(α + (Pi.single i (1:ℕ):Fin d->ℕ)) fm = α fm:=by
     simp [Pi.add_apply,pSE hne]
    rw [hα_same];have hsm:=Zs hU m (nLS hm) α hf;rw [Ve i fm (α fm) hU hsm x hx]
    apply Yj fm (α fm)
    filter_upwards [hU.mem_nhds hx] with y hy
    exact ih (nLS hm) h1 y hy
lemma Zt {d:ℕ} {U:Set (Pt d)} (hU:IsOpen U)
 (i:Fin d) (α : Fin d->ℕ) {f:Pt d->ℝ} (hf:CDO ℝ (⊤ : ℕ∞) f U) :
 ∀ x∈U,Z0 i (Z3 α f) x=Z3 (α + Pi.single i (1:ℕ)) f x :=
 Vn hU d le_rfl i i.2 α hf
lemma Vv {d:ℕ} {U:Set (Pt d)} (hU:IsOpen U)
 (i:Fin d) (k:ℕ) (α : Fin d->ℕ) {f:Pt d->ℝ} (hf:CDO ℝ (⊤ : ℕ∞) f U) :
 ∀ x∈U,Zi i k (Z3 α f) x=Z3 (α + Pi.single i k) f x:=by
 induction k with
 | zero=>intro x _;simp [Zi]
 | succ k ih =>
  intro x hx;rw [Zi]
  have heq:Z0 i (Zi i k (Z3 α f)) x=Z0 i (Z3 (α + Pi.single i k) f) x:=by
   apply Zr i
   filter_upwards [hU.mem_nhds hx] with y hy
   exact ih y hy
  rw [heq];have hp:=Zt hU i (α + Pi.single i k) hf x hx;rw [hp]
  have h0 : α + Pi.single i k+Pi.single i (1:ℕ) = α + Pi.single i (k+1):=by
   ext j
   by_cases hji:j=i
   · subst hji;simp [add_assoc]
   · simp [pSE hji]
  rw [h0]
lemma Y5 {d:ℕ} {U:Set (Pt d)} (hU:IsOpen U)
 (α β : Fin d->ℕ) {f:Pt d->ℝ} (hf:CDO ℝ (⊤ : ℕ∞) f U) :
 ∀ x∈U,Z3 α (Z3 β f) x=Z3 (α + β) f x:=by
 have h2:∀ (m:ℕ) (hm:m ≤ d) (γ : Fin d->ℕ),∀ x∈U,Zg m hm α (Z3 γ f) x=Z3 (γ + fun j=>if j.1 < m then α j else 0) f x:=by
  intro m hm
  induction m with
  | zero =>
   intro γ x _
   have h0 : γ + (fun _:Fin d=>(0:ℕ)) = γ := by ext j;simp
   simp [Zg,h0]
  | succ m ih =>
   intro γ x hx;simp only [Zg]
   let fm:Fin d:=⟨m,hm⟩
   have h1:Zi fm (α fm) (Zg m (nLS hm) α (Z3 γ f)) x=Zi fm (α fm) (Z3 (γ + fun j=>if j.1 < m then α j else 0) f) x:=by
    apply Yj
    filter_upwards [hU.mem_nhds hx] with y hy
    exact ih (nLS hm) γ y hy
   rw [h1,Vv hU fm (α fm) _ hf x hx]
   have h3:(γ + fun j:Fin d=>if j.1 < m then α j else 0)+Pi.single fm (α fm) = γ + fun j:Fin d=>if j.1 < m+1 then α j else 0:=by
    ext j
    by_cases hjm:j=fm
    · subst hjm;simp [fm]
    · have hne:j.1 ≠ m:=fun h=>hjm (Fin.ext h)
      have h4:j.1 ≤ m↔j.1 < m:=by omega
      simp [pSE hjm,h4]
   rw [h3]
 intro x hx;have h0:=h2 d le_rfl β x hx
 have h5:(β + fun j:Fin d=>if j.1 < d then α j else 0) = α + β := by
  ext j;simp [j.2,add_comm]
 rw [h5] at h0;exact h0
def Y3 {d k:ℕ} (τ : Fin k->Fin d):Fin d->ℕ :=
 fun i=>(Finset.univ.filter fun j => τ j=i).card
lemma Xl {d k:ℕ} (τ : Fin k->Fin d):Z2 (Y3 τ)=k:=by
 unfold Z2 Y3
 have h:=Finset.card_eq_sum_card_fiberwise (f := τ) (s:=Finset.univ) (t:=Finset.univ) (fun _ _=>fMU _)
 simpa using h.symm
lemma Ye {d:ℕ} {U:Set (Pt d)} (hU:IsOpen U) :
 ∀ {k:ℕ} (τ : Fin k->Fin d) {f:Pt d->ℝ},CDO ℝ (⊤ : ℕ∞) f U->∀ x∈U,Y8 τ f x=Z3 (Y3 τ) f x
 | 0,τ,f,_,x,_=>by
  have h0:Y3 τ = 0:=by ext i;simp [Y3]
  rw [h0,Ya];rfl
 | k+1,τ,f,hf,x,hx=>by
  simp only [Y8]
  have h1:Z0 (τ 0) (Y8 (fun j => τ j.succ) f) x=Z0 (τ 0) (Z3 (Y3 (fun j => τ j.succ)) f) x:=by
   apply Zr (τ 0)
   filter_upwards [hU.mem_nhds hx] with y hy
   exact Ye hU (fun j => τ j.succ) hf y hy
  rw [h1,Zt hU (τ 0) _ hf x hx]
  congr 1
  ext i
  simp only [Y3,Pi.add_apply]
  rw [Fin.card_filter_univ_succ]
  by_cases h0i : τ 0=i
  · subst h0i;simp [add_comm]
  · have hne:i ≠ τ 0:=fun h=>h0i h.symm
    simp [h0i,pSE hne]
lemma X4 {d:ℕ} {U:Set (Pt d)} (hU:IsOpen U) :
 ∀ {k:ℕ} (τ : Fin k->Fin d) {f:Pt d->ℝ},CDO ℝ (⊤ : ℕ∞) f U->∀ x∈U,Y8 τ f x=iteratedFDeriv ℝ k f x (fun j=>Zc (τ j))
 | 0,_,_,_,_,_=>by
  simp [Y8,iteratedFDeriv_zero_apply]
 | k+1,τ,f,hf,x,hx=>by
  simp only [Y8]
  have h1:Z0 (τ 0) (Y8 (fun j => τ j.succ) f) x=Z0 (τ 0) (fun y=>iteratedFDeriv ℝ k f y (fun j=>Zc (τ j.succ))) x:=by
   apply Zr (τ 0)
   filter_upwards [hU.mem_nhds hx] with y hy
   exact X4 hU (fun j => τ j.succ) hf y hy
  rw [h1]
  have h0:DAt ℝ (iteratedFDeriv ℝ k f) x:=by
   have hcd:ContDiffAt ℝ (⊤ : ℕ∞) f x:=hf.contDiffAt (hU.mem_nhds hx)
   have hle:((1:ℕ∞):WithTop ℕ∞)+(k:WithTop ℕ∞) ≤ ((⊤ : ℕ∞):WithTop ℕ∞):=by
    exact_mod_cast (le_top:(1:ℕ∞)+(k:ℕ∞) ≤ ⊤)
   have h4:ContDiffAt ℝ (1:ℕ∞) (iteratedFDeriv ℝ k f) x :=
    hcd.iteratedFDeriv_right hle
   exact h4.differentiableAt (by simp)
  have h2:HasFDerivAt (fun y=>iteratedFDeriv ℝ k f y (fun j=>Zc (τ j.succ))) ((ContinuousMultilinearMap.apply ℝ (fun _:Fin k=>Pt d) ℝ (fun j=>Zc (τ j.succ))).comp (fderiv ℝ (iteratedFDeriv ℝ k f) x)) x :=
   (ContinuousMultilinearMap.apply ℝ (fun _:Fin k=>Pt d) ℝ (fun j=>Zc (τ j.succ))).hasFDerivAt.comp x h0.hasFDerivAt
  have hpd:Z0 (τ 0) (fun y=>iteratedFDeriv ℝ k f y (fun j=>Zc (τ j.succ))) x=fderiv ℝ (iteratedFDeriv ℝ k f) x (Zc (τ 0)) (fun j=>Zc (τ j.succ)):=by
   simpa [Z0] using congrArg (fun L=>L (Zc (τ 0))) h2.fderiv
  rw [hpd]
  have h5:Fin.cons (Zc (τ 0)) (fun j:Fin k=>Zc (τ j.succ))=(fun j:Fin (k+1)=>Zc (τ j)):=by
   ext j
   refine Fin.cases ?_ ?_ j <;> simp
  have h3:iteratedFDeriv ℝ (k+1) f x (fun j=>Zc (τ j))=fderiv ℝ (iteratedFDeriv ℝ k f) x (Zc (τ 0)) (fun j=>Zc (τ j.succ)):=by
   rw [← h5,iteratedFDeriv_succ_apply_left];rfl
  exact h3.symm
lemma Xi {d:ℕ} {U:Set (Pt d)} (hU:IsOpen U)
 (α : Fin d->ℕ) {f:Pt d->ℝ} (hf:CDO ℝ (⊤ : ℕ∞) f U) {x:Pt d} (hx:x∈U) :
 |Z3 α f x| ≤ ‖iteratedFDeriv ℝ (Z2 α) f x‖ := by
 have h0:Fintype.card (Σ i:Fin d,Fin (α i))=Z2 α := by
  simp [Z2,Fintype.card_sigma]
 let e:Fin (Z2 α) ≃ Σ i:Fin d,Fin (α i) :=
  (Fintype.equivFinOfCardEq h0).symm
 let τ : Fin (Z2 α)->Fin d:=fun j=>(e j).1
 have h3:Y3 τ = α := by
  ext i
  simp only [Y3,τ]
  have h4:(Finset.univ.filter fun j:Fin (Z2 α)=>(e j).1=i).card=(Finset.univ.filter fun p : Σ r:Fin d,Fin (α r)=>p.1=i).card:=by
   refine Finset.card_bij (fun j _=>e j) ?_ ?_ ?_
   · intro j hj;simp only [fMF,fMU,true_and] at hj ⊢;exact hj
   · intro j₁ _ j₂ _ h;exact e.injective h
   · intro p hp
     refine ⟨e.symm p,?_,e.apply_symm_apply p⟩
     simp only [fMF,fMU,true_and] at hp ⊢
     simpa [e.apply_symm_apply] using hp
  rw [h4]
  have h1:(Finset.univ.filter fun p : Σ r:Fin d,Fin (α r)=>p.1=i).card=(Finset.univ:Finset (Fin (α i))).card:=by
   refine Finset.card_bij (fun p hp=>cast (by
    simp only [fMF,fMU,true_and] at hp
    rw [hp]) p.2) ?_ ?_ ?_
   · intro _ _;exact fMU _
   · intro p₁ hp₁ p₂ hp₂ heq
     simp only [fMF,fMU,true_and] at hp₁ hp₂
     cases p₁ with | mk r₁ k₁ =>
     cases p₂ with | mk r₂ k₂ =>
     dsimp at hp₁ hp₂ heq;subst hp₁;subst hp₂;simpa using heq
   · intro k _
     refine ⟨⟨i,k⟩,by simp,rfl⟩
  simpa using h1
 have h2:=Ye hU τ hf x hx;rw [h3] at h2;rw [← h2,X4 hU τ hf x hx]
 calc
  |iteratedFDeriv ℝ (Z2 α) f x (fun j=>Zc (τ j))|
   = ‖iteratedFDeriv ℝ (Z2 α) f x (fun j=>Zc (τ j))‖ := (rNE _).symm
  _ ≤ ‖iteratedFDeriv ℝ (Z2 α) f x‖ * ∏ j:Fin (Z2 α),‖Zc (τ j)‖ :=
   ContinuousMultilinearMap.le_opNorm _ _
  _=‖iteratedFDeriv ℝ (Z2 α) f x‖ := by simp [Wb]
lemma Ub {d:ℕ} {U:Set (Pt d)} (hU:IsOpen U) (i:Fin d) (k:ℕ)
 {f g:Pt d->ℝ} (hf:CDO ℝ (⊤ : ℕ∞) f U) (hg:CDO ℝ (⊤ : ℕ∞) g U) :
 ∀ x∈U,Zi i k (fun y=>f y*g y) x=∑ r∈Finset.range (k+1),(k.choose r:ℝ)*Zi i r f x*Zi i (k - r) g x:=by
 induction k with
 | zero=>intro x _;simp [Zi]
 | succ k ih =>
  intro x hx;rw [Zi]
  let F:ℕ->Pt d->ℝ:=fun r y =>
   (k.choose r:ℝ)*Zi i r f y*Zi i (k - r) g y
  have h3:Z0 i (Zi i k (fun y=>f y*g y)) x=Z0 i (fun y=>∑ r∈Finset.range (k+1),F r y) x:=by
   apply Zr i
   filter_upwards [hU.mem_nhds hx] with y hy
   exact ih y hy
  rw [h3]
  have h0:∀ r,DAt ℝ (Zi i r f) x:=fun r =>
   ((Y4 i r hU hf).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have h1:∀ r,DAt ℝ (Zi i r g) x:=fun r =>
   ((Y4 i r hU hg).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have h2:∀ r∈Finset.range (k+1),DAt ℝ (F r) x:=fun r _ =>
   ((h0 r).const_mul (k.choose r:ℝ)).mul (h1 (k - r))
  rw [Wp (Finset.range (k+1)) i h2]
  have h4:∀ r∈Finset.range (k+1),Z0 i (F r) x=(k.choose r:ℝ)*Zi i (r+1) f x*Zi i (k - r) g x+(k.choose r:ℝ)*Zi i r f x*Zi i (k - r+1) g x:=by
   intro r _;dsimp only [F];rw [Wa i ((h0 r).const_mul _) (h1 (k - r)),Vb i _ (h0 r)];simp only [Zi]
  rw [fSC rfl h4,fSA]
  have hS1:∑ r∈Finset.range (k+1),(k.choose r:ℝ)*Zi i (r+1) f x*Zi i (k - r) g x=∑ r∈Finset.range (k+2),(if r=0 then 0 else (k.choose (r - 1):ℝ))*Zi i r f x*Zi i (k+1 - r) g x:=by
   symm;rw [Finset.sum_range_succ'];simp only [↓reduceIte,zero_mul,add_zero]
   refine fSC rfl fun r _ => ?_
   have hne:r+1 ≠ 0:=Nat.succ_ne_zero r;have h5:r+1 - 1=r:=Nat.add_sub_cancel r 1;have h6:k+1 - (r+1)=k - r:=Nat.succ_sub_succ k r;rw [if_neg hne,h5,h6]
  have hS2:∑ r∈Finset.range (k+1),(k.choose r:ℝ)*Zi i r f x*Zi i (k - r+1) g x=∑ r∈Finset.range (k+2),(if r=k+1 then 0 else (k.choose r:ℝ))*Zi i r f x*Zi i (k+1 - r) g x:=by
   symm;rw [Finset.sum_range_succ];simp only [↓reduceIte,zero_mul,add_zero]
   refine fSC rfl fun r hr => ?_
   have hlt:r < k+1:=Finset.mem_range.mp hr;have hne:r ≠ k+1:=ne_of_lt hlt
   have h7:k+1 - r=k - r+1:=by omega
   rw [if_neg hne,h7]
  rw [hS1,hS2,← fSA]
  refine fSC rfl fun r hr => ?_
  have hle:r ≤ k+1:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rcases r with _ | r
  · simp
  · by_cases hrk:r+1=k+1
    · have:r=k:=by omega
      subst this;simp
    · have hlt:r < k:=by omega
      simp only [Nat.succ_ne_zero,ite_false,hrk,Nat.add_sub_cancel,Nat.choose_succ_succ]
      push_cast;ring
def Zz {d:ℕ} (α : Fin d->ℕ):Finset (Fin d->ℕ) :=
 Fintype.piFinset fun i=>Finset.range (α i+1)
lemma Vp {d:ℕ} {U:Set (Pt d)} (hU:IsOpen U) (α : Fin d->ℕ)
 {f g:Pt d->ℝ} (hf:CDO ℝ (⊤ : ℕ∞) f U) (hg:CDO ℝ (⊤ : ℕ∞) g U) :
 ∀ x∈U,Z3 α (fun y=>f y*g y) x=∑ γ ∈ Zz α,(∏ i:Fin d,((α i).choose (γ i):ℝ))*Z3 γ f x*Z3 (α - γ) g x:=by
 have hh:∀ (m:ℕ) (hm:m ≤ d),∀ x∈U,Zg m hm α (fun y=>f y*g y) x=∑ γ ∈ Fintype.piFinset (fun i:Fin d =>
  Finset.range ((if i.1 < m then α i else 0)+1)),
  (∏ i:Fin d,((if i.1 < m then α i else 0).choose (γ i):ℝ))*Zg m hm γ f x*Zg m hm (α - γ) g x:=by
  intro m hm
  induction m with
  | zero =>
   intro x _
   have h0:Fintype.piFinset (fun _:Fin d=>Finset.range 1)={(0:Fin d->ℕ)}:=by
    ext γ
    simp [fMP,funext_iff]
   simp [Zg,h0]
  | succ m ih =>
   intro x hx;simp only [Zg]
   let fm:Fin d:=⟨m,hm⟩
   let αm:Fin d->ℕ:=fun i=>if i.1 < m then α i else 0
   let αm1:Fin d->ℕ:=fun i=>if i.1 < m+1 then α i else 0
   let S₀ := Fintype.piFinset fun i:Fin d=>Finset.range (αm i+1)
   let S₁ := Fintype.piFinset fun i:Fin d=>Finset.range (αm1 i+1)
   have h1:Zi fm (α fm) (Zg m (nLS hm) α (fun y=>f y*g y)) x=Zi fm (α fm) (fun y =>
    ∑ γ ∈ S₀,(∏ i:Fin d,((αm i).choose (γ i):ℝ))*Zg m (nLS hm) γ f y*Zg m (nLS hm) (α - γ) g y) x:=by
    apply Yj
    filter_upwards [hU.mem_nhds hx] with y hy
    exact ih (nLS hm) y hy
   rw [h1]
   have h3:∀ (k:ℕ) (x' : Pt d),x' ∈ U → Zi fm k (fun y =>
    ∑ γ ∈ S₀,(∏ i:Fin d,((αm i).choose (γ i):ℝ))*Zg m (nLS hm) γ f y*Zg m (nLS hm) (α - γ) g y) x' =
    ∑ γ ∈ S₀,(∏ i:Fin d,((αm i).choose (γ i):ℝ))*Zi fm k (fun y =>
     Zg m (nLS hm) γ f y*Zg m (nLS hm) (α - γ) g y) x' := by
    intro k
    induction k with
    | zero=>intro x' _;simp [Zi,mul_assoc]
    | succ k ihk =>
     intro x' hx';rw [Zi]
     let H:(Fin d->ℕ)->Pt d->ℝ:=fun γ y =>
      (∏ i:Fin d,((αm i).choose (γ i):ℝ))*Zi fm k (fun z =>
       Zg m (nLS hm) γ f z*Zg m (nLS hm) (α - γ) g z) y
     have hc:Z0 fm (Zi fm k (fun y =>
      ∑ γ ∈ S₀,(∏ i:Fin d,((αm i).choose (γ i):ℝ))*Zg m (nLS hm) γ f y*Zg m (nLS hm) (α - γ) g y)) x' =
      Z0 fm (fun y=>∑ γ ∈ S₀,H γ y) x' := by
      apply Zr
      filter_upwards [hU.mem_nhds hx'] with y hy
      exact ihk y hy
     rw [hc]
     have hdf:∀ γ ∈ S₀,DAt ℝ (H γ) x' := by
      intro γ _;have hfγ := Zs hU m (nLS hm) γ hf;have hgγ := Zs hU m (nLS hm) (α - γ) hg;have h4:=Y4 fm k hU (hfγ.mul hgγ);exact ((h4.contDiffAt (hU.mem_nhds hx')).differentiableAt (by simp)).const_mul _
     rw [Wp S₀ fm hdf]
     refine fSC rfl fun γ _ => ?_
     have hfγ := Zs hU m (nLS hm) γ hf;have hgγ := Zs hU m (nLS hm) (α - γ) hg;have h4:=Y4 fm k hU (hfγ.mul hgγ);dsimp only [H];rw [Vb fm _ ((h4.contDiffAt (hU.mem_nhds hx')).differentiableAt (by simp))];rfl
   rw [h3 (α fm) x hx]
   have h9:∀ γ ∈ S₀,(∏ i:Fin d,((αm i).choose (γ i):ℝ))*Zi fm (α fm) (fun y =>
    Zg m (nLS hm) γ f y*Zg m (nLS hm) (α - γ) g y) x =
    ∑ r∈Finset.range (α fm+1),((∏ i:Fin d,((αm i).choose (γ i):ℝ))*((α fm).choose r:ℝ))*Zi fm r (Zg m (nLS hm) γ f) x*Zi fm (α fm - r) (Zg m (nLS hm) (α - γ) g) x:=by
    intro γ _;have hfγ := Zs hU m (nLS hm) γ hf;have hgγ := Zs hU m (nLS hm) (α - γ) hg;rw [Ub hU fm (α fm) hfγ hgγ x hx,Finset.mul_sum]
    refine fSC rfl fun r _=>by ring
   rw [fSC rfl h9,← Finset.sum_product']
   refine Finset.sum_bij (fun p _=>Function.update p.1 fm p.2) ?_ ?_ ?_ ?_
   · intro ⟨γ,r⟩ hp
     simp only [Finset.mem_product,S₀,S₁,fMP,fMR,αm,αm1,fm] at hp ⊢
     intro i
     by_cases him:i=⟨m,hm⟩
     · subst him;simp [hp.2]
     · have hne:i.1 ≠ m:=fun h=>him (Fin.ext h)
       have h5:i.1 < m+1↔i.1 < m:=by omega
       simpa [Function.update_of_ne him,h5] using hp.1 i
   · intro ⟨γ₁,r₁⟩ hp₁ ⟨γ₂,r₂⟩ hp₂ heq
     simp only [Finset.mem_product,S₀,fMP,fMR,αm,fm] at hp₁ hp₂
     have hr:r₁ = r₂ := by
      have:=congrFun heq fm;simpa [fm] using this
     have hγ : γ₁ = γ₂ := by
      ext i
      by_cases him:i=fm
      · subst him
        have h1 : γ₁ fm < 1:=by simpa [αm,fm] using hp₁.1 fm
        have h2 : γ₂ fm < 1:=by simpa [αm,fm] using hp₂.1 fm
        omega
      · have:=congrFun heq i;simpa [Function.update_of_ne him] using this
     exact Prod.ext hγ hr
   · intro δ hδ
     simp only [S₁,fMP,fMR,αm1,fm] at hδ
     refine ⟨(Function.update δ fm 0,δ fm),?_,?_⟩
     · simp only [Finset.mem_product,S₀,fMP,fMR,αm,fm]
       refine ⟨fun i => ?_,?_⟩
       · by_cases him:i=⟨m,hm⟩
         · subst him;simp
         · have hne:i.1 ≠ m:=fun h=>him (Fin.ext h)
           have h5:i.1 < m+1↔i.1 < m:=by omega
           simpa [Function.update_of_ne him,h5] using hδ i
       · simpa using hδ ⟨m,hm⟩
     · ext i
       by_cases him:i=fm
       · subst him;simp [fm]
       · simp [Function.update_of_ne him]
   · intro ⟨γ,r⟩ hp
     simp only [Finset.mem_product,S₀,fMP,fMR,αm] at hp
     let δ := Function.update γ fm r
     have hγm : γ fm=0:=by have:=hp.1 fm;simp [fm] at this;exact this
     have h6:(∏ i:Fin d,((αm i).choose (γ i):ℝ))*((α fm).choose r:ℝ)=∏ i:Fin d,((αm1 i).choose (δ i):ℝ):=by
      rw [← Finset.mul_prod_erase Finset.univ _ (fMU fm)]
      rw [← Finset.mul_prod_erase Finset.univ (fun i=>((αm1 i).choose (δ i):ℝ)) (fMU fm)]
      have h7:((αm fm).choose (γ fm):ℝ)=1:=by simp [αm,fm,hγm]
      have h8:((αm1 fm).choose (δ fm):ℝ)=((α fm).choose r:ℝ):=by
       simp [αm1,δ,fm]
      have ha:∏ i∈Finset.univ.erase fm,((αm i).choose (γ i):ℝ)=∏ i∈Finset.univ.erase fm,((αm1 i).choose (δ i):ℝ):=by
       refine Finset.prod_congr rfl fun i hi => ?_
       have hne:i ≠ fm:=Finset.ne_of_mem_erase hi
       have hne' : i.1 ≠ m:=fun h=>hne (Fin.ext h)
       have h5:i.1 ≤ m↔i.1 < m:=by omega
       simp [αm,αm1,δ,Function.update_of_ne hne,h5]
      rw [h7,one_mul,h8,ha,mul_comm]
     have hb:Zg m (nLS hm) γ f=Zg m (nLS hm) δ f:=by
      apply X0
      intro j hj
      have hne:j ≠ fm:=fun h=>by subst h;exact Nat.lt_irrefl _ hj
      simp [δ,Function.update_of_ne hne]
     have hd:Zg m (nLS hm) (α - γ) g=Zg m (nLS hm) (α - δ) g:=by
      apply X0
      intro j hj
      have hne:j ≠ fm:=fun h=>by subst h;exact Nat.lt_irrefl _ hj
      simp [δ,Function.update_of_ne hne]
     have hδm : δ fm=r:=by simp [δ]
     have he:(α - δ) fm = α fm - r:=by simp [δ]
     dsimp only;rw [h6,hb,hd]
     change (∏ i:Fin d,((αm1 i).choose (δ i):ℝ))*Zi fm r (Zg m (nLS hm) δ f) x*Zi fm (α fm - r) (Zg m (nLS hm) (α - δ) g) x=(∏ i:Fin d,((αm1 i).choose (δ i):ℝ))*Zi fm (δ fm) (Zg m (nLS hm) δ f) x*Zi fm ((α - δ) fm) (Zg m (nLS hm) (α - δ) g) x;rw [hδm,he]
 intro x hx;have h0:=hh d le_rfl x hx
 have hk:(fun i:Fin d=>if i.1 < d then α i else 0) = α := by ext i;simp [i.2]
 simpa [Z3,Zz,hk] using h0
lemma U2 {d:ℕ} {U:Set (Pt d)} (hU:IsOpen U) {f:Pt d->ℝ} (hf:CDO ℝ (⊤ : ℕ∞) f U) (x z:Pt d):∀ (k:ℕ) (t:ℝ),x+t•z∈U → iteratedDeriv k (fun s:ℝ=>f (x+s•z)) t=∑ τ : Fin k->Fin d,Y8 τ f (x+t•z)*∏ j:Fin k,z (τ j):=by
 intro k
 induction k with
 | zero=>intro t _;simp [Y8]
 | succ k ih =>
  intro t ht;rw [iteratedDeriv_succ]
  have h3:IsOpen {s:ℝ | x+s•z∈U} :=
   hU.preimage (by fun_prop)
  have h5:deriv (iteratedDeriv k (fun s=>f (x+s•z))) t=deriv (fun s=>∑ τ : Fin k->Fin d,Y8 τ f (x+s•z)*∏ j:Fin k,z (τ j)) t:=by
   apply Filter.EventuallyEq.deriv_eq
   filter_upwards [h3.mem_nhds ht] with s hs
   exact ih s hs
  rw [h5]
  have h0:∀ τ : Fin k->Fin d,HDA (fun s:ℝ=>Y8 τ f (x+s•z)*∏ j:Fin k,z (τ j)) ((∑ i:Fin d,Z0 i (Y8 τ f) (x+t•z)*z i)*∏ j:Fin k,z (τ j)) t:=by
   intro τ;have h7:DAt ℝ (Y8 τ f) (x+t•z) :=
    ((Yw hU τ hf).contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)
   have h8:HDA (fun s:ℝ=>x+s•z) z t:=by
    simpa using ((hasDerivAt_id t).smul_const z).const_add x
   have h4:=h7.hasFDerivAt.comp_hasDerivAt t h8
   have ha:fderiv ℝ (Y8 τ f) (x+t•z) z=∑ i:Fin d,Z0 i (Y8 τ f) (x+t•z)*z i:=by
    have h9:=Wc z
    rw [show fderiv ℝ (Y8 τ f) (x+t•z) z=fderiv ℝ (Y8 τ f) (x+t•z) (∑ i:Fin d,z i•Zc i) by rw [← h9]]
    simp only [map_sum,map_smul,sEM,Z0]
    refine fSC rfl fun i _=>mul_comm _ _
   rw [ha] at h4;exact h4.mul_const _
  have h1:HDA (fun s=>∑ τ : Fin k->Fin d,Y8 τ f (x+s•z)*∏ j:Fin k,z (τ j)) (∑ τ : Fin k->Fin d,(∑ i:Fin d,Z0 i (Y8 τ f) (x+t•z)*z i)*∏ j:Fin k,z (τ j)) t :=
   HasDerivAt.fun_sum fun τ _=>h0 τ
  rw [h1.deriv];let h2:(Fin (k+1)->Fin d) ≃ Fin d × (Fin k->Fin d) :=
   { toFun:=fun τ => (τ 0,fun j => τ j.succ)
     invFun:=fun p=>Fin.cons p.1 p.2
     left_inv:=fun τ => by ext j;refine Fin.cases ?_ ?_ j <;> simp
     right_inv:=fun ⟨a,b⟩=>by simp }
  have h6:∑ τ : Fin (k+1)->Fin d,Y8 τ f (x+t•z)*∏ j:Fin (k+1),z (τ j)=∑ p:Fin d × (Fin k->Fin d),Z0 p.1 (Y8 p.2 f) (x+t•z)*(z p.1*∏ j:Fin k,z (p.2 j)):=by
   refine Fintype.sum_equiv h2 _ _ fun τ => ?_
   simp [h2,Y8,Fin.prod_univ_succ]
  rw [h6,Fintype.sum_prod_type_right]
  refine fSC rfl fun τ _ => ?_
  rw [Finset.sum_mul]
  refine fSC rfl fun i _=>by ring
lemma Xt {d:ℕ} {f:Pt d->ℝ}
 {p:FormalMultilinearSeries ℝ (Pt d) ℝ} {x₀ : Pt d} {r:ℝ≥0∞}
 (hf:HasFPowerSeriesOnBall f p x₀ r) :
 ∃ ρ > (0:ℝ),∃ C A:ℝ,1 ≤ C∧1 ≤ A∧∀ y∈Metric.closedBall x₀ ρ,∀ k:ℕ,‖iteratedFDeriv ℝ k f y‖ ≤ C*A^k*(k.factorial:ℝ):=by
 obtain ⟨r0,hr0_pos,hr0_lt⟩:∃ r0:ℝ≥0,0 < r0∧(r0:ℝ≥0∞) < r:=by
  obtain ⟨t,ht0,htr⟩:=exists_between hf.r_pos
  refine ⟨t.toNNReal,?_,?_⟩
  · exact ENNReal.toNNReal_pos (ne_of_gt ht0) (ne_top_of_lt htr)
  · rwa [ENNReal.coe_toNNReal (ne_top_of_lt htr)]
 have ha:(r0:ℝ≥0∞) < p.radius:=lt_of_lt_of_le hr0_lt hf.r_le
 have hj:Summable (fun n=>‖p n‖ * (r0:ℝ)^n):=by
  have h1:=p.summable_nnnorm_mul_pow ha
  exact (NNReal.summable_coe.mpr h1).congr fun n=>by simp
 obtain ⟨M0,hM0_nn,hM0⟩:∃ M0:ℝ,0 ≤ M0∧∀ n:ℕ,‖p n‖ * (r0:ℝ)^n ≤ M0:=by
  refine ⟨∑' n,‖p n‖ * (r0:ℝ)^n,tsum_nonneg fun n=>by positivity,fun n => ?_⟩
  exact hj.le_tsum n (fun m _=>by positivity)
 have hd:(0:ℝ) < (r0:ℝ):=hr0_pos
 set ρ : ℝ:=(r0:ℝ) / 4 with hρ_def
 have hρ_pos:0 < ρ := by positivity
 set C:ℝ:=max 1 (2*M0) with hC_def
 set A:ℝ:=max 1 (2 / (r0:ℝ)) with hA_def
 refine ⟨ρ,hρ_pos,C,A,lML _ _,lML _ _,fun y hy k => ?_⟩
 have hi:‖y - x₀‖ ≤ ρ := by simpa [Metric.mem_closedBall,dist_eq_norm] using hy
 have h0:(‖y - x₀‖₊ : ℝ≥0∞) < r:=by
  have h1:(‖y - x₀‖₊ : ℝ≥0) < r0:=by
   rw [← NNReal.coe_lt_coe];simp only [coe_nnnorm];linarith
  exact lt_trans (ENNReal.coe_lt_coe.mpr h1) hr0_lt
 have hch:=hf.changeOrigin h0;have hk:x₀ + (y - x₀)=y:=add_sub_cancel x₀ y;rw [hk] at hch
 have h7:‖iteratedFDeriv ℝ k f y‖ ≤ (k.factorial:ℝ)*‖p.changeOrigin (y - x₀) k‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  rw [hch.iteratedFDeriv_eq_sum_of_completeSpace v]
  calc
   ‖∑ σ : Equiv.Perm (Fin k),p.changeOrigin (y - x₀) k (fun i=>v (σ i))‖ ≤ ∑ σ : Equiv.Perm (Fin k),‖p.changeOrigin (y - x₀) k (fun i=>v (σ i))‖ :=
    norm_sum_le _ _
   _ ≤ ∑ σ : Equiv.Perm (Fin k),‖p.changeOrigin (y - x₀) k‖ * ∏ i:Fin k,‖v (σ i)‖ := by
    refine fSLS fun σ _=>ContinuousMultilinearMap.le_opNorm _ _
   _=∑ _σ : Equiv.Perm (Fin k),‖p.changeOrigin (y - x₀) k‖ * ∏ i:Fin k,‖v i‖ := by
    refine fSC rfl fun σ _=>by
     congr 1;exact Fintype.prod_equiv σ _ _ (fun _=>rfl)
   _=(k.factorial:ℝ)*‖p.changeOrigin (y - x₀) k‖ * ∏ i:Fin k,‖v i‖ := by
    simp [Finset.sum_const,Fintype.card_perm,mul_assoc]
 have h2:(‖y - x₀‖₊ : ℝ≥0∞) < p.radius:=lt_of_lt_of_le h0 hf.r_le;have hg:=p.nnnorm_changeOrigin_le k h2
 have h8:‖p.changeOrigin (y - x₀) k‖ ≤ ∑' l:ℕ,((k+l).choose l:ℝ)*‖p (k+l)‖ * ‖y - x₀‖ ^ l:=by
  have h3:=p.changeOriginSeries_summable_aux₂ h2 k
  have hh:(∑' s : Σ l:ℕ,{s:Finset (Fin (k+l)) // s.card=l},‖p (k+s.1)‖₊ * ‖y - x₀‖₊ ^ s.1)=∑' l:ℕ,((k+l).choose l:ℝ≥0)*(‖p (k+l)‖₊ * ‖y - x₀‖₊ ^ l):=by
   rw [h3.tsum_sigma' (fun l=>(NNReal.summable_sigma.1 h3).1 l)]
   congr 1;ext l
   rw [tsum_fintype]
   have hb:Fintype.card {s:Finset (Fin (k+l)) // s.card=l}=(k+l).choose l:=by
    rw [Fintype.card_subtype]
    have hl:Finset.univ.filter (fun s:Finset (Fin (k+l))=>s.card=l)=Finset.powersetCard l (Finset.univ:Finset (Fin (k+l))):=by
     ext s;simp [Finset.mem_powersetCard]
    rw [hl,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
   have h6:(∑ _b:{s:Finset (Fin (k+l)) // s.card=l},‖p (k+l)‖₊ * ‖y - x₀‖₊ ^ l)=((k+l).choose l:ℝ≥0)*(‖p (k+l)‖₊ * ‖y - x₀‖₊ ^ l):=by
    rw [Finset.sum_const,Finset.card_univ,hb,nsmul_eq_mul]
   exact congrArg _ h6
  have h1:(‖p.changeOrigin (y - x₀) k‖₊ : ℝ) ≤ ((∑' l:ℕ,((k+l).choose l:ℝ≥0)*(‖p (k+l)‖₊ * ‖y - x₀‖₊ ^ l)):ℝ≥0):=by
   exact_mod_cast (hh ▸ hg)
  rw [NNReal.coe_tsum] at h1;simpa [mul_assoc] using h1
 have h5:∀ l:ℕ,((k+l).choose l:ℝ)*‖p (k+l)‖ * ‖y - x₀‖ ^ l ≤ M0*(2 / (r0:ℝ))^k*(1 / 2:ℝ)^l:=by
  intro l
  have hch_le:((k+l).choose l:ℝ) ≤ (2:ℝ)^(k+l):=by
   exact_mod_cast Nat.choose_le_two_pow (k+l) l
  have hp_le:‖p (k+l)‖ ≤ M0 / (r0:ℝ)^(k+l):=by
   rw [le_div_iff₀ (pow_pos hd _)];exact hM0 (k+l)
  have hpow_le:‖y - x₀‖ ^ l ≤ ρ ^ l:=pLL (norm_nonneg _) hi l;have hr0_ne:(r0:ℝ) ≠ 0:=hd.ne'
  calc
   ((k+l).choose l:ℝ)*‖p (k+l)‖ * ‖y - x₀‖ ^ l ≤ (2:ℝ)^(k+l)*(M0 / (r0:ℝ)^(k+l)) * ρ ^ l:=by
    gcongr
   _=M0*(2 / (r0:ℝ))^k*(1 / 2:ℝ)^l:=by
    rw [hρ_def,pow_add,pow_add,div_pow,div_pow,div_pow]
    have h4:(4:ℝ)^l=(2:ℝ)^l*(2:ℝ)^l:=by
     rw [← mul_pow];norm_num
    rw [h4]
    field_simp;ring
 have he:Summable (fun l:ℕ=>M0*(2 / (r0:ℝ))^k*(1 / 2:ℝ)^l) :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
 have hc:(∑' l:ℕ,((k+l).choose l:ℝ)*‖p (k+l)‖ * ‖y - x₀‖ ^ l) ≤ 2*M0*(2 / (r0:ℝ))^k:=by
  have h9:Summable (fun l:ℕ=>((k+l).choose l:ℝ)*‖p (k+l)‖ * ‖y - x₀‖ ^ l) :=
   Summable.of_nonneg_of_le (fun l=>by positivity) h5 he
  calc
   (∑' l:ℕ,((k+l).choose l:ℝ)*‖p (k+l)‖ * ‖y - x₀‖ ^ l) ≤ ∑' l:ℕ,M0*(2 / (r0:ℝ))^k*(1 / 2:ℝ)^l :=
    h9.tsum_le_tsum h5 he
   _=M0*(2 / (r0:ℝ))^k*∑' l:ℕ,(1 / 2:ℝ)^l:=tsum_mul_left
   _=M0*(2 / (r0:ℝ))^k*(1 - 1 / 2)⁻¹ := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
   _=2*M0*(2 / (r0:ℝ))^k:=by ring
 have hch_bound:‖p.changeOrigin (y - x₀) k‖ ≤ C*A^k:=by
  calc
   ‖p.changeOrigin (y - x₀) k‖ ≤ 2*M0*(2 / (r0:ℝ))^k:=lT h8 hc
   _ ≤ C*A^k:=by
    apply mMM (lMR _ _) (pLL (by positivity) (lMR _ _) k) (by positivity) (lT zero_le_one (lML _ _))
 calc
  ‖iteratedFDeriv ℝ k f y‖ ≤ (k.factorial:ℝ)*‖p.changeOrigin (y - x₀) k‖ := h7
  _ ≤ (k.factorial:ℝ)*(C*A^k):=by gcongr
  _=C*A^k*(k.factorial:ℝ):=by ring
lemma Yy {d:ℕ} {f:Pt d->ℝ} {U K:Set (Pt d)} (hU:IsOpen U) (hf:AnalyticOnNhd ℝ f U) (hK:IsCompact K) (hKU:K ⊆ U):∃ C A:ℝ,1 ≤ C∧1 ≤ A∧∀ x∈K,∀ α : Fin d->ℕ,
 |Z3 α f x| ≤ C*A^(Z2 α)*((Z2 α).factorial:ℝ):=by
 classical
 have h6:∀ x∈K,∃ ρ > (0:ℝ),∃ C A:ℝ,1 ≤ C∧1 ≤ A∧∀ y∈Metric.ball x ρ,∀ k:ℕ,‖iteratedFDeriv ℝ k f y‖ ≤ C*A^k*(k.factorial:ℝ):=by
  intro x hx
  obtain ⟨p,r,hps⟩:=hf x (hKU hx)
  obtain ⟨ρ,hρ,C,A,hC,hA,hbd⟩:=Xt hps
  exact ⟨ρ,hρ,C,A,hC,hA,fun y hy=>hbd y (Metric.ball_subset_closedBall hy)⟩
 choose ρ hρ_pos C A hC hA hbd using h6
 obtain ⟨t,htK,h7⟩:=hK.elim_nhds_subcover (fun x=>if hx:x∈K then Metric.ball x (ρ x hx) else ∅) (fun x hx=>by
  simp only [dif_pos hx]
  exact Metric.ball_mem_nhds x (hρ_pos x hx))
 let h0:ℝ:=1+∑ x∈t,(if hx:x∈K then C x hx else 0);let h1:ℝ:=1+∑ x∈t,(if hx:x∈K then A x hx else 0)
 have h2:1 ≤ h0:=by
  dsimp [h0];have hsn:0 ≤ ∑ x∈t,(if hx:x∈K then C x hx else 0) :=
   fSN fun x _=>by
    by_cases hx:x∈K
    · simp only [dif_pos hx];exact lT zero_le_one (hC x hx)
    · simp only [dif_neg hx];exact le_rfl
  linarith
 have h3:1 ≤ h1:=by
  dsimp [h1];have hsn:0 ≤ ∑ x∈t,(if hx:x∈K then A x hx else 0) :=
   fSN fun x _=>by
    by_cases hx:x∈K
    · simp only [dif_pos hx];exact lT zero_le_one (hA x hx)
    · simp only [dif_neg hx];exact le_rfl
  linarith
 refine ⟨h0,h1,h2,h3,fun y hy α => ?_⟩
 have h4:=h7 hy;simp only [Set.mem_iUnion] at h4
 obtain ⟨x,hxt,hyx⟩:=h4
 have hxK:x∈K:=htK x hxt;simp only [dif_pos hxK] at hyx
 have hCx:C x hxK ≤ h0:=by
  dsimp [h0]
  have hle:=fSL (f:=fun z=>if hz:z∈K then C z hz else 0) (fun z _=>by
   by_cases hz:z∈K
   · simp only [dif_pos hz];exact lT zero_le_one (hC z hz)
   · simp only [dif_neg hz];exact le_rfl) hxt
  simp only [dif_pos hxK] at hle
  linarith
 have hAx:A x hxK ≤ h1:=by
  dsimp [h1]
  have hle:=fSL (f:=fun z=>if hz:z∈K then A z hz else 0) (fun z _=>by
   by_cases hz:z∈K
   · simp only [dif_pos hz];exact lT zero_le_one (hA z hz)
   · simp only [dif_neg hz];exact le_rfl) hxt
  simp only [dif_pos hxK] at hle
  linarith
 have h5:CDO ℝ (⊤ : ℕ∞) f U:=hf.contDiffOn hU.uniqueDiffOn
 calc
  |Z3 α f y| ≤ ‖iteratedFDeriv ℝ (Z2 α) f y‖ :=
   Xi hU α h5 (hKU hy)
  _ ≤ C x hxK*A x hxK^(Z2 α)*((Z2 α).factorial:ℝ) :=
   hbd x hxK y hyx (Z2 α)
  _ ≤ h0*h1^(Z2 α)*((Z2 α).factorial:ℝ):=by
   have hC0:0 ≤ C x hxK:=lT zero_le_one (hC x hxK);have hA0:0 ≤ A x hxK:=lT zero_le_one (hA x hxK)
   gcongr
def Va {d:ℕ} (c:(Fin d->ℕ)->ℝ) (k:ℕ):ContinuousMultilinearMap ℝ (fun _:Fin k=>Pt d) ℝ :=
 MultilinearMap.mkContinuous
  { toFun:=fun v =>
     ((k.factorial:ℝ)⁻¹)*∑ τ : Fin k->Fin d,c (Y3 τ)*∏ j:Fin k,(v j) (τ j)
    map_update_add' := fun m j x y=>by
     classical
     simp only [Finset.mul_sum]
     rw [← fSA]
     refine fSC rfl fun τ _ => ?_
     have hprod:(∏ l:Fin k,Function.update m j (x+y) l (τ l))=(∏ l:Fin k,Function.update m j x l (τ l))+(∏ l:Fin k,Function.update m j y l (τ l)):=by
      rw [← Finset.mul_prod_erase Finset.univ _ (fMU j),← Finset.mul_prod_erase Finset.univ (fun l=>Function.update m j x l (τ l)) (fMU j),← Finset.mul_prod_erase Finset.univ (fun l=>Function.update m j y l (τ l)) (fMU j)]
      have h0:∏ l∈Finset.univ.erase j,Function.update m j (x+y) l (τ l)=∏ l∈Finset.univ.erase j,m l (τ l) :=
       Finset.prod_congr rfl fun l hl=>by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
      have h1:∏ l∈Finset.univ.erase j,Function.update m j x l (τ l)=∏ l∈Finset.univ.erase j,m l (τ l) :=
       Finset.prod_congr rfl fun l hl=>by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
      have h2:∏ l∈Finset.univ.erase j,Function.update m j y l (τ l)=∏ l∈Finset.univ.erase j,m l (τ l) :=
       Finset.prod_congr rfl fun l hl=>by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
      rw [h0,h1,h2,Function.update_self,Function.update_self,Function.update_self,pAA,add_mul]
     rw [hprod];ring
    map_update_smul' := fun m j r x=>by
     classical
     simp only [sEM,Finset.mul_sum]
     refine fSC rfl fun τ _ => ?_
     have hprod:(∏ l:Fin k,Function.update m j (r•x) l (τ l))=r*(∏ l:Fin k,Function.update m j x l (τ l)):=by
      rw [← Finset.mul_prod_erase Finset.univ _ (fMU j),← Finset.mul_prod_erase Finset.univ (fun l=>Function.update m j x l (τ l)) (fMU j)]
      have h0:∏ l∈Finset.univ.erase j,Function.update m j (r•x) l (τ l)=∏ l∈Finset.univ.erase j,m l (τ l) :=
       Finset.prod_congr rfl fun l hl=>by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
      have h1:∏ l∈Finset.univ.erase j,Function.update m j x l (τ l)=∏ l∈Finset.univ.erase j,m l (τ l) :=
       Finset.prod_congr rfl fun l hl=>by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
      rw [h0,h1,Function.update_self,Function.update_self,pSA,sEM,mul_assoc]
     rw [hprod];ring }
  (((k.factorial:ℝ)⁻¹)*∑ τ : Fin k->Fin d,|c (Y3 τ)|)
  (fun v=>by
   dsimp only [MultilinearMap.coe_mk];rw [rNE,abs_mul,aON (inv_nonneg.mpr (nCN _)),mul_assoc]
   gcongr
   calc
    |∑ τ : Fin k->Fin d,c (Y3 τ)*∏ j:Fin k,(v j) (τ j)|
     ≤ ∑ τ : Fin k->Fin d,|c (Y3 τ)*∏ j:Fin k,(v j) (τ j)| :=
      fAS _ _
    _ ≤ ∑ τ : Fin k->Fin d,|c (Y3 τ)| * ∏ j:Fin k,‖v j‖ := by
     refine fSLS fun τ _ => ?_
     rw [abs_mul,Finset.abs_prod]
     gcongr with j _
     exact PiLp.norm_apply_le (v j) (τ j)
    _=(∑ τ : Fin k->Fin d,|c (Y3 τ)|)*∏ j:Fin k,‖v j‖ :=
     (Finset.sum_mul _ _ _).symm)
lemma U1 {d:ℕ} {c:(Fin d->ℕ)->ℝ} {K M:ℝ} (hK:0 ≤ K) (hM:0 ≤ M) (hc:∀ α : Fin d->ℕ,|c α| ≤ K*M^(Z2 α)*((Z2 α).factorial:ℝ)) (k:ℕ):‖Va c k‖ ≤ K*((d:ℝ)*M)^k:=by
 have hle:‖Va c k‖ ≤ ((k.factorial:ℝ)⁻¹)*∑ τ : Fin k->Fin d,|c (Y3 τ)| := by
  unfold Va
  apply MultilinearMap.mkContinuous_norm_le
  positivity
 refine lT hle ?_
 have hsum:(∑ τ : Fin k->Fin d,|c (Y3 τ)|) ≤ (d:ℝ)^k*(K*M^k*(k.factorial:ℝ)):=by
  calc
   (∑ τ : Fin k->Fin d,|c (Y3 τ)|) ≤ ∑ _τ : Fin k->Fin d,K*M^k*(k.factorial:ℝ):=by
    refine fSLS fun τ _ => ?_
    simpa [Xl τ] using hc (Y3 τ)
   _=(d:ℝ)^k*(K*M^k*(k.factorial:ℝ)):=by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul];push_cast;rfl
 have hfac_ne:(k.factorial:ℝ) ≠ 0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
 calc
  (k.factorial:ℝ)⁻¹ * ∑ τ : Fin k->Fin d,|c (Y3 τ)|
   ≤ (k.factorial:ℝ)⁻¹ * ((d:ℝ)^k*(K*M^k*(k.factorial:ℝ))):=by gcongr
  _=K*((d:ℝ)*M)^k:=by rw [mul_pow];field_simp
lemma V9 (g:ℝ->ℝ) (m:ℕ) (s:Set ℝ) (a x:ℝ):taylorWithinEval g m s a x=∑ k∈Finset.range (m+1),((k.factorial:ℝ)⁻¹ * iteratedDerivWithin k g s a)*(x - a)^k:=by
 induction m with
 | zero =>
  rw [taylor_within_zero_eval]
  simp [iteratedDerivWithin_zero]
 | succ m ih =>
  rw [taylorWithinEval_succ,ih,sEM]
  conv_rhs=>rw [Finset.sum_range_succ]
  congr 1
  have h0:((m+1).factorial:ℝ)=((m+1:ℝ)*(m.factorial:ℝ)):=by
   rw [Nat.factorial_succ];push_cast;ring
  rw [h0];ring
lemma V8 {U:Set ℝ} (hU:IsOpen U) {g:ℝ->ℝ} (hg:CDO ℝ (⊤ : ℕ∞) g U) (j:ℕ):CDO ℝ (⊤ : ℕ∞) (iteratedDeriv j g) U:=by
 induction j with
 | zero=>simpa using hg
 | succ j ih =>
  rw [iteratedDeriv_succ];intro x hx
  have h1:ContDiffAt ℝ (((⊤ : ℕ∞)+1:ℕ∞)) (iteratedDeriv j g) x:=by
   simpa using ih.contDiffAt (hU.mem_nhds hx)
  have h2:ContDiffAt ℝ (⊤ : ℕ∞) (fun y=>fderiv ℝ (iteratedDeriv j g) y (1:ℝ)) x :=
   (h1.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hev:deriv (iteratedDeriv j g) =ᶠ[𝓝 x] fun y=>fderiv ℝ (iteratedDeriv j g) y (1:ℝ):=by
   filter_upwards [hU.mem_nhds hx] with y hy
   have hda:DAt ℝ (iteratedDeriv j g) y :=
    (ih.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
   exact hda.hasFDerivAt.hasDerivAt.deriv
  exact (h2.congr_of_eventuallyEq hev).contDiffWithinAt
theorem Ym {d:ℕ} (hd:0 < d)
 {Ω : Set (Pt d)} (hΩ_open:IsOpen Ω) (hΩ_conv:Convex ℝ Ω) (h0:(0:Pt d)∈closure Ω)
 (hstar:∀ z ∈ Ω,∀ t∈Set.Ioc (0:ℝ) 1,t•z ∈ Ω)
 {f:Pt d->ℝ} (hf_sm:CDO ℝ (⊤ : ℕ∞) f Ω) (hf_cont:COn f (closure Ω))
 {K M:ℝ} (hK:0 ≤ K) (hM:1 ≤ M)
 (hcauchy:∀ z ∈ Ω,∀ α : Fin d->ℕ,
  |Z3 α f z| ≤ K*M^(Z2 α)*((Z2 α).factorial:ℝ)) :
 ∃ ρ > (0:ℝ),∃ W:Pt d->ℝ,AnalyticOnNhd ℝ W (Metric.ball 0 ρ)∧EqOn W f (Metric.ball 0 ρ ∩ closure Ω):=by
 have gf:∀ α : Fin d->ℕ,∃ cα : ℝ,Tendsto (Z3 α f) (𝓝[Ω] 0) (𝓝 cα) ∧
  |cα| ≤ K*M^(Z2 α)*((Z2 α).factorial:ℝ):=by
  intro α;let L:ℝ:=Real.sqrt (d:ℝ)*(K*M^(Z2 α + 1)*((Z2 α + 1).factorial:ℝ))
  have g3:0 ≤ L:=by positivity
  have gg:∀ x ∈ Ω,∀ y ∈ Ω,|Z3 α f x - Z3 α f y| ≤ L*‖x - y‖ := by
   intro x hx y hy
   have ho:∀ w ∈ Ω,‖fderiv ℝ (Z3 α f) w‖ ≤ L:=by
    intro w hw
    apply ContinuousLinearMap.opNorm_le_bound _ g3
    intro v
    have gh:fderiv ℝ (Z3 α f) w v=∑ i:Fin d,v i*Z0 i (Z3 α f) w:=by
     conv_lhs=>rw [Wc v]
     simp [Z0,map_sum,map_smul]
    rw [rNE,gh]
    have hcs:|∑ i:Fin d,v i*Z0 i (Z3 α f) w| ≤ Real.sqrt (∑ i:Fin d,(v i)^2)*Real.sqrt (∑ i:Fin d,(Z0 i (Z3 α f) w)^2):=by
     have h1:=Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i=>|v i|) (fun i=>|Z0 i (Z3 α f) w|)
     refine lT (fAS _ _) ?_
     simpa [abs_mul,sq_abs] using h1
    have hvn:Real.sqrt (∑ i:Fin d,(v i)^2)=‖v‖ := by
     rw [EuclideanSpace.norm_eq]
     congr 1
     exact fSC rfl fun i _=>by simp [rNE]
    have hpn:Real.sqrt (∑ i:Fin d,(Z0 i (Z3 α f) w)^2) ≤ L:=by
     let B:ℝ:=K*M^(Z2 α + 1)*((Z2 α + 1).factorial:ℝ)
     have hB0:0 ≤ B:=by positivity
     have hsq:∑ i:Fin d,(Z0 i (Z3 α f) w)^2 ≤ (d:ℝ)*B^2:=by
      calc
       ∑ i:Fin d,(Z0 i (Z3 α f) w)^2 ≤ ∑ _i:Fin d,B^2:=by
        refine fSLS fun i _ => ?_
        rw [Zt hΩ_open i α hf_sm w hw]
        have hmo:Z2 (α + Pi.single i 1)=Z2 α + 1:=by
         simp [Z2,fSA]
        have hbi:=hcauchy w hw (α + Pi.single i 1);rw [hmo] at hbi
        nlinarith [sq_abs (Z3 (α + Pi.single i 1) f w),aN (Z3 (α + Pi.single i 1) f w)]
       _=(d:ℝ)*B^2:=by simp
     calc
      Real.sqrt (∑ i:Fin d,(Z0 i (Z3 α f) w)^2) ≤ Real.sqrt ((d:ℝ)*B^2):=rSL hsq
      _=Real.sqrt (d:ℝ)*Real.sqrt (B^2):=Real.sqrt_mul (nCN d) _
      _=L:=by rw [Real.sqrt_sq hB0]
    rw [hvn] at hcs
    calc
     |∑ i:Fin d,v i*Z0 i (Z3 α f) w|
      ≤ ‖v‖ * Real.sqrt (∑ i:Fin d,(Z0 i (Z3 α f) w)^2):=hcs
     _ ≤ ‖v‖ * L:=by gcongr
     _=L*‖v‖ := mul_comm _ _
   have ha:DifferentiableOn ℝ (Z3 α f) Ω := fun w hw =>
    (((Zn hΩ_open α hf_sm).contDiffAt (hΩ_open.mem_nhds hw)).differentiableAt (by simp)).differentiableWithinAt
   have h5:∀ w ∈ Ω,‖fderivWithin ℝ (Z3 α f) Ω w‖ ≤ L:=by
    intro w hw;rw [fderivWithin_of_isOpen hΩ_open hw];exact ho w hw
   simpa [rNE,dist_eq_norm] using hΩ_conv.norm_image_sub_le_of_norm_fderivWithin_le ha h5 hy hx
  have hne:(𝓝[Ω] (0:Pt d)).NeBot:=mem_closure_iff_nhdsWithin_neBot.mp h0
  have h4:Cauchy (Filter.map (Z3 α f) (𝓝[Ω] 0)):=by
   rw [Metric.cauchy_iff]
   refine ⟨hne.map _,fun ε hε => ?_⟩
   set δ : ℝ := ε / (2*(L+1)) with hδ_def
   have hδ_pos:0 < δ := by positivity
   refine ⟨Z3 α f '' (Ω ∩ Metric.ball 0 δ),?_,?_⟩
   · exact Filter.image_mem_map (inter_mem_nhdsWithin Ω (Metric.ball_mem_nhds 0 hδ_pos))
   · rintro _ ⟨x,⟨hxΩ,hxB⟩,rfl⟩ _ ⟨y,⟨hyΩ,hyB⟩,rfl⟩
     rw [Real.dist_eq]
     have hxy:‖x - y‖ < 2 * δ := by
      have hx1:‖x‖ < δ := by simpa [mMB] using hxB
      have hy1:‖y‖ < δ := by simpa [mMB] using hyB
      calc
       ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
       _ < δ + δ := add_lt_add hx1 hy1
       _=2 * δ := by ring
     calc
      |Z3 α f x - Z3 α f y| ≤ L*‖x - y‖ := gg x hxΩ y hyΩ
      _ ≤ L*(2 * δ):=by gcongr
      _ < (L+1)*(2 * δ):=by nlinarith
      _ = ε := by rw [hδ_def];field_simp
  obtain ⟨cα,hcα⟩:=CompleteSpace.complete h4
  refine ⟨cα,hcα,?_⟩
  have hp:∀ᶠ z in 𝓝[Ω] 0,
   |Z3 α f z| ≤ K*M^(Z2 α)*((Z2 α).factorial:ℝ):=by
   filter_upwards [self_mem_nhdsWithin] with z hz using hcauchy z hz α
  exact le_of_tendsto (Filter.Tendsto.abs hcα) hp
 choose c hc_tend hc_bd using gf
 let p:FormalMultilinearSeries ℝ (Pt d) ℝ:=fun k=>Va c k
 set ρ : ℝ:=1 / (2*(d:ℝ)*M) with hρ_def
 have hd_pos:(0:ℝ) < d:=Nat.cast_pos.mpr hd
 have hρ_pos:0 < ρ := by positivity
 have g4:ENNReal.ofReal (2 * ρ) ≤ p.radius:=by
  apply FormalMultilinearSeries.le_radius_of_bound p K
  intro k
  have h2ρ : (ENNReal.ofReal (2 * ρ)).toReal=1 / ((d:ℝ)*M):=by
   rw [ENNReal.toReal_ofReal (by positivity),hρ_def];field_simp
  have hnorm:=U1 hK (lT zero_le_one hM) hc_bd k
  calc
   ‖p k‖ * (ENNReal.ofReal (2 * ρ)).toReal^k ≤ (K*((d:ℝ)*M)^k)*(1 / ((d:ℝ)*M))^k:=by gcongr;rw [h2ρ]
   _=K:=by
    rw [mul_assoc,← mul_pow,mul_one_div_cancel (by positivity),one_pow,mul_one]
 let W:Pt d->ℝ:=fun z=>p.sum z
 have hl:HasFPowerSeriesOnBall W p 0 (ENNReal.ofReal ρ) :=
  { r_le:=lT (ENNReal.ofReal_le_ofReal (by linarith)) g4
    r_pos:=ENNReal.ofReal_pos.mpr hρ_pos
    hasSum:=fun {y} hy=>by
     have hy' : y∈Metric.eball 0 p.radius :=
      Metric.eball_subset_eball (lT (ENNReal.ofReal_le_ofReal (by linarith)) g4) hy
     simpa [W] using p.hasSum hy' }
 have hm:AnalyticOnNhd ℝ W (Metric.ball 0 ρ):=by
  intro z hz;rw [mMB] at hz
  have hze:z∈Metric.eball 0 (ENNReal.ofReal ρ):=by
   rw [Metric.mem_eball,edist_dist];exact (ENNReal.ofReal_lt_ofReal_iff hρ_pos).mpr hz
  exact hl.analyticAt_of_mem hze
 have hb:EqOn W f (Metric.ball 0 ρ ∩ Ω):=by
  intro z ⟨hzB,hzΩ⟩
  have hzn:‖z‖ < ρ := by simpa [mMB] using hzB
  have hq:HasSum (fun k=>p k (fun _=>z)) (W z):=by
   have hze:z∈Metric.eball 0 (ENNReal.ofReal ρ):=by
    rw [Metric.mem_eball,edist_dist,dist_zero_right];exact (ENNReal.ofReal_lt_ofReal_iff hρ_pos).mpr hzn
   simpa using hl.hasSum hze
  have gi:∀ N:ℕ,0 < N →
   |f z - ∑ k∈Finset.range N,p k (fun _=>z)| ≤ (N:ℝ)*K * ((d:ℝ)*M * ‖z‖)^N:=by
   intro N hN
   obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (ne_of_gt hN)
   let g:ℝ->ℝ:=fun t=>f (t•z)
   have hε_bound:∀ ε ∈ Set.Ioo (0:ℝ) 1,
    |f z - ∑ k∈Finset.range (m+1),((k.factorial:ℝ)⁻¹ * (∑ τ : Fin k->Fin d,Z3 (Y3 τ) f (ε • z)*∏ j:Fin k,z (τ j)))*(1 - ε)^k| ≤ ((m+1:ℕ):ℝ)*K * ((d:ℝ)*M * ‖z‖)^(m+1):=by
    intro ε hε
    have h3:Set.Icc ε 1 ⊆ {t:ℝ | t•z ∈ Ω}:=fun t ht =>
     hstar z hzΩ t ⟨lt_of_lt_of_le hε.1 ht.1,ht.2⟩
    have h8:IsOpen {t:ℝ | t•z ∈ Ω}:=hΩ_open.preimage (by fun_prop)
    have hn:CDO ℝ (⊤ : ℕ∞) g {t:ℝ | t•z ∈ Ω} :=
     hf_sm.comp (contDiff_id.smul contDiff_const).contDiffOn (fun _ ht=>ht)
    have hr:CDO ℝ (m+1) g (Set.Icc ε 1) :=
     (hn.mono h3).of_le (WithTop.coe_le_coe.mpr le_top)
    have he:∀ k:ℕ,∀ t∈Set.Icc ε 1,iteratedDerivWithin k g (Set.Icc ε 1) t=∑ τ : Fin k->Fin d,Z3 (Y3 τ) f (t•z)*∏ j:Fin k,z (τ j):=by
     intro k t ht;have g5:t•z ∈ Ω := h3 ht
     have gj:iteratedDerivWithin k g (Set.Icc ε 1) t=iteratedDeriv k g t:=by
      have hu:=uniqueDiffOn_Icc hε.2
      have g6:∀ j ≤ k,∀ s∈Set.Icc ε 1,iteratedDerivWithin j g (Set.Icc ε 1) s=iteratedDeriv j g s:=by
       intro j
       induction j with
       | zero=>intro _ s _;simp
       | succ j ihj =>
        intro hj s hs;rw [iteratedDerivWithin_succ,iteratedDeriv_succ];have hv:derivWithin (iteratedDerivWithin j g (Set.Icc ε 1)) (Set.Icc ε 1) s=derivWithin (iteratedDeriv j g) (Set.Icc ε 1) s :=
         derivWithin_congr (fun y hy=>ihj (nLS hj) y hy) (ihj (nLS hj) s hs)
        rw [hv];have hda:DAt ℝ (iteratedDeriv j g) s :=
         ((V8 h8 hn j).contDiffAt (h8.mem_nhds (h3 hs))).differentiableAt (by simp)
        exact hda.hasDerivAt.hasDerivWithinAt.derivWithin (hu s hs)
      exact g6 k le_rfl t ht
     rw [gj];have g7:=U2 hΩ_open hf_sm 0 z k t (by simpa using g5);simp only [zero_add] at g7
     rw [g7]
     refine fSC rfl fun τ _ => ?_
     rw [Ye hΩ_open τ hf_sm (t•z) g5]
    let C_bd:ℝ:=K*((d:ℝ)*M * ‖z‖)^(m+1)*((m+1).factorial:ℝ)
    have g8:∀ t∈Set.Icc ε 1,‖iteratedDerivWithin (m+1) g (Set.Icc ε 1) t‖ ≤ C_bd:=by
     intro t ht;rw [he (m+1) t ht,rNE]
     calc
      |∑ τ : F1 m->Fin d,Z3 (Y3 τ) f (t•z)*∏ j:F1 m,z (τ j)|
       ≤ ∑ τ : F1 m->Fin d,
        |Z3 (Y3 τ) f (t•z)| * ∏ j:F1 m,|z (τ j)| := by
        refine lT (fAS _ _) (fSLS fun τ _ => ?_)
        rw [abs_mul,Finset.abs_prod]
      _ ≤ ∑ _τ : F1 m->Fin d,(K*M^(m+1)*((m+1).factorial:ℝ))*‖z‖ ^ (m+1):=by
       refine fSLS fun τ _ => ?_
       apply mMM
       · simpa [Xl τ] using hcauchy (t•z) (h3 ht) (Y3 τ)
       · calc
          ∏ j:F1 m,|z (τ j)|
           ≤ ∏ _j:F1 m,‖z‖ :=
            Finset.prod_le_prod (fun _ _=>aN _) (fun j _=>PiLp.norm_apply_le z (τ j))
          _=‖z‖ ^ (m+1):=by simp
       · exact Finset.prod_nonneg fun _ _=>aN _
       · positivity
      _=C_bd:=by
       simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,C_bd,mul_pow]
       push_cast;ring
    have g0:=taylor_mean_remainder_bound (lL hε.2) hr ⟨lL hε.2,le_rfl⟩ g8
    have g9:taylorWithinEval g m (Set.Icc ε 1) ε 1=∑ k∈Finset.range (m+1),((k.factorial:ℝ)⁻¹ * (∑ τ : Fin k->Fin d,Z3 (Y3 τ) f (ε • z)*∏ j:Fin k,z (τ j)))*(1 - ε)^k:=by
     rw [V9]
     refine fSC rfl fun k _ => ?_
     rw [he k ε ⟨le_rfl,lL hε.2⟩]
    rw [g9,rNE] at g0
    have hg1:g 1=f z:=by simp [g]
    rw [hg1] at g0
    have h1e_le:(1 - ε)^(m+1) ≤ 1:=by
     have h0:0 ≤ 1 - ε := by linarith [hε.2]
     have h1:1 - ε ≤ 1:=by linarith [hε.1]
     exact pow_le_one₀ h0 h1
    have hfac_ne:(m.factorial:ℝ) ≠ 0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hg:C_bd / (m.factorial:ℝ)=((m+1:ℕ):ℝ)*K * ((d:ℝ)*M * ‖z‖)^(m+1):=by
     simp only [C_bd,Nat.factorial_succ,Nat.cast_mul]
     field_simp
    calc
     |f z - ∑ k∈Finset.range (m+1),((k.factorial:ℝ)⁻¹ * (∑ τ : Fin k->Fin d,Z3 (Y3 τ) f (ε • z)*∏ j:Fin k,z (τ j)))*(1 - ε)^k|
      ≤ C_bd*(1 - ε)^(m+1) / (m.factorial:ℝ):=g0
     _ ≤ C_bd*1 / (m.factorial:ℝ):=by gcongr
     _=((m+1:ℕ):ℝ)*K * ((d:ℝ)*M * ‖z‖)^(m+1):=by
      rw [mul_one];exact hg
   have g1:Tendsto (fun ε : ℝ => ε • z) (𝓝[>] (0:ℝ)) (𝓝[Ω] (0:Pt d)):=by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · have h0:Tendsto (fun ε : ℝ => ε • z) (𝓝 (0:ℝ)) (𝓝 ((0:ℝ)•z)) :=
       (continuous_id.smul cC).continuousAt
      simpa using h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ε hε
      exact hstar z hzΩ ε ⟨hε.1,lL hε.2⟩
   have h9:Tendsto (fun ε : ℝ =>
    |f z - ∑ k∈Finset.range (m+1),((k.factorial:ℝ)⁻¹ * (∑ τ : Fin k->Fin d,Z3 (Y3 τ) f (ε • z)*∏ j:Fin k,z (τ j)))*(1 - ε)^k|)
    (𝓝[>] (0:ℝ))
    (𝓝 |f z - ∑ k∈Finset.range (m+1),p k (fun _=>z)|):=by
    apply Tendsto.abs
    apply tendsto_const_nhds.sub
    have ga:∀ k∈Finset.range (m+1),Tendsto (fun ε : ℝ =>
     ((k.factorial:ℝ)⁻¹ * (∑ τ : Fin k->Fin d,Z3 (Y3 τ) f (ε • z)*∏ j:Fin k,z (τ j)))*(1 - ε)^k)
     (𝓝[>] (0:ℝ)) (𝓝 (p k (fun _=>z))):=by
     intro k _
     have hpk:p k (fun _=>z)=((k.factorial:ℝ)⁻¹ * (∑ τ : Fin k->Fin d,c (Y3 τ)*∏ j:Fin k,z (τ j)))*(1 - (0:ℝ))^k:=by
      simp [p,Va,MultilinearMap.coe_mkContinuous]
     rw [hpk]
     apply Tendsto.mul
     · apply tendsto_const_nhds.mul
       apply tendsto_finset_sum
       intro τ _;exact ((hc_tend (Y3 τ)).comp g1).mul_const _
     · have h1e:Tendsto (fun ε : ℝ=>(1 - ε)^k) (𝓝 (0:ℝ)) (𝓝 ((1 - (0:ℝ))^k)) :=
        ((continuous_const.sub continuous_id).pow k).continuousAt
       exact h1e.mono_left nhdsWithin_le_nhds
    exact tendsto_finset_sum _ ga
   apply le_of_tendsto h9
   filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ε hε
   exact hε_bound ε hε
  have gb:(d:ℝ)*M * ‖z‖ < 1 / 2:=by
   have h1:(d:ℝ)*M * ‖z‖ < (d:ℝ)*M * ρ := by gcongr
   have h2:(d:ℝ)*M * ρ = 1 / 2:=by rw [hρ_def];field_simp
   linarith
  have gc:0 ≤ (d:ℝ)*M * ‖z‖ := by positivity
  have gd:Tendsto (fun N:ℕ=>(N:ℝ)*K * ((d:ℝ)*M * ‖z‖)^N) atTop (𝓝 0):=by
   have h1:Tendsto (fun N:ℕ=>(N:ℝ)*((1 / 2:ℝ)^N)) atTop (𝓝 0):=by
    simpa using tendsto_self_mul_const_pow_of_abs_lt_one (show |(1 / 2:ℝ)| < 1 by norm_num)
   have h2:Tendsto (fun N:ℕ=>K*((N:ℝ)*(1 / 2:ℝ)^N)) atTop (𝓝 0):=by
    simpa using h1.const_mul K
   refine squeeze_zero (fun N=>by positivity) (fun N => ?_) h2
   have hpow:((d:ℝ)*M * ‖z‖)^N ≤ (1 / 2:ℝ)^N :=
    pLL gc (lL gb) N
   calc
    (N:ℝ)*K * ((d:ℝ)*M * ‖z‖)^N=K*((N:ℝ)*((d:ℝ)*M * ‖z‖)^N):=by ring
    _ ≤ K*((N:ℝ)*(1 / 2:ℝ)^N):=by gcongr
  have hf:Tendsto (fun N:ℕ=>∑ k∈Finset.range N,p k (fun _=>z)) atTop (𝓝 (W z)) :=
   hq.tendsto_sum_nat
  have g2:Tendsto (fun N:ℕ=>|f z - ∑ k∈Finset.range N,p k (fun _=>z)|) atTop (𝓝 |f z - W z|):=(tendsto_const_nhds.sub hf).abs
  have gk:|f z - W z| ≤ 0:=by
   refine le_of_tendsto_of_tendsto g2 gd ?_
   filter_upwards [Filter.eventually_ge_atTop 1] with N hN
   exact gi N hN
  have heq:f z - W z=0:=abs_nonpos_iff.mp gk;linarith
 refine ⟨ρ,hρ_pos,W,hm,?_⟩
 intro z ⟨hzB,hzCl⟩
 have hh:z∈closure (Metric.ball 0 ρ ∩ Ω):=by
  rw [Metric.mem_closure_iff];intro ε hε;have h6:Metric.ball 0 ρ ∈ 𝓝 z:=Metric.isOpen_ball.mem_nhds hzB;have ge:Metric.ball 0 ρ ∩ Metric.ball z ε ∈ 𝓝 z :=
   Filter.inter_mem h6 (Metric.ball_mem_nhds z hε)
  obtain ⟨w,⟨hwB,hwε⟩,hwΩ⟩:=(mem_closure_iff_nhds.mp hzCl) _ ge
  exact ⟨w,⟨hwB,hwΩ⟩,by simpa [mMB,dist_comm] using hwε⟩
 have hi:ContinuousWithinAt W (Metric.ball 0 ρ ∩ Ω) z :=
  (hm z hzB).continuousAt.continuousWithinAt
 have h7:ContinuousWithinAt f (Metric.ball 0 ρ ∩ Ω) z :=
  (hf_cont z hzCl).mono (inter_subset_right.trans sC)
 have hne:(𝓝[Metric.ball 0 ρ ∩ Ω] z).NeBot:=mem_closure_iff_nhdsWithin_neBot.mp hh;have hk:Tendsto W (𝓝[Metric.ball 0 ρ ∩ Ω] z) (𝓝 (f z)) :=
  h7.congr' (by
   filter_upwards [self_mem_nhdsWithin] with w hw
   exact (hb hw).symm)
 exact tendsto_nhds_unique hi hk
end
end Mod1a

section Mod1b
open Filter MeasureTheory Set Topology BigOperators
open scoped ContDiff NNReal ENNReal InnerProductSpace Real
noncomputable section
def Ze {d:ℕ} (a b:Fin d->ℝ):Set (Pt d) :=
 {z | ∀ i:Fin d,z i∈Set.Ioo (a i) (b i)}
def Z5 {d:ℕ} (r:ℝ):Set (Pt d) :=
 Ze (fun _ => -r) (fun _=>r)
def Z1 {m:ℕ} (r:ℝ):Set (P1 m) :=
 Ze (fun _ => -r) (fun i=>if i=Fin.last m then 0 else r)
def Z6 {m:ℕ} (z' : Pt m) (t:ℝ):P1 m :=
 WithLp.toLp 2 (Fin.snoc (fun i:Fin m=>z' i) t)
@[simp] lemma W0 {m:ℕ} (z' : Pt m) (t:ℝ) (i:Fin m):Z6 z' t (Fin.castSucc i)=z' i:=by
 simp [Z6,Fin.snoc_castSucc]
@[simp] lemma Uk {m:ℕ} (z' : Pt m) (t:ℝ):Z6 z' t (Fin.last m)=t:=by
 simp [Z6,Fin.snoc_last]
def Za {m:ℕ} (i:F1 m) (t:ℝ) (y:Fin m->ℝ):P1 m :=
 WithLp.toLp 2 (Fin.insertNth i t y)
@[simp] lemma Yu {m:ℕ} (i:F1 m) (t:ℝ) (y:Fin m->ℝ):Za i t y i=t:=by
 simp [Za]
@[simp] lemma W7 {m:ℕ} (i:F1 m) (t:ℝ) (y:Fin m->ℝ) (j:Fin m):Za i t y (i.succAbove j)=y j:=by
 simp [Za]
lemma Xs {m:ℕ} (i:F1 m) (t s:ℝ) (y:Fin m->ℝ):Za i (t+s) y=Za i t y+s•Zc i:=by
 ext k
 refine Fin.succAboveCases i ?_ ?_ k
 · simp [Za,pAA,pSA]
 · intro j
   have hne:i.succAbove j ≠ i:=Fin.succAbove_ne i j;simp [Za,pAA,pSA,hne]
lemma Z7 {d:ℕ} (a b:Fin d->ℝ):IsOpen (Ze a b):=by
 have heq:Ze a b = ⋂ i:Fin d,(fun z:Pt d=>z i) ⁻¹' Set.Ioo (a i) (b i):=by
  ext z;simp [Ze]
 rw [heq]
 exact isOpen_iInter_of_finite fun i=>isOpen_Ioo.preimage (ePr i).continuous
lemma Wv {d:ℕ} (a b:Fin d->ℝ):Convex ℝ (Ze a b):=by
 intro x hx y hy s t hs ht hst i;have hxi:=hx i;have hyi:=hy i;simp only [pAA,pSA,sEM,Set.mem_Ioo] at hxi hyi ⊢
 rcases eq_or_lt_of_le hs with rfl | hs_pos
 · have ht1:t=1:=by linarith
   subst ht1;simpa using hyi
 · constructor
   · have h1:=mul_pos hs_pos (sub_pos.mpr hxi.1)
     have h2:=mN ht (sub_nonneg.mpr (lL hyi.1))
     have ha:(s+t)*a i=a i:=by rw [hst,one_mul]
     linarith
   · have h1:=mul_pos hs_pos (sub_pos.mpr hxi.2)
     have h2:=mN ht (sub_nonneg.mpr (lL hyi.2))
     have hb:(s+t)*b i=b i:=by rw [hst,one_mul]
     linarith
lemma Zb {d:ℕ} {a b:Fin d->ℝ} (hab:∀ i,a i < b i) :
 closure (Ze a b)={z:Pt d | ∀ i,z i∈Set.Icc (a i) (b i)}:=by
 let e:Pt d ≃ₜ (Fin d->ℝ):=(EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
 have h0:Ze a b=e ⁻¹' Set.univ.pi (fun i=>Set.Ioo (a i) (b i)):=by
  ext z;simp [Ze,e]
 rw [h0,← e.preimage_closure,closure_pi_set]
 ext z
 simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,true_implies,Set.mem_setOf_eq,e]
 refine forall_congr' fun i => ?_
 rw [closure_Ioo (ne_of_lt (hab i))];simp only [Set.mem_Icc]
 rfl
lemma Zj {d:ℕ} {a b:Fin d->ℝ} (hab:∀ i,a i < b i):IsCompact (closure (Ze a b)):=by
 rw [Zb hab];let e:Pt d ≃ₜ (Fin d->ℝ):=(EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
 have h0:{z:Pt d | ∀ i,z i∈Set.Icc (a i) (b i)}=e ⁻¹' Set.univ.pi (fun i=>Set.Icc (a i) (b i)):=by
  ext z;simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,true_implies,Set.mem_setOf_eq,e];rfl
 rw [h0]
 exact e.isCompact_preimage.mpr (isCompact_univ_pi fun i=>isCompact_Icc)
lemma Z4 {d:ℕ} (a b:Fin d->ℝ):MeasurableSet (Ze a b) :=
 (Z7 a b).measurableSet
lemma Yr {m:ℕ} (i:F1 m):MeasurePreserving (fun z:P1 m=>(z i,i.removeNth (WithLp.ofLp z))) (volume:Measure (P1 m)) ((volume:Measure ℝ).prod (volume:Measure (Fin m->ℝ))):=by
 have h1:=PiLp.volume_preserving_ofLp (F1 m)
 have h2:=MeasureTheory.volume_preserving_piFinSuccAbove (fun _:F1 m=>ℝ) i
 exact h2.comp h1
lemma Yt {m:ℕ} (i:F1 m) (a b:F1 m->ℝ)
 {F:P1 m->ℝ} (hF:IOn F (Ze a b)) :
 ∫ z in Ze a b,F z=∫ y in Set.univ.pi (fun j:Fin m=>Set.Ioo (a (i.succAbove j)) (b (i.succAbove j))),∫ t in Set.Ioo (a i) (b i),F (Za i t y):=by
 let φ : P1 m ≃ᵐ ℝ × (Fin m->ℝ) :=
  (MeasurableEquiv.toLp 2 (F1 m->ℝ)).symm.trans (MeasurableEquiv.piFinSuccAbove (fun _:F1 m=>ℝ) i)
 have hmp:MeasurePreserving φ volume (volume.prod volume) :=
  Yr i
 have hinv:∀ p:ℝ × (Fin m->ℝ),φ.symm p=Za i p.1 p.2:=fun _=>rfl
 let S_t:Set ℝ:=Set.Ioo (a i) (b i);let S_y:Set (Fin m->ℝ) :=
  Set.univ.pi fun j:Fin m=>Set.Ioo (a (i.succAbove j)) (b (i.succAbove j))
 have h3:Ze a b = φ ⁻¹' (S_t ×ˢ S_y):=by
  ext z
  simp only [Ze,Set.mem_setOf_eq,Set.mem_preimage,Set.mem_prod,S_t,S_y,Set.mem_pi,Set.mem_univ,true_implies]
  constructor
  · intro hz
    exact ⟨hz i,fun j=>by simpa [φ,Fin.removeNth_apply] using hz (i.succAbove j)⟩
  · rintro ⟨ht,hy⟩ k
    refine Fin.succAboveCases i ?_ ?_ k
    · exact ht
    · intro j;simpa [φ,Fin.removeNth_apply] using hy j
 have hEq:∫ z in Ze a b,F z=∫ p in S_t ×ˢ S_y,F (Za i p.1 p.2):=by
  rw [h3]
  have h1:=hmp.setIntegral_preimage_emb φ.measurableEmbedding (fun p=>F (φ.symm p)) (S_t ×ˢ S_y)
  have h0:(fun x=>F (φ.symm (φ x)))=F:=funext fun x=>by simp
  rw [h0] at h1;exact h1
 rw [hEq]
 have h2:Integrable (fun p:ℝ × (Fin m->ℝ)=>F (Za i p.1 p.2)) ((volume.restrict S_t).prod (volume.restrict S_y)):=by
  rw [Measure.prod_restrict]
  have h4:=(hmp.integrableOn_comp_preimage φ.measurableEmbedding (f:=fun p=>F (φ.symm p)) (s:=S_t ×ˢ S_y)).mp
  apply h4
  have h0:(fun p=>F (φ.symm p)) ∘ φ = F:=funext fun x=>by simp
  rw [h0,← h3];exact hF
 rw [Measure.volume_eq_prod,← Measure.prod_restrict,MeasureTheory.integral_prod_symm _ h2]
lemma Ul {a b:ℝ} (hab:a ≤ b) {f g:ℝ->ℝ} (hf:COn f (Set.Icc a b)) (hg:COn g (Set.Icc a b))
 {f' g' : ℝ->ℝ}
 (hf' : COn f' (Set.Icc a b)) (hg' : COn g' (Set.Icc a b))
 (hdf:∀ t∈Set.Ioo a b,HDA f (f' t) t)
 (hdg:∀ t∈Set.Ioo a b,HDA g (g' t) t) :
 ∫ t in Set.Ioo a b,f' t*g t=(f b*g b - f a*g a) - ∫ t in Set.Ioo a b,f t*g' t:=by
 have h1:COn (fun t=>f t*g t) (Set.Icc a b):=hf.mul hg
 have h0:COn (fun t=>f' t*g t+f t*g' t) (Set.uIcc a b):=by
  rw [Set.uIcc_of_le hab];exact (hf'.mul hg).add (hf.mul hg')
 have h2:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab h1 (fun t ht=>(hdf t ht).mul (hdg t ht)) h0.intervalIntegrable
 rw [intervalIntegral.integral_of_le hab,MeasureTheory.integral_Ioc_eq_integral_Ioo] at h2
 have h3:IOn (fun t=>f' t*g t) (Set.Ioo a b) :=
  ((hf'.mul hg).integrableOn_Icc).mono_set ioS
 have h4:IOn (fun t=>f t*g' t) (Set.Ioo a b) :=
  ((hf.mul hg').integrableOn_Icc).mono_set ioS
 rw [iAd h3 h4] at h2;linarith
lemma V0 {m:ℕ} (i:F1 m) {a b:F1 m->ℝ} (hab:∀ k,a k < b k)
 {f g f' g' : P1 m->ℝ}
 (hf_cont:COn f (closure (Ze a b)))
 (hg_cont:COn g (closure (Ze a b)))
 (hf'_cont:COn f' (closure (Ze a b)))
 (hg'_cont:COn g' (closure (Ze a b)))
 (hdf:∀ z∈Ze a b,HDA (fun t=>f (z+(t - z i)•Zc i)) (f' z) (z i))
 (hdg:∀ z∈Ze a b,HDA (fun t=>g (z+(t - z i)•Zc i)) (g' z) (z i)) :
 ∫ z in Ze a b,f' z*g z=(∫ y in Set.univ.pi (fun j:Fin m=>Set.Ioo (a (i.succAbove j)) (b (i.succAbove j))),(f (Za i (b i) y)*g (Za i (b i) y) - f (Za i (a i) y)*g (Za i (a i) y))) - ∫ z in Ze a b,f z*g' z:=by
 have hK:IsCompact (closure (Ze a b)):=Zj hab
 have hd:IOn (fun z=>f' z*g z) (Ze a b) :=
  ((hf'_cont.mul hg_cont).integrableOn_compact hK).mono_set sC
 have h8:IOn (fun z=>f z*g' z) (Ze a b) :=
  ((hf_cont.mul hg'_cont).integrableOn_compact hK).mono_set sC
 rw [Yt i a b hd,Yt i a b h8];let Sy:Set (Fin m->ℝ) :=
  Set.univ.pi fun j:Fin m=>Set.Ioo (a (i.succAbove j)) (b (i.succAbove j))
 have hpt:∀ y∈Sy,(∫ t in Set.Ioo (a i) (b i),f' (Za i t y)*g (Za i t y))=(f (Za i (b i) y)*g (Za i (b i) y) - f (Za i (a i) y)*g (Za i (a i) y)) - (∫ t in Set.Ioo (a i) (b i),f (Za i t y)*g' (Za i t y)):=by
  intro y hy
  have h0:Continuous (fun t:ℝ=>Za i t y):=by
   have hf:(fun t:ℝ=>Za i t y)=fun t=>Za i 0 y+t•Zc i:=by
    ext t k
    simpa [zero_add] using congrFun (congrArg WithLp.ofLp (Xs i 0 t y)) k
   rw [hf];exact continuous_const.add (continuous_id.smul cC)
  have h2:MapsTo (fun t:ℝ=>Za i t y) (Set.Icc (a i) (b i)) (closure (Ze a b)):=by
   intro t ht;rw [Zb hab];intro k
   refine Fin.succAboveCases i ?_ ?_ k
   · simpa using ht
   · intro j
     have:=hy j (Set.mem_univ j);simpa using ioS this
  have h3:MapsTo (fun t:ℝ=>Za i t y) (Set.Ioo (a i) (b i)) (Ze a b):=by
   intro t ht k
   refine Fin.succAboveCases i ?_ ?_ k
   · simpa using ht
   · intro j;simpa using hy j (Set.mem_univ j)
  apply Ul (lL (hab i)) (hf_cont.comp h0.continuousOn h2) (hg_cont.comp h0.continuousOn h2) (hf'_cont.comp h0.continuousOn h2) (hg'_cont.comp h0.continuousOn h2)
  · intro t ht
    have h1:=hdf (Za i t y) (h3 ht);simp only [Yu] at h1
    have ha:(fun s:ℝ=>f (Za i t y+(s - t)•Zc i))=(fun s:ℝ=>f (Za i s y)):=by
     ext s;rw [← Xs];ring_nf
    rwa [ha] at h1
  · intro t ht
    have h1:=hdg (Za i t y) (h3 ht);simp only [Yu] at h1
    have ha:(fun s:ℝ=>g (Za i t y+(s - t)•Zc i))=(fun s:ℝ=>g (Za i s y)):=by
     ext s;rw [← Xs];ring_nf
    rwa [ha] at h1
 have h4:MeasurableSet Sy :=
  MeasurableSet.univ_pi fun _=>measurableSet_Ioo
 rw [sIC h4 hpt]
 have h5:IOn (fun y:Fin m->ℝ =>
  f (Za i (b i) y)*g (Za i (b i) y) - f (Za i (a i) y)*g (Za i (a i) y)) Sy:=by
  let Ky:Set (Fin m->ℝ) :=
   Set.univ.pi fun j:Fin m=>Set.Icc (a (i.succAbove j)) (b (i.succAbove j))
  have hKy:IsCompact Ky:=isCompact_univ_pi fun _=>isCompact_Icc
  have h9:∀ c∈Set.Icc (a i) (b i),COn (fun y:Fin m->ℝ=>f (Za i c y)*g (Za i c y)) Ky:=by
   intro c hc
   have hci:Continuous (fun y:Fin m->ℝ=>Za i c y):=by
    have he:(fun y:Fin m->ℝ=>Za i c y)=(EuclideanSpace.equiv (F1 m) ℝ).symm∘(fun y=>Fin.insertNth i c y):=rfl
    rw [he]
    refine (EuclideanSpace.equiv (F1 m) ℝ).symm.continuous.comp ?_
    rw [continuous_pi_iff];intro k
    refine Fin.succAboveCases i ?_ ?_ k
    · simpa using cC
    · intro j;simpa using continuous_apply j
   have hmp:MapsTo (fun y=>Za i c y) Ky (closure (Ze a b)):=by
    intro y hy;rw [Zb hab];intro k
    refine Fin.succAboveCases i ?_ ?_ k
    · simpa using hc
    · intro j;simpa using hy j (Set.mem_univ j)
   exact (hf_cont.mul hg_cont).comp hci.continuousOn hmp
  have hg:Sy ⊆ Ky:=fun y hy j _=>ioS (hy j (Set.mem_univ j))
  exact (((h9 (b i) ⟨lL (hab i),le_rfl⟩).sub (h9 (a i) ⟨le_rfl,lL (hab i)⟩)).integrableOn_compact hKy).mono_set hg
 have h6:IOn (fun y:Fin m->ℝ =>
  ∫ t in Set.Ioo (a i) (b i),f (Za i t y)*g' (Za i t y)) Sy:=by
  let φ : P1 m ≃ᵐ ℝ × (Fin m->ℝ) :=
   (MeasurableEquiv.toLp 2 (F1 m->ℝ)).symm.trans (MeasurableEquiv.piFinSuccAbove (fun _:F1 m=>ℝ) i)
  have hmp:MeasurePreserving φ volume (volume.prod volume):=Yr i
  have hh:Ze a b = φ ⁻¹' (Set.Ioo (a i) (b i) ×ˢ Sy):=by
   ext z
   simp only [Ze,Set.mem_setOf_eq,Set.mem_preimage,Set.mem_prod,Sy,Set.mem_pi,Set.mem_univ,true_implies]
   constructor
   · intro hz;exact ⟨hz i,fun j=>by simpa [φ,Fin.removeNth_apply] using hz (i.succAbove j)⟩
   · rintro ⟨ht,hy⟩ k
     refine Fin.succAboveCases i ?_ ?_ k
     · exact ht
     · intro j;simpa [φ,Fin.removeNth_apply] using hy j
  have hb:Integrable (fun p:ℝ × (Fin m->ℝ) =>
   f (Za i p.1 p.2)*g' (Za i p.1 p.2))
   ((volume.restrict (Set.Ioo (a i) (b i))).prod (volume.restrict Sy)):=by
   rw [Measure.prod_restrict]
   have h1:=(hmp.integrableOn_comp_preimage φ.measurableEmbedding (f:=fun p=>f (φ.symm p)*g' (φ.symm p)) (s:=Set.Ioo (a i) (b i) ×ˢ Sy)).mp
   apply h1
   have h7:(fun p=>f (φ.symm p)*g' (φ.symm p)) ∘ φ = fun z=>f z*g' z :=
    funext fun z=>by simp
   rw [h7,← hh];exact h8
  exact hb.integral_prod_right
 exact MeasureTheory.integral_sub h5 h6
lemma Xy {m:ℕ} {r:ℝ} (hr:0 < r)
 {w w' : P1 m->ℝ}
 (hw_cont:COn w (closure (Z1 r)))
 (hw'_cont:COn w' (closure (Z1 r)))
 (hdw:∀ z∈Z1 r,HDA (fun t=>w (z+(t - z (Fin.last m))•Zc (Fin.last m))) (w' z) (z (Fin.last m)))
 (hbot:∀ z' ∈ Z5 r,w (Z6 z' (-r))=0) :
 ∫ z' in Z5 r,w (Z6 z' 0)=∫ z in Z1 r,w' z:=by
 have hab:∀ k:F1 m,-r < (if k=Fin.last m then 0 else r):=by
  intro k;split_ifs <;> linarith
 have h4:=V0 (Fin.last m) hab hw_cont (cOC (c:=(1:ℝ))) hw'_cont (cOC (c:=(0:ℝ))) hdw (fun z _=>hasDerivAt_const (z (Fin.last m)) (1:ℝ))
 simp only [mul_one,mZ,integral_zero,sub_zero] at h4
 unfold Z1;rw [h4]
 have h2:∀ j:Fin m,(Fin.last m).succAbove j ≠ Fin.last m:=fun j =>
  Fin.succAbove_ne _ j
 have hS:Set.univ.pi (fun j:Fin m =>
  Set.Ioo (-r) (if (Fin.last m).succAbove j=Fin.last m then 0 else r)) =
  Set.univ.pi (fun _:Fin m=>Set.Ioo (-r) r):=by
  ext y;simp [h2]
 rw [hS];let e:(Fin m->ℝ) ≃ᵐ Pt m:=MeasurableEquiv.toLp 2 (Fin m->ℝ);have hmp:MeasurePreserving e volume volume:=PiLp.volume_preserving_toLp (Fin m)
 have h1:e ⁻¹' Z5 r=Set.univ.pi (fun _:Fin m=>Set.Ioo (-r) r):=by
  ext y;simp [Z5,Ze,e]
 rw [← h1]
 have htr:=hmp.setIntegral_preimage_emb e.measurableEmbedding (fun z' : Pt m=>w (Z6 z' 0)) (Z5 r)
 rw [← htr]
 refine sIC ((Z4 _ _).preimage e.measurable) fun y hy => ?_
 have h0:∀ t:ℝ,Za (Fin.last m) t y=Z6 (e y) t:=by
  intro t;ext k
  refine Fin.lastCases ?_ ?_ k
  · simp [Z6,Za,e]
  · intro j
    have h3:(Fin.last m).succAbove j=Fin.castSucc j:=congrFun Fin.succAbove_last j;rw [← h3,W7,h3,W0];rfl
 simp only [ite_true]
 rw [h0 0,h0 (-r),hbot (e y) hy,sub_zero]
lemma Vt {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {ι : Type*} (s:Finset ι) {f : ι -> E->ℝ}
 (hf:∀ j∈s,ContDiff ℝ (⊤ : ℕ∞) (f j)) :
 ContDiff ℝ (⊤ : ℕ∞) (fun z=>∏ j∈s,f j z):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using contDiff_const (c:=(1:ℝ))
 | insert a s ha ih =>
  have h0:(fun z=>∏ j∈insert a s,f j z)=fun z=>f a z*∏ j∈s,f j z:=by
   ext z;exact Finset.prod_insert ha
  rw [h0]
  exact (hf a (Finset.mem_insert_self a s)).mul (ih fun j hj=>hf j (Finset.mem_insert_of_mem hj))
lemma U4:∃ C:ℝ,0 < C∧∀ (r δ : ℝ),0 < r->0 < δ → ∃ χ : ℝ->ℝ,ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ t,0 ≤ χ t ∧ χ t ≤ 1)∧(∀ t,|t| ≤ r -> χ t=1)∧(∀ t,r + δ / 2 ≤ |t| -> χ t=0)∧(∀ t,|deriv χ t| ≤ C / δ):=by
 let B0:ContDiffBump (0:ℝ):=⟨1,2,by norm_num,by norm_num⟩
 have h8:ContDiff ℝ (⊤ : ℕ∞) (B0:ℝ->ℝ):=B0.contDiff;have hh:IsCompact (Metric.closedBall (0:ℝ) 2):=isCompact_closedBall 0 2
 obtain ⟨M,hM⟩:=hh.exists_bound_of_continuousOn (h8.continuous_deriv (by simp)).continuousOn
 set C:ℝ:=4*max M 1 with hC_def
 refine ⟨C,by positivity,fun r δ hr hδ => ?_⟩
 let step:ℝ->ℝ:=fun x=>if x ≤ 0 then 1 else B0 (1+x)
 have h7:∀ x:ℝ,(-1:ℝ) < x->step =ᶠ[𝓝 x] fun y=>B0 (1+y):=by
  intro x hx
  filter_upwards [Ioi_mem_nhds hx] with y hy
  have hy1:(-1:ℝ) < y:=hy
  by_cases hy0:y ≤ 0
  · simp only [step,if_pos hy0]
    have he:1+y∈Metric.closedBall (0:ℝ) 1:=by
     rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_le]
     constructor <;> linarith
    exact (B0.one_of_mem_closedBall he).symm
  · simp [step,hy0]
 have h0:ContDiff ℝ (⊤ : ℕ∞) step:=by
  rw [contDiff_iff_contDiffAt];intro x
  by_cases hx:x < 0
  · exact (contDiffAt_const (c:=(1:ℝ))).congr_of_eventuallyEq (by
     filter_upwards [Iio_mem_nhds hx] with y hy
     have hy' : y < 0:=hy
     simp [step,lL hy'])
  · push_neg at hx
    exact (h8.contDiffAt.comp x (contDiffAt_const.add contDiffAt_id)).congr_of_eventuallyEq (h7 x (by linarith))
 have h4:∀ x,0 ≤ step x∧step x ≤ 1:=by
  intro x;by_cases hx:x ≤ 0
  · simp [step,hx]
  · simp only [step,if_neg hx];exact ⟨B0.nonneg,B0.le_one⟩
 have h9:∀ x,x ≤ 0->step x=1:=fun x hx=>by simp [step,hx]
 have hc:∀ x,1 ≤ x->step x=0:=by
  intro x hx
  have hj:¬ x ≤ 0:=by linarith
  simp only [step,if_neg hj]
  apply B0.zero_of_le_dist
  rw [Real.dist_eq,sub_zero,aON (by linarith)];linarith
 have h5:∀ x,|deriv step x| ≤ max M 1:=by
  intro x
  by_cases hx:x < 0
  · have hd0:deriv step x=0:=by
     have hev:step =ᶠ[𝓝 x] fun _=>(1:ℝ):=by
      filter_upwards [Iio_mem_nhds hx] with y hy
      have hy' : y < 0:=hy;simp [step,lL hy']
     rw [hev.deriv_eq,deriv_const]
    rw [hd0,abs_zero];positivity
  · push_neg at hx
    rw [(h7 x (by linarith)).deriv_eq]
    have hd:deriv (fun y=>B0 (1+y)) x=deriv (B0:ℝ->ℝ) (1+x):=by
     have h1:HDA (fun y:ℝ=>1+y) 1 x:=by
      simpa using (hasDerivAt_id x).const_add (1:ℝ)
     have h2:HDA (B0:ℝ->ℝ) (deriv (B0:ℝ->ℝ) (1+x)) (1+x) :=
      (h8.differentiable (by simp) (1+x)).hasDerivAt
     have h3:=h2.comp x h1;simpa [Function.comp_def] using h3.deriv
    rw [hd]
    by_cases hx1:x ≤ 1
    · have he:1+x∈Metric.closedBall (0:ℝ) 2:=by
       rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_le];constructor <;> linarith
      exact lT (by simpa [rNE] using hM (1+x) he) (lML _ _)
    · push_neg at hx1
      have hd0:deriv (B0:ℝ->ℝ) (1+x)=0:=by
       have hk:(B0:ℝ->ℝ) =ᶠ[𝓝 (1+x)] fun _=>0:=by
        filter_upwards [Ioi_mem_nhds (by linarith:(2:ℝ) < 1+x)] with y hy
        have hy2:(2:ℝ) < y:=hy
        apply B0.zero_of_le_dist
        rw [Real.dist_eq,sub_zero,aON (by linarith)];linarith
       rw [hk.deriv_eq,deriv_const]
      rw [hd0,abs_zero];positivity
 let χ : ℝ->ℝ:=fun t=>step ((t - r) / (δ / 2))*step ((-t - r) / (δ / 2))
 refine ⟨χ,?_,?_,?_,?_,?_⟩
 · have h1:ContDiff ℝ (⊤ : ℕ∞) (fun t:ℝ=>step ((t - r) / (δ / 2))) :=
    h0.comp ((contDiff_id.sub contDiff_const).div_const _)
   have h2:ContDiff ℝ (⊤ : ℕ∞) (fun t:ℝ=>step ((-t - r) / (δ / 2))) :=
    h0.comp ((contDiff_id.neg.sub contDiff_const).div_const _)
   exact h1.mul h2
 · intro t
   have ha:=h4 ((t - r) / (δ / 2));have hb:=h4 ((-t - r) / (δ / 2));exact ⟨mN ha.1 hb.1,mul_le_one₀ ha.2 hb.1 hb.2⟩
 · intro t ht
   rw [abs_le] at ht;have h1:(t - r) / (δ / 2) ≤ 0:=div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity);have h2:(-t - r) / (δ / 2) ≤ 0:=div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity);simp [χ,h9 _ h1,h9 _ h2]
 · intro t ht
   rcases le_or_gt 0 t with ht0 | ht0
   · rw [aON ht0] at ht
     have h1:1 ≤ (t - r) / (δ / 2):=by
      rw [le_div_iff₀ (by positivity)];linarith
     simp [χ,hc _ h1]
   · rw [abs_of_neg ht0] at ht
     have h2:1 ≤ (-t - r) / (δ / 2):=by
      rw [le_div_iff₀ (by positivity)];linarith
     simp [χ,hc _ h2]
 · intro t
   have ha1:HDA (fun s:ℝ=>(s - r) / (δ / 2)) ((δ / 2)⁻¹) t:=by
    simpa using ((hasDerivAt_id t).sub_const r).div_const (δ / 2)
   have hb1:HDA (fun s:ℝ=>(-s - r) / (δ / 2)) (-(δ / 2)⁻¹) t:=by
    have h:=(((hasDerivAt_id t).neg).sub_const r).div_const (δ / 2);simpa [neg_div] using h
   have hd1:HDA (fun s=>step ((s - r) / (δ / 2))) (deriv step ((t - r) / (δ / 2))*(δ / 2)⁻¹) t :=
    (h0.differentiable (by simp) _).hasDerivAt.comp t ha1
   have hd2:HDA (fun s=>step ((-s - r) / (δ / 2))) (deriv step ((-t - r) / (δ / 2))*(-(δ / 2)⁻¹)) t :=
    (h0.differentiable (by simp) _).hasDerivAt.comp t hb1
   have hf:deriv χ t=deriv step ((t - r) / (δ / 2))*(δ / 2)⁻¹ * step ((-t - r) / (δ / 2))+step ((t - r) / (δ / 2))*(deriv step ((-t - r) / (δ / 2)) * -(δ / 2)⁻¹) :=
    (hd1.mul hd2).deriv
   rw [hf];have hi:=h4 ((t - r) / (δ / 2));have hg:=h4 ((-t - r) / (δ / 2));have hda:=h5 ((t - r) / (δ / 2));have hdb:=h5 ((-t - r) / (δ / 2))
   have h6:0 < (δ / 2)⁻¹ := by positivity
   calc
    |deriv step ((t - r) / (δ / 2))*(δ / 2)⁻¹ * step ((-t - r) / (δ / 2))+step ((t - r) / (δ / 2))*(deriv step ((-t - r) / (δ / 2)) * -(δ / 2)⁻¹)|
     ≤ |deriv step ((t - r) / (δ / 2))*(δ / 2)⁻¹ * step ((-t - r) / (δ / 2))| +
      |step ((t - r) / (δ / 2))*(deriv step ((-t - r) / (δ / 2)) * -(δ / 2)⁻¹)| :=
      aAL _ _
    _=|deriv step ((t - r) / (δ / 2))| * (δ / 2)⁻¹ * step ((-t - r) / (δ / 2))+step ((t - r) / (δ / 2))*(|deriv step ((-t - r) / (δ / 2))| * (δ / 2)⁻¹):=by
     simp only [abs_mul,abs_neg,aOP h6,aON hi.1,aON hg.1]
    _ ≤ (max M 1)*(δ / 2)⁻¹ * 1+1*((max M 1)*(δ / 2)⁻¹):=by
     have hM1:0 ≤ max M 1:=lT zero_le_one (lMR _ _)
     have h1:|deriv step ((t - r) / (δ / 2))| * (δ / 2)⁻¹ * step ((-t - r) / (δ / 2)) ≤ max M 1*(δ / 2)⁻¹ * 1 :=
      mMM (mR hda h6.le) hg.2 hg.1 (by positivity)
     have h2:step ((t - r) / (δ / 2))*(|deriv step ((-t - r) / (δ / 2))| * (δ / 2)⁻¹) ≤ 1*(max M 1*(δ / 2)⁻¹) :=
      mMM hi.2 (mR hdb h6.le) (by positivity) zero_le_one
     linarith
    _=C / δ := by rw [hC_def];field_simp;ring
lemma V1 (d:ℕ):∃ C:ℝ,0 < C∧∀ (r δ : ℝ),0 < r->0 < δ → ∃ η : Pt d->ℝ,ContDiff ℝ (⊤ : ℕ∞) η ∧ (∀ z,0 ≤ η z ∧ η z ≤ 1)∧(∀ z,(∀ i,|z i| ≤ r) -> η z=1)∧(∀ z,(∃ i,r + δ / 2 ≤ |z i|) -> η z=0)∧(∀ z i,|Z0 i η z| ≤ C / δ):=by
 obtain ⟨C,hC,h1d⟩:=U4
 refine ⟨C,hC,fun r δ hr hδ => ?_⟩
 obtain ⟨χ,hχ_cd,hχ_01,hχ_1,hχ_0,hχ_d⟩:=h1d r δ hr hδ
 let η : Pt d->ℝ:=fun z=>∏ j:Fin d,χ (z j)
 have hη_cd:ContDiff ℝ (⊤ : ℕ∞) η :=
  Vt Finset.univ fun j _ =>
   hχ_cd.comp (ePr j:Pt d →L[ℝ] ℝ).contDiff
 refine ⟨η,hη_cd,?_,?_,?_,?_⟩
 · intro z
   refine ⟨Finset.prod_nonneg fun j _=>(hχ_01 (z j)).1,Finset.prod_le_one (fun j _=>(hχ_01 (z j)).1) (fun j _=>(hχ_01 (z j)).2)⟩
 · intro z hz
   exact Finset.prod_eq_one fun j _=>hχ_1 (z j) (hz j)
 · rintro z ⟨i,hi⟩
   exact Finset.prod_eq_zero (fMU i) (hχ_0 (z i) hi)
 · intro z i
   have h4:DAt ℝ η z:=hη_cd.differentiable (by simp) z;rw [Xe i h4]
   have h5:(fun t:ℝ => η (z+t•Zc i))=fun t:ℝ => χ (z i+t)*∏ j∈Finset.univ.erase i,χ (z j):=by
    ext t
    simp only [η]
    rw [← Finset.mul_prod_erase Finset.univ _ (fMU i)]
    congr 1
    · simp [pAA,pSA]
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hne:j ≠ i:=Finset.ne_of_mem_erase hj;simp [pAA,pSA,hne]
   rw [h5]
   have hd:HDA (fun t:ℝ => χ (z i+t)*∏ j∈Finset.univ.erase i,χ (z j)) (deriv χ (z i)*∏ j∈Finset.univ.erase i,χ (z j)) 0:=by
    have h1:HDA (fun t:ℝ=>z i+t) 1 0:=by
     simpa using (hasDerivAt_id (0:ℝ)).const_add (z i)
    have h2:HDA χ (deriv χ (z i)) (z i+0):=by
     simpa using (hχ_cd.differentiable (by simp) (z i)).hasDerivAt
    simpa using (h2.comp 0 h1).mul_const _
   rw [hd.deriv,abs_mul];have h0:0 ≤ ∏ j∈Finset.univ.erase i,χ (z j) :=
    Finset.prod_nonneg fun j _=>(hχ_01 (z j)).1
   have h3:∏ j∈Finset.univ.erase i,χ (z j) ≤ 1 :=
    Finset.prod_le_one (fun j _=>(hχ_01 (z j)).1) (fun j _=>(hχ_01 (z j)).2)
   rw [aON h0]
   calc
    |deriv χ (z i)| * ∏ j∈Finset.univ.erase i,χ (z j) ≤ (C / δ)*1:=mMM (hχ_d (z i)) h3 h0 (by positivity)
    _=C / δ := mul_one _
lemma Wk {a b:ℝ} (hab:a < b) {f:ℝ->ℝ} (hf:CDO ℝ 1 f (Set.Ioo a b)) (hint_f:IOn f (Set.Ioo a b)) (hint_df:IOn (deriv f) (Set.Ioo a b))
 {x:ℝ} (hx:x∈Set.Ioo a b) :
 |f x| ≤ (b - a)⁻¹ * (∫ t in Set.Ioo a b,|f t|)+∫ t in Set.Ioo a b,|deriv f t| := by
 have h9:∀ t∈Set.Ioo a b,HDA f (deriv f t) t:=fun t ht =>
  ((hf.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
 have h1:IOn (fun t=>|f t|) (Set.Ioo a b):=by
  simpa only [IntegrableOn,rNE] using hint_f.norm
 have h0:IOn (fun t=>|deriv f t|) (Set.Ioo a b):=by
  simpa only [IntegrableOn,rNE] using hint_df.norm
 have hpt:∀ t∈Set.Ioo a b,|f x| ≤ |f t| + ∫ s in Set.Ioo a b,|deriv f s| := by
  intro t ht
  have hsub:|f x - f t| ≤ ∫ s in Set.Ioo a b,|deriv f s| := by
   rcases le_or_gt t x with htx | hxt
   · have h2:Set.Icc t x ⊆ Set.Ioo a b:=fun s hs =>
      ⟨lt_of_lt_of_le ht.1 hs.1,lt_of_le_of_lt hs.2 hx.2⟩
     have hcd:=hf.mono h2
     have h3:COn (deriv f) (Set.uIcc t x):=by
      rw [Set.uIcc_of_le htx]
      exact ((hf.continuousOn_derivWithin (uniqueDiffOn_Ioo a b) (by simp)).mono h2).congr (fun s hs=>by rw [derivWithin_of_isOpen isOpen_Ioo (h2 hs)])
     have ha:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htx hcd.continuousOn (fun s hs=>h9 s (h2 (ioS hs))) h3.intervalIntegrable
     rw [← ha,intervalIntegral.integral_of_le htx,MeasureTheory.integral_Ioc_eq_integral_Ioo]
     calc
      |∫ s in Set.Ioo t x,deriv f s|
       ≤ ∫ s in Set.Ioo t x,|deriv f s| := by
        simpa only [rNE] using MeasureTheory.norm_integral_le_integral_norm (fun s=>deriv f s)
      _ ≤ ∫ s in Set.Ioo a b,|deriv f s| :=
       sMS h0 (ae_of_all _ fun _=>aN _) (Eventually.of_forall fun s hs=>⟨lt_of_lt_of_le ht.1 (lL hs.1),lt_of_lt_of_le hs.2 (lL hx.2)⟩)
   · have h2:Set.Icc x t ⊆ Set.Ioo a b:=fun s hs =>
      ⟨lt_of_lt_of_le hx.1 hs.1,lt_of_le_of_lt hs.2 ht.2⟩
     have hcd:=hf.mono h2
     have h3:COn (deriv f) (Set.uIcc x t):=by
      rw [Set.uIcc_of_le (lL hxt)]
      exact ((hf.continuousOn_derivWithin (uniqueDiffOn_Ioo a b) (by simp)).mono h2).congr (fun s hs=>by rw [derivWithin_of_isOpen isOpen_Ioo (h2 hs)])
     have ha:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (lL hxt) hcd.continuousOn (fun s hs=>h9 s (h2 (ioS hs))) h3.intervalIntegrable
     rw [abs_sub_comm,← ha,intervalIntegral.integral_of_le (lL hxt),MeasureTheory.integral_Ioc_eq_integral_Ioo]
     calc
      |∫ s in Set.Ioo x t,deriv f s|
       ≤ ∫ s in Set.Ioo x t,|deriv f s| := by
        simpa only [rNE] using MeasureTheory.norm_integral_le_integral_norm (fun s=>deriv f s)
      _ ≤ ∫ s in Set.Ioo a b,|deriv f s| :=
       sMS h0 (ae_of_all _ fun _=>aN _) (Eventually.of_forall fun s hs=>⟨lt_of_lt_of_le hx.1 (lL hs.1),lt_of_lt_of_le hs.2 (lL ht.2)⟩)
  calc
   |f x| = |f t+(f x - f t)| := by ring_nf
   _ ≤ |f t| + |f x - f t| := aAL _ _
   _ ≤ |f t| + ∫ s in Set.Ioo a b,|deriv f s| := by linarith
 have h5:IOn (fun _:ℝ=>|f x|) (Set.Ioo a b) :=
  integrableOn_const (hs:=measure_Ioo_lt_top.ne)
 have h6:IOn (fun _:ℝ=>∫ s in Set.Ioo a b,|deriv f s|) (Set.Ioo a b) :=
  integrableOn_const (hs:=measure_Ioo_lt_top.ne)
 have h7:IOn (fun t:ℝ=>|f t| + ∫ s in Set.Ioo a b,|deriv f s|) (Set.Ioo a b):=h1.add h6
 have h4:=sMO h5 h7 measurableSet_Ioo hpt;rw [MeasureTheory.setIntegral_const,iAd h1 h6,MeasureTheory.setIntegral_const] at h4
 have hb:(volume.real (Set.Ioo a b))=b - a:=by
  simp [Measure.real,Real.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.mpr (lL hab))]
 simp only [sEM,hb] at h4
 have h8:0 < b - a:=sub_pos.mpr hab
 have hc:|f x| ≤ ((∫ t in Set.Ioo a b,|f t|)+(b - a)*∫ s in Set.Ioo a b,|deriv f s|) / (b - a):=(le_div_iff₀' h8).mpr h4
 calc
  |f x| ≤ ((∫ t in Set.Ioo a b,|f t|)+(b - a)*∫ s in Set.Ioo a b,|deriv f s|) / (b - a) :=
   hc
  _=(b - a)⁻¹ * (∫ t in Set.Ioo a b,|f t|)+∫ s in Set.Ioo a b,|deriv f s| := by
   field_simp
def Zk {d:ℕ} (S:Finset (Fin d)):Fin d->ℕ :=
 fun i=>if i∈S then 1 else 0
lemma Yz :
 ∀ {d:ℕ} {a b:Fin d->ℝ} {δ₀ : ℝ},0 < δ₀ -> (∀ i,δ₀ ≤ b i - a i) →
  ∀ {U:Set (Pt d)} (hU:IsOpen U),closure (Ze a b) ⊆ U →
  ∀ {w:Pt d->ℝ},CDO ℝ (⊤ : ℕ∞) w U →
  ∀ z∈Ze a b,
   |w z| ≤ (max 1 δ₀⁻¹)^d*∑ S:Finset (Fin d),∫ x in Ze a b,|Z3 (Zk S) w x|
 | 0,a,b,_,_,_,_,_,_,w,_,z,_=>by
  have h0:Finset.univ=({∅}:Finset (Finset (Fin 0))):=by
   ext S;simp only [fMU,Finset.mem_singleton,true_iff]
   exact Subsingleton.elim S ∅
  have gn:Ze a b=Set.univ:=by
   ext x;simp only [Ze,Set.mem_setOf_eq,Set.mem_univ,iff_true];intro i;exact Fin.elim0 i
  have go:∀ x:Pt 0,x=z:=fun x=>Subsingleton.elim x z
  simp only [pow_zero,one_mul,h0,Finset.sum_singleton,gn,Measure.restrict_univ]
  have gc:Zk (∅ : Finset (Fin 0))=0:=by ext i;exact Fin.elim0 i
  rw [gc,Ya]
  have g5:(fun x:Pt 0=>|w x|)=fun _=>|w z| := funext fun x=>by rw [go x]
  rw [g5,MeasureTheory.integral_const]
  have gd:volume.real (Set.univ:Set (Pt 0))=1:=by
   have hmp:=PiLp.volume_preserving_ofLp (Fin 0)
   have h1:(volume:Measure (Pt 0)) Set.univ=(volume:Measure (Fin 0->ℝ)) Set.univ:=by
    have:=hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet;simpa using this
   have h2:(volume:Measure (Fin 0->ℝ)) Set.univ=1:=by
    have ge:(Set.univ:Set (Fin 0->ℝ))=Set.univ.pi (fun _=>Set.univ):=by
     ext x;simp
    change Measure.pi (fun _:Fin 0=>(volume:Measure ℝ)) Set.univ=1
    rw [ge,Measure.pi_pi]
    simp
   simp [Measure.real,h1,h2]
  simp [gd]
 | m+1,a,b,δ₀,hδ₀,hlen,U,hU,hclU,w,hw_sm,z,hz=>by
  let i0:F1 m:=0
  let a' : Fin m->ℝ:=fun j=>a (i0.succAbove j)
  let b' : Fin m->ℝ:=fun j=>b (i0.succAbove j)
  have hab:∀ k,a k < b k:=fun k=>by linarith [hlen k]
  have gp:∀ j,a' j < b' j:=fun j=>hab (i0.succAbove j)
  have gf:∀ j:Fin m,δ₀ ≤ b' j - a' j:=fun j=>hlen (i0.succAbove j)
  let z' : Pt m:=WithLp.toLp 2 (i0.removeNth (WithLp.ofLp z))
  have hz' : z' ∈ Ze a' b' := fun j=>by
   simpa [z',a',b',Fin.removeNth_apply] using hz (i0.succAbove j)
  let h3:ℝ->P1 m:=fun t=>Za i0 t (WithLp.ofLp z')
  have hn:h3 (z i0)=z:=by
   ext k
   refine Fin.succAboveCases i0 ?_ ?_ k
   · simp [h3]
   · intro j;simp [h3,z',Fin.removeNth_apply]
  have h8:h3=fun t=>Za i0 0 (WithLp.ofLp z')+t•Zc i0:=by
   ext t k
   simpa [h3,zero_add] using
    congrFun (congrArg WithLp.ofLp (Xs i0 0 t (WithLp.ofLp z'))) k
  have h6:ContDiff ℝ (⊤ : ℕ∞) h3:=by
   rw [h8];exact contDiff_const.add (contDiff_id.smul contDiff_const)
  have h5:MapsTo h3 (Set.Icc (a i0) (b i0)) U:=by
   intro t ht
   apply hclU
   rw [Zb hab];intro k
   refine Fin.succAboveCases i0 ?_ ?_ k
   · simpa [h3] using ht
   · intro j;simpa [h3] using ioS (hz' j)
  have hj:MapsTo h3 (Set.Ioo (a i0) (b i0)) U :=
   h5.mono_left ioS
  have hf1:CDO ℝ 1 (w∘h3) (Set.Ioo (a i0) (b i0)) :=
   (hw_sm.comp h6.contDiffOn hj).of_le (WithTop.coe_le_coe.mpr le_top)
  have h7:∀ t∈Set.Icc (a i0) (b i0),HDA (w∘h3) (Z0 i0 w (h3 t)) t:=by
   intro t ht;have hdw:DAt ℝ w (h3 t) :=
    (hw_sm.contDiffAt (hU.mem_nhds (h5 ht))).differentiableAt (by simp)
   have hsl:HDA h3 (Zc i0) t:=by
    rw [h8];simpa using ((hasDerivAt_id t).smul_const (Zc i0)).const_add (Za i0 0 (WithLp.ofLp z'))
   simpa [Z0] using hdw.hasFDerivAt.comp_hasDerivAt t hsl
  have hs:IOn (w∘h3) (Set.Ioo (a i0) (b i0)) :=
   ((hw_sm.continuousOn.comp h6.continuous.continuousOn h5).integrableOn_Icc).mono_set ioS
  have g2:IOn (deriv (w∘h3)) (Set.Ioo (a i0) (b i0)):=by
   have g6:=Zd i0 hU hw_sm
   have hv:COn (fun t=>Z0 i0 w (h3 t)) (Set.Icc (a i0) (b i0)) :=
    g6.continuousOn.comp h6.continuous.continuousOn h5
   exact ((hv.integrableOn_Icc).mono_set ioS).congr_fun (fun t ht=>((h7 t (ioS ht)).deriv).symm) measurableSet_Ioo
  have h1d:=Wk (hab i0) hf1 hs g2 (hz i0);rw [Function.comp_apply,hn] at h1d
  have ho:|w z| ≤ max 1 δ₀⁻¹ * ((∫ t in Set.Ioo (a i0) (b i0),|w (h3 t)|)+(∫ t in Set.Ioo (a i0) (b i0),|Z0 i0 w (h3 t)|)):=by
   have gq:(b i0 - a i0)⁻¹ ≤ max 1 δ₀⁻¹ :=
    lT (inv_anti₀ hδ₀ (hlen i0)) (lMR _ _)
   have gg:(1:ℝ) ≤ max 1 δ₀⁻¹ := lML _ _
   have gh:∫ t in Set.Ioo (a i0) (b i0),|deriv (w∘h3) t| = ∫ t in Set.Ioo (a i0) (b i0),|Z0 i0 w (h3 t)| :=
    sIC measurableSet_Ioo fun t ht=>by
     rw [(h7 t (ioS ht)).deriv]
   rw [gh] at h1d
   have gr:0 ≤ ∫ t in Set.Ioo (a i0) (b i0),|w (h3 t)| :=
    iNN fun _=>aN _
   have gs:0 ≤ ∫ t in Set.Ioo (a i0) (b i0),|Z0 i0 w (h3 t)| :=
    iNN fun _=>aN _
   have gi:=mR gq gr;have g4:=mR gg gs;rw [one_mul] at g4
   calc
    |w z| ≤ (b i0 - a i0)⁻¹ * (∫ t in Set.Ioo (a i0) (b i0),|w (h3 t)|)+∫ t in Set.Ioo (a i0) (b i0),|Z0 i0 w (h3 t)| := h1d
    _ ≤ max 1 δ₀⁻¹ * (∫ t in Set.Ioo (a i0) (b i0),|w (h3 t)|)+max 1 δ₀⁻¹ * (∫ t in Set.Ioo (a i0) (b i0),|Z0 i0 w (h3 t)|) :=
     aLA gi g4
    _=max 1 δ₀⁻¹ * ((∫ t in Set.Ioo (a i0) (b i0),|w (h3 t)|)+∫ t in Set.Ioo (a i0) (b i0),|Z0 i0 w (h3 t)|):=by ring
  have he:∀ {g:P1 m->ℝ},CDO ℝ (⊤ : ℕ∞) g U → ∀ t∈Set.Ioo (a i0) (b i0),
   |g (h3 t)| ≤ (max 1 δ₀⁻¹)^m*∑ S' : Finset (Fin m),∫ y in Set.univ.pi (fun j:Fin m=>Set.Ioo (a' j) (b' j)),
    |Z3 (Zk (S'.map (Fin.succAboveEmb i0))) g (Za i0 t y)| := by
   intro g hg_sm t ht
   let emb:Pt m->P1 m:=fun y=>Za i0 t (WithLp.ofLp y)
   let V:Set (Pt m):=emb ⁻¹' U
   have ha:ContDiff ℝ (⊤ : ℕ∞) emb:=by
    have gt:ContDiff ℝ (⊤ : ℕ∞) (fun y:Pt m=>Za i0 0 (WithLp.ofLp y)):=by
     let L:Pt m →ₗ[ℝ] P1 m :=
      { toFun:=fun y=>Za i0 0 (WithLp.ofLp y)
        map_add' := fun x y=>by
         ext k;refine Fin.succAboveCases i0 ?_ ?_ k <;> simp [Za]
        map_smul' := fun c x=>by
         ext k;refine Fin.succAboveCases i0 ?_ ?_ k <;> simp [Za] }
     exact L.toContinuousLinearMap.contDiff
    have heq:emb=fun y=>Za i0 0 (WithLp.ofLp y)+t•Zc i0:=by
     ext y k;refine Fin.succAboveCases i0 ?_ ?_ k
     · simp [emb,Za]
     · intro j;simp [emb,Za,Fin.succAbove_ne]
    rw [heq];exact gt.add contDiff_const
   have hb:IsOpen V:=hU.preimage ha.continuous
   have gj:closure (Ze a' b') ⊆ V:=by
    intro y hy
    apply hclU
    rw [Zb gp] at hy;rw [Zb hab];intro k
    refine Fin.succAboveCases i0 ?_ ?_ k
    · simpa [emb] using ioS ht
    · intro j;simpa [emb] using hy j
   have hf:CDO ℝ (⊤ : ℕ∞) (g∘emb) V :=
    hg_sm.comp ha.contDiffOn (fun _ hy=>hy)
   have hg:∀ (j:Fin m) {h:P1 m->ℝ},CDO ℝ (⊤ : ℕ∞) h U → ∀ y∈V,Z0 j (h∘emb) y=Z0 (i0.succAbove j) h (emb y):=by
    intro j h hh y hy;have hdh:DAt ℝ h (emb y) :=
     (hh.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    have gu:DAt ℝ (h∘emb) y :=
     hdh.comp y (ha.differentiable (by simp) y)
    rw [Xe j gu,Xe (i0.succAbove j) hdh]
    refine congrArg (fun F:ℝ->ℝ=>deriv F 0) ?_
    ext s;refine congrArg h ?_;ext k
    refine Fin.succAboveCases i0 ?_ ?_ k
    · simp [emb,Za,(Fin.succAbove_ne i0 j).symm]
    · intro l
      by_cases hlj:l=j
      · subst hlj;simp [emb,Za]
      · have hne:i0.succAbove l ≠ i0.succAbove j:=fun h=>hlj (Fin.succAbove_right_injective h)
        simp [emb,Za,hlj,hne]
   have g3:∀ (S' : Finset (Fin m)),∀ y∈V,Z3 (Zk S') (g∘emb) y=Z3 (Zk (S'.map (Fin.succAboveEmb i0))) g (emb y):=by
    intro S'
    refine Finset.induction_on S' ?_ ?_
    · intro y _
      have h0:Zk (∅ : Finset (Fin m))=0:=by ext j;simp [Zk]
      have h1:Zk ((∅ : Finset (Fin m)).map (Fin.succAboveEmb i0))=0:=by
       ext k;simp [Zk]
      rw [h0,h1,Ya,Ya];rfl
    · intro j s hjs ih y hy
      have gk:Zk (insert j s)=Zk s+Pi.single j (1:ℕ):=by
       ext l;by_cases hlj:l=j
       · subst hlj;simp [Zk,hjs]
       · simp [Zk,hlj,pSE hlj]
      have hq:Zk ((insert j s).map (Fin.succAboveEmb i0))=Zk (s.map (Fin.succAboveEmb i0))+Pi.single (i0.succAbove j) (1:ℕ):=by
       ext k;by_cases hkj:k=i0.succAbove j
       · subst hkj
         have g7:i0.succAbove j ∉ s.map (Fin.succAboveEmb i0):=by
          simpa [Fin.succAboveEmb] using hjs
         have g8:i0.succAbove j∈(insert j s).map (Fin.succAboveEmb i0):=by
          simp [Fin.succAboveEmb]
         simp [Zk,g7,g8]
       · have gv:k∈(insert j s).map (Fin.succAboveEmb i0)↔k∈s.map (Fin.succAboveEmb i0):=by
          simp [hkj]
         simp only [Zk,gv,Pi.add_apply,pSE hkj,add_zero]
      rw [gk,← Zt hb j (Zk s) hf y hy,hq,← Zt hU (i0.succAbove j) _ hg_sm (emb y) hy]
      have g9:Z0 j (Z3 (Zk s) (g∘emb)) y=Z0 j ((Z3 (Zk (s.map (Fin.succAboveEmb i0))) g)∘emb) y:=by
       apply Zr j
       filter_upwards [hb.mem_nhds hy] with u hu
       exact ih u hu
      rw [g9];exact hg j (Zn hU _ hg_sm) y hy
   have hih:=Yz hδ₀ gf hb gj hf z' hz';have hk:emb z' = h3 t:=rfl;rw [Function.comp_apply,hk] at hih
   refine lT hih ?_
   gcongr with S' _
   let e:(Fin m->ℝ) ≃ᵐ Pt m:=MeasurableEquiv.toLp 2 (Fin m->ℝ);have hmp:MeasurePreserving e volume volume:=PiLp.volume_preserving_toLp (Fin m)
   have ga:e ⁻¹' Ze a' b' = Set.univ.pi (fun j:Fin m=>Set.Ioo (a' j) (b' j)):=by
    ext y;simp [Ze,e]
   rw [← ga]
   have htr:=hmp.setIntegral_preimage_emb e.measurableEmbedding (fun u:Pt m=>|Z3 (Zk S') (g∘emb) u|) (Ze a' b')
   rw [← htr]
   refine le_of_eq (sIC ((Z4 _ _).preimage e.measurable) fun y hy => ?_)
   have hyV:e y∈V:=gj (sC hy);rw [g3 S' (e y) hyV];rfl
  have hi:∀ S:Finset (F1 m),IOn (fun x=>|Z3 (Zk S) w x|) (Ze a b):=fun S =>
   (((Zn hU (Zk S) hw_sm).continuousOn.mono hclU).abs.integrableOn_compact (Zj hab)).mono_set sC
  let Sy:=Set.univ.pi fun j:Fin m=>Set.Ioo (a' j) (b' j)
  have h4:∀ (S:Finset (F1 m)),IOn (fun t:ℝ=>∫ y in Sy,|Z3 (Zk S) w (Za i0 t y)|) (Set.Ioo (a i0) (b i0))∧(∫ t in Set.Ioo (a i0) (b i0),∫ y in Sy,|Z3 (Zk S) w (Za i0 t y)|)=∫ x in Ze a b,|Z3 (Zk S) w x| := by
   intro S;let φ : P1 m ≃ᵐ ℝ × (Fin m->ℝ) :=
    (MeasurableEquiv.toLp 2 (F1 m->ℝ)).symm.trans (MeasurableEquiv.piFinSuccAbove (fun _:F1 m=>ℝ) i0)
   have hmp:MeasurePreserving φ volume (volume.prod volume):=Yr i0
   have ga:Ze a b = φ ⁻¹' (Set.Ioo (a i0) (b i0) ×ˢ Sy):=by
    ext x
    simp only [Ze,Set.mem_setOf_eq,Set.mem_preimage,Set.mem_prod,Sy,Set.mem_pi,Set.mem_univ,true_implies,a',b']
    constructor
    · intro hx;exact ⟨hx i0,fun j=>by simpa [φ,Fin.removeNth_apply] using hx (i0.succAbove j)⟩
    · rintro ⟨ht,hy⟩ k
      refine Fin.succAboveCases i0 ?_ ?_ k
      · exact ht
      · intro j;simpa [φ,Fin.removeNth_apply] using hy j
   have hp:Integrable (fun p:ℝ × (Fin m->ℝ) =>
    |Z3 (Zk S) w (Za i0 p.1 p.2)|)
    ((volume.restrict (Set.Ioo (a i0) (b i0))).prod (volume.restrict Sy)):=by
    rw [Measure.prod_restrict]
    apply (hmp.integrableOn_comp_preimage φ.measurableEmbedding (f:=fun p=>|Z3 (Zk S) w (φ.symm p)|) (s:=Set.Ioo (a i0) (b i0) ×ˢ Sy)).mp
    have hw:(fun p=>|Z3 (Zk S) w (φ.symm p)|) ∘ φ = fun x=>|Z3 (Zk S) w x| := funext fun x=>by simp
    rw [hw,← ga];exact hi S
   refine ⟨hp.integral_prod_left,?_⟩
   rw [Yt i0 a b (hi S)];have gl:=(MeasureTheory.integral_prod _ hp).symm.trans (MeasureTheory.integral_prod_symm _ hp);exact gl
  have hl:IOn (fun t=>|w (h3 t)|) (Set.Ioo (a i0) (b i0)):=by
   simpa only [IntegrableOn,Function.comp_apply,rNE] using hs.norm
  have hI1:∫ t in Set.Ioo (a i0) (b i0),|w (h3 t)| ≤ (max 1 δ₀⁻¹)^m*∑ S' : Finset (Fin m),∫ x in Ze a b,|Z3 (Zk (S'.map (Fin.succAboveEmb i0))) w x| := by
   have g0:IOn (fun t:ℝ=>∑ S' : Finset (Fin m),∫ y in Sy,|Z3 (Zk (S'.map (Fin.succAboveEmb i0))) w (Za i0 t y)|) (Set.Ioo (a i0) (b i0)) :=
    iFM Finset.univ fun (S' : Finset (Fin m)) _ =>
     (h4 (S'.map (Fin.succAboveEmb i0))).1
   have hd:∫ t in Set.Ioo (a i0) (b i0),|w (h3 t)| ≤ ∫ t in Set.Ioo (a i0) (b i0),(max 1 δ₀⁻¹)^m*∑ S' : Finset (Fin m),∫ y in Sy,
    |Z3 (Zk (S'.map (Fin.succAboveEmb i0))) w (Za i0 t y)| :=
    sMO hl (g0.const_mul _) measurableSet_Ioo fun t ht=>he hw_sm t ht
   refine lT hd ?_
   rw [iCM,iFS Finset.univ fun (S' : Finset (Fin m)) _ =>
    (h4 (S'.map (Fin.succAboveEmb i0))).1]
   refine le_of_eq (congrArg _ (fSC rfl fun S' _ => ?_))
   exact (h4 (S'.map (Fin.succAboveEmb i0))).2
  have hI2:∫ t in Set.Ioo (a i0) (b i0),|Z0 i0 w (h3 t)| ≤ (max 1 δ₀⁻¹)^m*∑ S' : Finset (Fin m),∫ x in Ze a b,
   |Z3 (Zk (insert i0 (S'.map (Fin.succAboveEmb i0)))) w x| := by
   have g1:=Zd i0 hU hw_sm
   have gb:∀ (S' : Finset (Fin m)),∀ x∈U,Z3 (Zk (S'.map (Fin.succAboveEmb i0))) (Z0 i0 w) x=Z3 (Zk (insert i0 (S'.map (Fin.succAboveEmb i0)))) w x:=by
    intro S' x hx
    have hm:∀ y∈U,Z0 i0 w y=Z3 (Pi.single i0 (1:ℕ)) w y:=by
     intro y hy;have h1' := Zt hU i0 0 hw_sm y hy;rwa [Ya,zero_add] at h1'
    have hc:Z3 (Zk (S'.map (Fin.succAboveEmb i0))) (Z0 i0 w) x=Z3 (Zk (S'.map (Fin.succAboveEmb i0))) (Z3 (Pi.single i0 (1:ℕ)) w) x:=by
     apply Y9
     filter_upwards [hU.mem_nhds hx] with y hy
     exact hm y hy
    rw [hc,Y5 hU _ _ hw_sm x hx]
    congr 1;ext k
    have g7:i0 ∉ S'.map (Fin.succAboveEmb i0):=by simp [Fin.succAbove_ne]
    by_cases hki:k=i0
    · subst hki;simp [Zk,g7]
    · simp [Zk,hki,pSE hki]
   have h9:IOn (fun t=>|Z0 i0 w (h3 t)|) (Set.Ioo (a i0) (b i0)) :=
    (((g1.continuousOn.comp h6.continuous.continuousOn h5).abs).integrableOn_Icc).mono_set ioS
   have hr:IOn (fun t:ℝ=>∑ S' : Finset (Fin m),∫ y in Sy,|Z3 (Zk (insert i0 (S'.map (Fin.succAboveEmb i0)))) w (Za i0 t y)|) (Set.Ioo (a i0) (b i0)) :=
    iFM Finset.univ fun (S' : Finset (Fin m)) _ =>
     (h4 (insert i0 (S'.map (Fin.succAboveEmb i0)))).1
   have hd:∫ t in Set.Ioo (a i0) (b i0),|Z0 i0 w (h3 t)| ≤ ∫ t in Set.Ioo (a i0) (b i0),(max 1 δ₀⁻¹)^m*∑ S' : Finset (Fin m),∫ y in Sy,
    |Z3 (Zk (insert i0 (S'.map (Fin.succAboveEmb i0)))) w (Za i0 t y)| := by
    apply sMO h9 (hr.const_mul _) measurableSet_Ioo
    intro t ht
    refine lT (he g1 t ht) (le_of_eq (congrArg _ (fSC rfl fun S' _ => ?_)))
    refine sIC (MeasurableSet.univ_pi fun _=>measurableSet_Ioo) fun y hy => ?_
    have g8:Za i0 t y∈Ze a b:=by
     intro k;refine Fin.succAboveCases i0 ?_ ?_ k
     · simpa using ht
     · intro j;simpa using hy j (Set.mem_univ j)
    rw [gb S' (Za i0 t y) (hclU (sC g8))]
   refine lT hd ?_
   rw [iCM,iFS Finset.univ fun (S' : Finset (Fin m)) _ =>
    (h4 (insert i0 (S'.map (Fin.succAboveEmb i0)))).1]
   refine le_of_eq (congrArg _ (fSC rfl fun S' _ => ?_))
   exact (h4 (insert i0 (S'.map (Fin.succAboveEmb i0)))).2
  have gm:(∑ S' : Finset (Fin m),∫ x in Ze a b,|Z3 (Zk (S'.map (Fin.succAboveEmb i0))) w x|)+(∑ S' : Finset (Fin m),∫ x in Ze a b,
   |Z3 (Zk (insert i0 (S'.map (Fin.succAboveEmb i0)))) w x|) =
   ∑ S:Finset (F1 m),∫ x in Ze a b,|Z3 (Zk S) w x| := by
   let F:Finset (F1 m)->ℝ:=fun S =>
    ∫ x in Ze a b,|Z3 (Zk S) w x|
   rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S:Finset (F1 m)=>i0∈S) F]
   rw [add_comm]
   congr 1
   · refine Finset.sum_bij (fun S' _=>insert i0 (S'.map (Fin.succAboveEmb i0))) ?_ ?_ ?_ ?_
     · intro S' _;simp
     · intro S1 _ S2 _ heq
       ext j
       have h1:i0.succAbove j∈insert i0 (S1.map (Fin.succAboveEmb i0))↔i0.succAbove j∈insert i0 (S2.map (Fin.succAboveEmb i0)):=by rw [heq]
       simpa [Fin.succAbove_ne] using h1
     · intro S hS
       simp only [fMF,fMU,true_and] at hS
       refine ⟨Finset.univ.filter (fun j:Fin m=>i0.succAbove j∈S),fMU _,?_⟩
       ext k
       refine Fin.succAboveCases i0 ?_ ?_ k
       · simp [hS]
       · intro j;simp [Fin.succAbove_ne]
     · intro _ _;rfl
   · refine Finset.sum_bij (fun S' _=>S'.map (Fin.succAboveEmb i0)) ?_ ?_ ?_ ?_
     · intro S' _;simp [Fin.succAbove_ne]
     · intro S1 _ S2 _ heq
       ext j
       have h1:i0.succAbove j∈S1.map (Fin.succAboveEmb i0)↔i0.succAbove j∈S2.map (Fin.succAboveEmb i0):=by rw [heq]
       simpa using h1
     · intro S hS
       simp only [fMF,fMU,true_and] at hS
       refine ⟨Finset.univ.filter (fun j:Fin m=>i0.succAbove j∈S),fMU _,?_⟩
       ext k
       refine Fin.succAboveCases i0 ?_ ?_ k
       · simp [hS,Fin.succAbove_ne]
       · intro j;simp
     · intro _ _;rfl
  calc
   |w z| ≤ max 1 δ₀⁻¹ * ((∫ t in Set.Ioo (a i0) (b i0),|w (h3 t)|)+(∫ t in Set.Ioo (a i0) (b i0),|Z0 i0 w (h3 t)|)):=ho
   _ ≤ max 1 δ₀⁻¹ * ((max 1 δ₀⁻¹)^m*(∑ S' : Finset (Fin m),∫ x in Ze a b,|Z3 (Zk (S'.map (Fin.succAboveEmb i0))) w x|)+(max 1 δ₀⁻¹)^m*(∑ S' : Finset (Fin m),∫ x in Ze a b,
    |Z3 (Zk (insert i0 (S'.map (Fin.succAboveEmb i0)))) w x|)):=by
    have h0:0 ≤ max 1 δ₀⁻¹ := lT zero_le_one (lML _ _);exact mL (aLA hI1 hI2) h0
   _=(max 1 δ₀⁻¹)^(m+1)*∑ S:Finset (F1 m),∫ x in Ze a b,|Z3 (Zk S) w x| := by
    rw [← mul_add,gm,pow_succ',mul_assoc]
lemma Vl {d:ℕ} {a b:Fin d->ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hlen:∀ i,δ₀ ≤ b i - a i)
 {w:Pt d->ℝ} (hw_sm:CDO ℝ (⊤ : ℕ∞) w (Ze a b))
 (hint:∀ S:Finset (Fin d),IOn (Z3 (Zk S) w) (Ze a b))
 {z:Pt d} (hz:z∈Ze a b) :
 |w z| ≤ (max 1 (2 / δ₀))^d*∑ S:Finset (Fin d),∫ x in Ze a b,|Z3 (Zk S) w x| := by
 have hex:∃ ε : ℝ,0 < ε ∧ ε ≤ δ₀ / 4∧∀ i:Fin d,a i + ε < z i∧z i < b i - ε := by
  let s:Finset (Fin d):=Finset.univ
  by_cases hd0:d=0
  · subst hd0;exact ⟨δ₀ / 4,by positivity,le_rfl,fun i=>Fin.elim0 i⟩
  · have hne:s.Nonempty:=⟨⟨0,Nat.pos_of_ne_zero hd0⟩,fMU _⟩
    let m:=s.inf' hne fun i=>min (z i - a i) (b i - z i)
    have hm_pos:0 < m:=by
     rw [Finset.lt_inf'_iff];intro i _;have hzi:=hz i;exact lt_min (sub_pos.mpr hzi.1) (sub_pos.mpr hzi.2)
    refine ⟨min (δ₀ / 4) (m / 2),lt_min (by positivity) (by positivity),min_le_left _ _,fun i => ?_⟩
    have hmi:m ≤ min (z i - a i) (b i - z i):=Finset.inf'_le _ (fMU i);have h1:min (δ₀ / 4) (m / 2) ≤ m / 2:=min_le_right _ _
    have h2:m / 2 < m:=by linarith
    have h3:m ≤ z i - a i:=lT hmi (min_le_left _ _);have h4:m ≤ b i - z i:=lT hmi (min_le_right _ _)
    constructor <;> linarith
 obtain ⟨ε,hε_pos,hε_le,hzε⟩:=hex
 let a1:Fin d->ℝ:=fun i=>a i + ε
 let b1:Fin d->ℝ:=fun i=>b i - ε
 have h8:∀ i,δ₀ / 2 ≤ b1 i - a1 i:=fun i=>by
  dsimp [a1,b1];linarith [hlen i]
 have h9:∀ i,a1 i < b1 i:=fun i=>by linarith [h8 i]
 have h0:closure (Ze a1 b1) ⊆ Ze a b:=by
  intro x hx;rw [Zb h9] at hx;intro i;have hxi:=hx i;dsimp [a1,b1] at hxi
  exact ⟨by linarith [hxi.1],by linarith [hxi.2]⟩
 have h5:Ze a1 b1 ⊆ Ze a b:=subset_closure.trans h0
 have hz1:z∈Ze a1 b1:=fun i=>hzε i
 have hbd:=Yz (show 0 < δ₀ / 2 by positivity) h8 (Z7 a b) h0 hw_sm z hz1
 have h7:(δ₀ / 2)⁻¹ = 2 / δ₀ := by field_simp
 rw [h7] at hbd
 refine lT hbd (mL (fSLS fun S _ => ?_) (by positivity))
 have h6:IOn (fun x=>|Z3 (Zk S) w x|) (Ze a b):=by
  simpa only [IntegrableOn,rNE] using (hint S).norm
 exact sMS h6 (ae_of_all _ fun _=>aN _) (Eventually.of_forall h5)
lemma W8 {d:ℕ} {a b:Fin d->ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hlen:∀ i,δ₀ ≤ b i - a i)
 {w:Pt d->ℝ} (hw_sm:CDO ℝ (⊤ : ℕ∞) w (Ze a b))
 (hL2:∀ S:Finset (Fin d),IOn (fun x=>(Z3 (Zk S) w x)^2) (Ze a b))
 {z:Pt d} (hz:z∈Ze a b) :
 |w z| ≤ (max 1 (2 / δ₀))^d*Real.sqrt (volume.real (Ze a b))*∑ S:Finset (Fin d),Real.sqrt (∫ x in Ze a b,(Z3 (Zk S) w x)^2):=by
 have hab:∀ i,a i < b i:=fun i=>by linarith [hlen i]
 have h3:volume (Ze a b) < ⊤ :=
  lt_of_le_of_lt (measure_mono sC) (Zj hab).measure_lt_top
 have h6:∀ S:Finset (Fin d),IOn (Z3 (Zk S) w) (Ze a b):=by
  intro S;have hsm:aM (Z3 (Zk S) w) (volume.restrict (Ze a b)) :=
   (Zn (Z7 a b) (Zk S) hw_sm).continuousOn.aestronglyMeasurable (Z4 a b)
  have h8:IOn (fun x=>(1:ℝ)+(Z3 (Zk S) w x)^2) (Ze a b) :=
   (integrableOn_const (hs:=h3.ne)).add (hL2 S)
  refine h8.mono' hsm (ae_of_all _ fun x => ?_)
  rw [rNE]
  nlinarith [sq_abs (Z3 (Zk S) w x),sNN (|Z3 (Zk S) w x| - 1)]
 have hL1:=Vl hδ₀ hlen hw_sm h6 hz
 refine lT hL1 ?_
 rw [mul_assoc]
 conv_rhs=>rw [Finset.mul_sum]
 have h4:0 ≤ (max (1:ℝ) (2 / δ₀))^d:=by positivity
 refine mL (fSLS fun S _ => ?_) h4
 have hcs:(∫ x in Ze a b,|Z3 (Zk S) w x|)^2 ≤ volume.real (Ze a b)*∫ x in Ze a b,(Z3 (Zk S) w x)^2:=by
  haveI:IsFiniteMeasure (volume.restrict (Ze a b)) :=
   ⟨by simpa only [Measure.restrict_apply_univ] using h3⟩
  have h7:ENNReal.ofReal 2=2:=by norm_num
  have h1:=MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (Ze a b)) Real.HolderConjugate.two_two (ae_of_all _ fun _=>(zero_le_one:(0:ℝ) ≤ 1)) (ae_of_all _ fun x=>aN (Z3 (Zk S) w x))
   (by rw [h7];exact memLp_const (c:=(1:ℝ)) (p:=2) (μ := volume.restrict (Ze a b)))
   (by
    rw [h7,memLp_two_iff_integrable_sq_norm ((Zn (Z7 a b) (Zk S) hw_sm).continuousOn.abs.aestronglyMeasurable (μ := volume) (Z4 a b))]
    simp only [rNE,sq_abs];exact hL2 S)
  have h0:0 ≤ volume.real (Ze a b):=ENNReal.toReal_nonneg;have h5:0 ≤ ∫ x in Ze a b,(Z3 (Zk S) w x)^2 :=
   iNN fun _=>sNN _
  have h1' : (∫ x in Ze a b,|Z3 (Zk S) w x|) ≤ Real.sqrt (volume.real (Ze a b))*Real.sqrt (∫ x in Ze a b,(Z3 (Zk S) w x)^2):=by
   simpa [Real.rpow_two,one_mul,MeasureTheory.integral_const,Measure.real,Real.sqrt_eq_rpow,sq_abs] using h1
  have h2:0 ≤ ∫ x in Ze a b,|Z3 (Zk S) w x| :=
   iNN fun _=>aN _
  calc
   (∫ x in Ze a b,|Z3 (Zk S) w x|)^2 ≤ (Real.sqrt (volume.real (Ze a b))*Real.sqrt (∫ x in Ze a b,(Z3 (Zk S) w x)^2))^2 :=
    pLL h2 h1' 2
   _=volume.real (Ze a b)*∫ x in Ze a b,(Z3 (Zk S) w x)^2:=by
    rw [mul_pow,Real.sq_sqrt h0,Real.sq_sqrt h5]
 have h2:0 ≤ ∫ x in Ze a b,|Z3 (Zk S) w x| :=
  iNN fun _=>aN _
 have h0:0 ≤ volume.real (Ze a b):=ENNReal.toReal_nonneg;rw [← Real.sqrt_sq h2,← Real.sqrt_mul h0];exact rSL hcs
end
end Mod1b

section Mod2a
open Filter MeasureTheory Set Topology BigOperators
open scoped ContDiff NNReal ENNReal InnerProductSpace Real Convolution
noncomputable section
lemma Yi {d:ℕ} (α β : Fin d->ℕ):Z2 (α + β)=Z2 α + Z2 β := by
 simp [Z2,fSA]
lemma Yn {d:ℕ} (i:Fin d) (k:ℕ):Z2 (Pi.single i k)=k:=by
 simp [Z2]
lemma W6 {d:ℕ} (i:Fin d):∀ (k:ℕ) (x:Pt d),Zi i k (fun _=>(0:ℝ)) x=0
 | 0,_=>rfl
 | k+1,x=>by
  change Z0 i (Zi i k (fun _=>(0:ℝ))) x=0
  have hfn:Zi i k (fun _=>(0:ℝ))=fun _=>(0:ℝ) :=
   funext (W6 i k)
  rw [hfn];simp [Z0]
lemma Vj {d:ℕ} (α : Fin d->ℕ) (x:Pt d):Z3 α (fun _=>(0:ℝ)) x=0:=by
 have h0:∀ (m:ℕ) (hm:m ≤ d) (y:Pt d),Zg m hm α (fun _=>(0:ℝ)) y=0:=by
  intro m;induction m with
  | zero=>intro _ _;rfl
  | succ m ih =>
   intro hm y
   change Zi ⟨m,hm⟩ (α ⟨m,hm⟩) (Zg m (nLS hm) α (fun _=>0)) y=0
   have hfn:Zg m (nLS hm) α (fun _=>0)=fun _=>0 :=
    funext (ih (nLS hm))
   rw [hfn];exact W6 _ _ _
 exact h0 d le_rfl x
lemma Vq {d:ℕ} {U:Set (Pt d)} (hU:IsOpen U) (i:Fin d) :
 ∀ (k:ℕ) {f g:Pt d->ℝ},CDO ℝ (⊤ : ℕ∞) f U->CDO ℝ (⊤ : ℕ∞) g U → ∀ x∈U,Zi i k (fun y=>f y+g y) x=Zi i k f x+Zi i k g x
 | 0,_,_,_,_,_,_=>rfl
 | k+1,f,g,hf,hg,x,hx=>by
  change Z0 i (Zi i k (fun y=>f y+g y)) x=Z0 i (Zi i k f) x+Z0 i (Zi i k g) x
  have hev:Zi i k (fun y=>f y+g y) =ᶠ[𝓝 x] fun y=>Zi i k f y+Zi i k g y:=by
   filter_upwards [hU.mem_nhds hx] with y hy
   exact Vq hU i k hf hg y hy
  rw [Zr i hev];exact U9 i (((Y4 i k hU hf).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)) (((Y4 i k hU hg).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
lemma Ua {d:ℕ} {U:Set (Pt d)} (hU:IsOpen U) (α : Fin d->ℕ)
 {f g:Pt d->ℝ} (hf:CDO ℝ (⊤ : ℕ∞) f U) (hg:CDO ℝ (⊤ : ℕ∞) g U)
 (x:Pt d) (hx:x∈U) :
 Z3 α (fun y=>f y+g y) x=Z3 α f x+Z3 α g x:=by
 have h0:∀ (m:ℕ) (hm:m ≤ d),∀ y∈U,Zg m hm α (fun z=>f z+g z) y=Zg m hm α f y+Zg m hm α g y:=by
  intro m;induction m with
  | zero=>intro _ _ _;rfl
  | succ m ih =>
   intro hm y hy
   change Zi ⟨m,hm⟩ (α ⟨m,hm⟩) (Zg m (nLS hm) α (fun z=>f z+g z)) y=Zi ⟨m,hm⟩ (α ⟨m,hm⟩) (Zg m (nLS hm) α f) y+Zi ⟨m,hm⟩ (α ⟨m,hm⟩) (Zg m (nLS hm) α g) y
   have hev:Zg m (nLS hm) α (fun z=>f z+g z) =ᶠ[𝓝 y] fun z=>Zg m (nLS hm) α f z+Zg m (nLS hm) α g z:=by
    filter_upwards [hU.mem_nhds hy] with z hz
    exact ih (nLS hm) z hz
   rw [Yj _ _ hev];exact Vq hU ⟨m,hm⟩ (α ⟨m,hm⟩) (Zs hU m (nLS hm) α hf) (Zs hU m (nLS hm) α hg) y hy
 exact h0 d le_rfl x hx
lemma W5 {d:ℕ} {U:Set (Pt d)} (hU:IsOpen U) {ι : Type*} (s:Finset ι)
 (i:Fin d):∀ (k:ℕ) {F : ι -> Pt d->ℝ},(∀ a∈s,CDO ℝ (⊤ : ℕ∞) (F a) U) → ∀ x∈U,Zi i k (fun y=>∑ a∈s,F a y) x=∑ a∈s,Zi i k (F a) x
 | 0,_,_,_,_=>rfl
 | k+1,F,hF,x,hx=>by
  change Z0 i (Zi i k (fun y=>∑ a∈s,F a y)) x=∑ a∈s,Z0 i (Zi i k (F a)) x
  have hev:Zi i k (fun y=>∑ a∈s,F a y) =ᶠ[𝓝 x] fun y=>∑ a∈s,Zi i k (F a) y:=by
   filter_upwards [hU.mem_nhds hx] with y hy
   exact W5 hU s i k hF y hy
  rw [Zr i hev]
  exact Wp s i fun a ha =>
   ((Y4 i k hU (hF a ha)).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
lemma Xb {d:ℕ} {U:Set (Pt d)} (hU:IsOpen U) {ι : Type*} {s:Finset ι}
 (α : Fin d->ℕ) {F : ι -> Pt d->ℝ}
 (hF:∀ a∈s,CDO ℝ (⊤ : ℕ∞) (F a) U) (x:Pt d) (hx:x∈U) :
 Z3 α (fun y=>∑ a∈s,F a y) x=∑ a∈s,Z3 α (F a) x:=by
 have h0:∀ (m:ℕ) (hm:m ≤ d),∀ y∈U,Zg m hm α (fun z=>∑ a∈s,F a z) y=∑ a∈s,Zg m hm α (F a) y:=by
  intro m;induction m with
  | zero=>intro _ _ _;rfl
  | succ m ih =>
   intro hm y hy
   change Zi ⟨m,hm⟩ (α ⟨m,hm⟩) (Zg m (nLS hm) α (fun z=>∑ a∈s,F a z)) y=∑ a∈s,Zi ⟨m,hm⟩ (α ⟨m,hm⟩) (Zg m (nLS hm) α (F a)) y
   have hev:Zg m (nLS hm) α (fun z=>∑ a∈s,F a z) =ᶠ[𝓝 y] fun z=>∑ a∈s,Zg m (nLS hm) α (F a) z:=by
    filter_upwards [hU.mem_nhds hy] with z hz
    exact ih (nLS hm) z hz
   rw [Yj _ _ hev]
   exact W5 hU s ⟨m,hm⟩ (α ⟨m,hm⟩) (fun a ha=>Zs hU m (nLS hm) α (hF a ha)) y hy
 exact h0 d le_rfl x hx
lemma Yx {d:ℕ} {D:Set (Pt d)} (hD:IsOpen D)
 {u:Pt d->ℝ}
 (hloc:∀ x∈closure D,∃ R > (0:ℝ),∃ v:Pt d->ℝ,(∀ y∈Metric.ball x R,An ℝ v y)∧Set.EqOn v u (Metric.ball x R ∩ closure D)) :
 ∃ (U:Set (Pt d)) (v:Pt d->ℝ),IsOpen U∧closure D ⊆ U∧Set.EqOn v u (closure D)∧∀ x∈U,An ℝ v x:=by
 classical
 let R:closure D->ℝ:=fun x=>cCh (hloc x.1 x.2)
 have h0:∀ x:closure D,0 < R x:=fun x =>
  (cS0 (hloc x.1 x.2)).1
 let vx:closure D->Pt d->ℝ:=fun x =>
  cCh (cS0 (hloc x.1 x.2)).2
 have h5:∀ (x:closure D),∀ y∈Metric.ball x.1 (R x),An ℝ (vx x) y:=fun x =>
  (cS0 (cS0 (hloc x.1 x.2)).2).1
 have h6:∀ (x:closure D),Set.EqOn (vx x) u (Metric.ball x.1 (R x) ∩ closure D):=fun x =>
  (cS0 (cS0 (hloc x.1 x.2)).2).2
 let r:closure D->ℝ:=fun x=>R x / 3
 have h7:∀ x:closure D,0 < r x:=fun x=>by dsimp [r];linarith [h0 x]
 let U:Set (Pt d) := ⋃ x:closure D,Metric.ball x.1 (r x)
 have hb:IsOpen U:=isOpen_iUnion fun _=>mOB
 have hc:closure D ⊆ U:=fun x hx =>
  Set.mem_iUnion.mpr ⟨⟨x,hx⟩,mBS (h7 ⟨x,hx⟩)⟩
 have ha:∀ (x y:closure D) (z:Pt d),z∈Metric.ball x.1 (r x)->z∈Metric.ball y.1 (r y)->vx x z=vx y z:=by
  have h4:∀ (x y:closure D) (z:Pt d),r y ≤ r x->z∈Metric.ball x.1 (r x)->z∈Metric.ball y.1 (r y)->vx x z=vx y z:=by
   intro x y z hryx hzx hzy
   have h3:Metric.ball y.1 (r y) ⊆ Metric.ball x.1 (R x):=by
    intro w hw;rw [mMB] at hw hzx hzy ⊢
    calc
     dist w x.1 ≤ dist w y.1+dist y.1 x.1:=dist_triangle _ _ _
     _ ≤ dist w y.1+(dist y.1 z+dist z x.1):=by linarith [dist_triangle y.1 z x.1]
     _ < r y+(r y+r x):=by
      rw [dist_comm y.1 z];linarith
     _ ≤ 3*r x:=by linarith
     _=R x:=by dsimp [r];ring
   have hne:(Metric.ball y.1 (r y) ∩ D).Nonempty :=
    mem_closure_iff.mp y.2 (Metric.ball y.1 (r y)) mOB (mBS (h7 y))
   obtain ⟨w₀,hw₀_ball,hw₀_D⟩:=hne
   have hev:vx x =ᶠ[𝓝 w₀] vx y:=by
    have h9:Metric.ball y.1 (r y) ∩ D ∈ 𝓝 w₀ :=
     (Metric.isOpen_ball.inter hD).mem_nhds ⟨hw₀_ball,hw₀_D⟩
    filter_upwards [h9] with w ⟨hw_b,hw_D⟩
    have hd:w∈closure D:=sC hw_D;rw [h6 x ⟨h3 hw_b,hd⟩,h6 y ⟨mBB (by dsimp [r];linarith [h0 y]) hw_b,hd⟩]
   have h1:AnalyticOnNhd ℝ (vx x) (Metric.ball y.1 (r y)):=fun w hw =>
    h5 x w (h3 hw)
   have h2:AnalyticOnNhd ℝ (vx y) (Metric.ball y.1 (r y)):=fun w hw =>
    h5 y w (mBB (by dsimp [r];linarith [h0 y]) hw)
   exact h1.eqOn_of_preconnected_of_eventuallyEq h2 (convex_ball y.1 (r y)).isPreconnected hw₀_ball hev hzy
  intro x y z hzx hzy
  rcases le_total (r y) (r x) with hle | hle
  · exact h4 x y z hle hzx hzy
  · exact (h4 y x z hle hzy hzx).symm
 let v:Pt d->ℝ:=fun z =>
  if hz:z∈U then vx (cCh (Set.mem_iUnion.mp hz)) z else 0
 have h8:∀ (x:closure D),Set.EqOn v (vx x) (Metric.ball x.1 (r x)):=by
  intro x z hz;have hzU:z∈U:=Set.mem_iUnion.mpr ⟨x,hz⟩;simp only [v,dif_pos hzU]
  exact ha (cCh (Set.mem_iUnion.mp hzU)) x z (cS0 (Set.mem_iUnion.mp hzU)) hz
 refine ⟨U,v,hb,hc,?_,?_⟩
 · intro x hx
   let xc:closure D:=⟨x,hx⟩;have he:x∈Metric.ball xc.1 (r xc):=mBS (h7 xc);rw [h8 xc he];exact h6 xc ⟨mBB (by dsimp [r];linarith [h0 xc]) he,hx⟩
 · intro z hz
   obtain ⟨x,hzx⟩:=Set.mem_iUnion.mp hz
   have hev:v =ᶠ[𝓝 z] vx x:=by
    filter_upwards [Metric.isOpen_ball.mem_nhds hzx] with w hw
    exact h8 x hw
   exact (h5 x z (mBB (by dsimp [r];linarith [h0 x]) hzx)).congr hev.symm
lemma Yp {d:ℕ} {D:Set (Pt d)} (hD:IsOpen D)
 {u:Pt d->ℝ} (hu:CDO ℝ 2 u D) {x:Pt d} (hx:x∈D) :
 InnerProductSpace.laplacianWithin u D x=∑ i:Fin d,Z0 i (Z0 i u) x:=by
 have h1:=InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis (f:=u) hD.uniqueDiffOn hx (EuclideanSpace.basisFun (Fin d) ℝ);rw [h1]
 refine fSC rfl fun i _ => ?_
 have h4:iteratedFDerivWithin ℝ 2 u D x=iteratedFDeriv ℝ 2 u x :=
  iteratedFDerivWithin_of_isOpen 2 hD hx
 rw [h4]
 have h0:EuclideanSpace.basisFun (Fin d) ℝ i=Zc i:=by
  simp [EuclideanSpace.basisFun_apply,Zc]
 rw [h0]
 have h2:iteratedFDeriv ℝ 2 u x ![Zc i,Zc i]=fderiv ℝ (fun y=>fderiv ℝ u y (Zc i)) x (Zc i):=by
  rw [iteratedFDeriv_succ_apply_left]
  have h7:fderiv ℝ (iteratedFDeriv ℝ 1 u) x (Zc i) ![Zc i]=fderiv ℝ (fun y=>iteratedFDeriv ℝ 1 u y ![Zc i]) x (Zc i):=by
   have h8:DAt ℝ (iteratedFDeriv ℝ 1 u) x:=by
    have hcd:=hu.contDiffAt (hD.mem_nhds hx);exact (hcd.iteratedFDeriv_right (m:=1) (i:=1) (by norm_num)).differentiableAt (by simp)
   have h5:ContinuousMultilinearMap.apply ℝ (fun _:Fin 1=>Pt d) ℝ ![Zc i]∘iteratedFDeriv ℝ 1 u=fun y=>iteratedFDeriv ℝ 1 u y ![Zc i]:=rfl
   have hf:=(ContinuousMultilinearMap.apply ℝ (fun _:Fin 1=>Pt d) ℝ ![Zc i]).hasFDerivAt.comp x h8.hasFDerivAt
   simpa [h5] using congrArg (fun L=>L (Zc i)) hf.fderiv.symm
  have h6:Fin.tail (![Zc i,Zc i]:Fin 2->Pt d) = ![Zc i]:=by
   ext j;fin_cases j;rfl
  rw [h6];change fderiv ℝ (iteratedFDeriv ℝ 1 u) x (Zc i) ![Zc i]=_;rw [h7]
  have h3:(fun y=>iteratedFDeriv ℝ 1 u y ![Zc i])=fun y=>fderiv ℝ u y (Zc i):=by
   ext y;rw [iteratedFDeriv_one_apply];rfl
  rw [h3]
 dsimp only [Z0];exact h2
lemma Uc (D:Set (Pt 1)) (u:Pt 1->ℝ) (lam:ℝ) (hD:IsOpen D) (hu1:CDO ℝ 1 u (closure D)) (hu2:CDO ℝ 2 u D) (hharm:∀ x∈D,InnerProductSpace.laplacianWithin u D x=0) (hrobin:OMA.S_mo_93456.hasRobinData D u lam):∃ (U:Set (Pt 1)) (v:Pt 1->ℝ),
 IsOpen U∧closure D ⊆ U∧Set.EqOn v u (closure D) ∧
 ∀ x∈U,An ℝ v x:=by
 let pt:ℝ->Pt 1:=fun t=>t•Zc (0:Fin 1)
 have hd:∀ t:ℝ,pt t 0=t:=fun t=>by simp [pt]
 have h2:∀ y:Pt 1,pt (y 0)=y:=fun y=>by
  ext i;fin_cases i;simp [pt]
 have h4:∀ t s:ℝ,dist (pt t) (pt s)=|t - s| := fun t s=>by
  rw [dist_eq_norm,← sub_smul,norm_smul,Wb,mul_one,rNE]
 have h5:∀ {a b:ℝ},a < b → (∀ t∈Set.Ioo a b,pt t∈D) → ∃ c₀ c₁ : ℝ,∀ t∈Set.Ioo a b,u (pt t)=c₀ + c₁ * t:=by
  intro a b hab hv
  let g:ℝ->ℝ:=fun t=>u (pt t)
  have h6:ContDiff ℝ (⊤ : ℕ∞) pt:=contDiff_id.smul contDiff_const;have hg2:CDO ℝ 2 g (Set.Ioo a b) :=
   hu2.comp (h6.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)) hv
  have g8:∀ t∈Set.Ioo a b,deriv (deriv g) t=0:=by
   intro t ht;have htD:pt t∈D:=hv t ht;have g0:=hharm (pt t) htD;rw [Yp hD hu2 htD,Fin.sum_univ_one] at g0
   have hd1:∀ s∈Set.Ioo a b,deriv g s=Z0 0 u (pt s):=by
    intro s hs;have hdu:DAt ℝ u (pt s) :=
     (hu2.contDiffAt (hD.mem_nhds (hv s hs))).differentiableAt (by simp)
    have hdp:HDA pt (Zc 0) s:=by
     simpa using (hasDerivAt_id s).smul_const (Zc (0:Fin 1))
    exact (hdu.hasFDerivAt.comp_hasDerivAt s hdp).deriv
   have hev:deriv g =ᶠ[𝓝 t] fun s=>Z0 0 u (pt s):=by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact hd1 s hs
   rw [hev.deriv_eq]
   have g9:DAt ℝ (Z0 0 u) (pt t):=by
    have hcd:=hu2.contDiffAt (hD.mem_nhds htD)
    have hf1:ContDiffAt ℝ 1 (fun y=>fderiv ℝ u y (Zc 0)) (pt t) :=
     (hcd.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const
    exact hf1.differentiableAt (by simp)
   have hdp:HDA pt (Zc 0) t:=by
    simpa using (hasDerivAt_id t).smul_const (Zc (0:Fin 1))
   have g1:=(g9.hasFDerivAt.comp_hasDerivAt t hdp).deriv;change deriv (Z0 0 u∘pt) t=0;rw [g1];exact g0
  obtain ⟨m,hm⟩:∃ m:ℝ,a < m∧m < b:=⟨(a+b) / 2,by linarith,by linarith⟩
  have hu:∀ t∈Set.Ioo a b,deriv g t=deriv g m:=by
   intro t ht
   have g2:CDO ℝ 1 (deriv g) (Set.Ioo a b):=by
    have h1:CDO ℝ 1 (derivWithin g (Set.Ioo a b)) (Set.Ioo a b):=by
     have:=hg2.derivWithin (uniqueDiffOn_Ioo a b) (m:=1) (by norm_num);exact this
    refine h1.congr fun s hs => ?_
    rw [derivWithin_of_isOpen isOpen_Ioo hs]
   exact (convex_Ioo a b).is_const_of_fderivWithin_eq_zero (g2.differentiableOn (by simp)) (fun s hs=>by
    rw [fderivWithin_of_isOpen isOpen_Ioo hs]
    ext
    simp only [ContinuousLinearMap.zero_apply]
    have hda:=(g2.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)
    have hdv:fderiv ℝ (deriv g) s 1=deriv (deriv g) s:=by
     simpa using congrArg (fun L=>L 1) hda.hasDerivAt.hasFDerivAt.fderiv
    rw [hdv,g8 s hs])
    ht hm
  refine ⟨g m - deriv g m*m,deriv g m,fun t ht => ?_⟩
  have hp:DifferentiableOn ℝ (fun s=>g s - (g m - deriv g m*m+deriv g m*s)) (Set.Ioo a b) :=
   (hg2.differentiableOn (by norm_num)).sub (differentiableOn_const _ |>.add (differentiableOn_const _ |>.mul differentiableOn_id))
  have hconst:=(convex_Ioo a b).is_const_of_fderivWithin_eq_zero hp (fun s hs=>by
   rw [fderivWithin_of_isOpen isOpen_Ioo hs]
   ext
   have g3:HDA g (deriv g s) s :=
    ((hg2.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
   have g4:HDA (fun x=>g m - deriv g m*m+deriv g m*x) (deriv g m) s:=by
    simpa using ((hasDerivAt_id s).const_mul (deriv g m)).const_add (g m - deriv g m*m)
   have hd0:HDA (fun x=>g x - (g m - deriv g m*m+deriv g m*x)) 0 s:=by
    have:=g3.sub g4;rwa [hu s hs,sub_self] at this
   rw [hd0.hasFDerivAt.fderiv];simp)
   ht hm
  linarith
 apply Yx hD
 intro x hx
 by_cases hxD:x∈D
 · obtain ⟨r,hl,g7⟩:=Metric.isOpen_iff.mp hD x hxD
   have hv:∀ t∈Set.Ioo (x 0 - r) (x 0+r),pt t∈D:=by
    intro t ht
    apply g7
    rw [mMB,← h2 x,h4,abs_lt]
    constructor <;> linarith [ht.1,ht.2]
   obtain ⟨c₀,c₁,hn⟩:=h5 (by linarith) hv
   let v:Pt 1->ℝ:=fun y=>c₀ + c₁ * y 0
   refine ⟨r,hl,v,fun y _ =>
    analyticAt_const.add (analyticAt_const.mul ((ePr (0:Fin 1):Pt 1 →L[ℝ] ℝ).analyticAt y)),?_⟩
   intro y ⟨hy_ball,_⟩
   have hb:y 0∈Set.Ioo (x 0 - r) (x 0+r):=by
    rw [mMB,← h2 y,← h2 x,h4,abs_lt] at hy_ball
    exact ⟨by linarith [hy_ball.1],by linarith [hy_ball.2]⟩
   have h1:=hn (y 0) hb;rw [h2 y] at h1;exact h1.symm
 · have hxF:x∈frontier D:=⟨hx,by rwa [hD.interior_eq]⟩
   obtain ⟨r,ρ,⟨hl,hρ0,hgrad_ne,hρ_an,hρ_D⟩,_⟩:=hrobin x hxF
   let gρ : ℝ->ℝ:=fun t => ρ (pt t)
   have h6:ContDiff ℝ (⊤ : ℕ∞) pt:=contDiff_id.smul contDiff_const
   have hgρ_diff:∀ t∈Set.Ioo (x 0 - r) (x 0+r),HDA gρ (gradient ρ (pt t) 0) t:=by
    intro t ht
    have hy:pt t∈Metric.ball x r:=by
     rw [mMB,← h2 x,h4,abs_lt]
     exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hda:DAt ℝ ρ (pt t):=(hρ_an (pt t) hy).differentiableAt
    have hdp:HDA pt (Zc 0) t:=by
     simpa using (hasDerivAt_id t).smul_const (Zc (0:Fin 1))
    have hc:=hda.hasFDerivAt.comp_hasDerivAt t hdp
    have hge:fderiv ℝ ρ (pt t) (Zc 0)=gradient ρ (pt t) 0:=by
     have hhg:=hda.hasGradientAt
     have:=congrArg (fun L=>L (Zc 0)) (hasGradientAt_iff_hasFDerivAt.mp hhg).fderiv
     rw [this,InnerProductSpace.toDual_apply_apply,Xh]
    rwa [hge] at hc
   have hq:gradient ρ x 0 ≠ 0:=by
    intro h0
    apply hgrad_ne
    ext i;fin_cases i;exact h0
   have ho:ContinuousAt (fun t=>gradient ρ (pt t) 0) (x 0):=by
    have hρ_cd:ContDiffAt ℝ 2 ρ x :=
     (hρ_an x (mBS hl)).contDiffAt (n:=2)
    have hw:ContinuousAt (fun y=>fderiv ℝ ρ y (Zc 0)) (pt (x 0)):=by
     rw [h2 x];exact ((hρ_cd.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).continuousAt
    have he:ContinuousAt (fun t=>fderiv ℝ ρ (pt t) (Zc 0)) (x 0) :=
     hw.comp h6.continuous.continuousAt
    refine he.congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds (show x 0∈Set.Ioo (x 0 - r) (x 0+r) by
     constructor <;> linarith)] with t ht
    have hy:pt t∈Metric.ball x r:=by
     rw [mMB,← h2 x,h4,abs_lt]
     exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hda:DAt ℝ ρ (pt t):=(hρ_an (pt t) hy).differentiableAt
    have:=congrArg (fun L=>L (Zc 0)) (hasGradientAt_iff_hasFDerivAt.mp hda.hasGradientAt).fderiv
    rw [this,InnerProductSpace.toDual_apply_apply,Xh]
   rcases lt_or_gt_of_ne hq with hneg | hpos
   · have hev:∀ᶠ t in 𝓝 (x 0),gradient ρ (pt t) 0 < 0 :=
      ho.eventually (Iio_mem_nhds (by simpa [h2] using hneg))
     obtain ⟨r₁,hr₁_pos,hr₁_sub⟩:=Metric.eventually_nhds_iff.mp hev
     let r₂ : ℝ:=min (r / 2) (r₁ / 2);have hr₂_pos:0 < r₂ := lt_min (by linarith) (by linarith)
     have h8:∀ t∈Set.Ioo (x 0) (x 0+r₂),pt t∈D:=by
      intro t ht
      have hf:pt t∈Metric.ball x r:=by
       rw [mMB,← h2 x,h4,abs_lt];have:r₂ ≤ r / 2:=min_le_left _ _
       constructor <;> linarith [ht.1,ht.2]
      rw [hρ_D (pt t) hf]
      have h7:StrictAntiOn gρ (Set.Icc (x 0) t):=by
       refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
       · intro s hs
         have hsm:pt s∈Metric.ball x r:=by
          rw [mMB,← h2 x,h4,abs_lt];have:r₂ ≤ r / 2:=min_le_left _ _
          constructor <;> linarith [hs.1,hs.2,ht.2]
         exact ((hρ_an (pt s) hsm).continuousAt.comp h6.continuous.continuousAt).continuousWithinAt
       · intro s hs
         rw [interior_Icc] at hs
         have hh:s∈Set.Ioo (x 0 - r) (x 0+r):=by
          have:r₂ ≤ r / 2:=min_le_left _ _
          exact ⟨by linarith [hs.1],by linarith [hs.2,ht.2]⟩
         rw [(hgρ_diff s hh).deriv]
         apply hr₁_sub
         rw [Real.dist_eq,abs_lt];have:r₂ ≤ r₁ / 2:=min_le_right _ _
         constructor <;> linarith [hs.1,hs.2,ht.2]
      have hlt:=h7 ⟨le_rfl,lL ht.1⟩ ⟨lL ht.1,le_rfl⟩ ht.1;simpa [gρ,h2,hρ0] using hlt
     obtain ⟨c₀,c₁,hn⟩:=h5 (by linarith) h8
     let v:Pt 1->ℝ:=fun y=>c₀ + c₁ * y 0
     refine ⟨r₂,hr₂_pos,v,fun y _ =>
      analyticAt_const.add (analyticAt_const.mul ((ePr (0:Fin 1):Pt 1 →L[ℝ] ℝ).analyticAt y)),?_⟩
     intro y ⟨hy_ball,hy_cl⟩
     have h3:|y 0 - x 0| < r₂ := by
      rw [mMB,← h2 y,← h2 x,h4] at hy_ball;exact hy_ball
     have g5:x 0 ≤ y 0:=by
      by_contra hlt
      push_neg at hlt
      have h7:StrictAntiOn gρ (Set.Icc (y 0) (x 0)):=by
       refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
       · intro s hs
         have hsm:pt s∈Metric.ball x r:=by
          rw [mMB,← h2 x,h4,abs_lt];have:r₂ ≤ r / 2:=min_le_left _ _;rw [abs_lt] at h3
          constructor <;> linarith [hs.1,hs.2,h3.1]
         exact ((hρ_an (pt s) hsm).continuousAt.comp h6.continuous.continuousAt).continuousWithinAt
       · intro s hs
         rw [interior_Icc] at hs
         have hh:s∈Set.Ioo (x 0 - r) (x 0+r):=by
          have:r₂ ≤ r / 2:=min_le_left _ _;rw [abs_lt] at h3
          exact ⟨by linarith [hs.1,h3.1],by linarith [hs.2]⟩
         rw [(hgρ_diff s hh).deriv]
         apply hr₁_sub
         rw [Real.dist_eq,abs_lt];have:r₂ ≤ r₁ / 2:=min_le_right _ _;rw [abs_lt] at h3
         constructor <;> linarith [hs.1,hs.2,h3.1]
      have hpos_ρ : 0 < ρ y:=by
       have:=h7 ⟨le_rfl,lL hlt⟩ ⟨lL hlt,le_rfl⟩ hlt;simpa [gρ,h2,hρ0] using this
      have hz:y∈Metric.ball x r :=
       mBB (lT (min_le_left _ _) (by linarith)) hy_ball
      have h9:IsOpen ({z:Pt 1 | z∈Metric.ball x r∧0 < ρ z}):=by
       rw [isOpen_iff_mem_nhds];intro z ⟨hzb,hzp⟩;exact Filter.inter_mem (Metric.isOpen_ball.mem_nhds hzb) ((hρ_an z hzb).continuousAt.eventually (Ioi_mem_nhds hzp))
      obtain ⟨z,⟨hzb,hzp⟩,hzD⟩:=mem_closure_iff.mp hy_cl _ h9 ⟨hz,hpos_ρ⟩
      have:=(hρ_D z hzb).mp hzD;linarith
     rcases eq_or_lt_of_le g5 with heq | hgt
     · have hi:Tendsto (fun t:ℝ=>v (pt t)) (𝓝[>] (x 0)) (𝓝 (v x)):=by
        have hc:Continuous (fun t=>v (pt t)):=by
         dsimp [v,pt];fun_prop
        have h1:=(hc.continuousAt (x:=x 0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (x 0)));rwa [h2 x] at h1
       have hj:Tendsto (fun t:ℝ=>u (pt t)) (𝓝[>] (x 0)) (𝓝 (u x)):=by
        have huc:ContinuousWithinAt u (closure D) (pt (x 0)):=by
         rw [h2 x];exact hu1.continuousOn x hx
        have hc:=huc.comp (h6.continuous.continuousAt.continuousWithinAt (s:=Set.Ioo (x 0) (x 0+r₂))) (fun t ht=>sC (h8 t ht))
        have ha:Set.Ioo (x 0) (x 0+r₂) ∈ 𝓝[>] (x 0) :=
         Ioo_mem_nhdsGT (by linarith)
        have h1:Tendsto (fun t=>u (pt t)) (𝓝[Set.Ioo (x 0) (x 0+r₂)] (x 0)) (𝓝 (u x)):=by
         have ht:=hc.tendsto;rw [Function.comp_apply,h2 x] at ht;exact ht
        exact h1.mono_left (nhdsWithin_le_iff.mpr ha)
       have hk:(fun t=>v (pt t)) =ᶠ[𝓝[>] (x 0)] (fun t=>u (pt t)):=by
        filter_upwards [Ioo_mem_nhdsGT (by linarith:x 0 < x 0+r₂)] with t ht
        have h1:=hn t ht;simp [v,hd,h1]
       have hvx:v x=u x:=tendsto_nhds_unique (hi.congr' hk) hj
       have hyx:y=x:=by rw [← h2 y,← h2 x,heq]
       rwa [hyx]
     · have hb:y 0∈Set.Ioo (x 0) (x 0+r₂):=by
        rw [abs_lt] at h3
        exact ⟨hgt,by linarith [h3.2]⟩
       have h1:=hn (y 0) hb;rw [h2 y] at h1;exact h1.symm
   · have hev:∀ᶠ t in 𝓝 (x 0),0 < gradient ρ (pt t) 0 :=
      ho.eventually (Ioi_mem_nhds (by simpa [h2] using hpos))
     obtain ⟨r₁,hr₁_pos,hr₁_sub⟩:=Metric.eventually_nhds_iff.mp hev
     let r₂ : ℝ:=min (r / 2) (r₁ / 2);have hr₂_pos:0 < r₂ := lt_min (by linarith) (by linarith)
     have h8:∀ t∈Set.Ioo (x 0 - r₂) (x 0),pt t∈D:=by
      intro t ht
      have hf:pt t∈Metric.ball x r:=by
       rw [mMB,← h2 x,h4,abs_lt];have:r₂ ≤ r / 2:=min_le_left _ _
       constructor <;> linarith [ht.1,ht.2]
      rw [hρ_D (pt t) hf]
      have h7:StrictMonoOn gρ (Set.Icc t (x 0)):=by
       refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
       · intro s hs
         have hsm:pt s∈Metric.ball x r:=by
          rw [mMB,← h2 x,h4,abs_lt];have:r₂ ≤ r / 2:=min_le_left _ _
          constructor <;> linarith [hs.1,hs.2,ht.1]
         exact ((hρ_an (pt s) hsm).continuousAt.comp h6.continuous.continuousAt).continuousWithinAt
       · intro s hs
         rw [interior_Icc] at hs
         have hh:s∈Set.Ioo (x 0 - r) (x 0+r):=by
          have:r₂ ≤ r / 2:=min_le_left _ _
          exact ⟨by linarith [hs.1,ht.1],by linarith [hs.2]⟩
         rw [(hgρ_diff s hh).deriv]
         apply hr₁_sub
         rw [Real.dist_eq,abs_lt];have:r₂ ≤ r₁ / 2:=min_le_right _ _
         constructor <;> linarith [hs.1,hs.2,ht.1]
      have hlt:=h7 ⟨le_rfl,lL ht.2⟩ ⟨lL ht.2,le_rfl⟩ ht.2;simpa [gρ,h2,hρ0] using hlt
     obtain ⟨c₀,c₁,hn⟩:=h5 (by linarith) h8
     let v:Pt 1->ℝ:=fun y=>c₀ + c₁ * y 0
     refine ⟨r₂,hr₂_pos,v,fun y _ =>
      analyticAt_const.add (analyticAt_const.mul ((ePr (0:Fin 1):Pt 1 →L[ℝ] ℝ).analyticAt y)),?_⟩
     intro y ⟨hy_ball,hy_cl⟩
     have h3:|y 0 - x 0| < r₂ := by
      rw [mMB,← h2 y,← h2 x,h4] at hy_ball;exact hy_ball
     have g6:y 0 ≤ x 0:=by
      by_contra hgt
      push_neg at hgt
      have h7:StrictMonoOn gρ (Set.Icc (x 0) (y 0)):=by
       refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
       · intro s hs
         have hsm:pt s∈Metric.ball x r:=by
          rw [mMB,← h2 x,h4,abs_lt];have:r₂ ≤ r / 2:=min_le_left _ _;rw [abs_lt] at h3
          constructor <;> linarith [hs.1,hs.2,h3.2]
         exact ((hρ_an (pt s) hsm).continuousAt.comp h6.continuous.continuousAt).continuousWithinAt
       · intro s hs
         rw [interior_Icc] at hs
         have hh:s∈Set.Ioo (x 0 - r) (x 0+r):=by
          have:r₂ ≤ r / 2:=min_le_left _ _;rw [abs_lt] at h3
          exact ⟨by linarith [hs.1],by linarith [hs.2,h3.2]⟩
         rw [(hgρ_diff s hh).deriv]
         apply hr₁_sub
         rw [Real.dist_eq,abs_lt];have:r₂ ≤ r₁ / 2:=min_le_right _ _;rw [abs_lt] at h3
         constructor <;> linarith [hs.1,hs.2,h3.2]
      have hpos_ρ : 0 < ρ y:=by
       have:=h7 ⟨le_rfl,lL hgt⟩ ⟨lL hgt,le_rfl⟩ hgt;simpa [gρ,h2,hρ0] using this
      have hz:y∈Metric.ball x r :=
       mBB (lT (min_le_left _ _) (by linarith)) hy_ball
      have h9:IsOpen ({z:Pt 1 | z∈Metric.ball x r∧0 < ρ z}):=by
       rw [isOpen_iff_mem_nhds];intro z ⟨hzb,hzp⟩;exact Filter.inter_mem (Metric.isOpen_ball.mem_nhds hzb) ((hρ_an z hzb).continuousAt.eventually (Ioi_mem_nhds hzp))
      obtain ⟨z,⟨hzb,hzp⟩,hzD⟩:=mem_closure_iff.mp hy_cl _ h9 ⟨hz,hpos_ρ⟩
      have:=(hρ_D z hzb).mp hzD;linarith
     rcases eq_or_lt_of_le g6 with heq | hlt
     · have hi:Tendsto (fun t:ℝ=>v (pt t)) (𝓝[<] (x 0)) (𝓝 (v x)):=by
        have hc:Continuous (fun t=>v (pt t)):=by dsimp [v,pt];fun_prop
        have h1:=(hc.continuousAt (x:=x 0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Iio (x 0)));rwa [h2 x] at h1
       have hj:Tendsto (fun t:ℝ=>u (pt t)) (𝓝[<] (x 0)) (𝓝 (u x)):=by
        have huc:ContinuousWithinAt u (closure D) (pt (x 0)):=by
         rw [h2 x];exact hu1.continuousOn x hx
        have hc:=huc.comp (h6.continuous.continuousAt.continuousWithinAt (s:=Set.Ioo (x 0 - r₂) (x 0))) (fun t ht=>sC (h8 t ht))
        have ha:Set.Ioo (x 0 - r₂) (x 0) ∈ 𝓝[<] (x 0) :=
         Ioo_mem_nhdsLT (by linarith)
        have h1:Tendsto (fun t=>u (pt t)) (𝓝[Set.Ioo (x 0 - r₂) (x 0)] (x 0)) (𝓝 (u x)):=by
         have ht:=hc.tendsto;rw [Function.comp_apply,h2 x] at ht;exact ht
        exact h1.mono_left (nhdsWithin_le_iff.mpr ha)
       have hk:(fun t=>v (pt t)) =ᶠ[𝓝[<] (x 0)] (fun t=>u (pt t)):=by
        filter_upwards [Ioo_mem_nhdsLT (by linarith:x 0 - r₂ < x 0)] with t ht
        have h1:=hn t ht;simp [v,hd,h1]
       have hvx:v x=u x:=tendsto_nhds_unique (hi.congr' hk) hj
       have hyx:y=x:=by rw [← h2 y,← h2 x,heq]
       rwa [hyx]
     · have hb:y 0∈Set.Ioo (x 0 - r₂) (x 0):=by
        rw [abs_lt] at h3;exact ⟨by linarith [h3.1],hlt⟩
       have h1:=hn (y 0) hb;rw [h2 y] at h1;exact h1.symm
lemma Vr {d:ℕ} {y:Pt d} (hy:y ≠ 0) (i:Fin d):HDA (fun t:ℝ=>‖y+(t - y i)•Zc i‖) (y i / ‖y‖) (y i):=by
 have hsq:HDA (fun t:ℝ=>‖y+(t - y i)•Zc i‖ ^ 2) (2*y i) (y i):=by
  have h5:(fun t:ℝ=>‖y+(t - y i)•Zc i‖ ^ 2)=fun t=>‖y‖ ^ 2+2*(t - y i)*y i+(t - y i)^2:=by
   ext t
   rw [norm_add_sq_real,norm_smul,Wb,mul_one,rNE,sq_abs,inner_smul_right,Xh];ring
  rw [h5]
  have h1:HDA (fun t:ℝ=>t - y i) 1 (y i):=(hasDerivAt_id (y i)).sub_const (y i)
  have h2:=(h1.const_mul (2*y i)).const_add (‖y‖ ^ 2);have h3:=h1.pow 2;have h4:=h2.add h3
  have h4' : HDA (fun t:ℝ=>‖y‖ ^ 2+2*(t - y i)*y i+(t - y i)^2) (2*y i*1+((2:ℕ):ℝ)*(y i - y i)^(2 - 1)*1) (y i) :=
   h4.congr_of_eventuallyEq (Eventually.of_forall fun t=>by simp only [Pi.add_apply,Pi.pow_apply];ring)
  have hd:2*y i*1+((2:ℕ):ℝ)*(y i - y i)^(2 - 1)*1=2*y i:=by norm_num
  rwa [hd] at h4'
 have h6:‖y+(y i - y i)•Zc i‖ ^ 2 ≠ 0:=by
  simpa using pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)
 have h0:=(Real.hasDerivAt_sqrt h6).comp (y i) hsq
 change HDA (fun t:ℝ=>Real.sqrt (‖y+(t - y i)•Zc i‖ ^ 2)) _ (y i) at h0
 have heq:(fun t:ℝ=>Real.sqrt (‖y+(t - y i)•Zc i‖ ^ 2))=fun t=>‖y+(t - y i)•Zc i‖ := by
  ext t;exact Real.sqrt_sq (norm_nonneg _)
 rw [heq] at h0
 have h7:1 / (2*Real.sqrt (‖y+(y i - y i)•Zc i‖ ^ 2))*(2*y i)=y i / ‖y‖ := by
  simp only [sub_self,zero_smul,add_zero,Real.sqrt_sq (norm_nonneg y)]
  have hne:‖y‖ ≠ 0:=norm_ne_zero_iff.mpr hy
  field_simp
 rwa [h7] at h0
lemma Vc {m:ℕ} {ρ : ℝ->ℝ} (hρ_cd:ContDiff ℝ (⊤ : ℕ∞) ρ) (hρ_zero_lo:∀ s:ℝ,s ≤ 1 / 4 -> ρ s=0) (hρ_zero_hi:∀ s:ℝ,3 / 4 ≤ s -> ρ s=0):∃ ψ : P1 m->ℝ,Continuous ψ ∧ (∀ y:P1 m,3 / 4 ≤ ‖y‖ -> ψ y=0)∧(∀ (i:F1 m) (y:P1 m),
 HDA (fun t:ℝ => ψ (y+(t - y i)•Zc i)) (ρ ‖y‖ * y i) (y i)):=by
 let h:ℝ->ℝ:=fun s=>∫ t in (1:ℝ)..s,t * ρ t
 have h3:∀ s:ℝ,HDA h (s * ρ s) s:=fun s =>
  intervalIntegral.integral_hasDerivAt_right ((continuous_id.mul hρ_cd.continuous).intervalIntegrable _ _) ((continuous_id.mul hρ_cd.continuous).stronglyMeasurableAtFilter _ _) (continuous_id.mul hρ_cd.continuous).continuousAt
 have h5:∀ s:ℝ,3 / 4 ≤ s->h s=0:=by
  intro s hs;dsimp [h]
  rw [intervalIntegral.integral_congr (μ := volume) (g:=fun _=>(0:ℝ)) fun t ht=>by
   have ha:3 / 4 ≤ t:=by
    rcases Set.mem_uIcc.mp ht with ⟨h1,_⟩ | ⟨h1,_⟩ <;> linarith
   simp [hρ_zero_hi t ha],intervalIntegral.integral_zero]
 have h4:∀ s:ℝ,s ≤ 1 / 4->h s=h (1 / 4):=by
  intro s hs
  have hsub:h s - h (1 / 4)=∫ t in (1 / 4:ℝ)..s,t * ρ t:=by
   dsimp [h]
   have:=intervalIntegral.integral_add_adjacent_intervals (f:=fun t:ℝ=>t * ρ t) ((continuous_id.mul hρ_cd.continuous).intervalIntegrable (μ := volume) 1 (1 / 4)) ((continuous_id.mul hρ_cd.continuous).intervalIntegrable (μ := volume) (1 / 4) s)
   linarith
  have h0:∫ t in (1 / 4:ℝ)..s,t * ρ t=0:=by
   rw [intervalIntegral.integral_congr (μ := volume) (g:=fun _=>(0:ℝ)) fun t ht=>by
    have hb:t ≤ 1 / 4:=by
     rcases Set.mem_uIcc.mp ht with ⟨_,h2⟩ | ⟨_,h2⟩ <;> linarith
    simp [hρ_zero_lo t hb],intervalIntegral.integral_zero]
  linarith
 refine ⟨fun y=>h ‖y‖,(continuous_iff_continuousAt.mpr fun s=>(h3 s).continuousAt).comp continuous_norm,fun y hy=>h5 ‖y‖ hy,fun i y => ?_⟩
 by_cases hy0:‖y‖ < 1 / 4
 · have hev:(fun t:ℝ=>h ‖y+(t - y i)•Zc i‖) =ᶠ[𝓝 (y i)] fun _=>h (1 / 4):=by
    have h6:Continuous (fun t:ℝ=>‖y+(t - y i)•Zc i‖):=by fun_prop
    have hlt:‖y+(y i - y i)•Zc i‖ < 1 / 4:=by simpa using hy0
    filter_upwards [h6.continuousAt.eventually (Iio_mem_nhds hlt)] with t ht
    exact h4 _ (lL ht)
   have hd0:HDA (fun t:ℝ=>h ‖y+(t - y i)•Zc i‖) 0 (y i) :=
    (hasDerivAt_const (y i) (h (1 / 4))).congr_of_eventuallyEq hev
   have h8 : ρ ‖y‖ * y i=0:=by rw [hρ_zero_lo ‖y‖ (lL hy0),zero_mul]
   rwa [h8]
 · push_neg at hy0
   have h7:y ≠ 0:=norm_ne_zero_iff.mp (by linarith);have h1:=Vr h7 i
   have hz0:‖y+(y i - y i)•Zc i‖ = ‖y‖ := by simp
   have h9:HDA h (‖y‖ * ρ ‖y‖) ‖y+(y i - y i)•Zc i‖ := by
    rw [hz0];exact h3 ‖y‖
   have h2:=h9.comp (y i) h1
   have hc:‖y‖ * ρ ‖y‖ * (y i / ‖y‖) = ρ ‖y‖ * y i:=by
    have hne:‖y‖ ≠ 0:=norm_ne_zero_iff.mpr h7
    field_simp
   change HDA (fun t:ℝ=>h ‖y+(t - y i)•Zc i‖) (‖y‖ * ρ ‖y‖ * (y i / ‖y‖)) (y i) at h2
   rwa [hc] at h2
lemma Xp {m:ℕ} {D:Set (P1 m)} (hD:IsOpen D)
 {u:P1 m->ℝ} (hu2:CDO ℝ 2 u D)
 (hharm:∀ x∈D,InnerProductSpace.laplacianWithin u D x=0)
 {ρ : ℝ->ℝ} (hρ_cd:ContDiff ℝ (⊤ : ℕ∞) ρ)
 (hρ_zero_lo:∀ s:ℝ,s ≤ 1 / 4 -> ρ s=0)
 (hρ_zero_hi:∀ s:ℝ,3 / 4 ≤ s -> ρ s=0)
 {x:P1 m} {t:ℝ}
 (hsub_cl:∀ y∈closure (Z5 (d:=m+1) (1:ℝ)),x+t•y∈D) :
 ∫ y in Z5 (1:ℝ),ρ ‖y‖ * ∑ i:F1 m,Z0 i u (x+t•y)*y i=0:=by
 obtain ⟨ψ,hψ_cont,hψ_zero,hψ_pderiv⟩:=Vc hρ_cd hρ_zero_lo hρ_zero_hi
 have h4:MeasurableSet (Z5 (d:=m+1) (1:ℝ)):=Z4 _ _;have hK1:IsCompact (closure (Z5 (d:=m+1) (1:ℝ))) :=
  Zj (fun _:F1 m=>by norm_num:∀ _,(-1:ℝ) < 1)
 have h5:Continuous (fun y:P1 m=>x+t•y):=by fun_prop
 have h2:∀ i:F1 m,COn (fun y=>Z0 i u (x+t•y)) (closure (Z5 1)):=by
  intro i
  have h1:COn (Z0 i u) D:=fun z hz =>
   (((hu2.contDiffAt (hD.mem_nhds hz)).fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).continuousAt.continuousWithinAt
  exact h1.comp h5.continuousOn fun y hy=>hsub_cl y hy
 have h0:∀ i:F1 m,COn (fun y=>Z0 i (Z0 i u) (x+t•y)) (closure (Z5 1)):=by
  intro i
  have h1:COn (Z0 i (Z0 i u)) D:=by
   intro z hz;have hcd:=hu2.contDiffAt (hD.mem_nhds hz);have hf:ContDiffAt ℝ 1 (Z0 i u) z :=
    (hcd.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const
   exact ((hf.fderiv_right (m:=0) (by norm_num)).clm_apply contDiffAt_const).continuousAt.continuousWithinAt
  exact h1.comp h5.continuousOn fun y hy=>hsub_cl y hy
 have h6:(∫ y in Z5 (1:ℝ),ρ ‖y‖ * ∑ i:F1 m,Z0 i u (x+t•y)*y i)=∑ i:F1 m,∫ y in Z5 (1:ℝ),(ρ ‖y‖ * y i)*Z0 i u (x+t•y):=by
  rw [← iFS]
  · refine sIC h4 fun y _ => ?_
    rw [Finset.mul_sum];refine fSC rfl fun i _=>by ring
  · intro i _
    have hc:COn (fun y=>(ρ ‖y‖ * y i)*Z0 i u (x+t•y)) (closure (Z5 1)) :=
     ((hρ_cd.continuous.comp continuous_norm).mul (ePr i).continuous).continuousOn.mul (h2 i)
    exact (hc.integrableOn_compact hK1).mono_set sC
 rw [h6]
 have h3:∀ i:F1 m,∫ y in Z5 (1:ℝ),(ρ ‖y‖ * y i)*Z0 i u (x+t•y) = - ∫ y in Z5 (1:ℝ),ψ y*(t*Z0 i (Z0 i u) (x+t•y)):=by
  intro i
  have hg:=V0 i (a:=fun _ => -1) (b:=fun _=>1) (fun _=>by norm_num) (f := ψ) (g:=fun y=>Z0 i u (x+t•y)) (f' := fun y => ρ ‖y‖ * y i) (g' := fun y=>t*Z0 i (Z0 i u) (x+t•y)) hψ_cont.continuousOn (h2 i) ((hρ_cd.continuous.comp continuous_norm).mul
   (ePr i).continuous).continuousOn
   (continuousOn_const.mul (h0 i))
   (fun y _=>hψ_pderiv i y)
   (fun y hy=>by
    have hyD:=hsub_cl y (sC hy)
    have h7:DAt ℝ (Z0 i u) (x+t•y):=by
     have hcd:=hu2.contDiffAt (hD.mem_nhds hyD);exact ((hcd.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by simp)
    have ha:HDA (fun s:ℝ=>x+t•(y+(s - y i)•Zc i)) (t•Zc i) (y i):=by
     have h1:HDA (fun s:ℝ=>y+(s - y i)•Zc i) (Zc i) (y i):=by
      simpa using (((hasDerivAt_id (y i)).sub_const (y i)).smul_const (Zc i)).const_add y
     exact (h1.const_smul t).const_add x
    have hy0:x+t•(y+(y i - y i)•Zc i)=x+t•y:=by simp
    have hfd:HasFDerivAt (Z0 i u) (fderiv ℝ (Z0 i u) (x+t•y)) (x+t•(y+(y i - y i)•Zc i)):=by
     rw [hy0];exact h7.hasFDerivAt
    have hc:=hfd.comp_hasDerivAt (y i) ha
    change HDA (fun s:ℝ=>Z0 i u (x+t•(y+(s - y i)•Zc i))) ((fderiv ℝ (Z0 i u) (x+t•y)) (t•Zc i)) (y i) at hc
    rwa [map_smul,sEM] at hc)
  have hb:∀ y' ∈ Set.univ.pi (fun _:Fin m=>Set.Ioo (-1:ℝ) 1),ψ (Za i 1 y')*Z0 i u (x+t•Za i 1 y') - ψ (Za i (-1) y')*Z0 i u (x+t•Za i (-1) y')=0:=by
   intro y' _
   have h8:3 / 4 ≤ ‖Za i 1 y'‖ := by
    have h:=PiLp.norm_apply_le (Za i 1 y') i;rw [Yu,rNE,abs_one] at h;linarith
   have h9:3 / 4 ≤ ‖Za i (-1) y'‖ := by
    have h:=PiLp.norm_apply_le (Za i (-1) y') i;rw [Yu,rNE,abs_neg,abs_one] at h;linarith
   rw [hψ_zero _ h8,hψ_zero _ h9];ring
  change ∫ y in Ze (fun _ => -1) (fun _=>1),(ρ ‖y‖ * y i)*Z0 i u (x+t•y)=_
  rw [hg,setIntegral_eq_zero_of_forall_eq_zero hb,zero_sub];rfl
 have hd:∑ i:F1 m,(- ∫ y in Z5 (1:ℝ),ψ y*(t*Z0 i (Z0 i u) (x+t•y))) = - ∫ y in Z5 (1:ℝ),ψ y*(t*∑ i:F1 m,Z0 i (Z0 i u) (x+t•y)):=by
  rw [Finset.sum_neg_distrib,← iFS]
  · congr 1
    refine sIC h4 fun y _ => ?_
    rw [Finset.mul_sum,Finset.mul_sum]
  · intro i _
    have hc:COn (fun y => ψ y*(t*Z0 i (Z0 i u) (x+t•y))) (closure (Z5 1)) :=
     hψ_cont.continuousOn.mul (continuousOn_const.mul (h0 i))
    exact (hc.integrableOn_compact hK1).mono_set sC
 rw [fSC rfl fun i _=>h3 i,hd]
 have he:∀ y∈Z5 (1:ℝ),ψ y*(t*∑ i:F1 m,Z0 i (Z0 i u) (x+t•y))=0:=by
  intro y hy;have hyD:=hsub_cl y (sC hy);rw [← Yp hD hu2 hyD,hharm _ hyD,mZ,mZ]
 rw [setIntegral_eq_zero_of_forall_eq_zero he,neg_zero]
lemma Ws {m:ℕ} {D:Set (P1 m)} (hD:IsOpen D)
 {u:P1 m->ℝ} (hu2:CDO ℝ 2 u D)
 (hharm:∀ x∈D,InnerProductSpace.laplacianWithin u D x=0)
 {ρ : ℝ->ℝ} (hρ_cd:ContDiff ℝ (⊤ : ℕ∞) ρ)
 (hρ_zero_lo:∀ s:ℝ,s ≤ 1 / 4 -> ρ s=0)
 (hρ_zero_hi:∀ s:ℝ,3 / 4 ≤ s -> ρ s=0)
 (hρ_int:∫ y:P1 m in Z5 (1:ℝ),ρ ‖y‖ = 1)
 {x₀ : P1 m} {R ε : ℝ} (hR_pos:0 < R) (hballR:Metric.ball x₀ R ⊆ D)
 (hε_pos:0 < ε) (hε_mul : ε * Real.sqrt ((m+1:ℕ):ℝ)=R / 4)
 {x:P1 m} (hx:x∈Metric.ball x₀ (ε / 2)) :
 u x=∫ y in Z5 (1:ℝ),ρ ‖y‖ * u (x + ε • y):=by
 have h3:MeasurableSet (Z5 (d:=m+1) (1:ℝ)):=Z4 _ _;have hK1:IsCompact (closure (Z5 (d:=m+1) (1:ℝ))) :=
  Zj (fun _:F1 m=>by norm_num:∀ _,(-1:ℝ) < 1)
 have h5:volume (Z5 (d:=m+1) (1:ℝ)) ≠ ⊤ :=
  (lt_of_le_of_lt (measure_mono sC) hK1.measure_lt_top).ne
 have h0:∀ t∈Set.Icc (0:ℝ) ε,∀ y∈closure (Z5 (1:ℝ)),x+t•y∈D:=by
  intro t ht y hy
  apply hballR
  rw [mMB,dist_eq_norm]
  have hk:∀ i,y i∈Set.Icc (-1:ℝ) 1:=by
   unfold Z5 at hy
   rwa [Zb (fun _=>by norm_num:∀ _:F1 m,(-1:ℝ) < 1)] at hy
  have hy_norm:‖y‖ ≤ Real.sqrt ((m+1:ℕ):ℝ):=by
   rw [EuclideanSpace.norm_eq]
   refine rSL ?_
   calc
    ∑ i:F1 m,‖y i‖ ^ 2 ≤ ∑ _i:F1 m,(1:ℝ):=by
     refine fSLS fun i _ => ?_
     have hi:=hk i;rw [rNE,sq_abs]
     nlinarith [hi.1,hi.2]
    _=((m+1:ℕ):ℝ):=by simp
  have hx_dist:‖x - x₀‖ < ε / 2:=by simpa [mMB,dist_eq_norm] using hx
  have hsq_ge:(1:ℝ) ≤ Real.sqrt ((m+1:ℕ):ℝ):=by
   rw [Real.le_sqrt (by norm_num) (by positivity)];norm_cast;omega
  have hε_le : ε ≤ R / 4:=by nlinarith
  calc
   ‖x+t•y - x₀‖ = ‖(x - x₀)+t•y‖ := by congr 1;abel
   _ ≤ ‖x - x₀‖ + ‖t•y‖ := norm_add_le _ _
   _=‖x - x₀‖ + |t| * ‖y‖ := by rw [norm_smul,rNE]
   _ ≤ ‖x - x₀‖ + ε * Real.sqrt ((m+1:ℕ):ℝ):=by
    rw [aON ht.1];gcongr;exact ht.2
   _ < ε / 2+R / 4:=by linarith
   _ < R:=by linarith
 let F:ℝ->ℝ:=fun t=>∫ y in Z5 (1:ℝ),ρ ‖y‖ * u (x+t•y)
 have hF0:F 0=u x:=by
  simp [F,MeasureTheory.integral_mul_const,hρ_int]
 have h7:IsCompact (Set.Icc (0:ℝ) ε ×ˢ closure (Z5 (d:=m+1) (1:ℝ))) :=
  isCompact_Icc.prod hK1
 have h2:∀ s:ℝ,Continuous (fun y:P1 m=>x+s•y):=fun s=>by fun_prop
 have he:COn F (Set.Icc 0 ε):=by
  have hm:COn (fun p:ℝ × P1 m => ρ ‖p.2‖ * u (x+p.1•p.2)) (Set.Icc 0 ε ×ˢ closure (Z5 (1:ℝ))):=by
   refine (hρ_cd.continuous.comp (continuous_norm.comp continuous_snd)).continuousOn.mul ?_
   exact hu2.continuousOn.comp (by fun_prop:Continuous fun p:ℝ × P1 m=>x+p.1•p.2).continuousOn fun p hp=>h0 p.1 hp.1 p.2 hp.2
  obtain ⟨M,hM⟩:=h7.exists_bound_of_continuousOn hm
  intro t ht
  refine MeasureTheory.continuousWithinAt_of_dominated (F:=fun s (y:P1 m) => ρ ‖y‖ * u (x+s•y)) (μ := volume.restrict (Z5 (d:=m+1) (1:ℝ))) (bound:=fun _:P1 m=>M) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hc:COn (fun y => ρ ‖y‖ * u (x+s•y)) (closure (Z5 1)) :=
     (hρ_cd.continuous.comp continuous_norm).continuousOn.mul (hu2.continuousOn.comp (h2 s).continuousOn fun y hy=>h0 s hs y hy)
    exact (hc.mono sC).aestronglyMeasurable h3
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [aRM h3] with y hy
    exact hM (s,y) ⟨hs,sC hy⟩
  · exact integrableOn_const (hs:=h5)
  · filter_upwards [aRM h3] with y hy
    have ha:ContinuousAt (fun s:ℝ => ρ ‖y‖ * u (x+s•y)) t :=
     continuousAt_const.mul (ContinuousAt.comp (g:=u) (f:=fun s:ℝ=>x+s•y) (hu2.continuousOn.continuousAt (hD.mem_nhds (h0 t ht y (sC hy)))) (by fun_prop))
    exact ha.continuousWithinAt
 have hb:∀ t∈Set.Ioo (0:ℝ) ε,HDA F 0 t:=by
  intro t ht;have h8:Set.Ioo (0:ℝ) ε ∈ 𝓝 t:=isOpen_Ioo.mem_nhds ht
  have hf:COn (fun p:ℝ × P1 m =>
   ρ ‖p.2‖ * ∑ i:F1 m,Z0 i u (x+p.1•p.2)*p.2 i)
   (Set.Icc 0 ε ×ˢ closure (Z5 (1:ℝ))):=by
   refine (hρ_cd.continuous.comp (continuous_norm.comp continuous_snd)).continuousOn.mul ?_
   refine continuousOn_finset_sum _ fun i _ => ?_
   have h4:COn (Z0 i u) D:=by
    intro z hz;have hcd:=hu2.contDiffAt (hD.mem_nhds hz);exact ((hcd.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).continuousAt.continuousWithinAt
   exact (h4.comp (by fun_prop:Continuous fun p:ℝ × P1 m=>x+p.1•p.2).continuousOn fun p hp=>h0 p.1 hp.1 p.2 hp.2).mul ((ePr i).continuous.comp continuous_snd).continuousOn
  obtain ⟨Md,hMd⟩:=h7.exists_bound_of_continuousOn hf
  have hg:∀ᶠ s in 𝓝 t,aM (fun y:P1 m => ρ ‖y‖ * u (x+s•y)) (volume.restrict (Z5 (d:=m+1) (1:ℝ))):=by
   filter_upwards [h8] with s hs
   have hc:COn (fun y:P1 m => ρ ‖y‖ * u (x+s•y)) (closure (Z5 1)) :=
    (hρ_cd.continuous.comp continuous_norm).continuousOn.mul (hu2.continuousOn.comp (h2 s).continuousOn fun y hy=>h0 s (ioS hs) y hy)
   exact (hc.mono sC).aestronglyMeasurable h3
  have hn:Integrable (fun y:P1 m => ρ ‖y‖ * u (x+t•y)) (volume.restrict (Z5 (d:=m+1) (1:ℝ))):=by
   have hc:COn (fun y:P1 m => ρ ‖y‖ * u (x+t•y)) (closure (Z5 1)) :=
    (hρ_cd.continuous.comp continuous_norm).continuousOn.mul (hu2.continuousOn.comp (h2 t).continuousOn fun y hy=>h0 t (ioS ht) y hy)
   exact (hc.integrableOn_compact hK1).mono_set sC
  have hd:aM (fun y:P1 m => ρ ‖y‖ * ∑ i:F1 m,Z0 i u (x+t•y)*y i) (volume.restrict (Z5 (d:=m+1) (1:ℝ))):=by
   have hc:COn (fun y:P1 m => ρ ‖y‖ * ∑ i:F1 m,Z0 i u (x+t•y)*y i) (closure (Z5 (d:=m+1) (1:ℝ))):=by
    refine (hρ_cd.continuous.comp continuous_norm).continuousOn.mul ?_
    refine continuousOn_finset_sum _ fun i _ => ?_
    have h4:COn (Z0 i u) D:=fun z hz =>
     (((hu2.contDiffAt (hD.mem_nhds hz)).fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).continuousAt.continuousWithinAt
    exact (h4.comp (h2 t).continuousOn fun y hy=>h0 t (ioS ht) y hy).mul (ePr i).continuous.continuousOn
   exact (hc.mono sC).aestronglyMeasurable h3
  have ho:∀ᵐ y ∂(volume.restrict (Z5 (d:=m+1) (1:ℝ))),∀ s∈Set.Ioo (0:ℝ) ε,‖ρ ‖y‖ * ∑ i:F1 m,Z0 i u (x+s•y)*y i‖ ≤ Md:=by
   filter_upwards [aRM h3] with y hy s hs
   exact hMd (s,y) ⟨ioS hs,sC hy⟩
  have hh:Integrable (fun _:P1 m=>Md) (volume.restrict (Z5 (d:=m+1) (1:ℝ))) :=
   integrableOn_const (hs:=h5)
  have h6:∀ᵐ y ∂(volume.restrict (Z5 (d:=m+1) (1:ℝ))),∀ s∈Set.Ioo (0:ℝ) ε,HDA (fun r:ℝ => ρ ‖y‖ * u (x+r•y)) (ρ ‖y‖ * ∑ i:F1 m,Z0 i u (x+s•y)*y i) s:=by
   filter_upwards [aRM h3] with y hy s hs
   have hdu:DAt ℝ u (x+s•y) :=
    (hu2.contDiffAt (hD.mem_nhds (h0 s (ioS hs) y (sC hy)))).differentiableAt (by simp)
   have hl:HDA (fun r:ℝ=>x+r•y) y s:=by
    simpa using ((hasDerivAt_id s).smul_const y).const_add x
   have ha:=(hdu.hasFDerivAt.comp_hasDerivAt s hl).const_mul (ρ ‖y‖)
   have hr:fderiv ℝ u (x+s•y) y=∑ i:F1 m,Z0 i u (x+s•y)*y i:=by
    have hq:=Wc y
    rw [show fderiv ℝ u (x+s•y) y=fderiv ℝ u (x+s•y) (∑ i:F1 m,y i•Zc i) by rw [← hq]]
    simp only [map_sum,map_smul,sEM,Z0]
    exact fSC rfl fun i _=>mul_comm _ _
   rwa [hr] at ha
  have hj:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Z5 (d:=m+1) (1:ℝ))) (F:=fun s y => ρ ‖y‖ * u (x+s•y)) (F' := fun s y => ρ ‖y‖ * ∑ i:F1 m,Z0 i u (x+s•y)*y i) (bound:=fun _=>Md) h8 hg hn hd ho hh h6
  have h9:∫ y in Z5 (1:ℝ),ρ ‖y‖ * ∑ i:F1 m,Z0 i u (x+t•y)*y i=0 :=
   Xp hD hu2 hharm hρ_cd hρ_zero_lo hρ_zero_hi (h0 t (ioS ht))
  have hdF:=hj.2;rwa [h9] at hdF
 obtain ⟨c,_,hc⟩:=exists_hasDerivAt_eq_slope F (fun _=>(0:ℝ)) hε_pos he (fun t ht=>hb t ht)
 have hFe:F ε = F 0:=by
  have h1:(F ε - F 0) / (ε - 0)=0:=hc.symm;rw [div_eq_zero_iff] at h1
  rcases h1 with hsub | hden
  · linarith
  · linarith
 rw [hF0] at hFe;exact hFe.symm
lemma Xa {m:ℕ} {D:Set (P1 m)} (hD:IsOpen D)
 {u:P1 m->ℝ} (hu2:CDO ℝ 2 u D)
 (hharm:∀ x∈D,InnerProductSpace.laplacianWithin u D x=0) :
 CDO ℝ (⊤ : ℕ∞) u D:=by
 classical
 let B:ContDiffBump (1 / 2:ℝ):=⟨1 / 8,1 / 4,by norm_num,by norm_num⟩
 have hf:ContDiff ℝ (⊤ : ℕ∞) (B:ℝ->ℝ):=B.contDiff
 have h6:∀ s:ℝ,s ≤ 1 / 4->B s=0:=fun s hs =>
  B.zero_of_le_dist (by rw [Real.dist_eq,abs_of_nonpos (by linarith)];linarith)
 have h7:∀ s:ℝ,3 / 4 ≤ s->B s=0:=fun s hs =>
  B.zero_of_le_dist (by rw [Real.dist_eq,aON (by linarith)];linarith)
 let I:ℝ:=∫ y:P1 m in Z5 (1:ℝ),B ‖y‖
 have hj:0 < I:=by
  let y₀ : P1 m:=(1 / 2:ℝ)•Zc 0
  have hy₀_norm:‖y₀‖ = 1 / 2:=by
   rw [norm_smul,Wb,mul_one,rNE,aOP (by norm_num)]
  have h2:Metric.ball y₀ (1 / 8) ⊆ Z5 (1:ℝ):=by
   intro y hy i
   have h8:‖y - y₀‖ < 1 / 8:=by simpa [mMB,dist_eq_norm] using hy
   have hk:|y i - y₀ i| < 1 / 8 :=
    lt_of_le_of_lt (by simpa [rNE] using PiLp.norm_apply_le (y - y₀) i) h8
   have hy₀i:|y₀ i| ≤ 1 / 2:=by
    by_cases hi:i=0
    · subst hi;simp [y₀]
    · simp [y₀,hi]
   rw [abs_lt] at hk;rw [abs_le] at hy₀i
   exact ⟨by linarith,by linarith⟩
  have hl:∀ y∈Metric.ball y₀ (1 / 8),(1:ℝ) ≤ B ‖y‖ := by
   intro y hy
   have h8:‖y - y₀‖ < 1 / 8:=by simpa [mMB,dist_eq_norm] using hy
   have hnd:|‖y‖ - 1 / 2| ≤ 1 / 8:=by
    rw [← hy₀_norm];exact lL (lt_of_le_of_lt (abs_norm_sub_norm_le y y₀) h8)
   have hr:‖y‖ ∈ Metric.closedBall (1 / 2:ℝ) (1 / 8):=by
    simpa [Metric.mem_closedBall,Real.dist_eq] using hnd
   rw [B.one_of_mem_closedBall hr]
  have h9:IOn (fun y:P1 m=>B ‖y‖) (Z5 (1:ℝ)):=by
   have hc:Continuous (fun y:P1 m=>B ‖y‖):=hf.continuous.comp continuous_norm
   exact (hc.continuousOn.integrableOn_compact (Zj (fun _=>by norm_num:∀ _:F1 m,(-1:ℝ) < 1))).mono_set sC
  have hmeas_pos:0 < volume.real (Metric.ball y₀ (1 / 8)) :=
   ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume ⟨y₀,mBS (by norm_num)⟩).ne' measure_ball_lt_top.ne
  have hle1:volume.real (Metric.ball y₀ (1 / 8)) ≤ ∫ y in Metric.ball y₀ (1 / 8),B ‖y‖ := by
   have hc1:IOn (fun _:P1 m=>(1:ℝ)) (Metric.ball y₀ (1 / 8)) :=
    integrableOn_const (hs:=measure_ball_lt_top.ne)
   have ho:=sMO hc1 (h9.mono_set h2) Metric.isOpen_ball.measurableSet hl;simpa [MeasureTheory.setIntegral_const] using ho
  have hle2:∫ y in Metric.ball y₀ (1 / 8),B ‖y‖ ≤ I :=
   sMS h9 (ae_of_all _ fun _=>B.nonneg) (Eventually.of_forall h2)
  linarith
 let ρ : ℝ->ℝ:=fun s=>I⁻¹ * B s
 have hρ_cd:ContDiff ℝ (⊤ : ℕ∞) ρ := contDiff_const.mul hf
 have hρ_zero_lo:∀ s:ℝ,s ≤ 1 / 4 -> ρ s=0:=fun s hs=>by simp [ρ,h6 s hs]
 have hρ_zero_hi:∀ s:ℝ,3 / 4 ≤ s -> ρ s=0:=fun s hs=>by simp [ρ,h7 s hs]
 have hρ_int:∫ y:P1 m in Z5 (1:ℝ),ρ ‖y‖ = 1:=by
  simp only [ρ,iCM]
  exact inv_mul_cancel₀ hj.ne'
 intro x₀ hx₀
 obtain ⟨R,hn,h3⟩:=Metric.isOpen_iff.mp hD x₀ hx₀
 let ε : ℝ:=R / (4*Real.sqrt ((m+1:ℕ):ℝ))
 have hε_pos:0 < ε := by positivity
 have hε_mul : ε * Real.sqrt ((m+1:ℕ):ℝ)=R / 4:=by dsimp [ε];field_simp
 have ht:∀ x∈Metric.ball x₀ (ε / 2),u x=∫ y in Z5 (1:ℝ),ρ ‖y‖ * u (x + ε • y):=fun x hx =>
  Ws hD hu2 hharm hρ_cd hρ_zero_lo hρ_zero_hi hρ_int hn h3 hε_pos hε_mul hx
 let Bcut:ContDiffBump x₀ := ⟨3 * ε / 2,2 * ε,by positivity,by linarith⟩
 let h0:P1 m->ℝ:=fun w=>if w∈D then Bcut w*u w else 0
 have h4:Continuous h0:=by
  rw [continuous_iff_continuousAt];intro w
  by_cases hw:w∈Metric.ball x₀ (2 * ε)
  · have hwD:w∈D:=h3 (mBB (by
     have h1:(1:ℝ) ≤ Real.sqrt ((m+1:ℕ):ℝ):=by
      rw [Real.le_sqrt (by norm_num) (by positivity)];norm_cast;omega
     have : ε ≤ R / 4:=by
      dsimp [ε];rw [div_le_div_iff₀ (by positivity) (by norm_num)];nlinarith
     linarith) hw)
    have hev:h0 =ᶠ[𝓝 w] fun z=>Bcut z*u z:=by
     filter_upwards [hD.mem_nhds hwD] with z hz
     simp [h0,hz]
    exact (((Bcut.contDiff (n:=(⊤ : ℕ∞))).continuous.continuousAt).mul (hu2.continuousOn.continuousAt (hD.mem_nhds hwD))).congr hev.symm
  · have hg:2 * ε ≤ dist w x₀ := by simpa [mMB,not_lt] using hw
    have hzero:h0 w=0:=by
     simp only [h0];split_ifs
     · rw [Bcut.zero_of_le_dist hg,zero_mul]
     · rfl
    by_cases hwD:w∈D
    · have hev:h0 =ᶠ[𝓝 w] fun z=>Bcut z*u z:=by
       filter_upwards [hD.mem_nhds hwD] with z hz;simp [h0,hz]
      exact (((Bcut.contDiff (n:=(⊤ : ℕ∞))).continuous.continuousAt).mul (hu2.continuousOn.continuousAt (hD.mem_nhds hwD))).congr hev.symm
    · have hev:h0 =ᶠ[𝓝 w] fun _=>(0:ℝ):=by
       have ha:2 * ε < dist w x₀ := by
        rcases eq_or_lt_of_le hg with heq | hlt
        · exfalso;apply hwD;apply h3
          rw [mMB,← heq]
          have h1:(1:ℝ) ≤ Real.sqrt ((m+1:ℕ):ℝ):=by
           rw [Real.le_sqrt (by norm_num) (by positivity)];norm_cast;omega
          have : ε ≤ R / 4:=by
           dsimp [ε];rw [div_le_div_iff₀ (by positivity) (by norm_num)];nlinarith
          linarith
        · exact hlt
       filter_upwards [(isOpen_Ioi.preimage (continuous_id.dist cC)).mem_nhds ha] with z hz
       have hz' : 2 * ε ≤ dist z x₀ := lL hz;simp only [h0];split_ifs
       · rw [Bcut.zero_of_le_dist hz',zero_mul]
       · rfl
      exact continuousAt_const.congr hev.symm
 let ρ_ε : P1 m->ℝ:=fun z => ε⁻¹ ^ (m+1) * ρ (‖z‖ / ε)
 have hρε_cd:ContDiff ℝ (⊤ : ℕ∞) ρ_ε := by
  rw [contDiff_iff_contDiffAt];intro z
  by_cases hz:‖z‖ < ε / 4
  · have hev : ρ_ε =ᶠ[𝓝 z] fun _=>(0:ℝ):=by
     filter_upwards [(isOpen_Iio.preimage continuous_norm).mem_nhds hz] with w hw
     have hw' : ‖w‖ < ε / 4:=hw
     have hlt:‖w‖ / ε ≤ 1 / 4:=by rw [div_le_iff₀ hε_pos];linarith
     simp [ρ_ε,hρ_zero_lo _ hlt]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push_neg at hz
    have hne:z ≠ 0:=norm_ne_zero_iff.mp (ne_of_gt (by linarith));exact contDiffAt_const.mul (hρ_cd.contDiffAt.comp _ ((contDiffAt_norm (𝕜 := ℝ) hne).div_const ε))
 have hρε_cs:HasCompactSupport ρ_ε := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:P1 m) ε) ?_
  intro z hz;rw [Function.mem_support] at hz;rw [Metric.mem_closedBall,dist_zero_right]
  by_contra hgt;push_neg at hgt
  apply hz
  have hge:3 / 4 ≤ ‖z‖ / ε := by rw [le_div_iff₀ hε_pos];linarith
  simp [ρ_ε,hρ_zero_hi _ hge]
 have hb:ContDiff ℝ (⊤ : ℕ∞) (ρ_ε ⋆[ContinuousLinearMap.mul ℝ ℝ,volume] h0) :=
  hρε_cs.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hρε_cd h4.locallyIntegrable
 have hd:∀ x∈Metric.ball x₀ (ε / 2),(ρ_ε ⋆[ContinuousLinearMap.mul ℝ ℝ,volume] h0) x=u x:=by
  intro x hx;rw [ht x hx,MeasureTheory.convolution_def];simp only [ContinuousLinearMap.mul_apply']
  have hh:=MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := volume) (fun t:P1 m => ρ_ε t*h0 (x - t)) ε (hR:=lL hε_pos)
  have hu:Module.finrank ℝ (P1 m)=m+1:=by simp
  rw [hu] at hh
  have h1:(∫ t:P1 m,ρ_ε t*h0 (x - t))=∫ y:P1 m,ρ ‖y‖ * h0 (x - ε • y):=by
   have hε_ne : ε ^ (m+1) ≠ 0:=pow_ne_zero _ hε_pos.ne'
   have he:∫ y:P1 m,ρ_ε (ε • y)*h0 (x - ε • y)=(ε ^ (m+1))⁻¹ * ∫ t:P1 m,ρ_ε t*h0 (x - t):=by
    simpa [sEM] using hh
   have hp:(fun y:P1 m => ρ_ε (ε • y)*h0 (x - ε • y))=fun y=>(ε ^ (m+1))⁻¹ * (ρ ‖y‖ * h0 (x - ε • y)):=by
    ext y
    simp only [ρ_ε,norm_smul,rNE,aOP hε_pos,mul_div_cancel_left₀ _ hε_pos.ne',inv_pow,mul_assoc]
   rw [hp,iCM] at he;exact mul_left_cancel₀ (inv_ne_zero hε_ne) he.symm
  rw [h1]
  have hv:(∫ y:P1 m,ρ ‖y‖ * h0 (x - ε • y))=∫ y:P1 m,ρ ‖y‖ * h0 (x + ε • y):=by
   have:=MeasureTheory.integral_neg_eq_self (fun y:P1 m => ρ ‖y‖ * h0 (x - ε • y)) volume
   simpa [norm_neg,smul_neg,sub_neg_eq_add] using this.symm
  rw [hv];rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Z5 (1:ℝ))]
  · refine sIC (Z4 _ _) fun y hy => ?_
    by_cases hy34:3 / 4 ≤ ‖y‖
    · simp [hρ_zero_hi ‖y‖ hy34]
    · push_neg at hy34
      have h5:x + ε • y∈Metric.closedBall x₀ (3 * ε / 2):=by
       rw [Metric.mem_closedBall,dist_eq_norm]
       have hx_d:‖x - x₀‖ < ε / 2:=by simpa [mMB,dist_eq_norm] using hx
       calc
        ‖x + ε • y - x₀‖ = ‖(x - x₀) + ε • y‖ := by congr 1;abel
        _ ≤ ‖x - x₀‖ + ‖ε • y‖ := norm_add_le _ _
        _=‖x - x₀‖ + ε * ‖y‖ := by rw [norm_smul,rNE,aOP hε_pos]
        _ ≤ ε / 2 + ε * (3 / 4):=by linarith [mL (lL hy34) (lL hε_pos)]
        _ ≤ 3 * ε / 2:=by linarith
      have hm:x + ε • y∈D:=h3 (Metric.closedBall_subset_ball (by
       have h1:(1:ℝ) ≤ Real.sqrt ((m+1:ℕ):ℝ):=by
        rw [Real.le_sqrt (by norm_num) (by positivity)];norm_cast;omega
       have : ε ≤ R / 4:=by
        dsimp [ε];rw [div_le_div_iff₀ (by positivity) (by norm_num)];nlinarith
       linarith) h5)
      simp [h0,hm,Bcut.one_of_mem_closedBall h5]
  · intro y hy
    have hge1:1 ≤ ‖y‖ := by
     by_contra hlt;push_neg at hlt
     apply hy
     intro i
     have hi:|y i| < 1:=lt_of_le_of_lt (by simpa [rNE] using PiLp.norm_apply_le y i) hlt
     rw [abs_lt] at hi;exact hi
    simp [hρ_zero_hi ‖y‖ (by linarith)]
 have hq:u =ᶠ[𝓝 x₀] (ρ_ε ⋆[ContinuousLinearMap.mul ℝ ℝ,volume] h0):=by
  filter_upwards [Metric.isOpen_ball.mem_nhds (mBS (by positivity:0 < ε / 2))] with x hx
  exact (hd x hx).symm
 exact (hb.contDiffAt.congr_of_eventuallyEq hq).contDiffWithinAt
lemma Xx (n:ℕ):(n:ℝ)^n ≤ Real.exp 1^n*(n.factorial:ℝ):=by
 induction n with
 | zero=>simp
 | succ n ih =>
  rcases n with _ | k
  · simp only [Nat.zero_add,Nat.cast_one,one_pow,pow_one,Nat.factorial_one,mul_one]
    linarith [Real.add_one_le_exp (1:ℝ)]
  · set m:ℕ:=k+1 with hm_def
    have h0:(0:ℝ) < (m:ℝ):=by positivity
    have h2:((m+1:ℝ) / (m:ℝ))^m ≤ Real.exp 1:=by
     have h1:(m+1:ℝ) / (m:ℝ)=1+(m:ℝ)⁻¹ := by field_simp
     rw [h1]
     calc
      (1+(m:ℝ)⁻¹)^m ≤ (Real.exp ((m:ℝ)⁻¹))^m :=
       pLL (by positivity) (by linarith [Real.add_one_le_exp ((m:ℝ)⁻¹)]) m
      _=Real.exp ((m:ℝ)*(m:ℝ)⁻¹):=by rw [← Real.exp_nat_mul]
      _=Real.exp 1:=by rw [mul_inv_cancel₀ h0.ne']
    have h3:((m+1:ℕ):ℝ)^(m+1)=((m+1:ℕ):ℝ)*(((m+1:ℝ) / (m:ℝ))^m*(m:ℝ)^m):=by
     rw [pow_succ',div_pow];push_cast;have hm_pow:(m:ℝ)^m ≠ 0:=pow_ne_zero _ h0.ne'
     field_simp
    rw [h3,pow_succ' (Real.exp 1) m,Nat.factorial_succ];push_cast;have hle:((m+1:ℝ) / (m:ℝ))^m*(m:ℝ)^m ≤ Real.exp 1*(Real.exp 1^m*(m.factorial:ℝ)) :=
     mMM h2 ih (by positivity) (by positivity)
    calc
     ((m:ℝ)+1)*(((m+1:ℝ) / (m:ℝ))^m*(m:ℝ)^m) ≤ ((m:ℝ)+1)*(Real.exp 1*(Real.exp 1^m*(m.factorial:ℝ))) :=
      mL hle (by positivity)
     _=Real.exp 1*Real.exp 1^m*(((m:ℝ)+1)*(m.factorial:ℝ)):=by ring
lemma Wf (m:ℕ) {R:ℝ} (hR:0 < R) :
 ∃ C₀ : ℝ,0 < C₀ ∧ ∀ {w:P1 m->ℝ},CDO ℝ (⊤ : ℕ∞) w (Z5 R) → (∀ z∈Z5 R,∑ i:F1 m,Z0 i (Z0 i w) z=0) →
  ∀ {r r' : ℝ},0 < r->r < r' -> r' < R →
  ∀ j:F1 m,Real.sqrt (∫ z in Z5 r,(Z0 j w z)^2) ≤ (C₀ / (r' - r))*Real.sqrt (∫ z in Z5 r',(w z)^2):=by
 obtain ⟨C,hC_pos,hu⟩:=V1 (m+1)
 refine ⟨2*Real.sqrt ((m+1:ℕ):ℝ)*C,by positivity,
  fun {w} hw_sm hharm {r r'} hr hrr' hr'R j => ?_⟩
 set δ : ℝ:=r' - r with hδ_def
 have hδ_pos:0 < δ := sub_pos.mpr hrr'
 obtain ⟨η,hη_cd,hη_01,hη_1,hη_0,hη_d⟩:=hu r δ hr hδ_pos
 have h4:closure (Z5 (d:=m+1) r') ⊆ Z5 R:=by
  intro z hz i;unfold Z5 at hz
  rw [Zb (fun _=>by linarith:∀ _:F1 m,-r' < r')] at hz
  exact ⟨by linarith [(hz i).1],by linarith [(hz i).2]⟩
 have hi:=Zj (fun _:F1 m=>by linarith:∀ _,-r' < r')
 have h5:COn w (closure (Z5 r')):=hw_sm.continuousOn.mono h4
 have h6:∀ i:F1 m,COn (Z0 i w) (closure (Z5 r')):=fun i =>
  (Zd i (Z7 _ _) hw_sm).continuousOn.mono h4
 have h9:∀ i:F1 m,COn (Z0 i (Z0 i w)) (closure (Z5 r')) :=
  fun i=>(Zd i (Z7 _ _) (Zd i (Z7 _ _) hw_sm)).continuousOn.mono h4
 have hf:∀ i:F1 m,∫ z in Z5 r',Z0 i (Z0 i w) z*((η z)^2*w z) = - ∫ z in Z5 r',Z0 i w z*((η z)^2*Z0 i w z+2 * η z*Z0 i η z*w z):=by
  intro i
  have hs:=V0 i (a:=fun _ => -r') (b:=fun _=>r') (fun _=>by linarith) (f:=Z0 i w) (g:=fun z=>(η z)^2*w z) (f' := Z0 i (Z0 i w)) (g' := fun z=>(η z)^2*Z0 i w z+2 * η z*Z0 i η z*w z) (h6 i) ((hη_cd.continuous.pow 2).continuousOn.mul h5) (h9 i)
   (((hη_cd.continuous.pow 2).continuousOn.mul (h6 i)).add ((((continuous_const.mul hη_cd.continuous).mul (continuousOn_univ.mp (Zd i isOpen_univ hη_cd.contDiffOn).continuousOn)).continuousOn).mul h5))
   (fun z hz=>by
    have hcd:=(Zd i (Z7 _ _) hw_sm).contDiffAt ((Z7 _ _).mem_nhds (h4 (sC hz)))
    have hb:HDA (fun t:ℝ=>z+(t - z i)•Zc i) (Zc i) (z i):=by
     simpa using (((hasDerivAt_id (z i)).sub_const (z i)).smul_const (Zc i)).const_add z
    have hz0:z+(z i - z i)•Zc i=z:=by simp
    have hfd:HasFDerivAt (Z0 i w) (fderiv ℝ (Z0 i w) z) (z+(z i - z i)•Zc i):=by
     rw [hz0];exact (hcd.differentiableAt (by simp)).hasFDerivAt
    exact hfd.comp_hasDerivAt (z i) hb)
   (fun z hz=>by
    have hdw:=(hw_sm.contDiffAt ((Z7 _ _).mem_nhds (h4 (sC hz)))).differentiableAt (by simp);have hdη := (hη_cd.differentiable (by simp) z)
    have hb:HDA (fun t:ℝ=>z+(t - z i)•Zc i) (Zc i) (z i):=by
     simpa using (((hasDerivAt_id (z i)).sub_const (z i)).smul_const (Zc i)).const_add z
    have hz0:z+(z i - z i)•Zc i=z:=by simp
    have h1:HDA (fun t=>w (z+(t - z i)•Zc i)) (Z0 i w z) (z i):=by
     have hfd:HasFDerivAt w (fderiv ℝ w z) (z+(z i - z i)•Zc i):=by
      rw [hz0];exact hdw.hasFDerivAt
     exact hfd.comp_hasDerivAt (z i) hb
    have h2:HDA (fun t => η (z+(t - z i)•Zc i)) (Z0 i η z) (z i):=by
     have hfd:HasFDerivAt η (fderiv ℝ η z) (z+(z i - z i)•Zc i):=by
      rw [hz0];exact hdη.hasFDerivAt
     exact hfd.comp_hasDerivAt (z i) hb
    have h3:=(h2.pow 2).mul h1
    change HDA (fun t => η (z+(t - z i)•Zc i)^2*w (z+(t - z i)•Zc i)) _ (z i) at h3
    convert h3 using 1
    simp only [Pi.pow_apply,sub_self,zero_smul,add_zero,Nat.reduceSub,pow_one,Nat.cast_ofNat]
    ring)
  have hq:∀ y' ∈ Set.univ.pi (fun _:Fin m=>Set.Ioo (-r') r'),Z0 i w (Za i r' y')*((η (Za i r' y'))^2*w (Za i r' y')) - Z0 i w (Za i (-r') y')*((η (Za i (-r') y'))^2*w (Za i (-r') y'))=0:=by
   intro y' _
   have h1 : η (Za i r' y')=0:=hη_0 _ ⟨i,by
    rw [Yu,aOP (by linarith)];linarith⟩
   have h2 : η (Za i (-r') y')=0:=hη_0 _ ⟨i,by
    rw [Yu,abs_neg,aOP (by linarith)];linarith⟩
   rw [h1,h2];ring
  change ∫ z in Ze (fun _ => -r') (fun _=>r'),Z0 i (Z0 i w) z*((fun z => η z^2*w z) z)=_
  rw [hs,setIntegral_eq_zero_of_forall_eq_zero hq,zero_sub];rfl
 have hh:∀ i:F1 m,IOn (fun z=>Z0 i (Z0 i w) z*((η z)^2*w z)) (Z5 r'):=fun i =>
  (((h9 i).mul ((hη_cd.continuous.pow 2).continuousOn.mul h5)).integrableOn_compact hi).mono_set sC
 have h7:∀ i:F1 m,IOn (fun z=>(η z*Z0 i w z)^2) (Z5 r'):=fun i =>
  ((((hη_cd.continuous.continuousOn.mul (h6 i)).pow 2)).integrableOn_compact hi).mono_set sC
 have h8:∀ i:F1 m,IOn (fun z=>2*(η z*Z0 i w z)*(Z0 i η z*w z)) (Z5 r'):=by
  intro i
  have hc:COn (fun z=>2*(η z*Z0 i w z)*(Z0 i η z*w z)) (closure (Z5 r')) :=
   ((continuousOn_const.mul (hη_cd.continuous.continuousOn.mul (h6 i))).mul ((continuousOn_univ.mp (Zd i isOpen_univ hη_cd.contDiffOn).continuousOn).continuousOn.mul h5))
  exact (hc.integrableOn_compact hi).mono_set sC
 have hg:∑ i:F1 m,∫ z in Z5 r',Z0 i (Z0 i w) z*((η z)^2*w z)=0:=by
  rw [← iFS _ fun i _=>hh i]
  refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
  rw [← Finset.sum_mul,hharm z (h4 (sC hz)),zero_mul]
 have hj:∑ i:F1 m,∫ z in Z5 r',(η z*Z0 i w z)^2 = - ∑ i:F1 m,∫ z in Z5 r',2*(η z*Z0 i w z)*(Z0 i η z*w z):=by
  have hm:∀ i:F1 m,∫ z in Z5 r',Z0 i w z*((η z)^2*Z0 i w z+2 * η z*Z0 i η z*w z)=(∫ z in Z5 r',(η z*Z0 i w z)^2)+∫ z in Z5 r',2*(η z*Z0 i w z)*(Z0 i η z*w z):=by
   intro i;rw [← iAd (h7 i) (h8 i)]
   refine sIC (Z4 _ _) fun z _=>by ring
  have h0:∑ i:F1 m,(- ((∫ z in Z5 r',(η z*Z0 i w z)^2)+∫ z in Z5 r',2*(η z*Z0 i w z)*(Z0 i η z*w z)))=0:=by
   simpa [hf,hm] using hg
  rw [Finset.sum_neg_distrib,fSA] at h0;linarith
 have he:IOn (fun z=>(w z)^2) (Z5 r') :=
  ((h5.pow 2).integrableOn_compact hi).mono_set sC
 have ha:∀ i:F1 m,- ∫ z in Z5 r',2*(η z*Z0 i w z)*(Z0 i η z*w z) ≤ (1 / 2:ℝ)*(∫ z in Z5 r',(η z*Z0 i w z)^2)+2*(C / δ)^2*∫ z in Z5 r',(w z)^2:=by
  intro i;rw [← MeasureTheory.integral_neg]
  have hpt:∀ z∈Z5 r',-(2*(η z*Z0 i w z)*(Z0 i η z*w z)) ≤ (1 / 2:ℝ)*(η z*Z0 i w z)^2+2*(C / δ)^2*(w z)^2:=by
   intro z _
   have hη_le:(Z0 i η z)^2 ≤ (C / δ)^2:=by
    rw [← sq_abs (Z0 i η z)];exact pLL (aN _) (hη_d z i) 2
   have ham : -(2*(η z*Z0 i w z)*(Z0 i η z*w z)) ≤ (1 / 2:ℝ)*(η z*Z0 i w z)^2+2*(Z0 i η z*w z)^2:=by
    nlinarith [sNN (η z*Z0 i w z+2*(Z0 i η z*w z))]
   have h2:2*(Z0 i η z*w z)^2 ≤ 2*(C / δ)^2*(w z)^2:=by
    rw [mul_pow];nlinarith [sNN (w z)]
   linarith
  have hn:IOn (fun z => -(2*(η z*Z0 i w z)*(Z0 i η z*w z))) (Z5 r'):=(h8 i).neg
  have ho:IOn (fun z=>(1 / 2:ℝ)*(η z*Z0 i w z)^2+2*(C / δ)^2*(w z)^2) (Z5 r') :=
   ((h7 i).const_mul (1 / 2)).add (he.const_mul (2*(C / δ)^2))
  have hle:=sMO hn ho (Z4 _ _) hpt;rw [iAd ((h7 i).const_mul _) (he.const_mul _),iCM,iCM] at hle;exact hle
 have hsum_le:∑ i:F1 m,∫ z in Z5 r',(η z*Z0 i w z)^2 ≤ 4*((m+1:ℕ):ℝ)*(C / δ)^2*∫ z in Z5 r',(w z)^2:=by
  have h1:∑ i:F1 m,∫ z in Z5 r',(η z*Z0 i w z)^2 ≤ (1 / 2:ℝ)*(∑ i:F1 m,∫ z in Z5 r',(η z*Z0 i w z)^2)+((m+1:ℕ):ℝ)*(2*(C / δ)^2*∫ z in Z5 r',(w z)^2):=by
   conv_lhs=>rw [hj,← Finset.sum_neg_distrib]
   calc
    ∑ i:F1 m,- ∫ z in Z5 r',2*(η z*Z0 i w z)*(Z0 i η z*w z) ≤ ∑ i:F1 m,((1 / 2:ℝ)*(∫ z in Z5 r',(η z*Z0 i w z)^2)+2*(C / δ)^2*∫ z in Z5 r',(w z)^2) :=
     fSLS fun i _=>ha i
    _=(1 / 2:ℝ)*(∑ i:F1 m,∫ z in Z5 r',(η z*Z0 i w z)^2)+((m+1:ℕ):ℝ)*(2*(C / δ)^2*∫ z in Z5 r',(w z)^2):=by
     rw [fSA,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith
 have hk:∫ z in Z5 r,(Z0 j w z)^2 ≤ 4*((m+1:ℕ):ℝ)*(C / δ)^2*∫ z in Z5 r',(w z)^2:=by
  have ht:Z5 (d:=m+1) r ⊆ Z5 r' := fun z hz i =>
   ⟨by linarith [(hz i).1],by linarith [(hz i).2]⟩
  have h1:∫ z in Z5 r,(Z0 j w z)^2=∫ z in Z5 r,(η z*Z0 j w z)^2:=by
   refine sIC (Z4 _ _) fun z hz => ?_
   have hη1 : η z=1:=hη_1 z fun i=>by
    rw [abs_le];exact ⟨lL (hz i).1,lL (hz i).2⟩
   rw [hη1,one_mul]
  have h2:∫ z in Z5 r,(η z*Z0 j w z)^2 ≤ ∫ z in Z5 r',(η z*Z0 j w z)^2 :=
   sMS (h7 j) (ae_of_all _ fun _=>sNN _) (Eventually.of_forall ht)
  have h3:∫ z in Z5 r',(η z*Z0 j w z)^2 ≤ ∑ i:F1 m,∫ z in Z5 r',(η z*Z0 i w z)^2 :=
   fSL (f:=fun i:F1 m=>∫ z in Z5 r',(η z*Z0 i w z)^2) (fun i _=>iNN fun _=>sNN _) (fMU j)
  linarith
 have hp:(2*Real.sqrt ((m+1:ℕ):ℝ)*C / δ)^2=4*((m+1:ℕ):ℝ)*(C / δ)^2:=by
  rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),div_pow];ring
 rw [← hp] at hk;have hl:=rSL hk;rw [Real.sqrt_mul (sNN _),Real.sqrt_sq (by positivity)] at hl;exact hl
lemma Vg {m:ℕ} {D:Set (P1 m)} (hD:IsOpen D)
 {u:P1 m->ℝ} (hu2:CDO ℝ 2 u D)
 (hharm:∀ x∈D,InnerProductSpace.laplacianWithin u D x=0)
 {x₀ : P1 m} (hx₀ : x₀ ∈ D) :
 An ℝ u x₀ := by
 have hf:CDO ℝ (⊤ : ℕ∞) u D:=Xa hD hu2 hharm
 obtain ⟨R_ball,hRb_pos,gb⟩:=Metric.isOpen_iff.mp hD x₀ hx₀
 let R:ℝ:=R_ball / (2*Real.sqrt ((m+1:ℕ):ℝ))
 have h8:0 < R:=by positivity
 let u₀ : P1 m->ℝ:=fun z=>u (x₀ + z)
 have h2:∀ z∈closure (Z5 R),x₀ + z∈D:=by
  intro z hz
  apply gb
  rw [mMB,dist_eq_norm,add_sub_cancel_left];unfold Z5 at hz
  rw [Zb (fun _=>by linarith:∀ _:F1 m,-R < R)] at hz
  have hzn:‖z‖ ≤ R*Real.sqrt ((m+1:ℕ):ℝ):=by
   rw [EuclideanSpace.norm_eq,← Real.sqrt_sq (lL h8),← Real.sqrt_mul (sNN R)]
   refine rSL ?_
   calc
    ∑ i:F1 m,‖z i‖ ^ 2 ≤ ∑ _i:F1 m,R^2:=by
     refine fSLS fun i _ => ?_
     rw [rNE,sq_abs]
     nlinarith [(hz i).1,(hz i).2]
    _=R^2*((m+1:ℕ):ℝ):=by simp [mul_comm]
  have gf:R*Real.sqrt ((m+1:ℕ):ℝ)=R_ball / 2:=by
   dsimp [R];field_simp
  linarith
 have hu₀_sm:CDO ℝ (⊤ : ℕ∞) u₀ (Z5 R) :=
  hf.comp (contDiff_const.add contDiff_id).contDiffOn fun z hz=>h2 z (sC hz)
 have hu₀_harm:∀ z∈Z5 R,∑ i:F1 m,Z0 i (Z0 i u₀) z=0:=by
  intro z hz
  have hp1:∀ (i:F1 m),∀ w∈Z5 R,Z0 i u₀ w=Z0 i u (x₀ + w):=by
   intro i w hw;have hdu:DAt ℝ u (x₀ + w) :=
    (hf.contDiffAt (hD.mem_nhds (h2 w (sC hw)))).differentiableAt (by simp)
   have htr:HasFDerivAt (fun y:P1 m=>x₀ + y) (ContinuousLinearMap.id ℝ _) w:=by
    simpa using (hasFDerivAt_id w).const_add x₀
   have:=(hdu.hasFDerivAt.comp w htr).fderiv;change fderiv ℝ (u∘HAdd.hAdd x₀) w (Zc i)=fderiv ℝ u (x₀ + w) (Zc i)
   exact congrArg (fun L=>L (Zc i)) this
  have hp2:∀ i:F1 m,Z0 i (Z0 i u₀) z=Z0 i (Z0 i u) (x₀ + z):=by
   intro i
   have h3:Z0 i (Z0 i u₀) z=Z0 i (fun w=>Z0 i u (x₀ + w)) z:=by
    apply Zr i
    filter_upwards [(Z7 _ _).mem_nhds hz] with w hw
    exact hp1 i w hw
   rw [h3];have hdp:DAt ℝ (Z0 i u) (x₀ + z) :=
    ((Zd i hD hf).contDiffAt (hD.mem_nhds (h2 z (sC hz)))).differentiableAt (by simp)
   have htr:HasFDerivAt (fun y:P1 m=>x₀ + y) (ContinuousLinearMap.id ℝ _) z:=by
    simpa using (hasFDerivAt_id z).const_add x₀
   have:=(hdp.hasFDerivAt.comp z htr).fderiv;change fderiv ℝ (Z0 i u∘HAdd.hAdd x₀) z (Zc i)=fderiv ℝ (Z0 i u) (x₀ + z) (Zc i)
   exact congrArg (fun L=>L (Zc i)) this
  simp_rw [hp2];rw [← Yp hD hu2 (h2 z (sC hz))];exact hharm _ (h2 z (sC hz))
 have hg:∀ (α : F1 m->ℕ),∀ z∈Z5 R,∑ i:F1 m,Z0 i (Z0 i (Z3 α u₀)) z=0:=by
  intro α z hz
  have heq:∀ i:F1 m,Z0 i (Z0 i (Z3 α u₀)) z=Z3 α (Z0 i (Z0 i u₀)) z:=by
   intro i
   have h1:∀ w∈Z5 R,Z0 i (Z3 α u₀) w=Z3 α (Z0 i u₀) w:=by
    intro w hw;rw [Zt (Z7 _ _) i α hu₀_sm w hw]
    have hpd:∀ v∈Z5 R,Z0 i u₀ v=Z3 (Pi.single i (1:ℕ)) u₀ v:=by
     intro v hv;have:=Zt (Z7 _ _) i 0 hu₀_sm v hv;rwa [Ya,zero_add] at this
    have hc:Z3 α (Z0 i u₀) w=Z3 α (Z3 (Pi.single i (1:ℕ)) u₀) w:=by
     apply Y9
     filter_upwards [(Z7 _ _).mem_nhds hw] with v hv
     exact hpd v hv
    rw [hc,Y5 (Z7 _ _) α _ hu₀_sm w hw,add_comm α (Pi.single i (1:ℕ))]
   have h3:Z0 i (Z0 i (Z3 α u₀)) z=Z0 i (Z3 α (Z0 i u₀)) z:=by
    apply Zr i
    filter_upwards [(Z7 _ _).mem_nhds hz] with w hw
    exact h1 w hw
   rw [h3];have h9:=Zd i (Z7 _ _) hu₀_sm;rw [Zt (Z7 _ _) i α h9 z hz]
   have gg:∀ v∈Z5 R,Z0 i (Z0 i u₀) v=Z3 (Pi.single i (1:ℕ)) (Z0 i u₀) v:=by
    intro v hv;have:=Zt (Z7 _ _) i 0 h9 v hv;rwa [Ya,zero_add] at this
   have hc:Z3 α (Z0 i (Z0 i u₀)) z=Z3 α (Z3 (Pi.single i (1:ℕ)) (Z0 i u₀)) z:=by
    apply Y9
    filter_upwards [(Z7 _ _).mem_nhds hz] with v hv
    exact gg v hv
   rw [hc,Y5 (Z7 _ _) α _ h9 z hz,add_comm α (Pi.single i (1:ℕ))]
  simp_rw [heq]
  rw [← Xb (Z7 _ _) α (fun i _=>Zd i (Z7 _ _) (Zd i (Z7 _ _) hu₀_sm)) z hz]
  have h0:Z3 α (fun w=>∑ i:F1 m,Z0 i (Z0 i u₀) w) z=Z3 α (fun _=>(0:ℝ)) z:=by
   apply Y9
   filter_upwards [(Z7 _ _).mem_nhds hz] with w hw
   exact hu₀_harm w hw
  rw [h0];exact Vj α z
 obtain ⟨C₀,hC₀_pos,gc⟩:=Wf m h8
 let L0:ℝ:=max 1 (Real.sqrt (∫ z in Z5 (3*R / 4),(u₀ z)^2));have hL0_pos:0 < L0:=lt_of_lt_of_le zero_lt_one (lML _ _)
 have h7:∀ (k:ℕ) (δ : ℝ),0 < δ -> ∀ (r:ℝ),0 < r->r+(k:ℝ) * δ ≤ 3*R / 4 → ∀ (α : F1 m->ℕ),Z2 α = k → Real.sqrt (∫ z in Z5 r,(Z3 α u₀ z)^2) ≤ (C₀ / δ)^k*L0:=by
  intro k
  induction k with
  | zero =>
   intro δ _ r hr hh α hα
   have hα0 : α = 0:=by
    ext i
    have hi : α i ≤ Z2 α := fSL (fun _ _=>Nat.zero_le _) (fMU i)
    change α i=0;omega
   subst hα0;rw [Ya,pow_zero,one_mul]
   have hy:Z5 (d:=m+1) r ⊆ Z5 (3*R / 4):=fun z hz i=>by
    have hle:r ≤ 3*R / 4:=by simpa using hh
    exact ⟨by linarith [(hz i).1],by linarith [(hz i).2]⟩
   have g7:closure (Z5 (d:=m+1) (3*R / 4)) ⊆ Z5 R:=by
    intro z hz i;unfold Z5 at hz
    rw [Zb (fun _=>by linarith:∀ _:F1 m,-(3*R / 4) < 3*R / 4)] at hz
    exact ⟨by linarith [(hz i).1],by linarith [(hz i).2]⟩
   have g0:IOn (fun z=>(u₀ z)^2) (Z5 (3*R / 4)) :=
    (((hu₀_sm.continuousOn.mono g7).pow 2).integrableOn_compact (Zj (fun _=>by linarith))).mono_set sC
   have hn:∫ z in Z5 r,(u₀ z)^2 ≤ ∫ z in Z5 (3*R / 4),(u₀ z)^2 :=
    sMS g0 (ae_of_all _ fun _=>sNN _) (Eventually.of_forall hy)
   exact lT (rSL hn) (lMR _ _)
  | succ k ih =>
   intro δ hδ r hr hh α hα
   have gh:∃ j:F1 m,0 < α j:=by
    by_contra hall
    push_neg at hall
    have h0:Z2 α = 0:=Finset.sum_eq_zero fun j _=>Nat.eq_zero_of_le_zero (hall j)
    omega
   obtain ⟨j,hj⟩:=gh
   let β : F1 m->ℕ:=Function.update α j (α j - 1)
   have hα_eq : α = β + Pi.single j (1:ℕ):=by
    ext i
    by_cases hij:i=j
    · subst hij;simp [β];omega
    · simp [β,hij,pSE hij]
   have hβ_ord:Z2 β = k:=by
    have h1:Z2 α = Z2 β + 1:=by
     rw [hα_eq,Yi,Yn]
    omega
   have ho:Z5 (d:=m+1) r ⊆ Z5 R:=fun z hz i=>by
    have hlt:r < R:=by
     have:0 ≤ ((k+1:ℕ):ℝ) * δ := by positivity
     linarith
    exact ⟨by linarith [(hz i).1],by linarith [(hz i).2]⟩
   have h3:∫ z in Z5 r,(Z3 α u₀ z)^2=∫ z in Z5 r,(Z0 j (Z3 β u₀) z)^2:=by
    refine sIC (Z4 _ _) fun z hz => ?_
    rw [hα_eq,← Zt (Z7 _ _) j β hu₀_sm z (ho hz)]
   rw [h3]
   have g1:r + δ < R:=by
    have h1:(1:ℝ) * δ ≤ ((k+1:ℕ):ℝ) * δ :=
     mR (by norm_cast;omega) (lL hδ)
    linarith
   have hc1:=gc (Zn (Z7 _ _) β hu₀_sm) (hg β) hr (by linarith:r < r + δ) g1 j
   have g2:r + δ - r = δ := by ring
   rw [g2] at hc1
   have g3:(r + δ)+(k:ℝ) * δ ≤ 3*R / 4:=by
    push_cast at hh;linarith
   have hih:=ih δ hδ (r + δ) (by linarith) g3 β hβ_ord;rw [pow_succ']
   calc
    Real.sqrt (∫ z in Z5 r,(Z0 j (Z3 β u₀) z)^2) ≤ (C₀ / δ)*Real.sqrt (∫ z in Z5 (r + δ),(Z3 β u₀ z)^2):=hc1
    _ ≤ (C₀ / δ)*((C₀ / δ)^k*L0):=mL hih (by positivity)
    _=(C₀ / δ)*(C₀ / δ)^k*L0:=by ring
 let A_L2:ℝ:=max 1 (4*C₀ * Real.exp 1 / R);have he:1 ≤ A_L2:=lML _ _
 have ha:∀ α : F1 m->ℕ,Real.sqrt (∫ z in Z5 (R / 2),(Z3 α u₀ z)^2) ≤ L0*A_L2^Z2 α * ((Z2 α).factorial:ℝ):=by
  intro α
  set k:ℕ:=Z2 α with hk_def
  rcases k with _ | k'
  · have h1:=h7 0 (R / 4) (by positivity) (R / 2) (by positivity) (by simp;linarith) α hk_def.symm
    simpa using h1
  · set n:ℕ:=k' + 1 with hn_def
    have hn_pos:(0:ℝ) < (n:ℝ):=by positivity
    let δ : ℝ:=R / (4*(n:ℝ))
    have hδ_pos:0 < δ := by positivity
    have hh:R / 2+(n:ℝ) * δ ≤ 3*R / 4:=by
     have gf:(n:ℝ) * δ = R / 4:=by dsimp [δ];field_simp
     linarith
    have h1:=h7 n δ hδ_pos (R / 2) (by positivity) hh α hk_def.symm
    have g4:C₀ / δ = (4*C₀ / R)*(n:ℝ):=by dsimp [δ];field_simp
    rw [g4,mul_pow] at h1;have hfac:=Xx n
    have hbase:(4*C₀ / R)*Real.exp 1 ≤ A_L2:=by
     have heq:(4*C₀ / R)*Real.exp 1=4*C₀ * Real.exp 1 / R:=by ring
     rw [heq];exact lMR _ _
    calc
     Real.sqrt (∫ z in Z5 (R / 2),(Z3 α u₀ z)^2) ≤ (4*C₀ / R)^n*(n:ℝ)^n*L0:=h1
     _ ≤ (4*C₀ / R)^n*(Real.exp 1^n*(n.factorial:ℝ))*L0:=by
      gcongr
     _=L0*((4*C₀ / R)*Real.exp 1)^n*(n.factorial:ℝ):=by
      rw [mul_pow];ring
     _ ≤ L0*A_L2^n*(n.factorial:ℝ):=by
      gcongr
 let Cs:ℝ:=(max 1 (2 / R))^(m+1)*Real.sqrt (volume.real (Z5 (d:=m+1) (R / 2)))
 have g5:0 ≤ Cs:=by positivity
 let K_pt:ℝ:=max 1 (Cs*(4:ℝ)^(m+1)*L0*A_L2^(m+1)*((m+1).factorial:ℝ));let M_pt:ℝ:=max 1 (2*A_L2);have hb:∀ α : F1 m->ℕ,∀ z∈Z5 (R / 2),
  |Z3 α u₀ z| ≤ K_pt*M_pt^Z2 α * ((Z2 α).factorial:ℝ):=by
  intro α z hz
  have h5:closure (Z5 (d:=m+1) (R / 2)) ⊆ Z5 R:=by
   intro w hw i;unfold Z5 at hw
   rw [Zb (fun _=>by linarith:∀ _:F1 m,-(R / 2) < R / 2)] at hw
   exact ⟨by linarith [(hw i).1],by linarith [(hw i).2]⟩
  have gi:∀ _i:F1 m,R ≤ R / 2 - -(R / 2):=fun _=>by linarith
  have g8:CDO ℝ (⊤ : ℕ∞) (Z3 α u₀) (Z5 (R / 2)) :=
   (Zn (Z7 _ _) α hu₀_sm).mono (subset_closure.trans h5)
  have hp:∀ S:Finset (F1 m),IOn (fun x=>(Z3 (Zk S) (Z3 α u₀) x)^2) (Z5 (R / 2)):=by
   intro S;have hq:=Zn (Z7 _ _) (Zk S + α) hu₀_sm
   have g9:COn (fun x=>(Z3 (Zk S + α) u₀ x)^2) (closure (Z5 (R / 2))):=(hq.continuousOn.mono h5).pow 2
   have hk:IOn (fun x=>(Z3 (Zk S + α) u₀ x)^2) (Z5 (R / 2)) :=
    (g9.integrableOn_compact (Zj (fun _=>by linarith))).mono_set sC
   refine hk.congr_fun (fun x hx => ?_) (Z4 _ _)
   rw [Y5 (Z7 _ _) (Zk S) α hu₀_sm x (h5 (sC hx))]
  have gj:=W8 h8 gi g8 hp hz
  have ga:∀ S:Finset (F1 m),Real.sqrt (∫ x in Z5 (R / 2),(Z3 (Zk S) (Z3 α u₀) x)^2) ≤ (2:ℝ)^(m+1)*L0*A_L2^(m+1)*((m+1).factorial:ℝ)*(2*A_L2)^Z2 α * ((Z2 α).factorial:ℝ):=by
   intro S
   have h3:∫ x in Z5 (R / 2),(Z3 (Zk S) (Z3 α u₀) x)^2=∫ x in Z5 (R / 2),(Z3 (Zk S + α) u₀ x)^2:=by
    refine sIC (Z4 _ _) fun x hx => ?_
    rw [Y5 (Z7 _ _) (Zk S) α hu₀_sm x (h5 (sC hx))]
   rw [h3];have hc:=ha (Zk S + α)
   have gk:Z2 (Zk S + α)=S.card+Z2 α := by
    rw [Yi]
    congr 1
    simp [Z2,Zk]
   rw [gk] at hc
   have h6:S.card ≤ m+1:=by
    have:=Finset.card_le_univ S;simpa using this
   have hfac_split:((S.card+Z2 α).factorial:ℝ) ≤ (2:ℝ)^(S.card+Z2 α)*(S.card.factorial:ℝ)*((Z2 α).factorial:ℝ):=by
    have hch:=Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right S.card (Z2 α));have hy:S.card+Z2 α - S.card=Z2 α := Nat.add_sub_cancel_left _ _;rw [hy] at hch;have hch_le:(S.card+Z2 α).choose S.card ≤ 2^(S.card+Z2 α) :=
     Nat.choose_le_two_pow _ _
    have h1:(S.card+Z2 α).factorial ≤ 2^(S.card+Z2 α)*S.card.factorial*(Z2 α).factorial:=by
     calc
      (S.card+Z2 α).factorial=(S.card+Z2 α).choose S.card*S.card.factorial*(Z2 α).factorial:=hch.symm
      _ ≤ 2^(S.card+Z2 α)*S.card.factorial*(Z2 α).factorial:=by
       gcongr
    exact_mod_cast h1
   have hcard_fac:(S.card.factorial:ℝ) ≤ ((m+1).factorial:ℝ):=by
    exact_mod_cast Nat.factorial_le h6
   have hpowA:A_L2^S.card ≤ A_L2^(m+1):=pLR he h6;have hpow2:(2:ℝ)^S.card ≤ (2:ℝ)^(m+1):=pLR (by norm_num) h6
   calc
    Real.sqrt (∫ x in Z5 (R / 2),(Z3 (Zk S + α) u₀ x)^2) ≤ L0*A_L2^(S.card+Z2 α)*((S.card+Z2 α).factorial:ℝ):=hc
    _ ≤ L0*A_L2^(S.card+Z2 α)*((2:ℝ)^(S.card+Z2 α)*(S.card.factorial:ℝ)*((Z2 α).factorial:ℝ)):=by gcongr
    _=(2:ℝ)^S.card*L0*A_L2^S.card*(S.card.factorial:ℝ)*(2*A_L2)^Z2 α * ((Z2 α).factorial:ℝ):=by
     rw [pow_add,pow_add,mul_pow];ring
    _ ≤ (2:ℝ)^(m+1)*L0*A_L2^(m+1)*((m+1).factorial:ℝ)*(2*A_L2)^Z2 α * ((Z2 α).factorial:ℝ):=by
     gcongr
  have hs:∑ S:Finset (F1 m),Real.sqrt (∫ x in Z5 (R / 2),(Z3 (Zk S) (Z3 α u₀) x)^2) ≤ (4:ℝ)^(m+1)*L0*A_L2^(m+1)*((m+1).factorial:ℝ)*(2*A_L2)^Z2 α * ((Z2 α).factorial:ℝ):=by
   calc
    ∑ S:Finset (F1 m),Real.sqrt (∫ x in Z5 (R / 2),(Z3 (Zk S) (Z3 α u₀) x)^2) ≤ ∑ _S:Finset (F1 m),((2:ℝ)^(m+1)*L0*A_L2^(m+1)*((m+1).factorial:ℝ)*(2*A_L2)^Z2 α * ((Z2 α).factorial:ℝ)) :=
     fSLS fun S _=>ga S
    _=(2:ℝ)^(m+1)*((2:ℝ)^(m+1)*L0*A_L2^(m+1)*((m+1).factorial:ℝ)*(2*A_L2)^Z2 α * ((Z2 α).factorial:ℝ)):=by
     rw [Finset.sum_const,Finset.card_univ,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul];push_cast;rfl
    _=(4:ℝ)^(m+1)*L0*A_L2^(m+1)*((m+1).factorial:ℝ)*(2*A_L2)^Z2 α * ((Z2 α).factorial:ℝ):=by
     have h4:(2:ℝ)^(m+1)*(2:ℝ)^(m+1)=(4:ℝ)^(m+1):=by
      rw [← mul_pow];norm_num
     calc
      (2:ℝ)^(m+1)*((2:ℝ)^(m+1)*L0*A_L2^(m+1)*((m+1).factorial:ℝ)*(2*A_L2)^Z2 α * ((Z2 α).factorial:ℝ))=((2:ℝ)^(m+1)*(2:ℝ)^(m+1))*L0*A_L2^(m+1)*((m+1).factorial:ℝ)*(2*A_L2)^Z2 α *
       ((Z2 α).factorial:ℝ):=by ring
      _=_:=by rw [h4]
  have hK_le:Cs*(4:ℝ)^(m+1)*L0*A_L2^(m+1)*((m+1).factorial:ℝ) ≤ K_pt :=
   lMR _ _
  have hM_le:2*A_L2 ≤ M_pt:=lMR _ _
  calc
   |Z3 α u₀ z|
    ≤ Cs*∑ S:Finset (F1 m),Real.sqrt (∫ x in Z5 (R / 2),(Z3 (Zk S) (Z3 α u₀) x)^2) :=
     gj
   _ ≤ Cs*((4:ℝ)^(m+1)*L0*A_L2^(m+1)*((m+1).factorial:ℝ)*(2*A_L2)^Z2 α * ((Z2 α).factorial:ℝ)) :=
    mL hs g5
   _=(Cs*(4:ℝ)^(m+1)*L0*A_L2^(m+1)*((m+1).factorial:ℝ))*(2*A_L2)^Z2 α * ((Z2 α).factorial:ℝ):=by ring
   _ ≤ K_pt*M_pt^Z2 α * ((Z2 α).factorial:ℝ):=by
    gcongr
 have hl:(0:P1 m)∈Z5 (R / 2):=fun i=>by
  simp only [PiLp.zero_apply];constructor <;> linarith
 have hu₀_cl_cont:COn u₀ (closure (Z5 (d:=m+1) (R / 2))) :=
  hu₀_sm.continuousOn.mono (by
   intro w hw i;unfold Z5 at hw
   rw [Zb (fun _=>by linarith:∀ _:F1 m,-(R / 2) < R / 2)] at hw
   exact ⟨by linarith [(hw i).1],by linarith [(hw i).2]⟩)
 have hu₀_half_sm:CDO ℝ (⊤ : ℕ∞) u₀ (Z5 (R / 2)) :=
  hu₀_sm.mono fun w hw i=>⟨by linarith [(hw i).1],by linarith [(hw i).2]⟩
 have hd:∀ z∈Z5 (d:=m+1) (R / 2),∀ t∈Set.Ioc (0:ℝ) 1,t•z∈Z5 (R / 2):=fun z hz t ht i=>by
  have hi:=hz i;simp only [pSA,sEM]
  exact ⟨by nlinarith [ht.1,ht.2,hi.1],by nlinarith [ht.1,ht.2,hi.2]⟩
 obtain ⟨ρ_ext,hρ_ext_pos,W,gd,ge⟩ :=
  Ym (Nat.succ_pos m) (Ω := Z5 (R / 2)) (Z7 _ _) (Wv _ _) (sC hl) hd hu₀_half_sm hu₀_cl_cont (K:=K_pt) (M:=M_pt) (lT zero_le_one (lML _ _)) (lML _ _) (fun z hz α => hb α z hz)
 have hu₀_an0:An ℝ u₀ 0:=by
  refine (gd 0 (mBS hρ_ext_pos)).congr ?_
  filter_upwards [(Metric.isOpen_ball.inter (Z7 _ _)).mem_nhds ⟨mBS hρ_ext_pos,hl⟩] with z ⟨hz_b,hz_o⟩
  exact ge ⟨hz_b,sC hz_o⟩
 have g6:An ℝ (fun x:P1 m=>x - x₀) x₀ :=
  analyticAt_id.sub analyticAt_const
 have hm:An ℝ (fun x:P1 m=>u₀ (x - x₀)) x₀ := by
  have hu₀_an' : An ℝ u₀ ((fun x:P1 m=>x - x₀) x₀):=by
   simpa using hu₀_an0
  exact AnalyticAt.comp (g:=u₀) (f:=fun x:P1 m=>x - x₀) hu₀_an' g6
 refine hm.congr (Eventually.of_forall fun x => ?_)
 simp [u₀]
end
end Mod2a

section Mod2b
open Filter MeasureTheory Set Topology BigOperators
open scoped ContDiff NNReal ENNReal InnerProductSpace Real
noncomputable section
@[simp] lemma Zl {d:ℕ} (i:Fin d):Zc i i=1:=by
 simp [Zc]
@[simp] lemma Zh {d:ℕ} {i j:Fin d} (h:j ≠ i):Zc i j=0:=by
 simp [Zc,h]
private lemma X3 {d:ℕ} {f g:Pt d->ℝ} {x:Pt d} (hf:DAt ℝ f x) (hg:DAt ℝ g x) (hg0:g x ≠ 0):DAt ℝ (fun y=>f y / g y) x:=by
 have h0:DAt ℝ (fun y=>(g y)⁻¹) x:=(differentiableAt_inv hg0).comp x hg
 simpa only [div_eq_mul_inv] using hf.fun_mul h0
lemma U8 {d:ℕ} {f g:Pt d->ℝ} {x:Pt d} (i:Fin d) (hf:DAt ℝ f x) (hg:DAt ℝ g x) (hg0:g x ≠ 0):Z0 i (fun y=>f y / g y) x=(Z0 i f x*g x - f x*Z0 i g x) / (g x)^2:=by
 have hq:DAt ℝ (fun y=>f y / g y) x:=X3 hf hg hg0
 have h0:(fun y=>(f y / g y)*g y) =ᶠ[𝓝 x] f:=by
  filter_upwards [hg.continuousAt.eventually (isOpen_ne.mem_nhds hg0)] with y hy
  exact div_mul_cancel₀ (f y) hy
 have h1:Z0 i f x=Z0 i (fun y=>f y / g y) x*g x+(f x / g x)*Z0 i g x:=by
  rw [← Zr i h0,Wa i hq hg]
 field_simp [hg0] at h1 ⊢;linarith
lemma Xc {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {ι : Type*} (s:Finset ι) {f : ι -> E->ℝ} {x:E}
 (hf:∀ i∈s,An ℝ (f i) x) :
 An ℝ (fun y=>∑ i∈s,f i y) x:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using analyticAt_const
 | @insert a t ha ih =>
  have h1:=hf a (Finset.mem_insert_self a t)
  have h2:=ih fun i hi=>hf i (Finset.mem_insert_of_mem hi)
  refine (h1.add h2).congr (Eventually.of_forall fun y => ?_)
  simp [Finset.sum_insert ha]
lemma U7 {x:ℝ} (hx:0 < x):An ℝ Real.sqrt x:=by
 let s:ℝ:=Real.sqrt x;have hs_pos:0 < s:=Real.sqrt_pos.mpr hx
 have h2:(2*s:ℝ) ≠ 0:=by positivity
 let L:ℝ ≃L[ℝ] ℝ:=ContinuousLinearEquiv.equivOfInverse (ContinuousLinearMap.toSpanSingleton ℝ (2*s)) (ContinuousLinearMap.toSpanSingleton ℝ (2*s)⁻¹) (fun y=>by simp [sEM];field_simp [h2]) (fun y=>by simp [sEM];field_simp [h2])
 have hfd:HasStrictFDerivAt (fun t:ℝ=>t^2) (L:ℝ →L[ℝ] ℝ) s:=by
  have h1:HasStrictDerivAt (fun t:ℝ=>t^2) (2*s) s:=by
   simpa using hasStrictDerivAt_pow 2 s
  exact h1.hasStrictFDerivAt
 let e:=hfd.toOpenPartialHomeomorph (fun t:ℝ=>t^2)
 have h0:s∈e.source:=hfd.mem_toOpenPartialHomeomorph_source;have h4:e s=x:=Real.sq_sqrt hx.le
 have han:An ℝ e.symm x:=by
  rw [← h4];exact e.analyticAt_symm' (i:=L) h0 (analyticAt_id.pow 2) hfd.hasFDerivAt.fderiv
 refine han.congr ?_
 have h3:x∈e.target:=h4 ▸ e.map_source h0;have h5:e.symm x=s:=h4 ▸ e.left_inv h0;have h6:ContinuousAt e.symm x :=
  e.continuousOn_symm.continuousAt (e.open_target.mem_nhds h3)
 filter_upwards [e.open_target.mem_nhds h3,h6.eventually (Ioi_mem_nhds (by rwa [h5]:0 < e.symm x))] with t ht_tgt ht_pos
 have hsq:(e.symm t)^2=t:=e.right_inv ht_tgt
 have hrt:Real.sqrt t=e.symm t:=by
  conv_lhs=>rw [← hsq]
  exact Real.sqrt_sq (lL ht_pos)
 exact hrt.symm
lemma Y0 {d:ℕ} {a b:Fin d->ℝ} (hab:∀ i,a i < b i):UniqueDiffOn ℝ (closure (Ze a b)):=by
 refine uniqueDiffOn_convex (Wv a b).closure ?_
 let mid:Pt d:=(EuclideanSpace.equiv (Fin d) ℝ).symm (fun i=>(a i+b i) / 2)
 have h0:mid∈Ze a b:=fun i=>by
  change (a i+b i) / 2∈Set.Ioo (a i) (b i)
  exact ⟨by linarith [hab i],by linarith [hab i]⟩
 exact ⟨mid,interior_maximal sC (Z7 a b) h0⟩
lemma Wh {m:ℕ} (ν : P1 m) (hν : ‖ν‖ = 1):∃ Q:P1 m ≃ₗᵢ[ℝ] P1 m,Q (Zc (Fin.last m)) = ν ∧ Q ν = Zc (Fin.last m):=by
 let e:P1 m:=Zc (Fin.last m);have h1:‖e‖ = 1:=Wb (Fin.last m)
 by_cases hEq : ν = e
 · subst hEq
   exact ⟨LinearIsometryEquiv.refl ℝ (P1 m),rfl,rfl⟩
 · let w:P1 m := ν - e
   have h6:w ≠ 0:=sub_ne_zero.mpr hEq;have h2:0 < ‖w‖ ^ 2:=pow_pos (norm_pos_iff.mpr h6) 2;have h4:‖w‖ ^ 2 ≠ 0:=h2.ne';let f:P1 m →ₗ[ℝ] P1 m :=
    { toFun:=fun v=>v - ((2 * ⟪w,v⟫_ℝ) / ‖w‖ ^ 2)•w
      map_add' := fun x y=>by
       rw [inner_add_right,mul_add,add_div,add_smul];abel
      map_smul' := fun c x=>by
       simp only [RingHom.id_apply,inner_smul_right,smul_sub,smul_smul]
       congr 2;ring }
   have h0:∀ v,f (f v)=v:=by
    intro v;dsimp [f];rw [inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq]
    have h5:2*(⟪w,v⟫_ℝ - 2 * ⟪w,v⟫_ℝ / ‖w‖ ^ 2*‖w‖ ^ 2) / ‖w‖ ^ 2 = -(2 * ⟪w,v⟫_ℝ / ‖w‖ ^ 2):=by
     field_simp;ring
    rw [h5,neg_smul,sub_neg_eq_add,sub_add_cancel]
   have h3:∀ v,‖f v‖ = ‖v‖ := by
    intro v
    have hsq:‖f v‖ ^ 2=‖v‖ ^ 2:=by
     dsimp [f];rw [norm_sub_sq_real,inner_smul_right,norm_smul,rNE,mul_pow,sq_abs];have h8 : ⟪v,w⟫_ℝ = ⟪w,v⟫_ℝ:=real_inner_comm w v;rw [h8]
     field_simp;ring
    have hnn1:0 ≤ ‖f v‖ := norm_nonneg _;have hnn2:0 ≤ ‖v‖ := norm_nonneg _
    nlinarith [sNN (‖f v‖ - ‖v‖)]
   let eLin:P1 m ≃ₗ[ℝ] P1 m :=
    LinearEquiv.ofLinearMap f f (LinearMap.ext h0) (LinearMap.ext h0)
   let Q:P1 m ≃ₗᵢ[ℝ] P1 m :=
    { eLin with norm_map' := h3 }
   have h7:‖w‖ ^ 2=2 - 2 * ⟪ν,e⟫_ℝ:=by
    dsimp [w];rw [norm_sub_sq_real,hν,h1];ring
   have hinner_ν : 2 * ⟪w,ν⟫_ℝ=‖w‖ ^ 2:=by
    dsimp [w];rw [inner_sub_left,real_inner_self_eq_norm_sq,hν,real_inner_comm ν e,h7];ring
   have hQν : Q ν = e:=by
    change f ν = e;dsimp [f];rw [hinner_ν,div_self h4,one_smul];dsimp [w];abel
   have hQe:Q e = ν := by
    rw [← hQν];exact h0 ν
   exact ⟨Q,hQe,hQν⟩
lemma Wq {d:ℕ} {D:Set (Pt d)} {x:Pt d}
 {r₁ r₂ : ℝ} {ρ₁ ρ₂ : Pt d->ℝ}
 (h1:OMA.S_mo_93456.regularAnalyticPatch D x r₁ ρ₁)
 (h2:OMA.S_mo_93456.regularAnalyticPatch D x r₂ ρ₂) :
 (‖gradient ρ₁ x‖ : ℝ)⁻¹ • gradient ρ₁ x=(‖gradient ρ₂ x‖ : ℝ)⁻¹ • gradient ρ₂ x:=by
 rcases h1 with ⟨hr₁,hρ₁0,hg₁_ne,hρ₁_an,hρ₁_D⟩
 rcases h2 with ⟨hr₂,hρ₂0,hg₂_ne,hρ₂_an,hρ₂_D⟩
 let n₁ : Pt d:=(‖gradient ρ₁ x‖ : ℝ)⁻¹ • gradient ρ₁ x;let n₂ : Pt d:=(‖gradient ρ₂ x‖ : ℝ)⁻¹ • gradient ρ₂ x
 have hn₁ : ‖n₁‖ = 1:=by
  dsimp [n₁];rw [norm_smul,rNE,aOP (inv_pos.mpr (norm_pos_iff.mpr hg₁_ne))];exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg₁_ne)
 have hn₂ : ‖n₂‖ = 1:=by
  dsimp [n₂];rw [norm_smul,rNE,aOP (inv_pos.mpr (norm_pos_iff.mpr hg₂_ne))];exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg₂_ne)
 by_contra hne
 let v:Pt d:=n₁ - n₂;have ha:v ≠ 0:=sub_ne_zero.mpr hne;have hv_sq:0 < ‖v‖ ^ 2:=pow_pos (norm_pos_iff.mpr ha) 2
 have hinner_lt : ⟪n₁,n₂⟫_ℝ < 1:=by
  have hsq:‖v‖ ^ 2=2 - 2 * ⟪n₁,n₂⟫_ℝ:=by
   dsimp [v];rw [norm_sub_sq_real,hn₁,hn₂];ring
  linarith
 have hd1:HDA (fun t:ℝ => ρ₁ (x+t•v)) (⟪gradient ρ₁ x,v⟫_ℝ) (0:ℝ):=by
  have hda:=(hρ₁_an x (mBS hr₁)).differentiableAt
  have hl:HDA (fun t:ℝ=>x+t•v) v (0:ℝ):=by
   simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have hx0:x+(0:ℝ)•v=x:=by simp
  have hfd:HasFDerivAt ρ₁ (InnerProductSpace.toDual ℝ (Pt d) (gradient ρ₁ x)) (x+(0:ℝ)•v):=by
   rw [hx0];exact hasGradientAt_iff_hasFDerivAt.mp hda.hasGradientAt
  have hc:=hfd.comp_hasDerivAt (0:ℝ) hl;rw [InnerProductSpace.toDual_apply_apply] at hc;exact hc
 have hd2:HDA (fun t:ℝ => ρ₂ (x+t•v)) (⟪gradient ρ₂ x,v⟫_ℝ) (0:ℝ):=by
  have hda:=(hρ₂_an x (mBS hr₂)).differentiableAt
  have hl:HDA (fun t:ℝ=>x+t•v) v (0:ℝ):=by
   simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have hx0:x+(0:ℝ)•v=x:=by simp
  have hfd:HasFDerivAt ρ₂ (InnerProductSpace.toDual ℝ (Pt d) (gradient ρ₂ x)) (x+(0:ℝ)•v):=by
   rw [hx0];exact hasGradientAt_iff_hasFDerivAt.mp hda.hasGradientAt
  have hc:=hfd.comp_hasDerivAt (0:ℝ) hl;rw [InnerProductSpace.toDual_apply_apply] at hc;exact hc
 have h4:0 < ⟪gradient ρ₁ x,v⟫_ℝ:=by
  have h0:gradient ρ₁ x=‖gradient ρ₁ x‖ • n₁ := by
   dsimp [n₁];rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hg₁_ne),one_smul]
  rw [h0,inner_smul_left];simp only [conj_trivial]
  have h3 : ⟪n₁,v⟫_ℝ=1 - ⟪n₁,n₂⟫_ℝ:=by
   dsimp [v];rw [inner_sub_right,real_inner_self_eq_norm_sq,hn₁];ring
  rw [h3];exact mul_pos (norm_pos_iff.mpr hg₁_ne) (by linarith)
 have h5 : ⟪gradient ρ₂ x,v⟫_ℝ < 0:=by
  have h0:gradient ρ₂ x=‖gradient ρ₂ x‖ • n₂ := by
   dsimp [n₂];rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hg₂_ne),one_smul]
  rw [h0,inner_smul_left];simp only [conj_trivial]
  have h3 : ⟪n₂,v⟫_ℝ = ⟪n₁,n₂⟫_ℝ - 1:=by
   dsimp [v];rw [inner_sub_right,real_inner_self_eq_norm_sq,hn₂,real_inner_comm n₂ n₁];ring
  rw [h3];exact mul_neg_of_pos_of_neg (norm_pos_iff.mpr hg₂_ne) (by linarith)
 have h6:Tendsto (fun t:ℝ=>(ρ₁ (x+t•v) - ρ₁ x) / t) (𝓝[>] (0:ℝ)) (𝓝 ⟪gradient ρ₁ x,v⟫_ℝ):=by
  have h1:=(hasDerivAt_iff_tendsto_slope.mp hd1).mono_left
   (nhdsWithin_mono (0:ℝ) (show Set.Ioi (0:ℝ) ⊆ {(0:ℝ)}ᶜ from fun t ht=>ne_of_gt ht))
  refine h1.congr fun t => ?_
  simp [slope_def_field]
 have h7:Tendsto (fun t:ℝ=>(ρ₂ (x+t•v) - ρ₂ x) / t) (𝓝[>] (0:ℝ)) (𝓝 ⟪gradient ρ₂ x,v⟫_ℝ):=by
  have h1:=(hasDerivAt_iff_tendsto_slope.mp hd2).mono_left
   (nhdsWithin_mono (0:ℝ) (show Set.Ioi (0:ℝ) ⊆ {(0:ℝ)}ᶜ from fun t ht=>ne_of_gt ht))
  refine h1.congr fun t => ?_
  simp [slope_def_field]
 have hb:∀ᶠ t in 𝓝[>] (0:ℝ),0 < (ρ₁ (x+t•v) - ρ₁ x) / t :=
  h6.eventually (Ioi_mem_nhds h4)
 have hd:∀ᶠ t in 𝓝[>] (0:ℝ),(ρ₂ (x+t•v) - ρ₂ x) / t < 0 :=
  h7.eventually (Iio_mem_nhds h5)
 have he:∀ᶠ t in 𝓝[>] (0:ℝ),x+t•v∈Metric.ball x r₁ ∧ x+t•v∈Metric.ball x r₂ := by
  have hc:Continuous (fun t:ℝ=>x+t•v):=by fun_prop
  have h1m:Metric.ball x r₁ ∈ 𝓝 (x+(0:ℝ)•v):=by
   simpa using Metric.isOpen_ball.mem_nhds (mBS hr₁)
  have h2m:Metric.ball x r₂ ∈ 𝓝 (x+(0:ℝ)•v):=by
   simpa using Metric.isOpen_ball.mem_nhds (mBS hr₂)
  exact ((hc.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))).eventually (Filter.inter_mem h1m h2m)
 have hf:∀ᶠ t in 𝓝[>] (0:ℝ),(0:ℝ) < t:=self_mem_nhdsWithin;have h8:∀ᶠ t in 𝓝[>] (0:ℝ),0 < t∧0 < (ρ₁ (x+t•v) - ρ₁ x) / t∧(ρ₂ (x+t•v) - ρ₂ x) / t < 0∧x+t•v∈Metric.ball x r₁ ∧ x+t•v∈Metric.ball x r₂ :=
  hf.and (hb.and (hd.and he))
 obtain ⟨t,h9,h1p,h2n,hb1,hb2⟩:=h8.exists
 rw [hρ₁0,sub_zero] at h1p;rw [hρ₂0,sub_zero] at h2n;have hρ1_pos:0 < ρ₁ (x+t•v):=(div_pos_iff_of_pos_right h9).mp h1p
 have hρ2_neg : ρ₂ (x+t•v) < 0:=((div_neg_iff.mp h2n).resolve_left (fun h=>by linarith [h.2])).1
 have hh:x+t•v∈D:=(hρ₂_D _ hb2).mpr hρ2_neg;have hlt0 : ρ₁ (x+t•v) < 0:=(hρ₁_D _ hb1).mp hh;linarith
structure Zo (m : ℕ) where
 R₀ : ℝ
 hR₀ : 0 < R₀
 uT:P1 m->ℝ
 G:F1 m->F1 m->P1 m->ℝ
 c:Pt m->ℝ
 lam₀ : ℝ
 hlam₀ : 0 < lam₀
 U_G:Set (P1 m)
 hUo:IsOpen U_G
 hUs:closure (Z1 R₀) ⊆ U_G
 hGa:∀ i j,AnalyticOnNhd ℝ (G i j) U_G
 U_c:Set (Pt m)
 hU_c_open:IsOpen U_c
 hU_c_sub:closure (Z5 R₀) ⊆ U_c
 hca:AnalyticOnNhd ℝ c U_c
 hC1:CDO ℝ 1 uT (closure (Z1 R₀))
 hsm:CDO ℝ (⊤ : ℕ∞) uT (Z1 R₀)
 hGs:∀ i j z,G i j z=G j i z
 hGe:∀ z∈closure (Z1 R₀),∀ ξ : F1 m->ℝ,lam₀ * ∑ i:F1 m,(ξ i)^2 ≤ ∑ i:F1 m,∑ j:F1 m,G i j z * ξ i * ξ j
 hPd:∀ z∈Z1 R₀,∑ i:F1 m,Z0 i (fun w=>∑ j:F1 m,G i j w*Z0 j uT w) z=0
 hWk:∀ (ψ : P1 m->ℝ) (r₁ : ℝ),0 < r₁ -> r₁ < R₀ → CDO ℝ 1 ψ (closure (Z1 R₀)) → (∀ z∈closure (Z1 R₀),((∃ k:Fin m,r₁ ≤ |z (Fin.castSucc k)|)∨z (Fin.last m) ≤ -r₁) -> ψ z=0) → ∫ z in Z1 R₀,∑ i:F1 m,∑ j:F1 m,G i j z*Z0 j uT z*Z0 i ψ z =
  ∫ z' in Z5 R₀,c z' * uT (Z6 z' 0) * ψ (Z6 z' 0)
lemma Yb {d:ℕ} {f:Pt d->ℝ} {x:Pt d} (hf:DAt ℝ f x) (i:Fin d):gradient f x i=Z0 i f x:=by
 have h1:=congrArg (fun L=>L (Zc i)) (hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt).fderiv
 dsimp only [Z0];rw [h1,InnerProductSpace.toDual_apply_apply,Xh]
private lemma V2 {m:ℕ} {α₀ p:ℝ} (hα₀ : 0 < α₀) (hp_lo : α₀ / 2 < p) (hp_hi:p < 2 * α₀) (q:F1 m->ℝ) (hq_last:q (Fin.last m)=p) (hq_sq:∑ k:Fin m,(q (Fin.castSucc k))^2 < (α₀ / 4)^2) (ξ : F1 m->ℝ) :
 (min (1 / 2) (3 * α₀ ^ 2 / 16) / (2 * α₀))*∑ i:F1 m,(ξ i)^2 ≤ ∑ i:F1 m,∑ j:F1 m,((if i=Fin.last m∧j=Fin.last m then ∑ l:F1 m,(q l)^2 else if i=Fin.last m then q j else if j=Fin.last m then q i else if i=j then 1 else 0) / p) * ξ i * ξ j:=by
 let M:F1 m->F1 m->ℝ:=fun i j =>
  if i=Fin.last m∧j=Fin.last m then ∑ l:F1 m,(q l)^2
  else if i=Fin.last m then q j
  else if j=Fin.last m then q i
  else if i=j then 1 else 0
 have h0:∑ i:F1 m,∑ j:F1 m,M i j * ξ i * ξ j=(∑ k:Fin m,(ξ (Fin.castSucc k) + ξ (Fin.last m)*q (Fin.castSucc k))^2)+(ξ (Fin.last m)*p)^2:=by
  rw [fSU]
  have h1:∑ k:Fin m,∑ j:F1 m,M (Fin.castSucc k) j * ξ (Fin.castSucc k) * ξ j=∑ k:Fin m,((ξ (Fin.castSucc k))^2+q (Fin.castSucc k) * ξ (Fin.castSucc k) * ξ (Fin.last m)):=by
   refine fSC rfl fun k _ => ?_
   rw [fSU]
   have h5:∑ l:Fin m,M (Fin.castSucc k) (Fin.castSucc l) * ξ (Fin.castSucc k) * ξ (Fin.castSucc l)=(ξ (Fin.castSucc k))^2:=by
    rw [Finset.sum_eq_single k]
    · simp [M,cSn];ring
    · intro l _ hlk
      have hne:Fin.castSucc k ≠ Fin.castSucc l:=fun h=>hlk (Fin.castSucc_inj.mp h).symm
      simp [M,cSn,hne]
    · intro hk;exact absurd (fMU k) hk
   rw [h5];simp [M,cSn]
  have h2:∑ j:F1 m,M (Fin.last m) j * ξ (Fin.last m) * ξ j=(∑ k:Fin m,q (Fin.castSucc k) * ξ (Fin.last m) * ξ (Fin.castSucc k))+(∑ k:Fin m,(q (Fin.castSucc k))^2+p^2)*(ξ (Fin.last m))^2:=by
   rw [fSU]
   congr 1
   · refine fSC rfl fun k _=>by simp [M,cSn]
   · simp [M,fSU,hq_last];ring
  rw [h1,h2]
  have h9:∑ k:Fin m,(ξ (Fin.castSucc k) + ξ (Fin.last m)*q (Fin.castSucc k))^2=(∑ k:Fin m,(ξ (Fin.castSucc k))^2)+2*(∑ k:Fin m,q (Fin.castSucc k) * ξ (Fin.castSucc k) * ξ (Fin.last m))+(ξ (Fin.last m))^2*∑ k:Fin m,(q (Fin.castSucc k))^2:=by
   rw [Finset.mul_sum,Finset.mul_sum,← fSA,← fSA]
   refine fSC rfl fun k _=>by ring
  rw [h9,fSA];have h6:∑ k:Fin m,q (Fin.castSucc k) * ξ (Fin.last m) * ξ (Fin.castSucc k)=∑ k:Fin m,q (Fin.castSucc k) * ξ (Fin.castSucc k) * ξ (Fin.last m) :=
   fSC rfl fun k _=>by ring
  rw [h6];ring
 have h7:min (1 / 2) (3 * α₀ ^ 2 / 16)*∑ i:F1 m,(ξ i)^2 ≤ ∑ i:F1 m,∑ j:F1 m,M i j * ξ i * ξ j:=by
  rw [h0,fSU]
  have h3:∀ k:Fin m,(1 / 2:ℝ)*(ξ (Fin.castSucc k))^2 - (ξ (Fin.last m))^2*(q (Fin.castSucc k))^2 ≤ (ξ (Fin.castSucc k) + ξ (Fin.last m)*q (Fin.castSucc k))^2:=fun k=>by
   nlinarith [sNN (ξ (Fin.castSucc k)+2*(ξ (Fin.last m)*q (Fin.castSucc k)))]
  have hsum_lb:(1 / 2:ℝ)*(∑ k:Fin m,(ξ (Fin.castSucc k))^2) - (ξ (Fin.last m))^2*(∑ k:Fin m,(q (Fin.castSucc k))^2) ≤ ∑ k:Fin m,(ξ (Fin.castSucc k) + ξ (Fin.last m)*q (Fin.castSucc k))^2:=by
   rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
   exact fSLS fun k _=>h3 k
  have hlast_lb:(3 * α₀ ^ 2 / 16)*(ξ (Fin.last m))^2 ≤ (ξ (Fin.last m)*p)^2 - (ξ (Fin.last m))^2*∑ k:Fin m,(q (Fin.castSucc k))^2:=by
   rw [mul_pow]
   have hp2:(α₀ / 2)^2 ≤ p^2:=by nlinarith
   have hdiff:3 * α₀ ^ 2 / 16 ≤ p^2 - ∑ k:Fin m,(q (Fin.castSucc k))^2:=by nlinarith
   nlinarith [sNN (ξ (Fin.last m))]
  have hmin1:min (1 / 2) (3 * α₀ ^ 2 / 16) ≤ 1 / 2:=min_le_left _ _;have hmin2:min (1 / 2) (3 * α₀ ^ 2 / 16) ≤ 3 * α₀ ^ 2 / 16:=min_le_right _ _
  have hnn1:0 ≤ ∑ k:Fin m,(ξ (Fin.castSucc k))^2:=fSN fun _ _=>sNN _
  have hnn2:0 ≤ (ξ (Fin.last m))^2:=sNN _
  nlinarith
 have h8:∑ i:F1 m,∑ j:F1 m,(M i j / p) * ξ i * ξ j=(∑ i:F1 m,∑ j:F1 m,M i j * ξ i * ξ j) / p:=by
  simp only [div_mul_eq_mul_div,← Finset.sum_div]
 change _ ≤ ∑ i:F1 m,∑ j:F1 m,(M i j / p) * ξ i * ξ j;rw [h8]
 have h4:0 < p:=by linarith
 calc
  (min (1 / 2) (3 * α₀ ^ 2 / 16) / (2 * α₀))*∑ i:F1 m,(ξ i)^2=(min (1 / 2) (3 * α₀ ^ 2 / 16)*∑ i:F1 m,(ξ i)^2) / (2 * α₀):=by ring
  _ ≤ (min (1 / 2) (3 * α₀ ^ 2 / 16)*∑ i:F1 m,(ξ i)^2) / p:=by
   gcongr
  _ ≤ (∑ i:F1 m,∑ j:F1 m,M i j * ξ i * ξ j) / p :=
   div_le_div_of_nonneg_right h7 h4.le
private lemma Wj {m:ℕ}
 {D₁ U_G:Set (P1 m)} {r_p R₀ : ℝ}
 {u₁ ρ₁ : P1 m->ℝ} {Φ : P1 m->P1 m}
 (hD₁_open:IsOpen D₁)
 (hu₁_sm:CDO ℝ (⊤ : ℕ∞) u₁ D₁)
 (hu₁_harm:∀ y∈D₁,∑ i:F1 m,Z0 i (Z0 i u₁) y=0)
 (hρ₁_an:∀ y∈Metric.ball (0:P1 m) r_p,An ℝ ρ₁ y)
 (hpd_ρ₁_an:∀ l:F1 m,∀ y∈Metric.ball (0:P1 m) r_p,An ℝ (Z0 l ρ₁) y)
 (hUs:closure (Z1 R₀) ⊆ U_G)
 (hΦ_an:∀ z∈U_G,An ℝ Φ z)
 (hΦ_maps_rp:∀ z∈U_G,Φ z∈Metric.ball (0:P1 m) r_p)
 (hΦ_maps_open:MapsTo Φ (Z1 R₀) D₁)
 (hp_ne_all:∀ z∈U_G,Z0 (Fin.last m) ρ₁ (Φ z) ≠ 0)
 (hpderiv_comp_Φ_tang:∀ {F:P1 m->ℝ} {z:P1 m},z∈U_G → DAt ℝ F (Φ z)->∀ k:Fin m,Z0 (Fin.castSucc k) (F ∘ Φ) z=Z0 (Fin.castSucc k) F (Φ z) - (Z0 (Fin.castSucc k) ρ₁ (Φ z) / Z0 (Fin.last m) ρ₁ (Φ z))*Z0 (Fin.last m) F (Φ z))
 (hpderiv_comp_Φ_last:∀ {F:P1 m->ℝ} {z:P1 m},z∈U_G → DAt ℝ F (Φ z) → Z0 (Fin.last m) (F ∘ Φ) z=(Z0 (Fin.last m) ρ₁ (Φ z))⁻¹ * Z0 (Fin.last m) F (Φ z))
 (z:P1 m) (hz:z∈Z1 R₀) :
 ∑ i:F1 m,Z0 i (fun w=>∑ j:F1 m,((if i=Fin.last m∧j=Fin.last m then ∑ l:F1 m,(Z0 l ρ₁ (Φ w))^2 else if i=Fin.last m then Z0 j ρ₁ (Φ w) else if j=Fin.last m then Z0 i ρ₁ (Φ w) else if i=j then 1 else 0) / Z0 (Fin.last m) ρ₁ (Φ w)) *
  Z0 j (u₁ ∘ Φ) w) z=0:=by
 let pFun:P1 m->ℝ:=fun w=>Z0 (Fin.last m) ρ₁ (Φ w)
 let Mmat:F1 m->F1 m->P1 m->ℝ:=fun i j w =>
  if i=Fin.last m∧j=Fin.last m then ∑ l:F1 m,(Z0 l ρ₁ (Φ w))^2
  else if i=Fin.last m then Z0 j ρ₁ (Φ w)
  else if j=Fin.last m then Z0 i ρ₁ (Φ w)
  else if i=j then 1 else 0
 let G:F1 m->F1 m->P1 m->ℝ:=fun i j w=>Mmat i j w / pFun w
 let uT:P1 m->ℝ:=u₁ ∘ Φ
 let h4:F1 m->P1 m->ℝ:=fun i w =>
  ∑ j:F1 m,G i j w*Z0 j uT w
 change ∑ i:F1 m,Z0 i (h4 i) z=0
 have h5:∀ w∈U_G,An ℝ pFun w:=fun w hw =>
  (hpd_ρ₁_an (Fin.last m) (Φ w) (hΦ_maps_rp w hw)).comp (hΦ_an w hw)
 have h6:∀ (k:Fin m),∀ w∈Z1 R₀,h4 (Fin.castSucc k) w=Z0 (Fin.castSucc k) u₁ (Φ w) / pFun w:=by
  intro k w hw;have hwG:w∈U_G:=hUs (sC hw);have hdu₁ : DAt ℝ u₁ (Φ w) :=
   (hu₁_sm.contDiffAt (hD₁_open.mem_nhds (hΦ_maps_open hw))).differentiableAt (by simp)
  have h0:pFun w ≠ 0:=hp_ne_all w hwG;dsimp [h4];rw [fSU]
  have h1:∑ l:Fin m,G (Fin.castSucc k) (Fin.castSucc l) w*Z0 (Fin.castSucc l) uT w=Z0 (Fin.castSucc k) uT w / pFun w:=by
   rw [Finset.sum_eq_single k]
   · simp [G,Mmat,cSn,div_eq_inv_mul,mul_comm]
   · intro l _ hlk
     have hne:Fin.castSucc k ≠ Fin.castSucc l:=fun h=>hlk (Fin.castSucc_inj.mp h).symm
     simp [G,Mmat,cSn,hne]
   · intro hk;exact absurd (fMU k) hk
  rw [h1];simp only [G,Mmat,cSn,false_and,↓reduceIte]
  rw [hpderiv_comp_Φ_tang hwG hdu₁ k,hpderiv_comp_Φ_last hwG hdu₁];dsimp [pFun] at h0 ⊢;field_simp [h0];ring
 have h7:∀ w∈Z1 R₀,h4 (Fin.last m) w=Z0 (Fin.last m) u₁ (Φ w)+∑ k:Fin m,(Z0 (Fin.castSucc k) ρ₁ (Φ w) / pFun w)*Z0 (Fin.castSucc k) u₁ (Φ w):=by
  intro w hw;have hwG:w∈U_G:=hUs (sC hw);have hdu₁ : DAt ℝ u₁ (Φ w) :=
   (hu₁_sm.contDiffAt (hD₁_open.mem_nhds (hΦ_maps_open hw))).differentiableAt (by simp)
  have h0:pFun w ≠ 0:=hp_ne_all w hwG;dsimp [h4];rw [fSU];simp only [G,Mmat,true_and,↓reduceIte,cSn,fSU]
  have hr:∑ k:Fin m,(Z0 (Fin.castSucc k) ρ₁ (Φ w) / pFun w)*Z0 (Fin.castSucc k) uT w=(∑ k:Fin m,(Z0 (Fin.castSucc k) ρ₁ (Φ w) / pFun w)*Z0 (Fin.castSucc k) u₁ (Φ w)) - (∑ k:Fin m,(Z0 (Fin.castSucc k) ρ₁ (Φ w))^2 / (pFun w)^2) *
   Z0 (Fin.last m) u₁ (Φ w):=by
   rw [Finset.sum_mul,← Finset.sum_sub_distrib]
   refine fSC rfl fun k _ => ?_
   rw [hpderiv_comp_Φ_tang hwG hdu₁ k];dsimp [pFun] at h0 ⊢;field_simp [h0]
  rw [hr,hpderiv_comp_Φ_last hwG hdu₁];have h8:(∑ k:Fin m,(Z0 (Fin.castSucc k) ρ₁ (Φ w))^2) / (pFun w)^2=∑ k:Fin m,(Z0 (Fin.castSucc k) ρ₁ (Φ w))^2 / (pFun w)^2 :=
   Finset.sum_div _ _ _
  dsimp [pFun] at h0 h8 ⊢;rw [← h8];set S_u:ℝ:=∑ k:Fin m,(Z0 (Fin.castSucc k) ρ₁ (Φ w) / Z0 (Fin.last m) ρ₁ (Φ w))*Z0 (Fin.castSucc k) u₁ (Φ w);set S_ρ : ℝ:=∑ k:Fin m,(Z0 (Fin.castSucc k) ρ₁ (Φ w))^2
  field_simp [h0];ring
 have hzG:z∈U_G:=hUs (sC hz);have hzD₁ : Φ z∈D₁ := hΦ_maps_open hz;have h9 : Φ z∈Metric.ball (0:P1 m) r_p:=hΦ_maps_rp z hzG;have h0:pFun z ≠ 0:=hp_ne_all z hzG
 have ha:IsOpen (Z1 (m:=m) R₀):=by unfold Z1;exact Z7 _ _
 rw [fSU];have he:∀ k:Fin m,Z0 (Fin.castSucc k) (h4 (Fin.castSucc k)) z=Z0 (Fin.castSucc k) (Z0 (Fin.castSucc k) u₁) (Φ z) / pFun z - Z0 (Fin.castSucc k) u₁ (Φ z)*Z0 (Fin.castSucc k) (Z0 (Fin.last m) ρ₁) (Φ z) / (pFun z)^2 - Z0 (Fin.castSucc k) ρ₁ (Φ z) *
  Z0 (Fin.last m) (Z0 (Fin.castSucc k) u₁) (Φ z) / (pFun z)^2 +
  Z0 (Fin.castSucc k) ρ₁ (Φ z)*Z0 (Fin.castSucc k) u₁ (Φ z)*Z0 (Fin.last m) (Z0 (Fin.last m) ρ₁) (Φ z) / (pFun z)^3:=by
  intro k
  have hc:Z0 (Fin.castSucc k) (h4 (Fin.castSucc k)) z=Z0 (Fin.castSucc k) (fun w=>Z0 (Fin.castSucc k) u₁ (Φ w) / pFun w) z:=by
   apply Zr
   filter_upwards [ha.mem_nhds hz] with w hw
   exact h6 k w hw
  rw [hc];have hd:DAt ℝ (Z0 (Fin.castSucc k) u₁) (Φ z) :=
   ((Zd (Fin.castSucc k) hD₁_open hu₁_sm).contDiffAt (hD₁_open.mem_nhds hzD₁)).differentiableAt (by simp)
  have hm:DAt ℝ (fun w=>Z0 (Fin.castSucc k) u₁ (Φ w)) z :=
   hd.comp z (hΦ_an z hzG).differentiableAt
  have hn:DAt ℝ pFun z:=(h5 z hzG).differentiableAt;rw [U8 (Fin.castSucc k) hm hn h0];have hg:DAt ℝ (Z0 (Fin.last m) ρ₁) (Φ z) :=
   (hpd_ρ₁_an (Fin.last m) (Φ z) h9).differentiableAt
  have h1:Z0 (Fin.castSucc k) (fun w=>Z0 (Fin.castSucc k) u₁ (Φ w)) z=Z0 (Fin.castSucc k) (Z0 (Fin.castSucc k) u₁) (Φ z) - (Z0 (Fin.castSucc k) ρ₁ (Φ z) / pFun z)*Z0 (Fin.last m) (Z0 (Fin.castSucc k) u₁) (Φ z) :=
   hpderiv_comp_Φ_tang hzG hd k
  have h2:Z0 (Fin.castSucc k) pFun z=Z0 (Fin.castSucc k) (Z0 (Fin.last m) ρ₁) (Φ z) - (Z0 (Fin.castSucc k) ρ₁ (Φ z) / pFun z)*Z0 (Fin.last m) (Z0 (Fin.last m) ρ₁) (Φ z) :=
   hpderiv_comp_Φ_tang hzG hg k
  rw [h1,h2];field_simp [h0];ring
 have hf:Z0 (Fin.last m) (h4 (Fin.last m)) z=Z0 (Fin.last m) (Z0 (Fin.last m) u₁) (Φ z) / pFun z+∑ k:Fin m,(Z0 (Fin.last m) (Z0 (Fin.castSucc k) ρ₁) (Φ z)*Z0 (Fin.castSucc k) u₁ (Φ z) / (pFun z)^2+Z0 (Fin.castSucc k) ρ₁ (Φ z) *
  Z0 (Fin.last m) (Z0 (Fin.castSucc k) u₁) (Φ z) / (pFun z)^2 -
  Z0 (Fin.castSucc k) ρ₁ (Φ z)*Z0 (Fin.castSucc k) u₁ (Φ z)*Z0 (Fin.last m) (Z0 (Fin.last m) ρ₁) (Φ z) / (pFun z)^3):=by
  have hc:Z0 (Fin.last m) (h4 (Fin.last m)) z=Z0 (Fin.last m) (fun w=>Z0 (Fin.last m) u₁ (Φ w)+∑ k:Fin m,(Z0 (Fin.castSucc k) ρ₁ (Φ w) / pFun w)*Z0 (Fin.castSucc k) u₁ (Φ w)) z:=by
   apply Zr
   filter_upwards [ha.mem_nhds hz] with w hw
   exact h7 w hw
  rw [hc];have hh:DAt ℝ (Z0 (Fin.last m) u₁) (Φ z) :=
   ((Zd (Fin.last m) hD₁_open hu₁_sm).contDiffAt (hD₁_open.mem_nhds hzD₁)).differentiableAt (by simp)
  have hb:∀ k:Fin m,DAt ℝ (fun w=>(Z0 (Fin.castSucc k) ρ₁ (Φ w) / pFun w)*Z0 (Fin.castSucc k) u₁ (Φ w)) z:=by
   intro k
   have h1:DAt ℝ (fun w=>Z0 (Fin.castSucc k) ρ₁ (Φ w)) z :=
    ((hpd_ρ₁_an (Fin.castSucc k) (Φ z) h9).comp (hΦ_an z hzG)).differentiableAt
   have h2:DAt ℝ pFun z:=(h5 z hzG).differentiableAt
   have h3:DAt ℝ (fun w=>Z0 (Fin.castSucc k) u₁ (Φ w)) z :=
    ((Zd (Fin.castSucc k) hD₁_open hu₁_sm).contDiffAt (hD₁_open.mem_nhds hzD₁)).differentiableAt (by simp) |>.comp z (hΦ_an z hzG).differentiableAt
   exact (X3 h1 h2 h0).fun_mul h3
  have ho:DAt ℝ (fun w=>∑ k:Fin m,(Z0 (Fin.castSucc k) ρ₁ (Φ w) / pFun w)*Z0 (Fin.castSucc k) u₁ (Φ w)) z :=
   DifferentiableAt.fun_sum fun k _=>hb k
  have hda_um_Φ : DAt ℝ (fun w=>Z0 (Fin.last m) u₁ (Φ w)) z :=
   hh.comp z (hΦ_an z hzG).differentiableAt
  have hq:=hpderiv_comp_Φ_last hzG hh
  rw [U9 (Fin.last m) hda_um_Φ ho,
   show (fun w=>Z0 (Fin.last m) u₁ (Φ w))=Z0 (Fin.last m) u₁ ∘ Φ from rfl,
   hq,Wp Finset.univ (Fin.last m) fun k _=>hb k]
  rw [div_eq_inv_mul]
  congr 1
  refine fSC rfl fun k _ => ?_
  have hp:DAt ℝ (Z0 (Fin.castSucc k) ρ₁) (Φ z) :=
   (hpd_ρ₁_an (Fin.castSucc k) (Φ z) h9).differentiableAt
  have hg:DAt ℝ (Z0 (Fin.last m) ρ₁) (Φ z) :=
   (hpd_ρ₁_an (Fin.last m) (Φ z) h9).differentiableAt
  have hi:DAt ℝ (Z0 (Fin.castSucc k) u₁) (Φ z) :=
   ((Zd (Fin.castSucc k) hD₁_open hu₁_sm).contDiffAt (hD₁_open.mem_nhds hzD₁)).differentiableAt (by simp)
  have hq_Φ : DAt ℝ (fun w=>Z0 (Fin.castSucc k) ρ₁ (Φ w)) z :=
   hp.comp z (hΦ_an z hzG).differentiableAt
  have hp_Φ : DAt ℝ pFun z:=(h5 z hzG).differentiableAt
  have huk_Φ : DAt ℝ (fun w=>Z0 (Fin.castSucc k) u₁ (Φ w)) z :=
   hi.comp z (hΦ_an z hzG).differentiableAt
  have ht:Z0 (Fin.last m) (fun w=>Z0 (Fin.castSucc k) ρ₁ (Φ w)) z=(Z0 (Fin.last m) ρ₁ (Φ z))⁻¹ * Z0 (Fin.last m) (Z0 (Fin.castSucc k) ρ₁) (Φ z) :=
   hpderiv_comp_Φ_last hzG hp
  have hv:Z0 (Fin.last m) pFun z=(Z0 (Fin.last m) ρ₁ (Φ z))⁻¹ * Z0 (Fin.last m) (Z0 (Fin.last m) ρ₁) (Φ z) :=
   hpderiv_comp_Φ_last hzG hg
  have hs:Z0 (Fin.last m) (fun w=>Z0 (Fin.castSucc k) u₁ (Φ w)) z=(Z0 (Fin.last m) ρ₁ (Φ z))⁻¹ * Z0 (Fin.last m) (Z0 (Fin.castSucc k) u₁) (Φ z) :=
   hpderiv_comp_Φ_last hzG hi
  rw [Wa (Fin.last m) (X3 hq_Φ hp_Φ h0) huk_Φ,U8 (Fin.last m) hq_Φ hp_Φ h0,ht,hv,hs];dsimp [pFun] at h0 ⊢;field_simp [h0];ring
 simp_rw [he];rw [hf]
 have hj:∀ k:Fin m,Z0 (Fin.castSucc k) (Z0 (Fin.last m) ρ₁) (Φ z)=Z0 (Fin.last m) (Z0 (Fin.castSucc k) ρ₁) (Φ z):=fun k =>
  U6 (Fin.castSucc k) (Fin.last m) ((hρ₁_an (Φ z) h9).contDiffAt (n:=2))
 simp_rw [hj]
 have hl:(∑ k:Fin m,(Z0 (Fin.castSucc k) (Z0 (Fin.castSucc k) u₁) (Φ z) / pFun z - Z0 (Fin.castSucc k) u₁ (Φ z)*Z0 (Fin.last m) (Z0 (Fin.castSucc k) ρ₁) (Φ z) / (pFun z)^2 - Z0 (Fin.castSucc k) ρ₁ (Φ z)*Z0 (Fin.last m) (Z0 (Fin.castSucc k) u₁) (Φ z) / (pFun z)^2 +
  Z0 (Fin.castSucc k) ρ₁ (Φ z)*Z0 (Fin.castSucc k) u₁ (Φ z)*Z0 (Fin.last m) (Z0 (Fin.last m) ρ₁) (Φ z) / (pFun z)^3)) +
  (Z0 (Fin.last m) (Z0 (Fin.last m) u₁) (Φ z) / pFun z+∑ k:Fin m,(Z0 (Fin.last m) (Z0 (Fin.castSucc k) ρ₁) (Φ z)*Z0 (Fin.castSucc k) u₁ (Φ z) / (pFun z)^2+Z0 (Fin.castSucc k) ρ₁ (Φ z)*Z0 (Fin.last m) (Z0 (Fin.castSucc k) u₁) (Φ z) / (pFun z)^2 -
   Z0 (Fin.castSucc k) ρ₁ (Φ z)*Z0 (Fin.castSucc k) u₁ (Φ z)*Z0 (Fin.last m) (Z0 (Fin.last m) ρ₁) (Φ z) / (pFun z)^3)) =
  (∑ i:F1 m,Z0 i (Z0 i u₁) (Φ z)) / pFun z:=by
  rw [fSU,add_div,Finset.sum_div]
  have hsum_add:(∑ k:Fin m,(Z0 (Fin.castSucc k) (Z0 (Fin.castSucc k) u₁) (Φ z) / pFun z - Z0 (Fin.castSucc k) u₁ (Φ z)*Z0 (Fin.last m) (Z0 (Fin.castSucc k) ρ₁) (Φ z) / (pFun z)^2 - Z0 (Fin.castSucc k) ρ₁ (Φ z) *
   Z0 (Fin.last m) (Z0 (Fin.castSucc k) u₁) (Φ z) / (pFun z)^2 +
   Z0 (Fin.castSucc k) ρ₁ (Φ z)*Z0 (Fin.castSucc k) u₁ (Φ z)*Z0 (Fin.last m) (Z0 (Fin.last m) ρ₁) (Φ z) / (pFun z)^3)) +
   (∑ k:Fin m,(Z0 (Fin.last m) (Z0 (Fin.castSucc k) ρ₁) (Φ z)*Z0 (Fin.castSucc k) u₁ (Φ z) / (pFun z)^2+Z0 (Fin.castSucc k) ρ₁ (Φ z)*Z0 (Fin.last m) (Z0 (Fin.castSucc k) u₁) (Φ z) / (pFun z)^2 - Z0 (Fin.castSucc k) ρ₁ (Φ z)*Z0 (Fin.castSucc k) u₁ (Φ z) *
    Z0 (Fin.last m) (Z0 (Fin.last m) ρ₁) (Φ z) / (pFun z)^3)) =
   ∑ k:Fin m,Z0 (Fin.castSucc k) (Z0 (Fin.castSucc k) u₁) (Φ z) / pFun z:=by
   rw [← fSA]
   refine fSC rfl fun k _=>by ring
  linarith
 rw [hl,hu₁_harm (Φ z) hzD₁,zero_div]
private lemma Xq {m:ℕ}
 {R₀ : ℝ} (hR₀ : 0 < R₀)
 {uT:P1 m->ℝ}
 {G:F1 m->F1 m->P1 m->ℝ}
 {c:Pt m->ℝ}
 {U_G:Set (P1 m)} (hUs:closure (Z1 R₀) ⊆ U_G)
 (hGa:∀ i j,AnalyticOnNhd ℝ (G i j) U_G)
 (huTilde_C1:CDO ℝ 1 uT (closure (Z1 R₀)))
 (huTilde_smooth:CDO ℝ (⊤ : ℕ∞) uT (Z1 R₀))
 (hPd:∀ z∈Z1 R₀,∑ i:F1 m,Z0 i (fun w=>∑ j:F1 m,G i j w*Z0 j uT w) z=0)
 (hVcl_top:∀ z' ∈ Z5 R₀,∑ j:F1 m,G (Fin.last m) j (Z6 z' 0)*fderivWithin ℝ uT (closure (Z1 R₀)) (Z6 z' 0) (Zc j)=c z' * uT (Z6 z' 0))
 (ψ : P1 m->ℝ) (r₁ : ℝ) (hr₁_pos:0 < r₁) (hr₁_lt:r₁ < R₀)
 (hψ_C1:CDO ℝ 1 ψ (closure (Z1 R₀)))
 (hψ_supp:∀ z∈closure (Z1 R₀),((∃ k:Fin m,r₁ ≤ |z (Fin.castSucc k)|)∨z (Fin.last m) ≤ -r₁) -> ψ z=0) :
 ∫ z in Z1 R₀,∑ i:F1 m,∑ j:F1 m,G i j z*Z0 j uT z*Z0 i ψ z=∫ z' in Z5 R₀,c z' * uT (Z6 z' 0) * ψ (Z6 z' 0):=by
 have hhab_R₀ : ∀ k:F1 m,-R₀ < (if k=Fin.last m then 0 else R₀):=by
  intro k;split_ifs <;> linarith
 have hf:UniqueDiffOn ℝ (closure (Z1 R₀)):=Y0 hhab_R₀
 let duCl:F1 m->P1 m->ℝ:=fun j z =>
  fderivWithin ℝ uT (closure (Z1 R₀)) z (Zc j)
 let dψCl:F1 m->P1 m->ℝ:=fun i z =>
  fderivWithin ℝ ψ (closure (Z1 R₀)) z (Zc i)
 have hg:∀ j,COn (duCl j) (closure (Z1 R₀)):=fun j =>
  ((huTilde_C1.continuousOn_fderivWithin hf le_rfl).clm_apply cOC)
 have hdψCl_cont:∀ i,COn (dψCl i) (closure (Z1 R₀)):=fun i =>
  ((hψ_C1.continuousOn_fderivWithin hf le_rfl).clm_apply cOC)
 have hb:IsOpen (Z1 (m:=m) R₀):=by unfold Z1;exact Z7 _ _
 have h8:∀ j,∀ z∈Z1 R₀,duCl j z=Z0 j uT z:=by
  intro j z hz;dsimp [duCl,Z0];rw [fderivWithin_of_mem_nhds (fMS (hb.mem_nhds hz) sC)]
 have hdψCl_open:∀ i,∀ z∈Z1 R₀,dψCl i z=Z0 i ψ z:=by
  intro i z hz;dsimp [dψCl,Z0];rw [fderivWithin_of_mem_nhds (fMS (hb.mem_nhds hz) sC)]
 let h2:F1 m->P1 m->ℝ:=fun i z =>
  ∑ j:F1 m,G i j z*Z0 j uT z
 let Vcl:F1 m->P1 m->ℝ:=fun i z =>
  ∑ j:F1 m,G i j z*duCl j z
 have h5:∀ i,COn (Vcl i) (closure (Z1 R₀)):=fun i =>
  continuousOn_finsetSum _ fun j _ =>
   ((hGa i j).continuousOn.mono hUs).mul (hg j)
 have he:Continuous (fun w' : Pt m=>Z6 w' 0) :=
  (LinearMap.toContinuousLinearMap
   { toFun:=fun w' => Z6 w' 0
     map_add' := fun a b=>by ext i;refine Fin.lastCases ?_ ?_ i <;> simp
     map_smul' := fun (r:ℝ) a=>by
      ext i;refine Fin.lastCases ?_ ?_ i <;> simp [pSA] }).continuous
 have g6:∀ ε : ℝ,0 < ε -> ε < r₁ → ∫ z in Ze (fun _ => -R₀) (fun i=>if i=Fin.last m then -ε else R₀),∑ i:F1 m,Vcl i z*dψCl i z=∫ z' in Z5 R₀,Vcl (Fin.last m) (Z6 z' (-ε)) * ψ (Z6 z' (-ε)):=by
  intro ε hε_pos hε_lt
  let aε : F1 m->ℝ:=fun _ => -R₀
  let bε : F1 m->ℝ:=fun i=>if i=Fin.last m then -ε else R₀
  let r₂ : ℝ:=(r₁ + R₀) / 2
  have hr₂_gt:r₁ < r₂ := by dsimp [r₂];linarith
  have hr₂_lt:r₂ < R₀ := by dsimp [r₂];linarith
  let a2:F1 m->ℝ:=fun _ => -r₂
  let b2:F1 m->ℝ:=fun i=>if i=Fin.last m then -ε else r₂
  have hh:∀ i,a2 i < b2 i:=by intro i;dsimp [a2,b2,r₂];split_ifs <;> linarith
  have h0:closure (Ze a2 b2) ⊆ Z1 R₀ := by
   intro z hz i;rw [Zb hh] at hz;have hi:=hz i;dsimp [a2,b2] at hi;dsimp [Z1,Ze]
   split_ifs at hi ⊢ <;> constructor <;> linarith [hi.1,hi.2]
  have g7:Ze a2 b2 ⊆ Ze aε bε := fun z hz i=>by
   have hi:=hz i;dsimp [a2,b2,aε,bε] at hi ⊢
   split_ifs at hi ⊢ <;> constructor <;> linarith [hi.1,hi.2]
  have hdψ_zero_out:∀ z∈closure (Z1 R₀),((∃ k:Fin m,r₂ ≤ |z (Fin.castSucc k)|)∨z (Fin.last m) ≤ -r₂) → ψ z=0∧∀ i,dψCl i z=0:=by
   intro z hz hu
   have hψ0 : ψ z=0:=by
    apply hψ_supp z hz
    rcases hu with ⟨k,hk⟩ | hm
    · exact Or.inl ⟨k,by linarith⟩
    · exact Or.inr (by linarith)
   refine ⟨hψ0,fun i => ?_⟩
   have ht:IsOpen ({w:P1 m |
    (∃ k:Fin m,r₁ < |w (Fin.castSucc k)|)∨w (Fin.last m) < -r₁}):=by
    convert (isOpen_iUnion fun k:Fin m=>(isOpen_Ioi (a:=r₁)).preimage (continuous_abs.comp (ePr (Fin.castSucc k)).continuous)).union ((isOpen_Iio (a := -r₁)).preimage (ePr (Fin.last m)).continuous) using 1
    ext w;simp
   have gm:z∈{w:P1 m |
    (∃ k:Fin m,r₁ < |w (Fin.castSucc k)|)∨w (Fin.last m) < -r₁}:=by
    rcases hu with ⟨k,hk⟩ | hm
    · exact Or.inl ⟨k,by linarith⟩
    · exact Or.inr (by linarith)
   have gu : ψ =ᶠ[𝓝[closure (Z1 R₀)] z] fun _=>(0:ℝ):=by
    filter_upwards [nhdsWithin_le_nhds (ht.mem_nhds gm),self_mem_nhdsWithin] with w hw hw_cl
    apply hψ_supp w hw_cl
    rcases hw with ⟨k,hk⟩ | hm
    · exact Or.inl ⟨k,lL hk⟩
    · exact Or.inr (lL hm)
   have gv:fderivWithin ℝ ψ (closure (Z1 R₀)) z=0:=by
    rw [gu.fderivWithin_eq]
    · exact (hasFDerivWithinAt_const (0:ℝ) z (closure (Z1 R₀))).fderivWithin (hf z hz)
    · exact hψ0
   simp [dψCl,gv]
  have hj:∫ z in Ze aε bε,∑ i:F1 m,Vcl i z*dψCl i z=∫ z in Ze a2 b2,∑ i:F1 m,Vcl i z*dψCl i z:=by
   refine sAE (Z4 _ _).nullMeasurableSet g7 (ae_of_all _ fun z ⟨hzε,hzn2⟩ => ?_)
   have gn:z∈closure (Z1 R₀):=by
    unfold Z1;rw [Zb hhab_R₀];intro i;have hi:=hzε i;dsimp [aε,bε] at hi
    split_ifs at hi ⊢ <;> constructor <;> linarith [hi.1,hi.2,hε_pos]
   have hu:(∃ k:Fin m,r₂ ≤ |z (Fin.castSucc k)|)∨z (Fin.last m) ≤ -r₂ := by
    by_contra hnot;push_neg at hnot;apply hzn2;intro i;dsimp [Ze,a2,b2]
    refine Fin.lastCases ?_ ?_ i
    · simp only [if_pos rfl]
      have gf:=hzε (Fin.last m);simp only [aε,bε,if_pos rfl] at gf;exact ⟨hnot.2,gf.2⟩
    · intro k;simp only [cSn,if_false];exact abs_lt.mp (hnot.1 k)
   have hd0:=(hdψ_zero_out z gn hu).2
   exact Finset.sum_eq_zero fun i _=>by rw [hd0 i,mZ]
  rw [hj];have hK2:=Zj hh
  have hp:∀ i,CDO ℝ (⊤ : ℕ∞) (h2 i) (Z1 R₀):=by
   intro i
   refine ContDiffOn.sum fun j _ => ?_
   have go:CDO ℝ (⊤ : ℕ∞) (G i j) (Z1 R₀):=fun z hz =>
    (hGa i j z (hUs (sC hz))).contDiffAt.contDiffWithinAt
   exact go.mul (Zd j (Z7 _ _) huTilde_smooth)
  have h9:∀ i,∀ z∈closure (Ze a2 b2),Vcl i z=h2 i z:=fun i z hz=>by
   dsimp [Vcl,h2]
   exact fSC rfl fun j _=>by rw [h8 j z (h0 hz)]
  have h3:closure (Ze a2 b2) ⊆ closure (Z1 R₀):=h0.trans sC
  have hint_Vψ : ∀ i:F1 m,IOn (fun z=>Vcl i z*dψCl i z) (Ze a2 b2):=fun i =>
   (((h5 i).mono h3).mul ((hdψCl_cont i).mono h3)).integrableOn_compact hK2
    |>.mono_set sC
  rw [iFS _ fun i _=>hint_Vψ i]
  have hv:∀ i:F1 m,∫ z in Ze a2 b2,Vcl i z*dψCl i z=(∫ y in Set.univ.pi (fun j:Fin m=>Set.Ioo (a2 (i.succAbove j)) (b2 (i.succAbove j))),(h2 i (Za i (b2 i) y) * ψ (Za i (b2 i) y) - h2 i (Za i (a2 i) y) * ψ (Za i (a2 i) y))) -
   ∫ z in Ze a2 b2,Z0 i (h2 i) z * ψ z:=by
   intro i;have gh:∫ z in Ze a2 b2,Vcl i z*dψCl i z=∫ z in Ze a2 b2,h2 i z*dψCl i z :=
    sIC (Z4 _ _) fun z hz=>by
     rw [h9 i z (sC hz)]
   rw [gh]
   have h1:=V0 i hh ((hp i).continuousOn.mono h0) (hψ_C1.continuousOn.mono h3) ((Zd i (Z7 _ _) (hp i)).continuousOn.mono h0) ((hdψCl_cont i).mono h3) (fun z hz=>by
    have hda:=((hp i).contDiffAt ((Z7 _ _).mem_nhds (h0 (sC hz)))).differentiableAt (by simp)
    have hl:HDA (fun t:ℝ=>z+(t - z i)•Zc i) (Zc i) (z i):=by
     simpa using (((hasDerivAt_id (z i)).sub_const (z i)).smul_const (Zc i)).const_add z
    have hz0:z+(z i - z i)•Zc i=z:=by simp
    have hfd:HasFDerivAt (h2 i) (fderiv ℝ (h2 i) z) (z+(z i - z i)•Zc i):=by
     rw [hz0];exact hda.hasFDerivAt
    exact hfd.comp_hasDerivAt (z i) hl)
    (fun z hz=>by
     have hda:DAt ℝ ψ z:=by
      have hcw:=hψ_C1.contDiffAt (fMS ((Z7 _ _).mem_nhds (h0 (sC hz))) sC);exact hcw.differentiableAt (by simp)
     have hl:HDA (fun t:ℝ=>z+(t - z i)•Zc i) (Zc i) (z i):=by
      simpa using (((hasDerivAt_id (z i)).sub_const (z i)).smul_const (Zc i)).const_add z
     have hz0:z+(z i - z i)•Zc i=z:=by simp
     have hfd:HasFDerivAt ψ (fderiv ℝ ψ z) (z+(z i - z i)•Zc i):=by
      rw [hz0];exact hda.hasFDerivAt
     have hc:=hfd.comp_hasDerivAt (z i) hl
     have gw:fderiv ℝ ψ z (Zc i)=dψCl i z:=by
      rw [hdψCl_open i z (h0 (sC hz))];rfl
     rwa [gw] at hc)
   linarith
  simp_rw [hv];rw [Finset.sum_sub_distrib]
  have hx:∑ i:F1 m,∫ z in Ze a2 b2,Z0 i (h2 i) z * ψ z=0:=by
   rw [← iFS]
   · refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
     rw [← Finset.sum_mul,hPd z (h0 (sC hz)),zero_mul]
   · intro i _
     have hc:COn (fun z=>Z0 i (h2 i) z * ψ z) (closure (Ze a2 b2)) :=
      ((Zd i (Z7 _ _) (hp i)).continuousOn.mono h0).mul (hψ_C1.continuousOn.mono h3)
     exact (hc.integrableOn_compact hK2).mono_set sC
  rw [hx,sub_zero,fSU]
  have ho:∀ k:Fin m,∫ y in Set.univ.pi (fun j:Fin m =>
   Set.Ioo (a2 ((Fin.castSucc k).succAbove j)) (b2 ((Fin.castSucc k).succAbove j))),
   (h2 (Fin.castSucc k) (Za (Fin.castSucc k) (b2 (Fin.castSucc k)) y) * ψ (Za (Fin.castSucc k) (b2 (Fin.castSucc k)) y) - h2 (Fin.castSucc k) (Za (Fin.castSucc k) (a2 (Fin.castSucc k)) y) * ψ (Za (Fin.castSucc k) (a2 (Fin.castSucc k)) y))=0:=by
   intro k
   refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
   have h7:∀ c∈Set.Icc (a2 (Fin.castSucc k)) (b2 (Fin.castSucc k)),Za (Fin.castSucc k) c y∈closure (Z1 R₀):=by
    intro c hc
    apply h3;rw [Zb hh]
    intro i;refine Fin.succAboveCases (Fin.castSucc k) ?_ ?_ i
    · simpa using hc
    · intro j;simpa using ioS (hy j (Set.mem_univ j))
   have hψ1 : ψ (Za (Fin.castSucc k) (b2 (Fin.castSucc k)) y)=0:=by
    apply hψ_supp _ (h7 _ ⟨lL (hh _),le_rfl⟩)
    refine Or.inl ⟨k,?_⟩
    simp [b2,cSn,aOP (by linarith:0 < r₂)];linarith
   have hψ2 : ψ (Za (Fin.castSucc k) (a2 (Fin.castSucc k)) y)=0:=by
    apply hψ_supp _ (h7 _ ⟨le_rfl,lL (hh _)⟩)
    refine Or.inl ⟨k,?_⟩
    simp [a2,abs_neg,aOP (by linarith:0 < r₂)];linarith
   rw [hψ1,hψ2];ring
  rw [Finset.sum_eq_zero fun k _=>ho k,zero_add]
  have g8:∀ j:Fin m,(Fin.last m).succAbove j ≠ Fin.last m:=fun j =>
   Fin.succAbove_ne _ j
  have hS2:Set.univ.pi (fun j:Fin m =>
   Set.Ioo (a2 ((Fin.last m).succAbove j)) (b2 ((Fin.last m).succAbove j))) =
   Set.univ.pi (fun _:Fin m=>Set.Ioo (-r₂) r₂):=by
   ext y;simp [a2,b2,g8]
  rw [hS2];let e:(Fin m->ℝ) ≃ᵐ Pt m:=MeasurableEquiv.toLp 2 (Fin m->ℝ);have hmp:MeasurePreserving e volume volume:=PiLp.volume_preserving_toLp (Fin m)
  have gp:e ⁻¹' Z5 r₂ = Set.univ.pi (fun _:Fin m=>Set.Ioo (-r₂) r₂):=by
   ext y;simp [Z5,Ze,e]
  rw [← gp]
  have htr:=hmp.setIntegral_preimage_emb e.measurableEmbedding (fun z' : Pt m=>Vcl (Fin.last m) (Z6 z' (-ε)) * ψ (Z6 z' (-ε))) (Z5 r₂)
  have ha:Z5 (d:=m) r₂ ⊆ Z5 R₀ := fun z' hz' k =>
   ⟨by linarith [(hz' k).1],by linarith [(hz' k).2]⟩
  have gi:∫ z' in Z5 r₂,Vcl (Fin.last m) (Z6 z' (-ε)) * ψ (Z6 z' (-ε))=∫ z' in Z5 R₀,Vcl (Fin.last m) (Z6 z' (-ε)) * ψ (Z6 z' (-ε)):=by
   symm
   refine sAE (Z4 _ _).nullMeasurableSet ha (ae_of_all _ fun z' ⟨hz'R,hz'n2⟩ => ?_)
   have h7:Z6 z' (-ε)∈closure (Z1 R₀):=by
    unfold Z1;rw [Zb hhab_R₀]
    intro i;refine Fin.lastCases ?_ ?_ i
    · simp;constructor <;> linarith
    · intro k;simp [cSn];exact ioS (hz'R k)
   have hu:∃ k:Fin m,r₁ ≤ |(Z6 z' (-ε)) (Fin.castSucc k)| := by
    by_contra hall;push_neg at hall
    apply hz'n2;intro k
    have hk:=hall k;simp only [W0] at hk;exact abs_lt.mp (lt_trans hk hr₂_gt)
   rw [hψ_supp _ h7 (Or.inl hu),mZ]
  rw [← gi,← htr]
  refine sIC ((Z4 _ _).preimage e.measurable) fun y hy => ?_
  have hq:∀ t:ℝ,Za (Fin.last m) t y=Z6 (e y) t:=by
   intro t;ext i;refine Fin.lastCases ?_ ?_ i
   · simp [Z6,Za,e]
   · intro j
     have gg:(Fin.last m).succAbove j=Fin.castSucc j:=congrFun Fin.succAbove_last j;rw [← gg,W7,gg,W0];rfl
  have gq:b2 (Fin.last m) = -ε := if_pos rfl;have gr:a2 (Fin.last m) = -r₂ := rfl;rw [gq,gr,hq (-ε),hq (-r₂)]
  have gc:Z6 (e y) (-r₂)∈closure (Z1 R₀):=by
   unfold Z1;rw [Zb hhab_R₀]
   intro i;refine Fin.lastCases ?_ ?_ i
   · simp;constructor <;> linarith
   · intro k;simp [cSn];exact ioS (ha hy k)
  have g0 : ψ (Z6 (e y) (-r₂))=0 :=
   hψ_supp _ gc (Or.inr (by simp;linarith))
  have g9:Z6 (e y) (-ε)∈closure (Ze a2 b2):=by
   rw [Zb hh]
   intro i;refine Fin.lastCases ?_ ?_ i
   · simp [a2,b2];linarith
   · intro k;simp [a2,b2,cSn];exact ioS (hy k)
  rw [g0,mZ,sub_zero,h9 (Fin.last m) _ g9]
 let εSeq:ℕ->ℝ:=fun n=>r₁ / ((n:ℝ)+2)
 have hε_pos:∀ n,0 < εSeq n:=fun n=>div_pos hr₁_pos (by positivity)
 have hε_lt:∀ n,εSeq n < r₁ := fun n=>by
  dsimp [εSeq];rw [div_lt_iff₀ (by positivity)]
  have:(1:ℝ) < (n:ℝ)+2:=by linarith [nCN (α := ℝ) n]
  nlinarith
 have hε_tend:Tendsto εSeq atTop (𝓝 0):=by
  simpa using tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
 have ga:IsCompact (closure (Z1 R₀)):=Zj hhab_R₀
 let h4:P1 m->ℝ:=fun z=>∑ i:F1 m,Vcl i z*dψCl i z
 have h6:COn h4 (closure (Z1 R₀)) :=
  continuousOn_finsetSum _ fun i _=>(h5 i).mul (hdψCl_cont i)
 obtain ⟨M_lhs,gb⟩:=ga.exists_bound_of_continuousOn h6
 have g1:Tendsto (fun n=>∫ z in Ze (fun _ => -R₀) (fun i=>if i=Fin.last m then -εSeq n else R₀),h4 z) atTop (𝓝 (∫ z in Z1 R₀,h4 z)):=by
  have gx:∀ n,∫ z in Ze (fun _ => -R₀) (fun i=>if i=Fin.last m then -εSeq n else R₀),h4 z=∫ z in Z1 R₀,(Ze (fun _ => -R₀) (fun i=>if i=Fin.last m then -εSeq n else R₀)).indicator h4 z:=by
   intro n
   have gy:Ze (fun _ => -R₀) (fun i=>if i=Fin.last m then -εSeq n else R₀) ⊆ Z1 R₀ := fun z hz i=>by
    have hi:=hz i;dsimp [Z1,Ze] at hi ⊢
    split_ifs at hi ⊢ <;> constructor <;> linarith [hi.1,hi.2,hε_pos n]
   rw [MeasureTheory.setIntegral_indicator (Z4 _ _),Set.inter_eq_right.mpr gy]
  simp_rw [gx]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _=>M_lhs) ?_ ?_ ?_ ?_
  · intro n
    exact ((h6.mono sC).aestronglyMeasurable (Z4 _ _)).indicator (Z4 _ _)
  · exact integrableOn_const (hs:=(lt_of_le_of_lt (measure_mono sC) ga.measure_lt_top).ne)
  · intro n
    filter_upwards [aRM (Z4 _ _)] with z hz
    by_cases g2:z∈Ze (fun _ => -R₀) (fun i=>if i=Fin.last m then -εSeq n else R₀)
    · rw [Set.indicator_of_mem g2];exact gb z (sC hz)
    · rw [Set.indicator_of_notMem g2,norm_zero]
      exact lT (norm_nonneg _) (gb z (sC hz))
  · filter_upwards [aRM (Z4 _ _)] with z hz
    have hzm:z (Fin.last m) < 0:=by
     have:=hz (Fin.last m);simp only [if_pos rfl] at this;exact this.2
    have hev:∀ᶠ n in atTop,(Ze (fun _ => -R₀) (fun i=>if i=Fin.last m then -εSeq n else R₀)).indicator h4 z=h4 z:=by
     filter_upwards [hε_tend.eventually (Iio_mem_nhds (neg_pos.mpr hzm))] with n hn
     have g2:z∈Ze (fun _ => -R₀) (fun i=>if i=Fin.last m then -εSeq n else R₀):=by
      intro i;have hi:=hz i;dsimp [Z1,Ze] at hi ⊢
      split_ifs at hi ⊢ with h_last
      · subst h_last;exact ⟨hi.1,by linarith⟩
      · exact hi
     exact Set.indicator_of_mem g2 _
    exact tendsto_const_nhds.congr' (hev.mono fun _ h=>h.symm)
 have hVψ_cont:COn (fun z=>Vcl (Fin.last m) z * ψ z) (closure (Z1 R₀)) :=
  (h5 (Fin.last m)).mul hψ_C1.continuousOn
 obtain ⟨M_rhs,gl⟩:=ga.exists_bound_of_continuousOn hVψ_cont
 have g3:Tendsto (fun n=>∫ z' in Z5 R₀,Vcl (Fin.last m) (Z6 z' (-εSeq n)) * ψ (Z6 z' (-εSeq n))) atTop (𝓝 (∫ z' in Z5 R₀,Vcl (Fin.last m) (Z6 z' 0) * ψ (Z6 z' 0))):=by
  have gz:IsCompact (closure (Z5 (d:=m) R₀)) :=
   Zj (fun _:Fin m=>by linarith:∀ _,-R₀ < R₀)
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _=>M_rhs) ?_ ?_ ?_ ?_
  · intro n
    have gs:MapsTo (fun z' : Pt m=>Z6 z' (-εSeq n)) (Z5 R₀) (closure (Z1 R₀)):=by
     intro z' hz';unfold Z1;rw [Zb hhab_R₀]
     intro i;refine Fin.lastCases ?_ ?_ i
     · simp;constructor <;> linarith [hε_pos n,hε_lt n]
     · intro k;simp [cSn];exact ioS (hz' k)
    have gj:Continuous (fun z' : Pt m=>Z6 z' (-εSeq n)):=by
     have heq:(fun z' : Pt m=>Z6 z' (-εSeq n))=fun z' => Z6 z' 0+(-εSeq n)•Zc (Fin.last m):=by
      ext z' i;refine Fin.lastCases ?_ ?_ i <;> simp [cSn]
     rw [heq];exact he.add cC
    exact (hVψ_cont.comp gj.continuousOn gs).aestronglyMeasurable (Z4 _ _)
  · exact integrableOn_const (hs:=(lt_of_le_of_lt (measure_mono sC) gz.measure_lt_top).ne)
  · intro n
    filter_upwards [aRM (Z4 _ _)] with z' hz'
    have g2:Z6 z' (-εSeq n)∈closure (Z1 R₀):=by
     unfold Z1;rw [Zb hhab_R₀]
     intro i;refine Fin.lastCases ?_ ?_ i
     · simp;constructor <;> linarith [hε_pos n,hε_lt n]
     · intro k;simp [cSn];exact ioS (hz' k)
    exact gl _ g2
  · filter_upwards [aRM (Z4 _ _)] with z' hz'
    have gt:Z6 z' 0∈closure (Z1 R₀):=by
     unfold Z1;rw [Zb hhab_R₀]
     intro i;refine Fin.lastCases ?_ ?_ i
     · simp;linarith
     · intro k;simp [cSn];exact ioS (hz' k)
    have gk:Tendsto (fun n=>Z6 z' (-εSeq n)) atTop (𝓝[closure (Z1 R₀)] (Z6 z' 0)):=by
     rw [tendsto_nhdsWithin_iff]
     refine ⟨?_,Eventually.of_forall fun n => ?_⟩
     · have heq:(fun n=>Z6 z' (-εSeq n))=fun n=>Z6 z' 0+(-εSeq n)•Zc (Fin.last m):=by
        ext n i;refine Fin.lastCases ?_ ?_ i <;> simp [cSn]
       rw [heq];simpa using tendsto_const_nhds.add ((hε_tend.neg).smul_const (Zc (Fin.last m)))
     · unfold Z1;rw [Zb hhab_R₀]
       intro i;refine Fin.lastCases ?_ ?_ i
       · simp;constructor <;> linarith [hε_pos n,hε_lt n]
       · intro k;simp [cSn];exact ioS (hz' k)
    exact (hVψ_cont (Z6 z' 0) gt).tendsto.comp gk
 have gd:(fun n=>∫ z in Ze (fun _ => -R₀) (fun i=>if i=Fin.last m then -εSeq n else R₀),h4 z)=fun n=>∫ z' in Z5 R₀,Vcl (Fin.last m) (Z6 z' (-εSeq n)) * ψ (Z6 z' (-εSeq n)) :=
  funext fun n=>g6 (εSeq n) (hε_pos n) (hε_lt n)
 have ge:=tendsto_nhds_unique (gd ▸ g1) g3
 have g4:∫ z in Z1 R₀,∑ i:F1 m,∑ j:F1 m,G i j z*Z0 j uT z*Z0 i ψ z=∫ z in Z1 R₀,h4 z:=by
  refine sIC (Z4 _ _) fun z hz => ?_
  dsimp [h4,Vcl]
  refine fSC rfl fun i _ => ?_
  rw [Finset.sum_mul,hdψCl_open i z hz]
  refine fSC rfl fun j _=>by rw [h8 j z hz]
 have g5:∫ z' in Z5 R₀,Vcl (Fin.last m) (Z6 z' 0) * ψ (Z6 z' 0)=∫ z' in Z5 R₀,c z' * uT (Z6 z' 0) * ψ (Z6 z' 0) :=
  sIC (Z4 _ _) fun z' hz' => by
   dsimp [Vcl,duCl];rw [hVcl_top z' hz']
 rw [g4,ge,g5]
private structure Xm (m:ℕ) (D:Set (P1 m)) (u:P1 m->ℝ) (lam:ℝ) (x₀ : P1 m) where
 r_p:ℝ
 hr_p:0 < r_p
 ρ : P1 m->ℝ
 hρ_an:∀ y∈Metric.ball x₀ r_p,An ℝ ρ y
 hρ_D:∀ y∈Metric.ball x₀ r_p,y∈D ↔ ρ y < 0
 α₀ : ℝ
 hα₀_pos:0 < α₀
 Q:P1 m ≃ₗᵢ[ℝ] P1 m
 T:P1 m->P1 m
 Tinv:P1 m->P1 m
 hT_def:∀ y,T y=x₀ + Q y
 hTinv_def:∀ x,Tinv x=Q.symm (x - x₀)
 hTTinv:∀ x,T (Tinv x)=x
 hTinvT:∀ y,Tinv (T y)=y
 hT_ball:∀ y,T y∈Metric.ball x₀ r_p↔y∈Metric.ball (0:P1 m) r_p
 D₁ : Set (P1 m)
 u₁ : P1 m->ℝ
 ρ₁ : P1 m->ℝ
 hD₁_open:IsOpen D₁
 hu₁_def:u₁ = u∘T
 hρ₁_def : ρ₁ = ρ ∘ T
 hu₁_C1:CDO ℝ 1 u₁ (closure D₁)
 hu₁_sm:CDO ℝ (⊤ : ℕ∞) u₁ D₁
 hρ₁_an:∀ y∈Metric.ball (0:P1 m) r_p,An ℝ ρ₁ y
 hρ₁_cd:CDO ℝ (⊤ : ℕ∞) ρ₁ (Metric.ball (0:P1 m) r_p)
 hρ₁_0 : ρ₁ 0=0
 hρ₁_D₁ : ∀ y∈Metric.ball (0:P1 m) r_p,y∈D₁ ↔ ρ₁ y < 0
 hpderiv_ρ₁_0_last:Z0 (Fin.last m) ρ₁ 0 = α₀
 hpderiv_ρ₁_0_tang:∀ k:Fin m,Z0 (Fin.castSucc k) ρ₁ 0=0
 hu₁_harm:∀ y∈D₁,∑ i:F1 m,Z0 i (Z0 i u₁) y=0
 hrobin_u₁ : ∀ y∈Metric.ball (0:P1 m) r_p,ρ₁ y=0->gradient ρ₁ y ≠ 0 → ∃ L:P1 m →L[ℝ] ℝ,HasFDerivWithinAt u₁ L (closure D₁) y∧L ((‖gradient ρ₁ y‖ : ℝ)⁻¹ • gradient ρ₁ y)=lam*u₁ y
private lemma V5 {m:ℕ} (D:Set (P1 m)) (u:P1 m->ℝ) (lam:ℝ) (hD:IsOpen D) (hu1:CDO ℝ 1 u (closure D)) (hu2:CDO ℝ 2 u D) (hharm:∀ x∈D,InnerProductSpace.laplacianWithin u D x=0) (hrobin:OMA.S_mo_93456.hasRobinData D u lam)
 {x₀ : P1 m} (hx₀ : x₀ ∈ frontier D) :
 Nonempty (Xm m D u lam x₀):=by
 obtain ⟨r_p,ρ,hpatch₀,_⟩:=hrobin x₀ hx₀
 rcases hpatch₀ with ⟨hr_p,hρ0,hgrad_ne,hρ_an,hρ_D⟩
 let α₀ : ℝ:=‖gradient ρ x₀‖;have hα₀_pos:0 < α₀ := norm_pos_iff.mpr hgrad_ne;let ν₀ : P1 m := α₀⁻¹ • gradient ρ x₀
 have hν₀_norm:‖ν₀‖ = 1:=by
  dsimp [ν₀,α₀];rw [norm_smul,rNE,aOP (inv_pos.mpr hα₀_pos)];exact inv_mul_cancel₀ hα₀_pos.ne'
 obtain ⟨Q,hQe,hQν⟩:=Wh ν₀ hν₀_norm
 let T:P1 m->P1 m:=fun y=>x₀ + Q y
 let Tinv:P1 m->P1 m:=fun x=>Q.symm (x - x₀)
 have hTTinv:∀ x,T (Tinv x)=x:=fun x=>by simp [T,Tinv]
 have hTinvT:∀ y,Tinv (T y)=y:=fun y=>by simp [T,Tinv]
 have he:∀ y₁ y₂,dist (T y₁) (T y₂)=dist y₁ y₂ := fun y₁ y₂ => by
  simp only [T,dist_eq_norm,add_sub_add_left_eq_sub,← map_sub,Q.norm_map]
 have hT_ball:∀ y,T y∈Metric.ball x₀ r_p↔y∈Metric.ball (0:P1 m) r_p:=fun y=>by
  rw [mMB,mMB,show x₀ = T 0 by simp [T],he]
 let D₁ : Set (P1 m):=T ⁻¹' D;let u₁ : P1 m->ℝ:=u∘T;let ρ₁ : P1 m->ℝ := ρ ∘ T;let h8:Homeomorph (P1 m) (P1 m) :=
  { toFun:=T
    invFun:=Tinv
    left_inv:=hTinvT
    right_inv:=hTTinv
    continuous_toFun:=continuous_const.add Q.continuous
    continuous_invFun:=Q.symm.continuous.comp (continuous_id.sub cC) }
 have hD₁_open:IsOpen D₁ := hD.preimage h8.continuous;have hclD₁ : closure D₁ = T ⁻¹' closure D:=(h8.preimage_closure D).symm;have hg:ContDiff ℝ (⊤ : ℕ∞) T:=contDiff_const.add Q.toContinuousLinearEquiv.contDiff
 have hn:∀ y,An ℝ T y:=fun y =>
  analyticAt_const.add (Q.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt y)
 have h4:CDO ℝ (⊤ : ℕ∞) u D:=Xa hD hu2 hharm;have hu₁_C1:CDO ℝ 1 u₁ (closure D₁) :=
  hu1.comp (hg.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)) (fun y hy=>by rwa [hclD₁] at hy)
 have hu₁_sm:CDO ℝ (⊤ : ℕ∞) u₁ D₁ :=
  h4.comp hg.contDiffOn fun _ hy=>hy
 have hρ₁_an:∀ y∈Metric.ball (0:P1 m) r_p,An ℝ ρ₁ y:=fun y hy =>
  (hρ_an (T y) ((hT_ball y).mpr hy)).comp (hn y)
 have hρ₁_cd:CDO ℝ (⊤ : ℕ∞) ρ₁ (Metric.ball (0:P1 m) r_p):=fun y hy =>
  (hρ₁_an y hy).contDiffAt.contDiffWithinAt
 have hρ₁_0 : ρ₁ 0=0:=by simp [ρ₁,T,hρ0]
 have hρ₁_D₁ : ∀ y∈Metric.ball (0:P1 m) r_p,y∈D₁ ↔ ρ₁ y < 0:=fun y hy =>
  hρ_D (T y) ((hT_ball y).mpr hy)
 have hgrad_ρ₁ : ∀ y∈Metric.ball (0:P1 m) r_p,gradient ρ₁ y=Q.symm (gradient ρ (T y)):=by
  intro y hy;have hda:DAt ℝ ρ (T y):=(hρ_an (T y) ((hT_ball y).mpr hy)).differentiableAt;have h6:HasFDerivAt T Q.toContinuousLinearEquiv.toContinuousLinearMap y :=
   (Q.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x:=y)).const_add x₀
  have hh:=(hasGradientAt_iff_hasFDerivAt.mp hda.hasGradientAt).comp y h6
  have hhg:HasGradientAt ρ₁ (Q.symm (gradient ρ (T y))) y:=by
   rw [hasGradientAt_iff_hasFDerivAt]
   have hL:((InnerProductSpace.toDual ℝ (P1 m)) (gradient ρ (T y))).comp Q.toContinuousLinearEquiv.toContinuousLinearMap=(InnerProductSpace.toDual ℝ (P1 m)) (Q.symm (gradient ρ (T y))):=by
    ext v
    simp only [ContinuousLinearMap.comp_apply,InnerProductSpace.toDual_apply_apply]
    have:=Q.inner_map_map (Q.symm (gradient ρ (T y))) v;simpa using this
   rwa [← hL]
  exact hhg.gradient
 have hgrad_ρ₁_0:gradient ρ₁ 0 = α₀ • Zc (Fin.last m):=by
  rw [hgrad_ρ₁ 0 (mBS hr_p)];simp only [T,map_zero,add_zero]
  have h1:gradient ρ x₀ = α₀ • ν₀ := by
   dsimp [ν₀];rw [smul_smul,mul_inv_cancel₀ hα₀_pos.ne',one_smul]
  rw [h1,map_smul];congr 1;exact Q.symm_apply_eq.mpr hQe.symm
 have hpderiv_ρ₁_0_last:Z0 (Fin.last m) ρ₁ 0 = α₀ := by
  rw [← Yb (hρ₁_an 0 (mBS hr_p)).differentiableAt,hgrad_ρ₁_0]
  simp
 have hpderiv_ρ₁_0_tang:∀ k:Fin m,Z0 (Fin.castSucc k) ρ₁ 0=0:=by
  intro k;rw [← Yb (hρ₁_an 0 (mBS hr_p)).differentiableAt,hgrad_ρ₁_0];simp [cSn]
 have hu₁_harm:∀ y∈D₁,∑ i:F1 m,Z0 i (Z0 i u₁) y=0:=by
  intro y hy;let bQ:OrthonormalBasis (F1 m) ℝ (P1 m) :=
   (EuclideanSpace.basisFun (F1 m) ℝ).map Q
  have hs:=InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis (f:=u) hD.uniqueDiffOn hy bQ;have h0:=hharm (T y) hy;rw [hs] at h0
  have ho:∀ i:F1 m,Z0 i (Z0 i u₁) y=iteratedFDerivWithin ℝ 2 u D (T y) ![bQ i,bQ i]:=by
   intro i;rw [iteratedFDerivWithin_of_isOpen 2 hD hy]
   have hv:bQ i=Q (Zc i):=by
    simp [bQ,OrthonormalBasis.map_apply,EuclideanSpace.basisFun_apply,Zc]
   rw [hv]
   have h6:∀ w,HasFDerivAt T Q.toContinuousLinearEquiv.toContinuousLinearMap w:=fun w =>
    (Q.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x:=w)).const_add x₀
   have hp1:∀ w∈D₁,Z0 i u₁ w=fderiv ℝ u (T w) (Q (Zc i)):=by
    intro w hw;have hdu:=(h4.contDiffAt (hD.mem_nhds hw)).differentiableAt (by simp);change fderiv ℝ (u∘T) w (Zc i)=fderiv ℝ u (T w) (Q (Zc i));rw [(hdu.hasFDerivAt.comp w (h6 w)).fderiv];rfl
   have hi:Z0 i (Z0 i u₁) y=Z0 i (fun w=>fderiv ℝ u (T w) (Q (Zc i))) y:=by
    apply Zr i
    filter_upwards [hD₁_open.mem_nhds hy] with w hw
    exact hp1 w hw
   rw [hi]
   have h11:((1:WithTop ℕ∞)+1) ≤ (⊤ : ℕ∞):=by
    rw [← WithTop.coe_one,← WithTop.coe_add];exact WithTop.coe_le_coe.mpr le_top
   have g0:DAt ℝ (fun z=>fderiv ℝ u z (Q (Zc i))) (T y) :=
    (((h4.contDiffAt (hD.mem_nhds hy)).fderiv_right (m:=1) h11).clm_apply contDiffAt_const).differentiableAt (by simp)
   have hh:=(g0.hasFDerivAt.comp y (h6 y)).fderiv
   have g1:Z0 i (fun w=>fderiv ℝ u (T w) (Q (Zc i))) y=fderiv ℝ (fun z=>fderiv ℝ u z (Q (Zc i))) (T y) (Q (Zc i)):=by
    change fderiv ℝ ((fun z=>fderiv ℝ u z (Q (Zc i)))∘T) y (Zc i)=_
    rw [hh];rfl
   rw [g1,iteratedFDeriv_succ_apply_left]
   have hp:Fin.tail (![Q (Zc i),Q (Zc i)]:Fin 2->P1 m) = ![Q (Zc i)]:=by
    ext j;fin_cases j;rfl
   rw [hp];have g2:DAt ℝ (iteratedFDeriv ℝ 1 u) (T y) :=
    ((h4.contDiffAt (hD.mem_nhds hy)).iteratedFDeriv_right (m:=1) (i:=1) h11).differentiableAt (by simp)
   have hq:ContinuousMultilinearMap.apply ℝ (fun _:Fin 1=>P1 m) ℝ ![Q (Zc i)]∘iteratedFDeriv ℝ 1 u=fun z=>fderiv ℝ u z (Q (Zc i)):=by
    ext z;simp [iteratedFDeriv_one_apply]
   have hf:=(ContinuousMultilinearMap.apply ℝ (fun _:Fin 1=>P1 m) ℝ ![Q (Zc i)]).hasFDerivAt.comp (T y) g2.hasFDerivAt
   change fderiv ℝ (fun z=>fderiv ℝ u z (Q (Zc i))) (T y) (Q (Zc i))=fderiv ℝ (iteratedFDeriv ℝ 1 u) (T y) (Q (Zc i)) ![Q (Zc i)]
   simpa [hq] using congrArg (fun L=>L (Q (Zc i))) hf.fderiv
  simp_rw [ho];exact h0
 have hrobin_u₁ : ∀ y∈Metric.ball (0:P1 m) r_p,ρ₁ y=0->gradient ρ₁ y ≠ 0 → ∃ L:P1 m →L[ℝ] ℝ,HasFDerivWithinAt u₁ L (closure D₁) y∧L ((‖gradient ρ₁ y‖ : ℝ)⁻¹ • gradient ρ₁ y)=lam*u₁ y:=by
  intro y hy hρy hgy;have h5:T y∈Metric.ball x₀ r_p:=(hT_ball y).mpr hy;have h7:0 < r_p - dist (T y) x₀ := sub_pos.mpr (Metric.mem_ball.mp h5)
  have h3:gradient ρ (T y) ≠ 0:=by
   intro h0;apply hgy;rw [hgrad_ρ₁ y hy,h0,map_zero]
  have h9:OMA.S_mo_93456.regularAnalyticPatch D (T y) (r_p - dist (T y) x₀) ρ := by
   refine ⟨h7,hρy,h3,fun z hz=>hρ_an z ?_,fun z hz=>hρ_D z ?_⟩
   · rw [mMB] at hz ⊢;linarith [dist_triangle z (T y) x₀]
   · rw [mMB] at hz ⊢;linarith [dist_triangle z (T y) x₀]
  have ha:T y∈frontier D:=by
   refine ⟨?_,?_⟩
   · rw [Metric.mem_closure_iff]
     intro ε hε;have hda:=(hρ_an (T y) h5).differentiableAt;let w:=gradient ρ (T y)
     have hd:HDA (fun t:ℝ => ρ (T y - t•w)) (- ‖w‖ ^ 2) (0:ℝ):=by
      have hl:HDA (fun t:ℝ=>T y - t•w) (-w) (0:ℝ):=by
       have h1:HDA (fun t:ℝ=>t•w) w (0:ℝ):=by
        simpa using (hasDerivAt_id (0:ℝ)).smul_const w
       have h2:=(hasDerivAt_const (0:ℝ) (T y)).sub h1;rwa [zero_sub] at h2
      have hy0:T y - (0:ℝ)•w=T y:=by simp
      have hfd:HasFDerivAt ρ (InnerProductSpace.toDual ℝ (P1 m) w) (T y - (0:ℝ)•w):=by
       rw [hy0];exact hasGradientAt_iff_hasFDerivAt.mp hda.hasGradientAt
      have hc:=hfd.comp_hasDerivAt (0:ℝ) hl;rw [InnerProductSpace.toDual_apply_apply,inner_neg_right,real_inner_self_eq_norm_sq] at hc;exact hc
     have g3 : -‖w‖ ^ 2 < 0:=neg_lt_zero.mpr (pow_pos (norm_pos_iff.mpr h3) 2)
     have hj:Tendsto (fun t:ℝ=>(ρ (T y - t•w) - ρ (T y)) / t) (𝓝[>] (0:ℝ)) (𝓝 (-‖w‖ ^ 2)):=by
      have h1:=(hasDerivAt_iff_tendsto_slope.mp hd).mono_left
       (nhdsWithin_mono (0:ℝ) (show Set.Ioi (0:ℝ) ⊆ {(0:ℝ)}ᶜ from fun t ht=>ne_of_gt ht))
      refine h1.congr fun t => ?_
      simp [slope_def_field]
     have hev:∀ᶠ t in 𝓝[>] (0:ℝ),0 < t∧(ρ (T y - t•w) - ρ (T y)) / t < 0∧T y - t•w∈Metric.ball (T y) (min ε (r_p - dist (T y) x₀)):=by
      have h0:∀ᶠ t in 𝓝[>] (0:ℝ),(0:ℝ) < t:=self_mem_nhdsWithin;have h1:=hj.eventually (Iio_mem_nhds g3)
      have hc:Continuous (fun t:ℝ=>T y - t•w):=by fun_prop
      have h2:Metric.ball (T y) (min ε (r_p - dist (T y) x₀)) ∈ 𝓝 (T y - (0:ℝ)•w):=by
       simpa using Metric.isOpen_ball.mem_nhds (mBS (lt_min hε h7))
      exact h0.and (h1.and (((hc.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))).eventually h2))
     obtain ⟨t,ht_pos,hlt,hbt⟩:=hev.exists
     have hρ_t : ρ (T y - t•w) < 0:=by
      rw [show ρ (T y)=0 from hρy,sub_zero] at hlt
      exact ((div_neg_iff.mp hlt).resolve_left (fun h=>by linarith [h.2])).1
     have hk:T y - t•w∈Metric.ball x₀ r_p:=by
      rw [mMB] at hbt ⊢;linarith [dist_triangle (T y - t•w) (T y) x₀,min_le_right ε (r_p - dist (T y) x₀)]
     refine ⟨T y - t•w,(hρ_D _ hk).mpr hρ_t,?_⟩
     rw [dist_comm];exact lt_of_lt_of_le (Metric.mem_ball.mp hbt) (min_le_left _ _)
   · rw [hD.interior_eq]
     intro hmem;have:=(hρ_D (T y) h5).mp hmem;have hρ_eq0 : ρ (T y)=0:=hρy;linarith
  obtain ⟨r',ρ',hpatch',hrob'⟩:=hrobin (T y) ha
  have hb:=Wq hpatch' h9;rw [hb] at hrob';have hm:T y∈closure D:=ha.1;have hr:HasFDerivWithinAt u (fderivWithin ℝ u (closure D) (T y)) (closure D) (T y) :=
   (hu1 (T y) hm).differentiableWithinAt (by simp) |>.hasFDerivWithinAt
  have h6:HasFDerivWithinAt T Q.toContinuousLinearEquiv.toContinuousLinearMap (closure D₁) y :=
   ((Q.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x:=y)).const_add x₀).hasFDerivWithinAt
  refine ⟨(fderivWithin ℝ u (closure D) (T y)).comp Q.toContinuousLinearEquiv.toContinuousLinearMap,hr.comp y h6 (fun w hw=>by rwa [hclD₁] at hw),?_⟩
  simp only [ContinuousLinearMap.comp_apply]
  rw [hgrad_ρ₁ y hy,Q.symm.norm_map,map_smul];change (fderivWithin ℝ u (closure D) (T y)) (‖gradient ρ (T y)‖⁻¹ • Q (Q.symm (gradient ρ (T y))))=lam*u₁ y;rw [Q.apply_symm_apply];exact hrob'
 refine ⟨{
  r_p:=r_p,hr_p:=hr_p,ρ := ρ,hρ_an:=hρ_an,hρ_D:=hρ_D,α₀ := α₀,
  hα₀_pos:=hα₀_pos,Q:=Q,T:=T,Tinv:=Tinv,hT_def:=fun _=>rfl,
  hTinv_def:=fun _=>rfl,hTTinv:=hTTinv,hTinvT:=hTinvT,hT_ball:=hT_ball,
  D₁ := D₁,u₁ := u₁,ρ₁ := ρ₁,hD₁_open:=hD₁_open,hu₁_def:=rfl,hρ₁_def:=rfl,
  hu₁_C1:=hu₁_C1,hu₁_sm:=hu₁_sm,hρ₁_an:=hρ₁_an,hρ₁_cd:=hρ₁_cd,hρ₁_0:=hρ₁_0,
  hρ₁_D₁ := hρ₁_D₁,hpderiv_ρ₁_0_last:=hpderiv_ρ₁_0_last,
  hpderiv_ρ₁_0_tang:=hpderiv_ρ₁_0_tang,hu₁_harm:=hu₁_harm,hrobin_u₁ := hrobin_u₁
 }⟩
private structure Vh {m:ℕ} {D:Set (P1 m)}
 {u:P1 m->ℝ} {lam:ℝ} {x₀ : P1 m}
 (R:Xm m D u lam x₀) where
 Ψ : P1 m->P1 m
 hΨ_0 : Ψ 0=0
 hΨ_last:∀ y,Ψ y (Fin.last m)=R.ρ₁ y
 hΨ_an:∀ y∈Metric.ball (0:P1 m) R.r_p,An ℝ Ψ y
 H:OpenPartialHomeomorph (P1 m) (P1 m)
 Φ : P1 m->P1 m
 h0_src:(0:P1 m)∈H.source
 hH_eq:∀ y,H y = Ψ y
 hΦ_def : Φ = H.symm
 R₁ : ℝ
 hR₁_pos:0 < R₁
 R₀ : ℝ
 hR₀_pos:0 < R₀
 U_G:Set (P1 m)
 U_c:Set (Pt m)
 hU_G_eq:U_G=Metric.ball (0:P1 m) R₁
 hU_c_eq:U_c=Metric.ball (0:Pt m) (R₁ / 2)
 hR₁_prop:∀ z∈U_G,z∈H.target ∧ Φ z∈Metric.ball (0:P1 m) R.r_p∧R.α₀ / 2 < Z0 (Fin.last m) R.ρ₁ (Φ z)∧Z0 (Fin.last m) R.ρ₁ (Φ z) < 2*R.α₀ ∧ ∑ k:Fin m,(Z0 (Fin.castSucc k) R.ρ₁ (Φ z))^2 < (R.α₀ / 4)^2
 hUs:closure (Z1 R₀) ⊆ U_G
 hU_c_sub:closure (Z5 R₀) ⊆ U_c
 hembed_U_G:∀ z' ∈ U_c,Z6 z' 0∈U_G
 hΦ_an:∀ z∈U_G,An ℝ Φ z
 hΦ_cd:CDO ℝ (⊤ : ℕ∞) Φ U_G
 hΦ_pderiv_tang:∀ z∈U_G,∀ k:Fin m,fderiv ℝ Φ z (Zc (Fin.castSucc k))=Zc (Fin.castSucc k) - (Z0 (Fin.castSucc k) R.ρ₁ (Φ z) / Z0 (Fin.last m) R.ρ₁ (Φ z))•Zc (Fin.last m)
 hΦ_pderiv_last:∀ z∈U_G,fderiv ℝ Φ z (Zc (Fin.last m))=(Z0 (Fin.last m) R.ρ₁ (Φ z))⁻¹ • Zc (Fin.last m)
 hpderiv_comp_Φ_tang:∀ {F:P1 m->ℝ} {z:P1 m},z∈U_G → DAt ℝ F (Φ z)->∀ k:Fin m,Z0 (Fin.castSucc k) (F ∘ Φ) z=Z0 (Fin.castSucc k) F (Φ z) - (Z0 (Fin.castSucc k) R.ρ₁ (Φ z) / Z0 (Fin.last m) R.ρ₁ (Φ z))*Z0 (Fin.last m) F (Φ z)
 hpderiv_comp_Φ_last:∀ {F:P1 m->ℝ} {z:P1 m},z∈U_G → DAt ℝ F (Φ z) → Z0 (Fin.last m) (F ∘ Φ) z=(Z0 (Fin.last m) R.ρ₁ (Φ z))⁻¹ * Z0 (Fin.last m) F (Φ z)
private lemma Wn {m:ℕ} {D:Set (P1 m)}
 {u:P1 m->ℝ} {lam:ℝ} {x₀ : P1 m}
 (R:Xm m D u lam x₀) :
 Nonempty (Vh R):=by
 let r_p:=R.r_p;let ρ₁ := R.ρ₁;let α₀ := R.α₀;have hr_p:=R.hr_p;have hα₀_pos:=R.hα₀_pos;have hρ₁_an:=R.hρ₁_an;have hρ₁_cd:=R.hρ₁_cd;have hρ₁_0:=R.hρ₁_0;have hpderiv_ρ₁_0_last:=R.hpderiv_ρ₁_0_last;have hpderiv_ρ₁_0_tang:=R.hpderiv_ρ₁_0_tang
 let Ψ : P1 m->P1 m :=
  fun y=>y+(ρ₁ y - y (Fin.last m))•Zc (Fin.last m)
 have hΨ_0 : Ψ 0=0:=by simp [Ψ,ρ₁,hρ₁_0]
 have hΨ_last:∀ y,Ψ y (Fin.last m) = ρ₁ y:=fun y=>by
  simp [Ψ,pAA,pSA]
 have hΨ_an:∀ y∈Metric.ball (0:P1 m) r_p,An ℝ Ψ y:=fun y hy =>
  analyticAt_id.add (((hρ₁_an y hy).sub ((ePr (Fin.last m):P1 m →L[ℝ] ℝ).analyticAt y)).smul analyticAt_const)
 let DΨ : P1 m->P1 m →L[ℝ] P1 m:=fun y =>
  ContinuousLinearMap.id ℝ (P1 m)+((InnerProductSpace.toDual ℝ (P1 m)) (gradient ρ₁ y) - (ePr (Fin.last m):P1 m →L[ℝ] ℝ)).smulRight (Zc (Fin.last m))
 have hΨ_fd:∀ y∈Metric.ball (0:P1 m) r_p,HasFDerivAt Ψ (DΨ y) y:=by
  intro y hy;have hda:=(hρ₁_an y hy).differentiableAt;have h1:=hasGradientAt_iff_hasFDerivAt.mp hda.hasGradientAt;have h2:=(ePr (Fin.last m):P1 m →L[ℝ] ℝ).hasFDerivAt (x:=y);have h3:=(h1.sub h2).smul_const (Zc (Fin.last m));exact (hasFDerivAt_id y).add h3
 let invDΨ : P1 m->P1 m →L[ℝ] P1 m:=fun y =>
  ContinuousLinearMap.id ℝ (P1 m)+(((Z0 (Fin.last m) ρ₁ y)⁻¹ • ((ePr (Fin.last m):P1 m →L[ℝ] ℝ) - ∑ k:Fin m,Z0 (Fin.castSucc k) ρ₁ y•(ePr (Fin.castSucc k):P1 m →L[ℝ] ℝ))) - (ePr (Fin.last m):P1 m →L[ℝ] ℝ)).smulRight (Zc (Fin.last m))
 have hDΨ_inv:∀ y∈Metric.ball (0:P1 m) r_p,Z0 (Fin.last m) ρ₁ y ≠ 0 → (DΨ y).comp (invDΨ y)=ContinuousLinearMap.id ℝ (P1 m)∧(invDΨ y).comp (DΨ y)=ContinuousLinearMap.id ℝ (P1 m):=by
  intro y hy h0;have hda:=(hρ₁_an y hy).differentiableAt
  have h6:∀ v:P1 m,(InnerProductSpace.toDual ℝ (P1 m)) (gradient ρ₁ y) v=∑ k:Fin m,Z0 (Fin.castSucc k) ρ₁ y*v (Fin.castSucc k)+Z0 (Fin.last m) ρ₁ y*v (Fin.last m):=by
   intro v;rw [InnerProductSpace.toDual_apply_apply,EuclideanSpace.inner_eq_star_dotProduct];simp only [dotProduct,star_trivial,fSU]
   congr 1
   · refine fSC rfl fun k _=>by rw [Yb hda];ring
   · rw [Yb hda];ring
  have h8:∀ (i:F1 m) (v:P1 m),(ePr i:P1 m →L[ℝ] ℝ) v=v i:=fun _ _=>rfl
  constructor
  · ext w i
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,DΨ,invDΨ,add_apply,ContinuousLinearMap.smulRight_apply,sub_apply,smul_apply,sum_apply,h8,h6,pAA,pSA,sEM]
    refine Fin.lastCases ?_ ?_ i
    · simp only [Zl,mul_one]
      have h9:∑ k:Fin m,Z0 (Fin.castSucc k) ρ₁ y*(w (Fin.castSucc k)+((Z0 (Fin.last m) ρ₁ y)⁻¹ * (w (Fin.last m) - ∑ j:Fin m,Z0 (Fin.castSucc j) ρ₁ y*w (Fin.castSucc j)) - w (Fin.last m))*Zc (Fin.last m) (Fin.castSucc k)) =
       ∑ k:Fin m,Z0 (Fin.castSucc k) ρ₁ y*w (Fin.castSucc k) :=
       fSC rfl fun k _=>by simp [cSn]
      rw [h9];field_simp [h0];ring
    · intro k;simp [cSn]
  · ext w i
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,DΨ,invDΨ,add_apply,ContinuousLinearMap.smulRight_apply,sub_apply,smul_apply,sum_apply,h8,h6,pAA,pSA,sEM]
    refine Fin.lastCases ?_ ?_ i
    · simp only [Zl,mul_one]
      have h9:∑ k:Fin m,Z0 (Fin.castSucc k) ρ₁ y*(w (Fin.castSucc k)+((∑ j:Fin m,Z0 (Fin.castSucc j) ρ₁ y*w (Fin.castSucc j)+Z0 (Fin.last m) ρ₁ y*w (Fin.last m)) - w (Fin.last m))*Zc (Fin.last m) (Fin.castSucc k)) =
       ∑ k:Fin m,Z0 (Fin.castSucc k) ρ₁ y*w (Fin.castSucc k) :=
       fSC rfl fun k _=>by simp [cSn]
      rw [h9];field_simp [h0];ring
    · intro k;simp [cSn]
 let DΨ_equiv:∀ y∈Metric.ball (0:P1 m) r_p,Z0 (Fin.last m) ρ₁ y ≠ 0 → P1 m ≃L[ℝ] P1 m:=fun y hy h0 =>
  ContinuousLinearEquiv.equivOfInverse (DΨ y) (invDΨ y) (fun w=>by simpa using congrArg (fun L=>L w) (hDΨ_inv y hy h0).2) (fun w=>by simpa using congrArg (fun L=>L w) (hDΨ_inv y hy h0).1)
 have hΨ_strict0:HasStrictFDerivAt Ψ (DΨ_equiv 0 (mBS hr_p) (by rw [hpderiv_ρ₁_0_last];exact hα₀_pos.ne'):P1 m →L[ℝ] P1 m) 0:=by
  have hcd:=(hΨ_an 0 (mBS hr_p)).contDiffAt (n:=1);have hs:=hcd.hasStrictFDerivAt (by simp);have heq:fderiv ℝ Ψ 0=DΨ 0:=(hΨ_fd 0 (mBS hr_p)).fderiv;change HasStrictFDerivAt Ψ (DΨ 0) 0;rwa [← heq]
 let H:OpenPartialHomeomorph (P1 m) (P1 m) :=
  hΨ_strict0.toOpenPartialHomeomorph Ψ
 let Φ : P1 m->P1 m:=H.symm;have h0_src:(0:P1 m)∈H.source:=hΨ_strict0.mem_toOpenPartialHomeomorph_source
 have hH_eq:∀ y,H y = Ψ y:=fun _=>rfl
 have ha:(0:P1 m)∈H.target:=by
  have:=H.map_source h0_src;rwa [hH_eq,hΨ_0] at this
 have hΦ_0 : Φ 0=0:=by
  have:=H.left_inv h0_src;rwa [hH_eq,hΨ_0] at this
 have hΦ_cont0:ContinuousAt Φ 0:=H.continuousAt_symm ha
 have h7:∀ i:F1 m,ContinuousAt (fun z=>Z0 i ρ₁ (Φ z)) 0:=by
  intro i
  have h1:ContinuousAt (Z0 i ρ₁) (Φ 0):=by
   rw [hΦ_0];exact (Zd i mOB hρ₁_cd).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (mBS hr_p))
  exact h1.comp hΦ_cont0
 have he:∀ᶠ z in 𝓝 (0:P1 m),z∈H.target ∧ Φ z∈Metric.ball (0:P1 m) r_p ∧ α₀ / 2 < Z0 (Fin.last m) ρ₁ (Φ z)∧Z0 (Fin.last m) ρ₁ (Φ z) < 2 * α₀ ∧ ∑ k:Fin m,(Z0 (Fin.castSucc k) ρ₁ (Φ z))^2 < (α₀ / 4)^2:=by
  have h1:∀ᶠ z in 𝓝 (0:P1 m),z∈H.target:=H.open_target.mem_nhds ha;have h2:∀ᶠ z in 𝓝 (0:P1 m),Φ z∈Metric.ball (0:P1 m) r_p :=
   hΦ_cont0.eventually (by rw [hΦ_0];exact Metric.isOpen_ball.mem_nhds (mBS hr_p))
  have h3:∀ᶠ z in 𝓝 (0:P1 m),α₀ / 2 < Z0 (Fin.last m) ρ₁ (Φ z) :=
   (h7 (Fin.last m)).eventually (Ioi_mem_nhds (by
    change α₀ / 2 < Z0 (Fin.last m) ρ₁ (Φ 0);rw [hΦ_0,hpderiv_ρ₁_0_last];linarith))
  have h4:∀ᶠ z in 𝓝 (0:P1 m),Z0 (Fin.last m) ρ₁ (Φ z) < 2 * α₀ :=
   (h7 (Fin.last m)).eventually (Iio_mem_nhds (by
    change Z0 (Fin.last m) ρ₁ (Φ 0) < 2 * α₀;rw [hΦ_0,hpderiv_ρ₁_0_last];linarith))
  have h5:∀ᶠ z in 𝓝 (0:P1 m),∑ k:Fin m,(Z0 (Fin.castSucc k) ρ₁ (Φ z))^2 < (α₀ / 4)^2:=by
   have hc:ContinuousAt (fun z=>∑ k:Fin m,(Z0 (Fin.castSucc k) ρ₁ (Φ z))^2) 0 :=
    tendsto_finsetSum _ fun k _=>((h7 (Fin.castSucc k)).pow 2).tendsto
   have hh:∑ k:Fin m,(Z0 (Fin.castSucc k) ρ₁ (Φ 0))^2=0:=by
    simp [hΦ_0,ρ₁,hpderiv_ρ₁_0_tang]
   exact hc.eventually (Iio_mem_nhds (by
    change ∑ k:Fin m,(Z0 (Fin.castSucc k) ρ₁ (Φ 0))^2 < (α₀ / 4)^2
    rw [hh];positivity))
  exact h1.and (h2.and (h3.and (h4.and h5)))
 obtain ⟨R₁,hR₁_pos,hR₁_prop⟩:=Metric.eventually_nhds_iff_ball.mp he
 let U_G:Set (P1 m):=Metric.ball (0:P1 m) R₁;let R₀ : ℝ:=R₁ / (4*Real.sqrt ((m+1:ℕ):ℝ))
 have hR₀_pos:0 < R₀ := by positivity
 let U_c:Set (Pt m):=Metric.ball (0:Pt m) (R₁ / 2)
 have hhab_R₀ : ∀ k:F1 m,-R₀ < (if k=Fin.last m then 0 else R₀):=by
  intro k;split_ifs <;> linarith
 have hUs:closure (Z1 R₀) ⊆ U_G:=by
  intro z hz;unfold Z1 at hz;rw [Zb hhab_R₀] at hz;rw [mMB,dist_zero_right]
  have hd:‖z‖ ≤ R₀ * Real.sqrt ((m+1:ℕ):ℝ):=by
   rw [EuclideanSpace.norm_eq,← Real.sqrt_sq (lL hR₀_pos),← Real.sqrt_mul (sNN R₀)]
   refine rSL ?_
   calc
    ∑ i:F1 m,‖z i‖ ^ 2 ≤ ∑ _i:F1 m,R₀ ^ 2:=by
     refine fSLS fun i _ => ?_
     have hi:=hz i;rw [rNE,sq_abs]
     split_ifs at hi <;> nlinarith [hi.1,hi.2]
    _=R₀ ^ 2*((m+1:ℕ):ℝ):=by simp [mul_comm]
  have hl:R₀ * Real.sqrt ((m+1:ℕ):ℝ)=R₁ / 4:=by dsimp [R₀];field_simp
  linarith
 have hU_c_sub:closure (Z5 R₀) ⊆ U_c:=by
  intro z' hz';unfold Z5 at hz'
  rw [Zb (fun _=>by linarith:∀ _:Fin m,-R₀ < R₀)] at hz'
  rw [mMB,dist_zero_right]
  have hd:‖z'‖ ≤ R₀ * Real.sqrt ((m+1:ℕ):ℝ):=by
   rw [EuclideanSpace.norm_eq,← Real.sqrt_sq (lL hR₀_pos),← Real.sqrt_mul (sNN R₀)]
   refine rSL ?_
   calc
    ∑ i:Fin m,‖z' i‖ ^ 2 ≤ ∑ _i:Fin m,R₀ ^ 2:=by
     refine fSLS fun i _ => ?_
     rw [rNE,sq_abs];nlinarith [(hz' i).1,(hz' i).2]
    _=R₀ ^ 2*(m:ℝ):=by simp [mul_comm]
    _ ≤ R₀ ^ 2*((m+1:ℕ):ℝ):=by
     have:(m:ℝ) ≤ ((m+1:ℕ):ℝ):=by norm_cast;omega
     nlinarith [sNN R₀]
  have hl:R₀ * Real.sqrt ((m+1:ℕ):ℝ)=R₁ / 4:=by dsimp [R₀];field_simp
  linarith
 have hembed_U_G:∀ z' ∈ U_c,Z6 z' 0∈U_G:=by
  intro z' hz';rw [mMB,dist_zero_right] at hz' ⊢
  have hd:‖Z6 z' 0‖ = ‖z'‖ := by
   rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq,fSU];simp
  linarith
 have hΦ_an:∀ z∈U_G,An ℝ Φ z:=by
  intro z hz;have hzp:=hR₁_prop z hz
  have h0:Z0 (Fin.last m) ρ₁ (Φ z) ≠ 0:=by linarith [hzp.2.2.1]
  have hf:fderiv ℝ H (H.symm z)=(DΨ_equiv (Φ z) hzp.2.1 h0:P1 m →L[ℝ] P1 m) :=
   (hΨ_fd (Φ z) hzp.2.1).fderiv
  exact H.analyticAt_symm hzp.1 (hΨ_an (Φ z) hzp.2.1) hf
 have hΦ_cd:CDO ℝ (⊤ : ℕ∞) Φ U_G:=fun z hz=>(hΦ_an z hz).contDiffAt.contDiffWithinAt
 have hΦ_fd:∀ z∈U_G,fderiv ℝ Φ z=invDΨ (Φ z):=by
  intro z hz;have hzp:=hR₁_prop z hz
  have h0:Z0 (Fin.last m) ρ₁ (Φ z) ≠ 0:=by linarith [hzp.2.2.1]
  have hev : Ψ ∘ Φ =ᶠ[𝓝 z] id:=by
   filter_upwards [H.open_target.mem_nhds hzp.1] with w hw
   exact H.right_inv hw
  have hj:=(hΨ_fd (Φ z) hzp.2.1).comp z (hΦ_an z hz).differentiableAt.hasFDerivAt
  have hb:(DΨ (Φ z)).comp (fderiv ℝ Φ z)=ContinuousLinearMap.id ℝ (P1 m):=by
   have h1:=hj.fderiv;rw [hev.fderiv_eq,fderiv_id] at h1;exact h1.symm
  calc
   fderiv ℝ Φ z=(ContinuousLinearMap.id ℝ (P1 m)).comp (fderiv ℝ Φ z):=by simp
   _=((invDΨ (Φ z)).comp (DΨ (Φ z))).comp (fderiv ℝ Φ z):=by
    rw [(hDΨ_inv (Φ z) hzp.2.1 h0).2]
   _=(invDΨ (Φ z)).comp ((DΨ (Φ z)).comp (fderiv ℝ Φ z)):=ContinuousLinearMap.comp_assoc _ _ _
   _=invDΨ (Φ z):=by rw [hb];simp
 have hΦ_pderiv_tang:∀ z∈U_G,∀ k:Fin m,fderiv ℝ Φ z (Zc (Fin.castSucc k))=Zc (Fin.castSucc k) - (Z0 (Fin.castSucc k) ρ₁ (Φ z) / Z0 (Fin.last m) ρ₁ (Φ z))•Zc (Fin.last m):=by
  intro z hz k;rw [hΦ_fd z hz]
  have h8:∀ (l:F1 m) (v:P1 m),(ePr l:P1 m →L[ℝ] ℝ) v=v l:=fun _ _=>rfl
  ext i
  simp only [invDΨ,add_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,sub_apply,smul_apply,sum_apply,pAA,pSB,pSA,sEM,h8]
  have hg:∑ j:Fin m,Z0 (Fin.castSucc j) ρ₁ (Φ z)*Zc (Fin.castSucc k) (Fin.castSucc j)=Z0 (Fin.castSucc k) ρ₁ (Φ z):=by
   rw [Finset.sum_eq_single k]
   · simp
   · intro j _ hjk;simp [hjk]
   · intro hk;exact absurd (fMU k) hk
  rw [hg]
  refine Fin.lastCases ?_ ?_ i
  · simp [(cSn k).symm,div_eq_inv_mul]
  · intro j;simp [cSn]
 have hΦ_pderiv_last:∀ z∈U_G,fderiv ℝ Φ z (Zc (Fin.last m))=(Z0 (Fin.last m) ρ₁ (Φ z))⁻¹ • Zc (Fin.last m):=by
  intro z hz;rw [hΦ_fd z hz]
  have h8:∀ (l:F1 m) (v:P1 m),(ePr l:P1 m →L[ℝ] ℝ) v=v l:=fun _ _=>rfl
  ext i
  simp only [invDΨ,add_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,sub_apply,smul_apply,sum_apply,pAA,pSA,sEM,h8]
  have hg:∑ j:Fin m,Z0 (Fin.castSucc j) ρ₁ (Φ z)*Zc (Fin.last m) (Fin.castSucc j)=0 :=
   Finset.sum_eq_zero fun j _=>by simp [cSn]
  rw [hg]
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro k;simp [cSn]
 have hpderiv_comp_Φ_tang:∀ {F:P1 m->ℝ} {z:P1 m},z∈U_G → DAt ℝ F (Φ z)->∀ k:Fin m,Z0 (Fin.castSucc k) (F ∘ Φ) z=Z0 (Fin.castSucc k) F (Φ z) - (Z0 (Fin.castSucc k) ρ₁ (Φ z) / Z0 (Fin.last m) ρ₁ (Φ z))*Z0 (Fin.last m) F (Φ z):=by
  intro F z hz hF k;have hc:=(hF.hasFDerivAt.comp z (hΦ_an z hz).differentiableAt.hasFDerivAt).fderiv
  have h1:=congrArg (fun L=>L (Zc (Fin.castSucc k))) hc
  simp only [ContinuousLinearMap.comp_apply,hΦ_pderiv_tang z hz k,map_sub,map_smul,sEM] at h1
  simpa [Z0] using h1
 have hpderiv_comp_Φ_last:∀ {F:P1 m->ℝ} {z:P1 m},z∈U_G → DAt ℝ F (Φ z) → Z0 (Fin.last m) (F ∘ Φ) z=(Z0 (Fin.last m) ρ₁ (Φ z))⁻¹ * Z0 (Fin.last m) F (Φ z):=by
  intro F z hz hF;have hc:=(hF.hasFDerivAt.comp z (hΦ_an z hz).differentiableAt.hasFDerivAt).fderiv
  have h1:=congrArg (fun L=>L (Zc (Fin.last m))) hc
  simp only [ContinuousLinearMap.comp_apply,hΦ_pderiv_last z hz,map_smul,sEM] at h1
  simpa [Z0] using h1
 refine ⟨{
  Ψ := Ψ,hΨ_0:=hΨ_0,hΨ_last:=hΨ_last,hΨ_an:=hΨ_an,H:=H,Φ := Φ,
  h0_src:=h0_src,hH_eq:=hH_eq,hΦ_def:=rfl,R₁ := R₁,hR₁_pos:=hR₁_pos,
  R₀ := R₀,hR₀_pos:=hR₀_pos,U_G:=U_G,U_c:=U_c,hU_G_eq:=rfl,hU_c_eq:=rfl,
  hR₁_prop:=hR₁_prop,hUs:=hUs,hU_c_sub:=hU_c_sub,hembed_U_G:=hembed_U_G,
  hΦ_an:=hΦ_an,hΦ_cd:=hΦ_cd,hΦ_pderiv_tang:=hΦ_pderiv_tang,
  hΦ_pderiv_last:=hΦ_pderiv_last,hpderiv_comp_Φ_tang:=hpderiv_comp_Φ_tang,
  hpderiv_comp_Φ_last:=hpderiv_comp_Φ_last
 }⟩
lemma Xr {m:ℕ} (D:Set (P1 m)) (u:P1 m->ℝ) (lam:ℝ) (hD:IsOpen D) (hu1:CDO ℝ 1 u (closure D)) (hu2:CDO ℝ 2 u D) (hharm:∀ x∈D,InnerProductSpace.laplacianWithin u D x=0) (hrobin:OMA.S_mo_93456.hasRobinData D u lam)
 {x₀ : P1 m} (hx₀ : x₀ ∈ frontier D) :
 ∃ (P:Zo m) (Ψ_back:P1 m->P1 m) (r_ret:ℝ),0 < r_ret∧(∀ x∈Metric.ball x₀ r_ret,An ℝ Ψ_back x) ∧ Ψ_back x₀ = 0∧(∀ x∈Metric.ball x₀ r_ret ∩ closure D,Ψ_back x∈closure (Z1 P.R₀)∧P.uT (Ψ_back x)=u x):=by
 obtain ⟨R⟩:=V5 D u lam hD hu1 hu2 hharm hrobin hx₀
 obtain ⟨S⟩:=Wn R
 rcases R with ⟨r_p,hr_p,ρ,hρ_an,hρ_D,α₀,hα₀_pos,Q,T,Tinv,_,hTinv_def,hTTinv,_,hT_ball,D₁,u₁,ρ₁,hD₁_open,hu₁_def,hρ₁_def,hu₁_C1,hu₁_sm,hρ₁_an,_,_,hρ₁_D₁,_,_,hu₁_harm,hrobin_u₁⟩
 rcases S with ⟨Ψ,hΨ_0,hΨ_last,hΨ_an,H,Φ,h0_src,hH_eq,hΦ_def,R₁,_,R₀,hR₀_pos,U_G,U_c,hU_G_eq,hU_c_eq,hR₁_prop,hUs,hU_c_sub,hembed_U_G,hΦ_an,hΦ_cd,hΦ_pderiv_tang,hΦ_pderiv_last,hpderiv_comp_Φ_tang,hpderiv_comp_Φ_last⟩
 dsimp only at hΨ_last hΨ_an hR₁_prop hΦ_pderiv_tang hΦ_pderiv_last;dsimp only at hpderiv_comp_Φ_tang hpderiv_comp_Φ_last
 have hhab_R₀ : ∀ k:F1 m,-R₀ < (if k=Fin.last m then 0 else R₀):=by
  intro k;split_ifs <;> linarith
 let uT:P1 m->ℝ:=u₁ ∘ Φ
 let pFun:P1 m->ℝ:=fun z=>Z0 (Fin.last m) ρ₁ (Φ z)
 let Mmat:F1 m->F1 m->P1 m->ℝ:=fun i j z =>
  if i=Fin.last m∧j=Fin.last m then ∑ l:F1 m,(Z0 l ρ₁ (Φ z))^2
  else if i=Fin.last m then Z0 j ρ₁ (Φ z)
  else if j=Fin.last m then Z0 i ρ₁ (Φ z)
  else if i=j then 1 else 0
 let G:F1 m->F1 m->P1 m->ℝ:=fun i j z=>Mmat i j z / pFun z
 let c:Pt m->ℝ:=fun z' =>
  lam*Real.sqrt (∑ l:F1 m,(Z0 l ρ₁ (Φ (Z6 z' 0)))^2) / pFun (Z6 z' 0)
 let lam₀ : ℝ:=min (1 / 2) (3 * α₀ ^ 2 / 16) / (2 * α₀);have hlam₀_pos:0 < lam₀ :=
  div_pos (lt_min (by norm_num) (by positivity)) (by positivity)
 have hpd_ρ₁_an:∀ l:F1 m,∀ y∈Metric.ball (0:P1 m) r_p,An ℝ (Z0 l ρ₁) y:=by
  intro l y hy;exact ((ContinuousLinearMap.apply ℝ ℝ (Zc l)).analyticAt _).comp (hρ₁_an y hy).fderiv
 have he:AnalyticOnNhd ℝ pFun U_G:=fun z hz =>
  (hpd_ρ₁_an (Fin.last m) (Φ z) (hR₁_prop z hz).2.1).comp (hΦ_an z hz)
 have hGa:∀ i j,AnalyticOnNhd ℝ (G i j) U_G:=by
  intro i j z hz
  have h5:pFun z ≠ 0:=by linarith [(hR₁_prop z hz).2.2.1]
  have gb:An ℝ (Mmat i j) z:=by
   dsimp [Mmat]
   split_ifs
   · exact Xc _ fun l _ =>
      ((hpd_ρ₁_an l (Φ z) (hR₁_prop z hz).2.1).comp (hΦ_an z hz)).pow 2
   · exact (hpd_ρ₁_an j (Φ z) (hR₁_prop z hz).2.1).comp (hΦ_an z hz)
   · exact (hpd_ρ₁_an i (Φ z) (hR₁_prop z hz).2.1).comp (hΦ_an z hz)
   · exact analyticAt_const
   · exact analyticAt_const
  exact gb.div (he z hz) h5
 have hd:∀ z' : Pt m,An ℝ (fun w' : Pt m=>Z6 w' 0) z' := by
  intro z';let L:Pt m →L[ℝ] P1 m :=
   LinearMap.toContinuousLinearMap
    { toFun:=fun w' => Z6 w' 0
      map_add' := fun a b=>by ext i;refine Fin.lastCases ?_ ?_ i <;> simp
      map_smul' := fun (r:ℝ) a=>by
       ext i;refine Fin.lastCases ?_ ?_ i <;> simp [pSA] }
  exact L.analyticAt z'
 have hca:AnalyticOnNhd ℝ c U_c:=by
  intro z' hz';have hm:Z6 z' 0∈U_G:=hembed_U_G z' hz'
  have hv:An ℝ (fun w' => ∑ l:F1 m,(Z0 l ρ₁ (Φ (Z6 w' 0)))^2) z' :=
   Xc _ fun l _ =>
    (((hpd_ρ₁_an l (Φ (Z6 z' 0)) (hR₁_prop _ hm).2.1).comp (hΦ_an _ hm)).comp (g:=fun w=>Z0 l ρ₁ (Φ w)) (f:=fun w' => Z6 w' 0) (hd z')).pow 2
  have hn:0 < ∑ l:F1 m,(Z0 l ρ₁ (Φ (Z6 z' 0)))^2:=by
   have hterm:(Z0 (Fin.last m) ρ₁ (Φ (Z6 z' 0)))^2 ≤ ∑ l:F1 m,(Z0 l ρ₁ (Φ (Z6 z' 0)))^2 :=
    fSL (f:=fun l=>(Z0 l ρ₁ (Φ (Z6 z' 0)))^2) (fun l _=>sNN _) (fMU (Fin.last m))
   have hf:0 < Z0 (Fin.last m) ρ₁ (Φ (Z6 z' 0)):=by
    linarith [(hR₁_prop _ hm).2.2.1]
   linarith [sq_pos_of_pos hf]
  have ho:An ℝ (fun w' => Real.sqrt (∑ l:F1 m,(Z0 l ρ₁ (Φ (Z6 w' 0)))^2)) z' :=
   (U7 hn).comp (f:=fun w' => ∑ l:F1 m,(Z0 l ρ₁ (Φ (Z6 w' 0)))^2) hv
  have gc:An ℝ (fun w' => pFun (Z6 w' 0)) z' :=
   (he _ hm).comp (g:=pFun) (f:=fun w' => Z6 w' 0) (hd z')
  have h5:pFun (Z6 z' 0) ≠ 0:=by linarith [(hR₁_prop _ hm).2.2.1]
  exact (analyticAt_const.mul ho).div gc h5
 have hGs:∀ i j z,G i j z=G j i z:=by
  intro i j z;dsimp [G,Mmat]
  by_cases hi:i=Fin.last m <;> by_cases hj:j=Fin.last m
  · simp [hi,hj]
  · simp [hi,hj]
  · simp [hi,hj]
  · by_cases hij:i=j
    · subst hij;simp [hi]
    · have hji:j ≠ i:=Ne.symm hij;simp [hi,hj,hij,hji]
 have hGe:∀ z∈closure (Z1 R₀),∀ ξ : F1 m->ℝ,lam₀ * ∑ i:F1 m,(ξ i)^2 ≤ ∑ i:F1 m,∑ j:F1 m,G i j z * ξ i * ξ j:=fun z hz ξ =>
  V2 hα₀_pos (hR₁_prop z (hUs hz)).2.2.1 (hR₁_prop z (hUs hz)).2.2.2.1 (fun l=>Z0 l ρ₁ (Φ z)) rfl (hR₁_prop z (hUs hz)).2.2.2.2 ξ
 have hΦ_maps_open:MapsTo Φ (Z1 R₀) D₁ := by
  intro z hz;have hzG:z∈U_G:=hUs (sC hz);rw [hρ₁_D₁ (Φ z) (hR₁_prop z hzG).2.1]
  have h7 : ρ₁ (Φ z)=z (Fin.last m):=by
   rw [← hΨ_last (Φ z)];have g6:=H.right_inv (hR₁_prop z hzG).1
   simpa [hΦ_def,hH_eq] using congrArg (fun v:P1 m=>v (Fin.last m)) g6
  rw [h7];have hzm:=hz (Fin.last m);simp only [if_pos rfl] at hzm;exact hzm.2
 have hΦ_maps_cl:MapsTo Φ (closure (Z1 R₀)) (closure D₁):=by
  intro z hz;exact cM hΦ_maps_open.image_subset (mem_closure_image (hΦ_an z (hUs hz)).continuousAt hz)
 have h8:CDO ℝ 1 uT (closure (Z1 R₀)) :=
  hu₁_C1.comp ((hΦ_cd.mono hUs).of_le (WithTop.coe_le_coe.mpr le_top)) hΦ_maps_cl
 have h4:CDO ℝ (⊤ : ℕ∞) uT (Z1 R₀) :=
  hu₁_sm.comp (hΦ_cd.mono (subset_closure.trans hUs)) hΦ_maps_open
 have hPd:∀ z∈Z1 R₀,∑ i:F1 m,Z0 i (fun w=>∑ j:F1 m,G i j w*Z0 j uT w) z=0:=fun z hz =>
  Wj hD₁_open hu₁_sm hu₁_harm hρ₁_an hpd_ρ₁_an hUs hΦ_an (fun w hw=>(hR₁_prop w hw).2.1) hΦ_maps_open (fun w hw=>by linarith [(hR₁_prop w hw).2.2.1]) hpderiv_comp_Φ_tang hpderiv_comp_Φ_last z hz
 have g7:UniqueDiffOn ℝ (closure (Z1 R₀)):=Y0 hhab_R₀
 have hp:∀ z' ∈ Z5 R₀,∑ j:F1 m,G (Fin.last m) j (Z6 z' 0)*fderivWithin ℝ uT (closure (Z1 R₀)) (Z6 z' 0) (Zc j)=c z' * uT (Z6 z' 0):=by
  intro z' hz'
  set z:=Z6 z' 0 with hz_def
  have g4:z∈closure (Z1 R₀):=by
   unfold Z1;rw [Zb hhab_R₀]
   intro i;refine Fin.lastCases ?_ ?_ i
   · simp [z];linarith
   · intro k;simp [z,cSn];exact ioS (hz' k)
  have hzG:z∈U_G:=hUs g4;have hzp:=hR₁_prop z hzG
  have hf:0 < pFun z:=by linarith [hzp.2.2.1]
  have h5:pFun z ≠ 0:=hf.ne'
  have hρ₁_z : ρ₁ (Φ z)=0:=by
   rw [← hΨ_last (Φ z)];have g6:=H.right_inv hzp.1
   have:=congrArg (fun v:P1 m=>v (Fin.last m)) g6
   simpa [hΦ_def,hH_eq,z] using this
  have h9:gradient ρ₁ (Φ z) ≠ 0:=by
   intro h0
   have h7:gradient ρ₁ (Φ z) (Fin.last m)=0:=by rw [h0];rfl
   rw [Yb (hρ₁_an (Φ z) hzp.2.1).differentiableAt] at h7;exact h5 h7
  obtain ⟨L,gg,ga⟩:=hrobin_u₁ (Φ z) hzp.2.1 hρ₁_z h9
  have hq:HasFDerivWithinAt uT (L.comp (fderiv ℝ Φ z)) (closure (Z1 R₀)) z :=
   gg.comp z (hΦ_an z hzG).differentiableAt.hasFDerivAt.hasFDerivWithinAt hΦ_maps_cl
  have hg:fderivWithin ℝ uT (closure (Z1 R₀)) z=L.comp (fderiv ℝ Φ z) :=
   hq.fderivWithin (g7 z g4)
  have g0:∑ j:F1 m,G (Fin.last m) j z•(fderiv ℝ Φ z (Zc j))=(pFun z)⁻¹ • gradient ρ₁ (Φ z):=by
   rw [fSU,hΦ_pderiv_last z hzG]
   have g8:∑ k:Fin m,G (Fin.last m) (Fin.castSucc k) z•(fderiv ℝ Φ z (Zc (Fin.castSucc k)))=(∑ k:Fin m,(Z0 (Fin.castSucc k) ρ₁ (Φ z) / pFun z)•Zc (Fin.castSucc k)) - (∑ k:Fin m,(Z0 (Fin.castSucc k) ρ₁ (Φ z))^2 / (pFun z)^2)•Zc (Fin.last m):=by
    rw [Finset.sum_smul,← Finset.sum_sub_distrib]
    refine fSC rfl fun k _ => ?_
    rw [hΦ_pderiv_tang z hzG k,smul_sub,smul_smul];simp only [G,Mmat,cSn,and_false,↓reduceIte]
    congr 2;dsimp [pFun] at h5 ⊢;field_simp [h5]
   rw [g8]
   have hc:∀ (f:Fin m->P1 m) (i:F1 m),(∑ k:Fin m,f k) i=∑ k:Fin m,f k i:=fun f i=>by
    simp [map_sum (ePr i:P1 m →L[ℝ] ℝ) f Finset.univ]
   ext i
   simp only [G,Mmat,true_and,↓reduceIte,fSU,pAA,pSB,pSA,sEM,hc]
   have hda:=(hρ₁_an (Φ z) hzp.2.1).differentiableAt;rw [Yb hda]
   refine Fin.lastCases ?_ ?_ i
   · have hs1:∑ k:Fin m,(Z0 (Fin.castSucc k) ρ₁ (Φ z) / pFun z)*Zc (Fin.castSucc k) (Fin.last m)=0 :=
      Finset.sum_eq_zero fun k _=>by rw [Zh (cSn k).symm,mZ]
     rw [hs1];simp only [Zl,mul_one,zero_sub];have g9:∑ k:Fin m,(Z0 (Fin.castSucc k) ρ₁ (Φ z))^2 / (pFun z)^2=(∑ k:Fin m,(Z0 (Fin.castSucc k) ρ₁ (Φ z))^2) / (pFun z)^2 :=
      (Finset.sum_div _ _ _).symm
     rw [g9];dsimp [pFun] at h5 ⊢;field_simp [h5];ring
   · intro k
     have hs1:∑ l:Fin m,(Z0 (Fin.castSucc l) ρ₁ (Φ z) / pFun z)*Zc (Fin.castSucc l) (Fin.castSucc k)=Z0 (Fin.castSucc k) ρ₁ (Φ z) / pFun z:=by
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk
        have hne:Fin.castSucc k ≠ Fin.castSucc l:=fun h=>hlk (Fin.castSucc_inj.mp h).symm
        rw [Zh hne,mZ]
      · intro hk;exact absurd (fMU k) hk
     rw [hs1];simp [cSn,div_eq_inv_mul,mul_comm]
  have g1:∑ j:F1 m,G (Fin.last m) j z*fderivWithin ℝ uT (closure (Z1 R₀)) z (Zc j)=L ((pFun z)⁻¹ • gradient ρ₁ (Φ z)):=by
   rw [hg,← g0,map_sum]
   refine fSC rfl fun j _=>by simp [ContinuousLinearMap.comp_apply]
  rw [g1]
  have hh:‖gradient ρ₁ (Φ z)‖ = Real.sqrt (∑ l:F1 m,(Z0 l ρ₁ (Φ z))^2):=by
   rw [EuclideanSpace.norm_eq]
   congr 1;refine fSC rfl fun l _ => ?_
   rw [Yb (hρ₁_an (Φ z) hzp.2.1).differentiableAt,rNE,sq_abs]
  have hgn_ne:‖gradient ρ₁ (Φ z)‖ ≠ 0:=norm_ne_zero_iff.mpr h9
  have hs:(pFun z)⁻¹ • gradient ρ₁ (Φ z)=((pFun z)⁻¹ * ‖gradient ρ₁ (Φ z)‖)•((‖gradient ρ₁ (Φ z)‖ : ℝ)⁻¹ • gradient ρ₁ (Φ z)):=by
   rw [smul_smul];congr 1;field_simp
  rw [hs,map_smul,sEM,ga,hh];dsimp [c,uT,z];ring
 have hWk:∀ (ψ : P1 m->ℝ) (r₁ : ℝ),0 < r₁ -> r₁ < R₀ → CDO ℝ 1 ψ (closure (Z1 R₀)) → (∀ z∈closure (Z1 R₀),((∃ k:Fin m,r₁ ≤ |z (Fin.castSucc k)|)∨z (Fin.last m) ≤ -r₁) -> ψ z=0) → ∫ z in Z1 R₀,∑ i:F1 m,∑ j:F1 m,G i j z*Z0 j uT z*Z0 i ψ z =
  ∫ z' in Z5 R₀,c z' * uT (Z6 z' 0) * ψ (Z6 z' 0) :=
  fun ψ r₁ hr₁_pos hr₁_lt hψ_C1 hψ_supp =>
   Xq hR₀_pos hUs hGa h8 h4 hPd hp ψ r₁ hr₁_pos hr₁_lt hψ_C1 hψ_supp
 let P:Zo m :=
  { R₀ := R₀
    hR₀ := hR₀_pos
    uT:=uT
    G:=G
    c:=c
    lam₀ := lam₀
    hlam₀ := hlam₀_pos
    U_G:=U_G
    hUo:=by rw [hU_G_eq];exact mOB
    hUs:=hUs
    hGa:=hGa
    U_c:=U_c
    hU_c_open:=by rw [hU_c_eq];exact mOB
    hU_c_sub:=hU_c_sub
    hca:=hca
    hC1:=h8
    hsm:=h4
    hGs:=hGs
    hGe:=hGe
    hPd:=hPd
    hWk:=hWk }
 let Ψ_back:P1 m->P1 m:=fun x => Ψ (Tinv x)
 have ha:∀ x,An ℝ Tinv x:=fun x=>by
  have gh:Tinv=fun w=>Q.symm (w - x₀):=funext hTinv_def
  rw [gh];exact (Q.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
 have hb:Tinv x₀ = 0:=by rw [hTinv_def];simp
 have hΨb_0 : Ψ_back x₀ = 0:=by simp [Ψ_back,hb,hΨ_0]
 have hΨb_cont:ContinuousAt Ψ_back x₀ := by
  have h1:ContinuousAt Ψ (Tinv x₀):=by
   rw [hb];exact (hΨ_an 0 (mBS hr_p)).continuousAt
  exact h1.comp (ha x₀).continuousAt
 have g2:∀ᶠ x in 𝓝 x₀,x∈Metric.ball x₀ r_p∧Tinv x∈H.source ∧ Ψ_back x∈Z5 R₀ := by
  have h1:=Metric.isOpen_ball.mem_nhds (mBS (x:=x₀) hr_p);have h2:∀ᶠ x in 𝓝 x₀,Tinv x∈H.source :=
   (ha x₀).continuousAt.eventually (by
    rw [hb];exact H.open_source.mem_nhds h0_src)
  have h3:∀ᶠ x in 𝓝 x₀,Ψ_back x∈Z5 R₀ :=
   hΨb_cont.eventually (by
    rw [hΨb_0]
    exact (Z7 _ _).mem_nhds fun i=>by
     simp only [PiLp.zero_apply];constructor <;> linarith)
  exact Filter.Eventually.and h1 (h2.and h3)
 obtain ⟨r_ret,hl,h6⟩:=Metric.eventually_nhds_iff_ball.mp g2
 refine ⟨P,Ψ_back,r_ret,hl,?_,hΨb_0,?_⟩
 · intro x hx
   have ht:Tinv x∈Metric.ball (0:P1 m) r_p:=by
    rw [← hT_ball,hTTinv];exact (h6 x hx).1
   exact (hΨ_an (Tinv x) ht).comp (ha x)
 · intro x ⟨hx_ball,hx_cl⟩
   have hxp:=h6 x hx_ball
   have hρx_le : ρ x ≤ 0:=by
    by_contra hpos;push_neg at hpos
    have gd:IsOpen ({w:P1 m | w∈Metric.ball x₀ r_p∧0 < ρ w}):=by
     rw [isOpen_iff_mem_nhds];intro w ⟨hwb,hwp⟩;exact Filter.inter_mem (Metric.isOpen_ball.mem_nhds hwb) ((hρ_an w hwb).continuousAt.eventually (Ioi_mem_nhds hwp))
    obtain ⟨w,⟨hwb,hwp⟩,hwD⟩:=mem_closure_iff.mp hx_cl _ gd ⟨hxp.1,hpos⟩
    have:=(hρ_D w hwb).mp hwD;linarith
   have g3 : Ψ_back x∈closure (Z1 P.R₀):=by
    unfold Z1;rw [Zb hhab_R₀];intro i
    refine Fin.lastCases ?_ ?_ i
    · simp only [if_pos rfl]
      have ge:=hxp.2.2 (Fin.last m)
      have h7 : Ψ_back x (Fin.last m) = ρ x:=by
       dsimp [Ψ_back];rw [hΨ_last,hρ₁_def];exact congrArg ρ (hTTinv x)
      rw [h7];exact ⟨lL (h7 ▸ ge.1),hρx_le⟩
    · intro k
      simp only [cSn,if_false]
      exact ioS (hxp.2.2 (Fin.castSucc k))
   have gf:P.uT (Ψ_back x)=u x:=by
    dsimp [P,uT,Ψ_back];rw [hΦ_def];have g5:=H.left_inv hxp.2.1;rw [hH_eq] at g5;rw [g5,hu₁_def];exact congrArg u (hTTinv x)
   exact ⟨g3,gf⟩
end
end Mod2b

section Mod3a
open Filter MeasureTheory Set Topology BigOperators
open scoped ContDiff NNReal ENNReal InnerProductSpace Real
noncomputable section
def Yg {m:ℕ} (k:Fin m) (h:ℝ) (f:P1 m->ℝ):P1 m->ℝ :=
 fun z=>(f (z+h•Zc (Fin.castSucc k)) - f z) / h
def Zw {m:ℕ} (k:Fin m) (h:ℝ) (f:P1 m->ℝ):P1 m->ℝ :=
 fun z=>(f (z - h•Zc (Fin.castSucc k)) - f z) / h
def X9 {m:ℕ} (z:P1 m):Pt m :=
 WithLp.toLp 2 (fun k:Fin m=>z (Fin.castSucc k))
@[simp] lemma Ui {m:ℕ} (z:P1 m) (k:Fin m):X9 z k=z (Fin.castSucc k):=rfl
@[simp] lemma Uf {m:ℕ} (z' : Pt m) (t:ℝ):X9 (Z6 z' t)=z' := by
 ext k;simp [X9]
lemma W1 {m:ℕ} (z' : Pt m) (t:ℝ) (k:Fin m) (h:ℝ):Z6 z' t+h•Zc (Fin.castSucc k)=Z6 (z' + h•Zc k) t:=by
 ext i;refine Fin.lastCases ?_ ?_ i
 · simp [(cSn k).symm]
 · intro j;by_cases hjk:j=k
   · subst hjk;simp
   · have hne:Fin.castSucc j ≠ Fin.castSucc k:=fun e=>hjk (Fin.castSucc_inj.mp e)
     simp [hjk,hne]
lemma Xz {m:ℕ} (z' : Pt m) (t:ℝ) (k:Fin m) (h:ℝ):Z6 z' t - h•Zc (Fin.castSucc k)=Z6 (z' - h•Zc k) t:=by
 simpa [neg_smul,sub_eq_add_neg] using W1 z' t k (-h)
def Zp {m:ℕ} (c:Pt m->ℝ):P1 m->ℝ :=
 fun z=>c (X9 z)
@[simp] lemma Ug {m:ℕ} (c:Pt m->ℝ) (z' : Pt m) (t:ℝ):Zp c (Z6 z' t)=c z' := by
 simp [Zp]
def Z8 {m:ℕ}:∀ {q:ℕ},(Fin q->Fin m)->(Fin q->ℝ) → (P1 m->ℝ)->P1 m->ℝ
 | 0,_,_,f=>f
 | _+1,ks,hs,f=>Yg (ks 0) (hs 0) (Z8 (fun j=>ks j.succ) (fun j=>hs j.succ) f)
def Zx {m:ℕ}:∀ {q:ℕ},(Fin q->Fin m)->(Fin q->ℝ) → (P1 m->ℝ)->P1 m->ℝ
 | 0,_,_,f=>f
 | _+1,ks,hs,f =>
  Zx (fun j=>ks j.succ) (fun j=>hs j.succ) (Zw (ks 0) (hs 0) f)
def Z9 {m:ℕ}:∀ {q:ℕ},Finset (Fin q)->(Fin q->Fin m)->(Fin q->ℝ) → (P1 m->ℝ)->P1 m->ℝ
 | 0,_,_,_,f=>f
 | _+1,S,ks,hs,f =>
  let S' : Finset (Fin _):=Finset.univ.filter fun j=>j.succ∈S
  let rest:=Z9 S' (fun j=>ks j.succ) (fun j=>hs j.succ) f
  if (0:Fin _)∈S then Yg (ks 0) (hs 0) rest else rest
def Zf {m q:ℕ} (S:Finset (Fin q)) (ks:Fin q->Fin m) (hs:Fin q->ℝ) (z:P1 m):P1 m :=
 z+∑ ℓ ∈ S,(hs ℓ)•Zc (Fin.castSucc (ks ℓ))
lemma Xn {m:ℕ}:∀ {q:ℕ} (ks:Fin q->Fin m) (hs:Fin q->ℝ) (f:P1 m->ℝ),Z9 Finset.univ ks hs f=Z8 ks hs f
 | 0,_,_,_=>rfl
 | q+1,ks,hs,f=>by
  have hS' : (Finset.univ.filter fun j:Fin q=>j.succ∈(Finset.univ:Finset (Fin (q+1))))=Finset.univ:=by ext j;simp
  dsimp only [Z9,Z8];rw [if_pos (fMU _),hS',Xn]
lemma Yv {m:ℕ}:∀ {q:ℕ} (ks:Fin q->Fin m) (hs:Fin q->ℝ) (f:P1 m->ℝ),Z9 ∅ ks hs f=f
 | 0,_,_,_=>rfl
 | q+1,ks,hs,f=>by
  have hS' : (Finset.univ.filter fun j:Fin q=>j.succ∈(∅ : Finset (Fin (q+1)))) = ∅ := by
   ext j;simp
  dsimp only [Z9];rw [if_neg (Finset.notMem_empty _),hS'];exact Yv _ _ _
lemma U5 {m:ℕ} {ι : Type*} (s:Finset ι) (k:Fin m) (h:ℝ) (f : ι -> P1 m->ℝ) (z:P1 m):Yg k h (fun w=>∑ i∈s,f i w) z=∑ i∈s,Yg k h (f i) z:=by
 simp only [Yg,← Finset.sum_sub_distrib,Finset.sum_div]
lemma Ue {m:ℕ} (k:Fin m) (h:ℝ) (v:P1 m) (f:P1 m->ℝ) (z:P1 m):Yg k h (fun w=>f (w+v)) z=Yg k h f (z+v):=by
 simp only [Yg,add_right_comm]
lemma Uh {m:ℕ} (k:Fin m) (h:ℝ) (a b:P1 m->ℝ) (z:P1 m):Yg k h (fun w=>a w*b w) z=a (z+h•Zc (Fin.castSucc k))*Yg k h b z+Yg k h a z*b z:=by
 simp only [Yg];ring
lemma Y7 {m:ℕ} :
 ∀ {q:ℕ} (S:Finset (Fin q)) (ks:Fin q->Fin m) (hs:Fin q->ℝ),∃ (ks' : Fin S.card->Fin m) (hs' : Fin S.card->ℝ),(∀ f,Z9 S ks hs f=Z8 ks' hs' f)∧(∀ i,∃ ℓ ∈ S,hs' i=hs ℓ)∧(∑ i:Fin S.card,|hs' i| = ∑ ℓ ∈ S,|hs ℓ|)
 | 0,S,ks,hs=>by
  have hS:S = ∅ := Subsingleton.elim S ∅;subst hS
  refine ⟨Fin.elim0,Fin.elim0,fun _=>rfl,fun i=>Fin.elim0 i,?_⟩
  rw [Finset.sum_empty]
  exact Finset.sum_eq_zero fun i _=>Fin.elim0 i
 | q+1,S,ks,hs=>by
  let S' : Finset (Fin q):=Finset.univ.filter fun j=>j.succ∈S
  obtain ⟨ks1,hs1,hfn1,hmem1,hsum1⟩ :=
   Y7 S' (fun j=>ks j.succ) (fun j=>hs j.succ)
  have hmap_eq:S'.map ⟨Fin.succ,Fin.succ_injective q⟩=S.erase 0:=by
   ext i
   refine Fin.cases ?_ ?_ i
   · simp
   · intro j;simp [S']
  have h3:∑ ℓ ∈ S.erase 0,|hs ℓ| = ∑ j∈S',|hs j.succ| := by
   rw [← hmap_eq,Finset.sum_map];rfl
  by_cases h0:(0:Fin (q+1))∈S
  · have h5:S.card=S'.card+1:=by
     have hc:=Finset.card_erase_add_one h0;rw [← hmap_eq,Finset.card_map] at hc;omega
    let e:Fin S.card ≃ Fin (S'.card+1):=finCongr h5
    let ks' : Fin S.card->Fin m:=fun i => @Fin.cons S'.card (fun _=>Fin m) (ks 0) ks1 (e i)
    let hs' : Fin S.card->ℝ:=fun i => @Fin.cons S'.card (fun _=>ℝ) (hs 0) hs1 (e i)
    have h4:∀ (n₁ n₂ : ℕ) (heq:n₁ = n₂) (k1:Fin n₁ -> Fin m) (h1:Fin n₁ -> ℝ) (k2:Fin n₂ -> Fin m) (h2:Fin n₂ -> ℝ),(∀ i,k1 i=k2 (finCongr heq i))->(∀ i,h1 i=h2 (finCongr heq i)) → ∀ f,Z8 k1 h1 f=Z8 k2 h2 f:=by
     rintro n₁ _ rfl k1 h1 k2 h2 hk hh f
     have hk' : k1=k2:=funext hk;have hh' : h1=h2:=funext hh;subst hk';subst hh';rfl
    refine ⟨ks',hs',fun f => ?_,fun i => ?_,?_⟩
    · have h1:=h4 S.card (S'.card+1) h5 ks' hs' (@Fin.cons S'.card (fun _=>Fin m) (ks 0) ks1) (@Fin.cons S'.card (fun _=>ℝ) (hs 0) hs1) (fun i=>rfl) (fun i=>rfl) f
      rw [h1];dsimp only [Z9,Z8];rw [if_pos h0];simp only [Fin.cons_zero,Fin.cons_succ]
      rw [hfn1 f]
    · cases h:e i using Fin.cases with
      | zero=>exact ⟨0,h0,by simp [hs',h]⟩
      | succ j =>
       obtain ⟨ℓ,hℓS',hℓeq⟩:=hmem1 j
       exact ⟨ℓ.succ,(Finset.mem_filter.mp hℓS').2,by simp [hs',h,hℓeq]⟩
    · have h1:∑ i:Fin S.card,|hs' i| = ∑ j:Fin (S'.card+1),|@Fin.cons S'.card (fun _=>ℝ) (hs 0) hs1 j| :=
       Fintype.sum_equiv e _ _ fun _=>rfl
      rw [h1,fUS];simp only [Fin.cons_zero,Fin.cons_succ,hsum1,← h3]
      rw [Finset.add_sum_erase S (fun ℓ => |hs ℓ|) h0]
  · have h5:S.card=S'.card:=by
     have heq:S.erase 0=S:=Finset.erase_eq_of_notMem h0;rw [← heq,← hmap_eq,Finset.card_map]
    let e:Fin S.card ≃ Fin S'.card:=finCongr h5
    let ks' : Fin S.card->Fin m:=fun i=>ks1 (e i)
    let hs' : Fin S.card->ℝ:=fun i=>hs1 (e i)
    have h4:∀ (n₁ n₂ : ℕ) (heq:n₁ = n₂) (k1:Fin n₁ -> Fin m) (h1:Fin n₁ -> ℝ) (k2:Fin n₂ -> Fin m) (h2:Fin n₂ -> ℝ),(∀ i,k1 i=k2 (finCongr heq i))->(∀ i,h1 i=h2 (finCongr heq i)) → ∀ f,Z8 k1 h1 f=Z8 k2 h2 f:=by
     rintro n₁ _ rfl k1 h1 k2 h2 hk hh f
     have hk' : k1=k2:=funext hk;have hh' : h1=h2:=funext hh;subst hk';subst hh';rfl
    refine ⟨ks',hs',fun f => ?_,fun i => ?_,?_⟩
    · have h1:=h4 S.card S'.card h5 ks' hs' ks1 hs1 (fun _=>rfl) (fun _=>rfl) f
      rw [h1];simp only [Z9,if_neg h0]
      exact hfn1 f
    · obtain ⟨ℓ,hℓS',hℓeq⟩:=hmem1 (e i)
      exact ⟨ℓ.succ,(Finset.mem_filter.mp hℓS').2,hℓeq⟩
    · have h1:∑ i:Fin S.card,|hs' i| = ∑ j:Fin S'.card,|hs1 j| :=
       Fintype.sum_equiv e _ _ fun _=>rfl
      rw [h1,hsum1,← h3,Finset.erase_eq_of_notMem h0]
lemma V6 {m:ℕ} :
 ∀ {q:ℕ} (ks:Fin q->Fin m) (hs:Fin q->ℝ) (a b:P1 m->ℝ) (z:P1 m),Z8 ks hs (fun w=>a w*b w) z=∑ S:Finset (Fin q),Z9 Sᶜ ks hs a (Zf S ks hs z)*Z9 S ks hs b z
 | 0,ks,hs,a,b,z=>by
  rw [Finset.univ_unique];have hdef:(default:Finset (Fin 0)) = ∅ := Subsingleton.elim _ _;simp [Z8,Z9,Zf,hdef]
 | q+1,ks,hs,a,b,z=>by
  let ks' : Fin q->Fin m:=fun j=>ks j.succ
  let hs' : Fin q->ℝ:=fun j=>hs j.succ
  have hfun:Z8 ks' hs' (fun w=>a w*b w)=fun w=>∑ S' : Finset (Fin q),Z9 S'ᶜ ks' hs' a (Zf S' ks' hs' w)*Z9 S' ks' hs' b w :=
   funext fun w=>V6 ks' hs' a b w
  simp only [Z8]
  rw [hfun,U5]
  have hstep:∀ S' : Finset (Fin q),Yg (ks 0) (hs 0) (fun w=>Z9 S'ᶜ ks' hs' a (Zf S' ks' hs' w)*Z9 S' ks' hs' b w) z=Z9 S'ᶜ ks' hs' a (Zf S' ks' hs' (z+hs 0•Zc (Fin.castSucc (ks 0))))*Yg (ks 0) (hs 0) (Z9 S' ks' hs' b) z +
   Yg (ks 0) (hs 0) (Z9 S'ᶜ ks' hs' a) (Zf S' ks' hs' z)*Z9 S' ks' hs' b z:=by
   intro S';rw [Uh]
   congr 2
   have hsh:(fun w=>Z9 S'ᶜ ks' hs' a (Zf S' ks' hs' w))=fun w=>Z9 S'ᶜ ks' hs' a (w+∑ ℓ ∈ S',(hs' ℓ)•Zc (Fin.castSucc (ks' ℓ))):=rfl
   rw [hsh,Ue];rfl
  simp_rw [hstep,fSA]
  let F:Finset (Fin (q+1))->ℝ:=fun S =>
   Z9 Sᶜ ks hs a (Zf S ks hs z)*Z9 S ks hs b z
  change _=∑ S:Finset (Fin (q+1)),F S
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S:Finset (Fin (q+1))=>(0:Fin (q+1))∈S) F]
  let emb:Fin q ↪ Fin (q+1):=⟨Fin.succ,Fin.succ_injective q⟩
  congr 1
  · refine Finset.sum_bij (fun S' _=>insert 0 (S'.map emb)) ?_ ?_ ?_ ?_
    · intro S' _;simp
    · intro S1 _ S2 _ heq
      ext j
      have h1:j.succ∈insert (0:Fin (q+1)) (S1.map emb)↔j.succ∈insert (0:Fin (q+1)) (S2.map emb):=by rw [heq]
      simpa [emb] using h1
    · intro S hS
      simp only [fMF,fMU,true_and] at hS
      refine ⟨Finset.univ.filter (fun j:Fin q=>j.succ∈S),fMU _,?_⟩
      ext i;refine Fin.cases ?_ ?_ i
      · simp [hS]
      · intro j;simp [emb]
    · intro S' _
      dsimp [F];have h4:(0:Fin (q+1))∈insert 0 (S'.map emb):=Finset.mem_insert_self _ _
      have h2:(0:Fin (q+1)) ∉ (insert 0 (S'.map emb))ᶜ := by simp [h4]
      have h3:(Finset.univ.filter fun j:Fin q=>j.succ∈insert 0 (S'.map emb))=S' := by
       ext j;simp [emb]
      have h0:(Finset.univ.filter fun j:Fin q=>j.succ∈(insert 0 (S'.map emb))ᶜ)=S'ᶜ := by
       ext j;simp [emb]
      have h5:Zf (insert 0 (S'.map emb)) ks hs z=Zf S' ks' hs' (z+hs 0•Zc (Fin.castSucc (ks 0))):=by
       dsimp [Zf,ks',hs']
       have h0n:(0:Fin (q+1)) ∉ S'.map emb:=by simp [emb]
       rw [Finset.sum_insert h0n,Finset.sum_map];simp [emb];abel
      simp only [Z9,if_pos h4,if_neg h2,h3,h0,h5]
      rfl
  · refine Finset.sum_bij (fun S' _=>S'.map emb) ?_ ?_ ?_ ?_
    · intro S' _;simp [emb]
    · intro S1 _ S2 _ heq
      ext j
      have h1:j.succ∈S1.map emb↔j.succ∈S2.map emb:=by rw [heq]
      simpa [emb] using h1
    · intro S hS
      simp only [fMF,fMU,true_and] at hS
      refine ⟨Finset.univ.filter (fun j:Fin q=>j.succ∈S),fMU _,?_⟩
      ext i;refine Fin.cases ?_ ?_ i
      · simp [hS,emb]
      · intro j;simp [emb]
    · intro S' _
      dsimp [F]
      have h6:(0:Fin (q+1)) ∉ S'.map emb:=by simp [emb]
      have h7:(0:Fin (q+1))∈(S'.map emb)ᶜ := by simp [h6]
      have h3:(Finset.univ.filter fun j:Fin q=>j.succ∈S'.map emb)=S' := by
       ext j;simp [emb]
      have h0:(Finset.univ.filter fun j:Fin q=>j.succ∈(S'.map emb)ᶜ)=S'ᶜ := by
       ext j;simp [emb]
      have h5:Zf (S'.map emb) ks hs z=Zf S' ks' hs' z:=by
       dsimp [Zf,ks',hs'];rw [Finset.sum_map];rfl
      simp only [Z9,if_neg h6,if_pos h7,h3,h0,h5]
      rfl
lemma Ud {m:ℕ} (k:Fin m) (h:ℝ) (i:F1 m) {f:P1 m->ℝ}
 {z:P1 m} (hf1:DAt ℝ f z)
 (hf2:DAt ℝ f (z+h•Zc (Fin.castSucc k))) :
 Z0 i (Yg k h f) z=Yg k h (Z0 i f) z:=by
 have htr:HasFDerivAt (fun w:P1 m=>w+h•Zc (Fin.castSucc k)) (ContinuousLinearMap.id ℝ _) z :=
  (hasFDerivAt_id z).add_const (h•Zc (Fin.castSucc k))
 have h1:HasFDerivAt (fun w=>f (w+h•Zc (Fin.castSucc k))) (fderiv ℝ f (z+h•Zc (Fin.castSucc k))) z:=by
  have hc:=hf2.hasFDerivAt.comp z htr;rwa [ContinuousLinearMap.comp_id] at hc
 have h0:HasFDerivAt (Yg k h f) (h⁻¹ • (fderiv ℝ f (z+h•Zc (Fin.castSucc k)) - fderiv ℝ f z)) z:=by
  have hs:=(h1.sub hf1.hasFDerivAt).const_smul h⁻¹
  have hfn:(fun w=>h⁻¹ • ((fun w=>f (w+h•Zc (Fin.castSucc k))) w - f w))=Yg k h f:=by
   ext w;simp [Yg,sEM,div_eq_inv_mul]
  rwa [show (h⁻¹ • ((fun w=>f (w+h•Zc (Fin.castSucc k))) - f))=Yg k h f from hfn] at hs
 have hfd:=congrArg (fun L=>L (Zc i)) h0.fderiv
 simpa [Z0,Yg,sEM,div_eq_inv_mul] using hfd
lemma Vi {m:ℕ} (k:Fin m) (h:ℝ) (i:F1 m) {f:P1 m->ℝ}
 {z:P1 m} (hf1:DAt ℝ f z)
 (hf2:DAt ℝ f (z - h•Zc (Fin.castSucc k))) :
 Z0 i (Zw k h f) z=Zw k h (Z0 i f) z:=by
 have htr:HasFDerivAt (fun w:P1 m=>w - h•Zc (Fin.castSucc k)) (ContinuousLinearMap.id ℝ _) z :=
  (hasFDerivAt_id z).sub_const (h•Zc (Fin.castSucc k))
 have h1:HasFDerivAt (fun w=>f (w - h•Zc (Fin.castSucc k))) (fderiv ℝ f (z - h•Zc (Fin.castSucc k))) z:=by
  have hc:=hf2.hasFDerivAt.comp z htr;rwa [ContinuousLinearMap.comp_id] at hc
 have h0:HasFDerivAt (Zw k h f) (h⁻¹ • (fderiv ℝ f (z - h•Zc (Fin.castSucc k)) - fderiv ℝ f z)) z:=by
  have hs:=(h1.sub hf1.hasFDerivAt).const_smul h⁻¹
  have hfn:(fun w=>h⁻¹ • ((fun w=>f (w - h•Zc (Fin.castSucc k))) w - f w))=Zw k h f:=by
   ext w;simp [Zw,sEM,div_eq_inv_mul]
  rwa [show (h⁻¹ • ((fun w=>f (w - h•Zc (Fin.castSucc k))) - f))=Zw k h f from hfn] at hs
 have hfd:=congrArg (fun L=>L (Zc i)) h0.fderiv
 simpa [Z0,Zw,sEM,div_eq_inv_mul] using hfd
lemma Xd {m:ℕ} {r R₀ h:ℝ} (k:Fin m)
 (hsum:r+|h| ≤ R₀) {z:P1 m} (hz:z∈Z1 r) :
 z+h•Zc (Fin.castSucc k)∈Z1 R₀ := by
 intro i
 refine Fin.lastCases ?_ ?_ i
 · have hi:=hz (Fin.last m);dsimp [Z1,Ze] at hi ⊢
   simp only [if_pos rfl,pAA,pSA,sEM,Zh (cSn k).symm,mZ,add_zero] at hi ⊢
   exact ⟨by linarith [hi.1,aN h],hi.2⟩
 · intro j
   have hi:=hz (Fin.castSucc j);dsimp [Z1,Ze] at hi ⊢;simp only [cSn,if_false,pAA,pSA,sEM] at hi ⊢
   by_cases hjk:j=k
   · subst hjk
     simp only [Zl,mul_one]
     have habs:=nAL h;have habs2:=lAS h
     exact ⟨by linarith [hi.1],by linarith [hi.2]⟩
   · have hne:Fin.castSucc j ≠ Fin.castSucc k:=fun e=>hjk (Fin.castSucc_inj.mp e)
     simp only [Zh hne,mZ,add_zero]
     exact ⟨by linarith [hi.1,aN h],by linarith [hi.2,aN h]⟩
lemma Xk {m:ℕ} {r R₀ h:ℝ} (hr:0 < r) (k:Fin m)
 (hsum:r+|h| ≤ R₀) {z:P1 m} (hz:z∈closure (Z1 r)) :
 z+h•Zc (Fin.castSucc k)∈closure (Z1 R₀):=by
 have h0:∀ i:F1 m,-r < (if i=Fin.last m then 0 else r):=by
  intro i;split_ifs <;> linarith
 have h1:∀ i:F1 m,-R₀ < (if i=Fin.last m then 0 else R₀):=by
  intro i;split_ifs <;> linarith [aN h]
 unfold Z1 at hz ⊢;rw [Zb h0] at hz;rw [Zb h1];intro i
 refine Fin.lastCases ?_ ?_ i
 · have hi:=hz (Fin.last m)
   simp only [if_pos rfl,pAA,pSA,sEM,Zh (cSn k).symm,mZ,add_zero] at hi ⊢
   exact ⟨by linarith [hi.1,aN h],hi.2⟩
 · intro j
   have hi:=hz (Fin.castSucc j);simp only [cSn,if_false,pAA,pSA,sEM] at hi ⊢
   by_cases hjk:j=k
   · subst hjk
     simp only [Zl,mul_one]
     have habs:=nAL h;have habs2:=lAS h
     exact ⟨by linarith [hi.1],by linarith [hi.2]⟩
   · have hne:Fin.castSucc j ≠ Fin.castSucc k:=fun e=>hjk (Fin.castSucc_inj.mp e)
     simp only [Zh hne,mZ,add_zero]
     exact ⟨by linarith [hi.1,aN h],by linarith [hi.2,aN h]⟩
lemma Vk {m:ℕ} {n:ℕ∞} (k:Fin m) (h:ℝ) {r R₀ : ℝ}
 (hsum:r+|h| ≤ R₀) {f:P1 m->ℝ} (hf:CDO ℝ n f (Z1 R₀)) :
 CDO ℝ n (Yg k h f) (Z1 r):=by
 have h1:CDO ℝ n (fun z=>f (z+h•Zc (Fin.castSucc k))) (Z1 r) :=
  hf.comp (contDiff_id.add contDiff_const).contDiffOn fun z hz=>Xd k hsum hz
 have h2:CDO ℝ n f (Z1 r) :=
  hf.mono fun z hz i=>by
   have hi:=hz i;dsimp [Z1,Ze] at hi ⊢
   split_ifs at hi ⊢ <;> constructor <;> linarith [hi.1,hi.2,aN h]
 exact (h1.sub h2).div_const h
lemma Wl {m:ℕ} {n:ℕ∞} (k:Fin m) (h:ℝ) {r R₀ : ℝ} (hr:0 < r)
 (hsum:r+|h| ≤ R₀) {f:P1 m->ℝ} (hf:CDO ℝ n f (closure (Z1 R₀))) :
 CDO ℝ n (Yg k h f) (closure (Z1 r)):=by
 have h0:∀ i:F1 m,-r < (if i=Fin.last m then 0 else r):=by
  intro i;split_ifs <;> linarith
 have h3:∀ i:F1 m,-R₀ < (if i=Fin.last m then 0 else R₀):=by
  intro i;split_ifs <;> linarith [aN h]
 have h1:CDO ℝ n (fun z=>f (z+h•Zc (Fin.castSucc k))) (closure (Z1 r)) :=
  hf.comp (contDiff_id.add contDiff_const).contDiffOn fun z hz=>Xk hr k hsum hz
 have h2:CDO ℝ n f (closure (Z1 r)) :=
  hf.mono fun z hz=>by
   unfold Z1 at hz ⊢;rw [Zb h0] at hz;rw [Zb h3];intro i;have hi:=hz i;split_ifs at hi ⊢ <;> constructor <;> linarith [hi.1,hi.2,aN h]
 exact (h1.sub h2).div_const h
lemma X1 {m:ℕ} {n:ℕ∞} :
 ∀ {q:ℕ} (ks:Fin q->Fin m) (hs:Fin q->ℝ) {r R₀ : ℝ}
  {f:P1 m->ℝ},0 < r->r+∑ ℓ : Fin q,|hs ℓ| ≤ R₀ →
  CDO ℝ n f (Z1 R₀)->CDO ℝ n (Z8 ks hs f) (Z1 r)
 | 0,_,_,r,R₀,f,_,hsum,hf =>
  hf.mono fun z hz i=>by
   simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero] at hsum
   have hi:=hz i;dsimp [Z1,Ze] at hi ⊢
   split_ifs at hi ⊢ <;> constructor <;> linarith [hi.1,hi.2]
 | q+1,ks,hs,r,R₀,f,hr,hsum,hf=>by
  rw [fUS] at hsum
  have hrest:=X1 (n:=n) (fun j=>ks j.succ) (fun j=>hs j.succ) (r:=r+|hs 0|) (R₀ := R₀) (by linarith [aN (hs 0)]) (by linarith) hf
  exact Vk (ks 0) (hs 0) le_rfl hrest
lemma Y6 {m:ℕ} {n:ℕ∞} :
 ∀ {q:ℕ} (ks:Fin q->Fin m) (hs:Fin q->ℝ) {r R₀ : ℝ}
  {f:P1 m->ℝ},0 < r->r+∑ ℓ : Fin q,|hs ℓ| ≤ R₀ →
  CDO ℝ n f (closure (Z1 R₀))->CDO ℝ n (Z8 ks hs f) (closure (Z1 r))
 | 0,_,_,r,R₀,f,hr,hsum,hf =>
  hf.mono fun z hz=>by
   simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero] at hsum
   have hab_r:∀ i:F1 m,-r < (if i=Fin.last m then 0 else r):=by
    intro i;split_ifs <;> linarith
   have h0:∀ i:F1 m,-R₀ < (if i=Fin.last m then 0 else R₀):=by
    intro i;split_ifs <;> linarith
   unfold Z1 at hz ⊢;rw [Zb hab_r] at hz;rw [Zb h0];intro i;have hi:=hz i;split_ifs at hi ⊢ <;> constructor <;> linarith [hi.1,hi.2]
 | q+1,ks,hs,r,R₀,f,hr,hsum,hf=>by
  rw [fUS] at hsum
  have h1:=Y6 (n:=n) (fun j=>ks j.succ) (fun j=>hs j.succ) (r:=r+|hs 0|) (R₀ := R₀) (by linarith [aN (hs 0)]) (by linarith) hf
  exact Wl (ks 0) (hs 0) hr le_rfl h1
lemma Xg {m:ℕ} :
 ∀ {q:ℕ} (ks:Fin q->Fin m) (hs:Fin q->ℝ) (i:F1 m)
  {R₀ r:ℝ} {f:P1 m->ℝ},
  0 < r->r+∑ ℓ : Fin q,|hs ℓ| ≤ R₀ →
  CDO ℝ 1 f (Z1 R₀) →
  ∀ z∈Z1 r,Z0 i (Z8 ks hs f) z=Z8 ks hs (Z0 i f) z
 | 0,_,_,_,_,_,_,_,_,_,_,_=>rfl
 | q+1,ks,hs,i,R₀,r,f,hr,hsum,hf,z,hz=>by
  let ks' : Fin q->Fin m:=fun j=>ks j.succ
  let hs' : Fin q->ℝ:=fun j=>hs j.succ
  rw [fUS] at hsum
  have hr1_pos:0 < r+|hs 0| := by linarith [aN (hs 0)]
  have h0:CDO ℝ 1 (Z8 ks' hs' f) (Z1 (r+|hs 0|)) :=
   X1 ks' hs' hr1_pos (by linarith) hf
  have hz1:z∈Z1 (r+|hs 0|):=fun j=>by
   have hj:=hz j;dsimp [Z1,Ze] at hj ⊢
   split_ifs at hj ⊢ <;> constructor <;> linarith [hj.1,hj.2,aN (hs 0)]
  have hz2:z+hs 0•Zc (Fin.castSucc (ks 0))∈Z1 (r+|hs 0|) :=
   Xd (ks 0) le_rfl hz
  have h1:DAt ℝ (Z8 ks' hs' f) z :=
   (h0.contDiffAt ((Z7 _ _).mem_nhds hz1)).differentiableAt (by simp)
  have h2:DAt ℝ (Z8 ks' hs' f) (z+hs 0•Zc (Fin.castSucc (ks 0))) :=
   (h0.contDiffAt ((Z7 _ _).mem_nhds hz2)).differentiableAt (by simp)
  simp only [Z8]
  rw [Ud (ks 0) (hs 0) i h1 h2];dsimp [Yg];rw [Xg ks' hs' i hr1_pos (by linarith) hf _ hz2,Xg ks' hs' i hr1_pos (by linarith) hf _ hz1]
lemma Vs {m:ℕ} (k:Fin m) (h:ℝ) {r₁ R₀ : ℝ} (hr₁ : 0 < r₁) (hsum:r₁ + |h| < R₀)
 {ψ : P1 m->ℝ} (hψ_C1:CDO ℝ 1 ψ (closure (Z1 R₀)))
 (hψ_supp:∀ z:P1 m,((∃ j:Fin m,r₁ ≤ |z (Fin.castSucc j)|)∨z (Fin.last m) ≤ -r₁) -> ψ z=0) :
 CDO ℝ 1 (Zw k h ψ) (closure (Z1 R₀)) ∧
 (∀ z:P1 m,((∃ j:Fin m,r₁ + |h| ≤ |z (Fin.castSucc j)|)∨z (Fin.last m) ≤ -r₁) → Zw k h ψ z=0) ∧
 (∀ (i:F1 m),∀ z∈Z1 R₀,Z0 i (Zw k h ψ) z=Zw k h (Z0 i ψ) z):=by
 have h9:∀ i:F1 m,-R₀ < (if i=Fin.last m then 0 else R₀):=by
  intro i;split_ifs <;> linarith [aN h]
 have h5:CDO ℝ 1 (fun z => ψ (z - h•Zc (Fin.castSucc k))) (closure (Z1 R₀)):=by
  intro z hz
  by_cases h3:r₁ < |z (Fin.castSucc k) - h|
  · have h0:IsOpen ({w:P1 m | r₁ < |w (Fin.castSucc k) - h|}) :=
     isOpen_Ioi.preimage (continuous_abs.comp ((ePr (Fin.castSucc k)).continuous.sub cC))
    have hev:(fun w => ψ (w - h•Zc (Fin.castSucc k))) =ᶠ[𝓝 z] fun _=>(0:ℝ):=by
     filter_upwards [h0.mem_nhds h3] with w hw
     apply hψ_supp
     refine Or.inl ⟨k,?_⟩
     simpa [pSB,pSA] using lL (Set.mem_Ioi.mp hw)
    exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  · push_neg at h3
    have h0:IsOpen ({w:P1 m | |w (Fin.castSucc k) - h| < R₀}) :=
     isOpen_Iio.preimage (continuous_abs.comp ((ePr (Fin.castSucc k)).continuous.sub cC))
    have hlt:|z (Fin.castSucc k) - h| < R₀ := by linarith [aN h]
    let S:Set (P1 m):=closure (Z1 R₀) ∩ {w | |w (Fin.castSucc k) - h| < R₀}
    have h4:MapsTo (fun w=>w - h•Zc (Fin.castSucc k)) S (closure (Z1 R₀)):=by
     intro w ⟨hw_cl,hw_lt⟩;unfold Z1 at hw_cl ⊢;rw [Zb h9] at hw_cl ⊢;intro i
     refine Fin.lastCases ?_ ?_ i
     · have hi:=hw_cl (Fin.last m)
       simp only [if_pos rfl,pSB,pSA,sEM,Zh (cSn k).symm,mZ,sub_zero] at hi ⊢
       exact hi
     · intro j
       have hi:=hw_cl (Fin.castSucc j);simp only [cSn,if_false,pSB,pSA,sEM] at hi ⊢
       by_cases hjk:j=k
       · subst hjk
         simp only [Zl,mul_one]
         exact ioS (abs_lt.mp hw_lt)
       · have hne:Fin.castSucc j ≠ Fin.castSucc k:=fun e=>hjk (Fin.castSucc_inj.mp e)
         simp only [Zh hne,mZ,sub_zero]
         exact hi
    have hd:ContDiffWithinAt ℝ 1 (fun w => ψ (w - h•Zc (Fin.castSucc k))) S z :=
     (hψ_C1 _ (h4 ⟨hz,hlt⟩)).comp z (contDiff_id.sub contDiff_const).contDiffWithinAt h4
    have ha:S ∈ 𝓝[closure (Z1 R₀)] z :=
     inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (h0.mem_nhds hlt))
    exact hd.mono_of_mem_nhdsWithin ha
 refine ⟨(h5.sub hψ_C1).div_const h,?_,?_⟩
 · intro z hout
   dsimp [Zw]
   have h1 : ψ z=0:=by
    apply hψ_supp z
    rcases hout with ⟨j,hj⟩ | hm
    · exact Or.inl ⟨j,by linarith [aN h]⟩
    · exact Or.inr hm
   have h2 : ψ (z - h•Zc (Fin.castSucc k))=0:=by
    apply hψ_supp
    rcases hout with ⟨j,hj⟩ | hm
    · refine Or.inl ⟨j,?_⟩
      by_cases hjk:j=k
      · subst hjk
        simp only [pSB,pSA,sEM,Zl,mul_one]
        have htri:|z (Fin.castSucc j)| - |h| ≤ |z (Fin.castSucc j) - h| := by
         linarith [abs_sub_abs_le_abs_sub (z (Fin.castSucc j)) h]
        linarith
      · have hne:Fin.castSucc j ≠ Fin.castSucc k:=fun e=>hjk (Fin.castSucc_inj.mp e)
        simp only [pSB,pSA,sEM,Zh hne,mZ,sub_zero]
        linarith [aN h]
    · refine Or.inr ?_
      simp only [pSB,pSA,sEM,Zh (cSn k).symm,mZ,sub_zero]
      exact hm
   rw [h1,h2,sub_self,zero_div]
 · intro i z hz
   have hb:DAt ℝ ψ z :=
    (hψ_C1.contDiffAt (fMS ((Z7 _ _).mem_nhds hz) sC)).differentiableAt (by simp)
   by_cases hmem:z - h•Zc (Fin.castSucc k)∈Z1 R₀
   · have h6:DAt ℝ ψ (z - h•Zc (Fin.castSucc k)) :=
      (hψ_C1.contDiffAt (fMS ((Z7 _ _).mem_nhds hmem) sC)).differentiableAt (by simp)
     exact Vi k h i hb h6
   · have h3:r₁ < |z (Fin.castSucc k) - h| := by
      by_contra hle;push_neg at hle
      apply hmem;intro j
      refine Fin.lastCases ?_ ?_ j
      · have hj:=hz (Fin.last m);dsimp [Z1,Ze] at hj ⊢
        simp only [if_pos rfl,pSB,pSA,sEM,Zh (cSn k).symm,mZ,sub_zero] at hj ⊢
        exact hj
      · intro l
        have hj:=hz (Fin.castSucc l);dsimp [Z1,Ze] at hj ⊢;simp only [cSn,if_false,pSB,pSA,sEM] at hj ⊢
        by_cases hlk:l=k
        · subst hlk;simp only [Zl,mul_one]
          exact abs_lt.mp (by linarith [aN h])
        · have hne:Fin.castSucc l ≠ Fin.castSucc k:=fun e=>hlk (Fin.castSucc_inj.mp e)
          simp only [Zh hne,mZ,sub_zero];exact hj
     have h0:IsOpen ({w:P1 m | r₁ < |w (Fin.castSucc k) - h|}) :=
      isOpen_Ioi.preimage (continuous_abs.comp ((ePr (Fin.castSucc k)).continuous.sub cC))
     have hev_sh:(fun w => ψ (w - h•Zc (Fin.castSucc k))) =ᶠ[𝓝 z] fun _=>(0:ℝ):=by
      filter_upwards [h0.mem_nhds h3] with w hw
      apply hψ_supp;refine Or.inl ⟨k,?_⟩
      simpa [pSB,pSA] using lL (Set.mem_Ioi.mp hw)
     have h7 : ψ =ᶠ[𝓝 (z - h•Zc (Fin.castSucc k))] fun _=>(0:ℝ):=by
      have h8:IsOpen ({w:P1 m | r₁ < |w (Fin.castSucc k)|}) :=
       isOpen_Ioi.preimage (continuous_abs.comp (ePr (Fin.castSucc k)).continuous)
      have hc:r₁ < |(z - h•Zc (Fin.castSucc k)) (Fin.castSucc k)| := by
       simpa [pSB,pSA] using h3
      filter_upwards [h8.mem_nhds hc] with w hw
      exact hψ_supp w (Or.inl ⟨k,lL (Set.mem_Ioi.mp hw)⟩)
     have h6:DAt ℝ ψ (z - h•Zc (Fin.castSucc k)) :=
      differentiableAt_const (0:ℝ) |>.congr_of_eventuallyEq h7
     exact Vi k h i hb h6
lemma Xo {m:ℕ} :
 ∀ {q:ℕ} (ks:Fin q->Fin m) (hs:Fin q->ℝ) {r₁ R₀ : ℝ} (hr₁ : 0 < r₁) (hsum:r₁ + ∑ ℓ : Fin q,|hs ℓ| < R₀)
  {ψ : P1 m->ℝ} (hψ_C1:CDO ℝ 1 ψ (closure (Z1 R₀)))
  (hψ_supp:∀ z:P1 m,((∃ j:Fin m,r₁ ≤ |z (Fin.castSucc j)|)∨z (Fin.last m) ≤ -r₁) -> ψ z=0),
  CDO ℝ 1 (Zx ks hs ψ) (closure (Z1 R₀)) ∧
  (∀ z:P1 m,((∃ j:Fin m,r₁ + ∑ ℓ : Fin q,|hs ℓ| ≤ |z (Fin.castSucc j)|)∨z (Fin.last m) ≤ -r₁) → Zx ks hs ψ z=0) ∧
  (∀ (i:F1 m),∀ z∈Z1 R₀,Z0 i (Zx ks hs ψ) z=Zx ks hs (Z0 i ψ) z)
 | 0,_,_,r₁,R₀,_,_,ψ,hψ_C1,hψ_supp=>by
  refine ⟨hψ_C1,fun z hz => ?_,fun _ _ _=>rfl⟩
  simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero] at hz
  exact hψ_supp z hz
 | q+1,ks,hs,r₁,R₀,hr₁,hsum,ψ,hψ_C1,hψ_supp=>by
  rw [fUS] at hsum
  have hnn:0 ≤ ∑ j:Fin q,|hs j.succ| := fSN fun _ _=>aN _
  obtain ⟨h1_C1,h1_supp,h1_pd⟩:=Vs (ks 0) (hs 0) hr₁ (by linarith) hψ_C1 hψ_supp
  have hr2_pos:0 < r₁ + |hs 0| := by linarith [aN (hs 0)]
  have h1:∀ z:P1 m,((∃ j:Fin m,r₁ + |hs 0| ≤ |z (Fin.castSucc j)|)∨z (Fin.last m) ≤ -(r₁ + |hs 0|)) → Zw (ks 0) (hs 0) ψ z=0:=by
   intro z hz;apply h1_supp z
   rcases hz with h | hm
   · exact Or.inl h
   · exact Or.inr (by linarith [aN (hs 0)])
  obtain ⟨hf,h7,hh⟩:=Xo (fun j=>ks j.succ) (fun j=>hs j.succ) hr2_pos (by linarith) h1_C1 h1
  refine ⟨hf,?_,?_⟩
  · intro z hz
    rw [fUS] at hz
    have h8:z (Fin.last m) ≤ -r₁ -> Zx (fun j=>ks j.succ) (fun j=>hs j.succ) (Zw (ks 0) (hs 0) ψ) z=0:=by
     have h2:∀ {p:ℕ} (k' : Fin p->Fin m) (h' : Fin p->ℝ) (g:P1 m->ℝ),(∀ w,w (Fin.last m) ≤ -r₁ -> g w=0)->∀ w,w (Fin.last m) ≤ -r₁ → Zx k' h' g w=0:=by
      intro p;induction p with
      | zero=>intro _ _ g hg w hw;exact hg w hw
      | succ p ih =>
       intro k' h' g hg w hw
       apply ih (fun j=>k' j.succ) (fun j=>h' j.succ) (Zw (k' 0) (h' 0) g) ?_ w hw
       intro u hu;dsimp [Zw]
       have hu1:(u - h' 0•Zc (Fin.castSucc (k' 0))) (Fin.last m)=u (Fin.last m):=by
        simp [(cSn (k' 0)).symm]
       rw [hg _ (by rwa [hu1]),hg _ hu,sub_self,zero_div]
     exact h2 _ _ _ (fun w hw=>h1_supp w (Or.inr hw)) z
    rcases hz with ⟨j,hj⟩ | hm
    · exact h7 z (Or.inl ⟨j,by linarith⟩)
    · exact h8 hm
  · intro i z hz
    simp only [Zx]
    rw [hh i z hz]
    have h5:∀ {p:ℕ} (k' : Fin p->Fin m) (h' : Fin p->ℝ) (g₁ g₂ : P1 m->ℝ) (r_s:ℝ),0 < r_s->r_s+∑ ℓ : Fin p,|h' ℓ| < R₀ → (∀ w∈Z1 R₀,g₁ w=g₂ w) → (∀ w,(∃ j:Fin m,r_s ≤ |w (Fin.castSucc j)|)->g₁ w=0∧g₂ w=0) →
     ∀ w∈Z1 R₀,Zx k' h' g₁ w=Zx k' h' g₂ w:=by
     intro p;induction p with
     | zero=>intro _ _ g₁ g₂ _ _ _ heq _ w hw;exact heq w hw
     | succ p ih =>
      intro k' h' g₁ g₂ r_s hr_s hsm heq hsupp w hw;rw [fUS] at hsm
      have hnn' : 0 ≤ ∑ j:Fin p,|h' j.succ| := fSN fun _ _=>aN _
      apply ih (fun j=>k' j.succ) (fun j=>h' j.succ) (Zw (k' 0) (h' 0) g₁) (Zw (k' 0) (h' 0) g₂) (r_s+|h' 0|) (by linarith [aN (h' 0)]) (by linarith) ?_ ?_ w hw
      · intro u hu
        dsimp [Zw];rw [heq u hu]
        by_cases hum:u - h' 0•Zc (Fin.castSucc (k' 0))∈Z1 R₀
        · rw [heq _ hum]
        · have hi:r_s ≤ |(u - h' 0•Zc (Fin.castSucc (k' 0))) (Fin.castSucc (k' 0))| := by
           by_contra hlt;push_neg at hlt
           apply hum;intro j
           refine Fin.lastCases ?_ ?_ j
           · have hj:=hu (Fin.last m);dsimp [Z1,Ze] at hj ⊢
             simp only [if_pos rfl,pSB,pSA,sEM,Zh (cSn (k' 0)).symm,mZ,sub_zero] at hj ⊢;exact hj
           · intro l
             have hj:=hu (Fin.castSucc l);dsimp [Z1,Ze] at hj ⊢;simp only [cSn,if_false,pSB,pSA,sEM] at hj ⊢
             by_cases hlk:l=k' 0
             · subst hlk
               simp only [pSB,pSA,sEM,Zl,mul_one] at hlt ⊢
               exact abs_lt.mp (by linarith [aN (h' 0)])
             · have hne:Fin.castSucc l ≠ Fin.castSucc (k' 0):=fun e=>hlk (Fin.castSucc_inj.mp e)
               simp only [Zh hne,mZ,sub_zero];exact hj
          have hz0:=hsupp _ ⟨k' 0,hi⟩;rw [hz0.1,hz0.2]
      · intro u ⟨j,hj⟩
        have hz1:=hsupp u ⟨j,by linarith [aN (h' 0)]⟩
        have hz2:g₁ (u - h' 0•Zc (Fin.castSucc (k' 0)))=0∧g₂ (u - h' 0•Zc (Fin.castSucc (k' 0)))=0:=by
         apply hsupp;refine ⟨j,?_⟩
         by_cases hjk:j=k' 0
         · subst hjk
           simp only [pSB,pSA,sEM,Zl,mul_one]
           linarith [abs_sub_abs_le_abs_sub (u (Fin.castSucc (k' 0))) (h' 0)]
         · have hne:Fin.castSucc j ≠ Fin.castSucc (k' 0):=fun e=>hjk (Fin.castSucc_inj.mp e)
           simp only [pSB,pSA,sEM,Zh hne,mZ,sub_zero]
           linarith [aN (h' 0)]
        simp [Zw,hz1.1,hz1.2,hz2.1,hz2.2]
    have h6:∀ w,(∃ j:Fin m,r₁ + |hs 0| < |w (Fin.castSucc j)|) → Z0 i (Zw (ks 0) (hs 0) ψ) w=0∧Zw (ks 0) (hs 0) (Z0 i ψ) w=0:=by
     intro w ⟨j,hj⟩
     have h9:IsOpen ({u:P1 m | r₁ + |hs 0| < |u (Fin.castSucc j)|}) :=
      isOpen_Ioi.preimage (continuous_abs.comp (ePr (Fin.castSucc j)).continuous)
     have hk:Zw (ks 0) (hs 0) ψ =ᶠ[𝓝 w] fun _=>(0:ℝ):=by
      filter_upwards [h9.mem_nhds hj] with u hu
      exact h1_supp u (Or.inl ⟨j,lL (Set.mem_Ioi.mp hu)⟩)
     have hl:Z0 i (Zw (ks 0) (hs 0) ψ) w=0:=by
      rw [Zr i hk];simp [Z0]
     have h3:IsOpen ({u:P1 m | r₁ < |u (Fin.castSucc j)|}) :=
      isOpen_Ioi.preimage (continuous_abs.comp (ePr (Fin.castSucc j)).continuous)
     have hb : ψ =ᶠ[𝓝 w] fun _=>(0:ℝ):=by
      filter_upwards [h3.mem_nhds (by linarith [aN (hs 0)]:r₁ < |w (Fin.castSucc j)|)] with u hu
      exact hψ_supp u (Or.inl ⟨j,lL (Set.mem_Ioi.mp hu)⟩)
     have hc:Z0 i ψ w=0:=by rw [Zr i hb];simp [Z0]
     have ha:r₁ < |(w - hs 0•Zc (Fin.castSucc (ks 0))) (Fin.castSucc j)| := by
      by_cases hjk:j=ks 0
      · subst hjk
        simp only [pSB,pSA,sEM,Zl,mul_one]
        linarith [abs_sub_abs_le_abs_sub (w (Fin.castSucc (ks 0))) (hs 0)]
      · have hne:Fin.castSucc j ≠ Fin.castSucc (ks 0):=fun e=>hjk (Fin.castSucc_inj.mp e)
        simp only [pSB,pSA,sEM,Zh hne,mZ,sub_zero]
        linarith [aN (hs 0)]
     have hd : ψ =ᶠ[𝓝 (w - hs 0•Zc (Fin.castSucc (ks 0)))] fun _=>(0:ℝ):=by
      filter_upwards [h3.mem_nhds ha] with u hu
      exact hψ_supp u (Or.inl ⟨j,lL (Set.mem_Ioi.mp hu)⟩)
     have he:Z0 i ψ (w - hs 0•Zc (Fin.castSucc (ks 0)))=0:=by
      rw [Zr i hd];simp [Z0]
     exact ⟨hl,by simp [Zw,hc,he]⟩
    let h0:ℝ:=(r₁ + |hs 0| + (R₀ - ∑ j:Fin q,|hs j.succ|)) / 2
    have hrmid_gt:r₁ + |hs 0| < h0:=by dsimp [h0];linarith
    have h4:h0+∑ j:Fin q,|hs j.succ| < R₀ := by dsimp [h0];linarith
    exact h5 (fun j=>ks j.succ) (fun j=>hs j.succ) _ _ h0 (by linarith) h4 (h1_pd i) (fun w ⟨j,hj⟩=>h6 w ⟨j,by linarith⟩) z hz
def Zq {m:ℕ} (R_t R_n:ℝ):Set (P1 m) :=
 Ze (fun i=>if i=Fin.last m then -R_n else -R_t) (fun i=>if i=Fin.last m then 0 else R_t)
lemma Wo {m:ℕ} (R:ℝ):Zq (m:=m) R R=Z1 R:=by
 ext z;simp only [Zq,Z1,Ze,Set.mem_setOf_eq]
 refine forall_congr' fun i => ?_
 by_cases hi:i=Fin.last m <;> simp [hi]
lemma Wz {m:ℕ} {R_t1 R_t2 R_n h:ℝ} (hRt:0 < R_t1) (hRn:0 < R_n)
 (k:Fin m) (hsum:R_t1+|h| ≤ R_t2) {z:P1 m}
 (hz:z∈closure (Zq R_t1 R_n)) :
 z+h•Zc (Fin.castSucc k)∈closure (Zq R_t2 R_n):=by
 have h0:∀ i:F1 m,(if i=Fin.last m then -R_n else -R_t1) < (if i=Fin.last m then 0 else R_t1):=by intro i;split_ifs <;> linarith
 have h1:∀ i:F1 m,(if i=Fin.last m then -R_n else -R_t2) < (if i=Fin.last m then 0 else R_t2):=by intro i;split_ifs <;> linarith [aN h]
 unfold Zq at hz ⊢;rw [Zb h0] at hz;rw [Zb h1]
 intro i;refine Fin.lastCases ?_ ?_ i
 · have hi:=hz (Fin.last m)
   simp only [if_pos rfl,pAA,pSA,sEM,Zh (cSn k).symm,mZ,add_zero] at hi ⊢;exact hi
 · intro j
   have hi:=hz (Fin.castSucc j);simp only [cSn,if_false,pAA,pSA,sEM] at hi ⊢
   by_cases hjk:j=k
   · subst hjk;simp only [Zl,mul_one]
     exact ⟨by linarith [hi.1,nAL h],by linarith [hi.2,lAS h]⟩
   · have hne:Fin.castSucc j ≠ Fin.castSucc k:=fun e=>hjk (Fin.castSucc_inj.mp e)
     simp only [Zh hne,mZ,add_zero]
     exact ⟨by linarith [hi.1,aN h],by linarith [hi.2,aN h]⟩
lemma Yo {m:ℕ} :
 ∀ {q:ℕ} (ks:Fin q->Fin m) (hs:Fin q->ℝ) {R_t1 R_t2 R_n:ℝ}
  {F:P1 m->ℝ},0 < R_t1->0 < R_n->R_t1+∑ ℓ : Fin q,|hs ℓ| ≤ R_t2 →
  COn F (closure (Zq R_t2 R_n)) →
  COn (Z8 ks hs F) (closure (Zq R_t1 R_n))
 | 0,_,_,R_t1,R_t2,R_n,F,hRt,hRn,hle,hF=>by
  simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero] at hle
  refine hF.mono fun z hz => ?_
  have hab1:∀ i:F1 m,(if i=Fin.last m then -R_n else -R_t1) < (if i=Fin.last m then 0 else R_t1):=by intro i;split_ifs <;> linarith
  have h0:∀ i:F1 m,(if i=Fin.last m then -R_n else -R_t2) < (if i=Fin.last m then 0 else R_t2):=by intro i;split_ifs <;> linarith
  unfold Zq at hz ⊢;rw [Zb hab1] at hz;rw [Zb h0];intro i;have hi:=hz i;split_ifs at hi ⊢ <;> constructor <;> linarith [hi.1,hi.2]
 | q+1,ks,hs,R_t1,R_t2,R_n,F,hRt,hRn,hle,hF=>by
  rw [fUS] at hle
  have hr1:=Yo (fun j=>ks j.succ) (fun j=>hs j.succ) (R_t1:=R_t1+|hs 0|) (R_t2:=R_t2) (R_n:=R_n) (by linarith [aN (hs 0)]) hRn (by linarith) hF
  have h1:COn (fun z=>Z8 (fun j=>ks j.succ) (fun j=>hs j.succ) F (z+hs 0•Zc (Fin.castSucc (ks 0)))) (closure (Zq R_t1 R_n)) :=
   hr1.comp (continuous_id.add cC).continuousOn fun z hz =>
    Wz hRt hRn (ks 0) le_rfl hz
  have h2:COn (Z8 (fun j=>ks j.succ) (fun j=>hs j.succ) F) (closure (Zq R_t1 R_n)) :=
   hr1.mono fun z hz=>by
    have hab1:∀ i:F1 m,(if i=Fin.last m then -R_n else -R_t1) < (if i=Fin.last m then 0 else R_t1):=by intro i;split_ifs <;> linarith
    have h0:∀ i:F1 m,(if i=Fin.last m then -R_n else -(R_t1+|hs 0|)) < (if i=Fin.last m then 0 else R_t1+|hs 0|):=by
     intro i;split_ifs <;> linarith [aN (hs 0)]
    unfold Zq at hz ⊢;rw [Zb hab1] at hz;rw [Zb h0];intro i;have hi:=hz i;split_ifs at hi ⊢ <;> constructor <;> linarith [hi.1,hi.2,aN (hs 0)]
  exact (h1.sub h2).div_const (hs 0)
lemma Ww {m:ℕ} (k:Fin m) (h:ℝ) {r₁ R_t R_n:ℝ} (hr₁ : 0 < r₁) (hRn:0 < R_n) (hsum:r₁ + |h| < R_t)
 {f g:P1 m->ℝ}
 (hf:COn f (closure (Zq R_t R_n)))
 (hg:COn g (closure (Zq R_t R_n)))
 (hg_supp:∀ z:P1 m,(∃ j:Fin m,r₁ ≤ |z (Fin.castSucc j)|)->g z=0) :
 ∫ z in Zq R_t R_n,f z*Zw k h g z=∫ z in Zq R_t R_n,Yg k h f z*g z:=by
 have h9:∀ i:F1 m,(if i=Fin.last m then -R_n else -R_t) < (if i=Fin.last m then 0 else R_t):=by
  intro i;split_ifs <;> linarith [aN h]
 have hK:=Zj h9;let v:P1 m:=h•Zc (Fin.castSucc k)
 have h4:∫ z in Zq R_t R_n,f z*g (z - v)=∫ z in Zq R_t R_n,f (z+v)*g z:=by
  let F1:P1 m->ℝ:=(Zq R_t R_n).indicator (fun z=>f z*g (z - v))
  let F2:P1 m->ℝ:=(Zq R_t R_n).indicator (fun z=>f (z+v)*g z)
  have hc:∀ z:P1 m,F1 (z+v)=F2 z:=by
   intro z;dsimp [F1,F2]
   by_cases hz:z∈Zq R_t R_n
   · by_cases hzv:z+v∈Zq R_t R_n
     · simp [Set.indicator_of_mem hz,Set.indicator_of_mem hzv]
     · rw [Set.indicator_of_notMem hzv,Set.indicator_of_mem hz]
       have h2:r₁ ≤ |z (Fin.castSucc k)| := by
        by_contra hlt;push_neg at hlt;apply hzv;intro i
        refine Fin.lastCases ?_ ?_ i
        · have hi:=hz (Fin.last m);dsimp [Zq,Ze] at hi ⊢
          simp only [v,if_pos rfl,pAA,pSA,sEM,Zh (cSn k).symm,mZ,add_zero] at hi ⊢;exact hi
        · intro j
          have hi:=hz (Fin.castSucc j);dsimp [Zq,Ze] at hi ⊢;simp only [v,cSn,if_false,pAA,pSA,sEM] at hi ⊢
          by_cases hjk:j=k
          · subst hjk;simp only [Zl,mul_one]
            have h1:|z (Fin.castSucc j)+h| ≤ |z (Fin.castSucc j)| + |h| := aAL _ _
            exact abs_lt.mp (by linarith)
          · have hne:Fin.castSucc j ≠ Fin.castSucc k:=fun e=>hjk (Fin.castSucc_inj.mp e)
            simp only [Zh hne,mZ,add_zero];exact hi
       rw [hg_supp z ⟨k,h2⟩,mZ]
   · rw [Set.indicator_of_notMem hz]
     by_cases hzv:z+v∈Zq R_t R_n
     · rw [Set.indicator_of_mem hzv,add_sub_cancel_right]
       have h2:r₁ ≤ |z (Fin.castSucc k)| := by
        by_contra hlt;push_neg at hlt;apply hz;intro i
        refine Fin.lastCases ?_ ?_ i
        · have hi:=hzv (Fin.last m);dsimp [Zq,Ze] at hi ⊢
          simp only [v,if_pos rfl,pAA,pSA,sEM,Zh (cSn k).symm,mZ,add_zero] at hi ⊢;exact hi
        · intro j
          have hi:=hzv (Fin.castSucc j);dsimp [Zq,Ze] at hi ⊢;simp only [v,cSn,if_false,pAA,pSA,sEM] at hi ⊢
          by_cases hjk:j=k
          · subst hjk
            exact abs_lt.mp (by linarith [aN h])
          · have hne:Fin.castSucc j ≠ Fin.castSucc k:=fun e=>hjk (Fin.castSucc_inj.mp e)
            simp only [Zh hne,mZ,add_zero] at hi;exact hi
       rw [hg_supp z ⟨k,h2⟩,mZ]
     · rw [Set.indicator_of_notMem hzv]
  have hm:MeasurableSet (Zq (m:=m) R_t R_n):=Z4 _ _;rw [← MeasureTheory.integral_indicator hm,← MeasureTheory.integral_indicator hm];change ∫ z,F1 z=∫ z,F2 z;rw [← MeasureTheory.integral_add_right_eq_self F1 v];exact integral_congr_ae (ae_of_all _ hc)
 have h5:IOn (fun z=>f z*g z) (Zq R_t R_n) :=
  ((hf.mul hg).integrableOn_compact hK).mono_set sC
 have ha:IOn (fun z=>f z*g (z - v)) (Zq R_t R_n):=by
  have h6:COn (fun z=>g (z - v)) (closure (Zq R_t R_n)):=by
   intro z hz
   by_cases h2:r₁ < |z (Fin.castSucc k) - h|
   · have h0:IsOpen ({w:P1 m | r₁ < |w (Fin.castSucc k) - h|}) :=
      isOpen_Ioi.preimage (continuous_abs.comp ((ePr (Fin.castSucc k)).continuous.sub cC))
     have hev:(fun w=>g (w - v)) =ᶠ[𝓝 z] fun _=>(0:ℝ):=by
      filter_upwards [h0.mem_nhds h2] with w hw
      exact hg_supp _ ⟨k,by simpa [v,pSB,pSA] using lL (Set.mem_Ioi.mp hw)⟩
     exact (continuousAt_const.congr hev.symm).continuousWithinAt
   · push_neg at h2
     have h0:IsOpen ({w:P1 m | |w (Fin.castSucc k) - h| < R_t}) :=
      isOpen_Iio.preimage (continuous_abs.comp ((ePr (Fin.castSucc k)).continuous.sub cC))
     have hlt:|z (Fin.castSucc k) - h| < R_t:=by linarith [aN h]
     let S:=closure (Zq R_t R_n) ∩ {w | |w (Fin.castSucc k) - h| < R_t}
     have h3:MapsTo (fun w=>w - v) S (closure (Zq R_t R_n)):=by
      intro w ⟨hw_cl,hw_lt⟩;unfold Zq at hw_cl ⊢;rw [Zb h9] at hw_cl ⊢;intro i
      refine Fin.lastCases ?_ ?_ i
      · have hi:=hw_cl (Fin.last m)
        simp only [v,if_pos rfl,pSB,pSA,sEM,Zh (cSn k).symm,mZ,sub_zero] at hi ⊢;exact hi
      · intro j
        have hi:=hw_cl (Fin.castSucc j);simp only [v,cSn,if_false,pSB,pSA,sEM] at hi ⊢
        by_cases hjk:j=k
        · subst hjk;simp only [Zl,mul_one];exact ioS (abs_lt.mp hw_lt)
        · have hne:Fin.castSucc j ≠ Fin.castSucc k:=fun e=>hjk (Fin.castSucc_inj.mp e)
          simp only [Zh hne,mZ,sub_zero];exact hi
     exact ((hg _ (h3 ⟨hz,hlt⟩)).comp (f:=fun w=>w - v) (continuous_id.sub cC).continuousWithinAt h3).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (h0.mem_nhds hlt)))
  exact ((hf.mul h6).integrableOn_compact hK).mono_set sC
 have h7:IOn (fun z=>f (z+v)*g z) (Zq R_t R_n):=by
  have h8:COn (fun z=>f (z+v)*g z) (closure (Zq R_t R_n)):=by
   intro z hz
   by_cases h2:r₁ < |z (Fin.castSucc k)|
   · have h0:IsOpen ({w:P1 m | r₁ < |w (Fin.castSucc k)|}) :=
      isOpen_Ioi.preimage (continuous_abs.comp (ePr (Fin.castSucc k)).continuous)
     have hev:(fun w=>f (w+v)*g w) =ᶠ[𝓝 z] fun _=>(0:ℝ):=by
      filter_upwards [h0.mem_nhds h2] with w hw
      rw [hg_supp w ⟨k,lL (Set.mem_Ioi.mp hw)⟩,mZ]
     exact (continuousAt_const.congr hev.symm).continuousWithinAt
   · push_neg at h2
     have h0:IsOpen ({w:P1 m | |w (Fin.castSucc k)+h| < R_t}) :=
      isOpen_Iio.preimage (continuous_abs.comp ((ePr (Fin.castSucc k)).continuous.add cC))
     have hlt:|z (Fin.castSucc k)+h| < R_t:=lt_of_le_of_lt (aAL _ _) (by linarith)
     let S:=closure (Zq R_t R_n) ∩ {w | |w (Fin.castSucc k)+h| < R_t}
     have h3:MapsTo (fun w=>w+v) S (closure (Zq R_t R_n)):=by
      intro w ⟨hw_cl,hw_lt⟩;unfold Zq at hw_cl ⊢;rw [Zb h9] at hw_cl ⊢;intro i
      refine Fin.lastCases ?_ ?_ i
      · have hi:=hw_cl (Fin.last m)
        simp only [v,if_pos rfl,pAA,pSA,sEM,Zh (cSn k).symm,mZ,add_zero] at hi ⊢;exact hi
      · intro j
        have hi:=hw_cl (Fin.castSucc j);simp only [v,cSn,if_false,pAA,pSA,sEM] at hi ⊢
        by_cases hjk:j=k
        · subst hjk;simp only [Zl,mul_one];exact ioS (abs_lt.mp hw_lt)
        · have hne:Fin.castSucc j ≠ Fin.castSucc k:=fun e=>hjk (Fin.castSucc_inj.mp e)
          simp only [Zh hne,mZ,add_zero];exact hi
     have hcS:=((hf _ (h3 ⟨hz,hlt⟩)).comp (f:=fun w=>w+v) (continuous_id.add cC).continuousWithinAt h3).mul ((hg z hz).mono Set.inter_subset_left)
     exact hcS.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (h0.mem_nhds hlt)))
  exact (h8.integrableOn_compact hK).mono_set sC
 have hd:∫ z in Zq R_t R_n,f z*Zw k h g z=((∫ z in Zq R_t R_n,f z*g (z - v)) - ∫ z in Zq R_t R_n,f z*g z) / h:=by
  have hb:(fun z=>f z*Zw k h g z)=fun z=>(f z*g (z - v) - f z*g z) / h:=by
   ext z;dsimp [Zw,v];ring
  rw [hb,MeasureTheory.integral_div,MeasureTheory.integral_sub ha h5]
 have he:∫ z in Zq R_t R_n,Yg k h f z*g z=((∫ z in Zq R_t R_n,f (z+v)*g z) - ∫ z in Zq R_t R_n,f z*g z) / h:=by
  have hb:(fun z=>Yg k h f z*g z)=fun z=>(f (z+v)*g z - f z*g z) / h:=by
   ext z;dsimp [Yg,v];ring
  rw [hb,MeasureTheory.integral_div,MeasureTheory.integral_sub h7 h5]
 rw [hd,he,h4]
lemma X8 {m:ℕ} :
 ∀ {q:ℕ} (ks:Fin q->Fin m) (hs:Fin q->ℝ) {r₁ R_t R_n:ℝ} (hr₁ : 0 < r₁) (hRn:0 < R_n) (hsum:r₁ + ∑ ℓ : Fin q,|hs ℓ| < R_t)
  {f g:P1 m->ℝ}
  (hf:COn f (closure (Zq R_t R_n)))
  (hg:COn g (closure (Zq R_t R_n)))
  (hg_supp:∀ z:P1 m,(∃ j:Fin m,r₁ ≤ |z (Fin.castSucc j)|)->g z=0),
  ∫ z in Zq R_t R_n,f z*Zx ks hs g z=∫ z in Zq R_t R_n,Z8 ks hs f z*g z
 | 0,_,_,_,_,_,_,_,_,_,_,_,_,_=>rfl
 | q+1,ks,hs,r₁,R_t,R_n,hr₁,hRn,hsum,f,g,hf,hg,hg_supp=>by
  rw [fUS] at hsum
  have hnn:0 ≤ ∑ j:Fin q,|hs j.succ| := fSN fun _ _=>aN _
  have hab_R:∀ i:F1 m,(if i=Fin.last m then -R_n else -R_t) < (if i=Fin.last m then 0 else R_t):=by intro i;split_ifs <;> linarith [aN (hs 0)]
  have h7:COn (Zw (ks 0) (hs 0) g) (closure (Zq R_t R_n)):=by
   let v:=hs 0•Zc (Fin.castSucc (ks 0))
   have hsh:COn (fun z=>g (z - v)) (closure (Zq R_t R_n)):=by
    intro z hz
    by_cases hbig:r₁ < |z (Fin.castSucc (ks 0)) - hs 0|
    · have h8:IsOpen ({w:P1 m | r₁ < |w (Fin.castSucc (ks 0)) - hs 0|}) :=
       isOpen_Ioi.preimage (continuous_abs.comp ((ePr (Fin.castSucc (ks 0))).continuous.sub cC))
      have hev:(fun w=>g (w - v)) =ᶠ[𝓝 z] fun _=>(0:ℝ):=by
       filter_upwards [h8.mem_nhds hbig] with w hw
       exact hg_supp _ ⟨ks 0,by simpa [v,pSB,pSA] using lL (Set.mem_Ioi.mp hw)⟩
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
    · push_neg at hbig
      have h8:IsOpen ({w:P1 m | |w (Fin.castSucc (ks 0)) - hs 0| < R_t}) :=
       isOpen_Iio.preimage (continuous_abs.comp ((ePr (Fin.castSucc (ks 0))).continuous.sub cC))
      have hlt:|z (Fin.castSucc (ks 0)) - hs 0| < R_t:=by linarith [aN (hs 0)]
      let S:=closure (Zq R_t R_n) ∩ {w | |w (Fin.castSucc (ks 0)) - hs 0| < R_t}
      have hc:MapsTo (fun w=>w - v) S (closure (Zq R_t R_n)):=by
       intro w ⟨hw_cl,hw_lt⟩;unfold Zq at hw_cl ⊢;rw [Zb hab_R] at hw_cl ⊢;intro i
       refine Fin.lastCases ?_ ?_ i
       · have hi:=hw_cl (Fin.last m)
         simp only [v,if_pos rfl,pSB,pSA,sEM,Zh (cSn (ks 0)).symm,mZ,sub_zero] at hi ⊢;exact hi
       · intro j
         have hi:=hw_cl (Fin.castSucc j);simp only [v,cSn,if_false,pSB,pSA,sEM] at hi ⊢
         by_cases hjk:j=ks 0
         · subst hjk;simp only [Zl,mul_one];exact ioS (abs_lt.mp hw_lt)
         · have hne:Fin.castSucc j ≠ Fin.castSucc (ks 0):=fun e=>hjk (Fin.castSucc_inj.mp e)
           simp only [Zh hne,mZ,sub_zero];exact hi
      exact ((hg _ (hc ⟨hz,hlt⟩)).comp (f:=fun w=>w - v) (continuous_id.sub cC).continuousWithinAt hc).mono_of_mem_nhdsWithin
       (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (h8.mem_nhds hlt)))
   exact (hsh.sub hg).div_const (hs 0)
  have h5:∀ z:P1 m,(∃ j:Fin m,r₁ + |hs 0| ≤ |z (Fin.castSucc j)|)->Zw (ks 0) (hs 0) g z=0:=by
   intro z ⟨j,hj⟩;dsimp [Zw]
   have h1:g z=0:=hg_supp z ⟨j,by linarith [aN (hs 0)]⟩
   have h2:g (z - hs 0•Zc (Fin.castSucc (ks 0)))=0:=by
    apply hg_supp;refine ⟨j,?_⟩
    by_cases hjk:j=ks 0
    · subst hjk
      simp only [pSB,pSA,sEM,Zl,mul_one]
      linarith [abs_sub_abs_le_abs_sub (z (Fin.castSucc (ks 0))) (hs 0)]
    · have hne:Fin.castSucc j ≠ Fin.castSucc (ks 0):=fun e=>hjk (Fin.castSucc_inj.mp e)
      simp only [pSB,pSA,sEM,Zh hne,mZ,sub_zero]
      linarith [aN (hs 0)]
   rw [h1,h2,sub_self,zero_div]
  simp only [Zx,Z8]
  rw [X8 (fun j=>ks j.succ) (fun j=>hs j.succ) (r₁ := r₁ + |hs 0|) (by linarith [aN (hs 0)]) hRn (by linarith) hf h7 h5]
  let h0:ℝ:=R_t - ∑ j:Fin q,|hs j.succ|
  have h6:r₁ + |hs 0| < h0:=by dsimp [h0];linarith
  have hRmid_le:h0 ≤ R_t:=by dsimp [h0];linarith
  have hd:Zq (m:=m) h0 R_n ⊆ Zq (m:=m) R_t R_n:=fun z hz i=>by
   have hi:=hz i;dsimp [Zq,Ze] at hi ⊢
   split_ifs at hi ⊢ <;> constructor <;> linarith [hi.1,hi.2]
  have hb:closure (Zq h0 R_n) ⊆ closure (Zq R_t R_n):=cM hd
  have h4:COn (Z8 (fun j=>ks j.succ) (fun j=>hs j.succ) f) (closure (Zq h0 R_n)) :=
   Yo (fun j=>ks j.succ) (fun j=>hs j.succ) (by linarith [aN (hs 0)]) hRn (by dsimp [h0];linarith) hf
  have h3:∀ z∈Zq R_t R_n \ Zq h0 R_n,∃ j:Fin m,r₁ + |hs 0| ≤ |z (Fin.castSucc j)| := by
   intro z ⟨hzT,hznM⟩
   by_contra hall;push_neg at hall;apply hznM;intro i
   refine Fin.lastCases ?_ ?_ i
   · have hi:=hzT (Fin.last m);dsimp [Zq,Ze] at hi ⊢
     simp only [if_pos rfl] at hi ⊢;exact hi
   · intro j;dsimp [Zq,Ze];simp only [cSn,if_false]
     exact abs_lt.mp (lt_trans (hall j) h6)
  have h9:∫ z in Zq R_t R_n,Z8 (fun j=>ks j.succ) (fun j=>hs j.succ) f z*Zw (ks 0) (hs 0) g z=∫ z in Zq h0 R_n,Z8 (fun j=>ks j.succ) (fun j=>hs j.succ) f z*Zw (ks 0) (hs 0) g z:=by
   refine sAE (Z4 _ _).nullMeasurableSet hd (ae_of_all _ fun z hz => ?_)
   rw [h5 z (h3 z hz),mZ]
  have ha:∫ z in Zq R_t R_n,Yg (ks 0) (hs 0) (Z8 (fun j=>ks j.succ) (fun j=>hs j.succ) f) z*g z=∫ z in Zq h0 R_n,Yg (ks 0) (hs 0) (Z8 (fun j=>ks j.succ) (fun j=>hs j.succ) f) z*g z:=by
   refine sAE (Z4 _ _).nullMeasurableSet hd (ae_of_all _ fun z hz => ?_)
   obtain ⟨j,hj⟩:=h3 z hz
   rw [hg_supp z ⟨j,by linarith [aN (hs 0)]⟩,mZ]
  rw [h9,ha];exact Ww (ks 0) (hs 0) hr₁ hRn h6 h4 (hg.mono hb) hg_supp
lemma Wg {m:ℕ} {q:ℕ} (ks:Fin q->Fin m) (hs:Fin q->ℝ)
 {r₁ R₀ : ℝ} (hr₁ : 0 < r₁) (hsum:r₁ + ∑ ℓ : Fin q,|hs ℓ| < R₀)
 {f g:P1 m->ℝ}
 (hf:COn f (closure (Z1 R₀)))
 (hg:COn g (closure (Z1 R₀)))
 (hg_supp:∀ z:P1 m,(∃ j:Fin m,r₁ ≤ |z (Fin.castSucc j)|)->g z=0) :
 ∫ z in Z1 R₀,f z*Zx ks hs g z=∫ z in Z1 R₀,Z8 ks hs f z*g z:=by
 have hR₀ : 0 < R₀ := by linarith [fSN (s:=Finset.univ) fun (ℓ : Fin q) _=>aN (hs ℓ)]
 rw [← Wo R₀] at hf hg ⊢;exact X8 ks hs hr₁ hR₀ hsum hf hg hg_supp
lemma Wr {m:ℕ} (k:Fin m) (h:ℝ) {r₁ R_t:ℝ} (hr₁ : 0 < r₁) (hsum:r₁ + |h| < R_t)
 {f g:P1 m->ℝ}
 (hf:COn (fun z' : Pt m=>f (Z6 z' 0)) (closure (Z5 R_t)))
 (hg:COn (fun z' : Pt m=>g (Z6 z' 0)) (closure (Z5 R_t)))
 (hg_supp:∀ z' : Pt m,(∃ j:Fin m,r₁ ≤ |z' j|)->g (Z6 z' 0)=0) :
 ∫ z' in Z5 R_t,f (Z6 z' 0)*Zw k h g (Z6 z' 0)=∫ z' in Z5 R_t,Yg k h f (Z6 z' 0)*g (Z6 z' 0):=by
 have h6:∀ _i:Fin m,-R_t < R_t:=fun _=>by linarith [aN h]
 have hK:=Zj h6;let v:Pt m:=h•Zc k
 have h3:∫ z' in Z5 R_t,f (Z6 z' 0)*g (Z6 (z' - v) 0)=∫ z' in Z5 R_t,f (Z6 (z' + v) 0)*g (Z6 z' 0):=by
  let F1:Pt m->ℝ:=(Z5 R_t).indicator (fun z' => f (Z6 z' 0)*g (Z6 (z' - v) 0))
  let F2:Pt m->ℝ:=(Z5 R_t).indicator (fun z' => f (Z6 (z' + v) 0)*g (Z6 z' 0))
  have ha:∀ z' : Pt m,F1 (z' + v)=F2 z' := by
   intro z';dsimp [F1,F2]
   by_cases hz:z' ∈ Z5 R_t
   · by_cases hzv:z' + v∈Z5 R_t
     · simp [Set.indicator_of_mem hz,Set.indicator_of_mem hzv]
     · rw [Set.indicator_of_notMem hzv,Set.indicator_of_mem hz]
       have h1:r₁ ≤ |z' k| := by
        by_contra hlt;push_neg at hlt;apply hzv;intro j
        have hj:=hz j
        by_cases hjk:j=k
        · subst hjk;simp only [v,pAA,pSA,sEM,Zl,mul_one]
          exact abs_lt.mp (lt_of_le_of_lt (aAL _ _) (by linarith))
        · simp only [v,pAA,pSA,sEM,Zh hjk,mZ,add_zero]
          exact hj
       rw [hg_supp z' ⟨k,h1⟩,mZ]
   · rw [Set.indicator_of_notMem hz]
     by_cases hzv:z' + v∈Z5 R_t
     · rw [Set.indicator_of_mem hzv,add_sub_cancel_right]
       have h1:r₁ ≤ |z' k| := by
        by_contra hlt;push_neg at hlt;apply hz;intro j
        have hj:=hzv j
        by_cases hjk:j=k
        · subst hjk;exact abs_lt.mp (by linarith [aN h])
        · simp only [v,pAA,pSA,sEM,Zh hjk,mZ,add_zero] at hj
          exact hj
       rw [hg_supp z' ⟨k,h1⟩,mZ]
     · rw [Set.indicator_of_notMem hzv]
  have hm:MeasurableSet (Z5 (d:=m) R_t):=Z4 _ _;rw [← MeasureTheory.integral_indicator hm,← MeasureTheory.integral_indicator hm];change ∫ z',F1 z' = ∫ z',F2 z';rw [← MeasureTheory.integral_add_right_eq_self F1 v];exact integral_congr_ae (ae_of_all _ ha)
 have h4:IOn (fun z' => f (Z6 z' 0)*g (Z6 z' 0)) (Z5 R_t) :=
  ((hf.mul hg).integrableOn_compact hK).mono_set sC
 have h7:IOn (fun z' => f (Z6 z' 0)*g (Z6 (z' - v) 0)) (Z5 R_t):=by
  have h8:COn (fun z' => g (Z6 (z' - v) 0)) (closure (Z5 R_t)):=by
   intro z' hz'
   by_cases h1:r₁ < |z' k - h|
   · have h0:IsOpen ({w' : Pt m | r₁ < |w' k - h|}) :=
      isOpen_Ioi.preimage (continuous_abs.comp ((ePr k).continuous.sub cC))
     have hev:(fun w' => g (Z6 (w' - v) 0)) =ᶠ[𝓝 z'] fun _=>(0:ℝ):=by
      filter_upwards [h0.mem_nhds h1] with w' hw'
      exact hg_supp _ ⟨k,by simpa [v,pSB,pSA] using lL (Set.mem_Ioi.mp hw')⟩
     exact (continuousAt_const.congr hev.symm).continuousWithinAt
   · push_neg at h1
     have h0:IsOpen ({w' : Pt m | |w' k - h| < R_t}) :=
      isOpen_Iio.preimage (continuous_abs.comp ((ePr k).continuous.sub cC))
     have hlt:|z' k - h| < R_t:=by linarith [aN h]
     let S:=closure (Z5 R_t) ∩ {w' | |w' k - h| < R_t}
     have h2:MapsTo (fun w' => w' - v) S (closure (Z5 R_t)):=by
      intro w' ⟨hw_cl,hw_lt⟩;unfold Z5 at hw_cl ⊢;rw [Zb h6] at hw_cl ⊢;intro j
      by_cases hjk:j=k
      · subst hjk;simp only [v,pSB,pSA,sEM,Zl,mul_one]
        exact ioS (abs_lt.mp hw_lt)
      · simp only [v,pSB,pSA,sEM,Zh hjk,mZ,sub_zero]
        exact hw_cl j
     exact ((hg _ (h2 ⟨hz',hlt⟩)).comp (g:=fun w' => g (Z6 w' 0)) (f:=fun w' => w' - v) (continuous_id.sub cC).continuousWithinAt h2).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (h0.mem_nhds hlt)))
  exact ((hf.mul h8).integrableOn_compact hK).mono_set sC
 have h5:IOn (fun z' => f (Z6 (z' + v) 0)*g (Z6 z' 0)) (Z5 R_t):=by
  have h8:COn (fun z' => f (Z6 (z' + v) 0)*g (Z6 z' 0)) (closure (Z5 R_t)):=by
   intro z' hz'
   by_cases h1:r₁ < |z' k|
   · have h0:IsOpen ({w' : Pt m | r₁ < |w' k|}) :=
      isOpen_Ioi.preimage (continuous_abs.comp (ePr k).continuous)
     have hev:(fun w' => f (Z6 (w' + v) 0)*g (Z6 w' 0)) =ᶠ[𝓝 z'] fun _=>(0:ℝ):=by
      filter_upwards [h0.mem_nhds h1] with w' hw'
      rw [hg_supp w' ⟨k,lL (Set.mem_Ioi.mp hw')⟩,mZ]
     exact (continuousAt_const.congr hev.symm).continuousWithinAt
   · push_neg at h1
     have h0:IsOpen ({w' : Pt m | |w' k+h| < R_t}) :=
      isOpen_Iio.preimage (continuous_abs.comp ((ePr k).continuous.add cC))
     have hlt:|z' k+h| < R_t:=lt_of_le_of_lt (aAL _ _) (by linarith)
     let S:=closure (Z5 R_t) ∩ {w' | |w' k+h| < R_t}
     have h2:MapsTo (fun w' => w' + v) S (closure (Z5 R_t)):=by
      intro w' ⟨hw_cl,hw_lt⟩;unfold Z5 at hw_cl ⊢;rw [Zb h6] at hw_cl ⊢;intro j
      by_cases hjk:j=k
      · subst hjk;simp only [v,pAA,pSA,sEM,Zl,mul_one]
        exact ioS (abs_lt.mp hw_lt)
      · simp only [v,pAA,pSA,sEM,Zh hjk,mZ,add_zero]
        exact hw_cl j
     have hcS:=((hf _ (h2 ⟨hz',hlt⟩)).comp (g:=fun w' => f (Z6 w' 0)) (f:=fun w' => w' + v) (continuous_id.add cC).continuousWithinAt h2).mul ((hg z' hz').mono Set.inter_subset_left)
     exact hcS.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (h0.mem_nhds hlt)))
  exact (h8.integrableOn_compact hK).mono_set sC
 have hb:∫ z' in Z5 R_t,f (Z6 z' 0)*Zw k h g (Z6 z' 0)=((∫ z' in Z5 R_t,f (Z6 z' 0)*g (Z6 (z' - v) 0)) - ∫ z' in Z5 R_t,f (Z6 z' 0)*g (Z6 z' 0)) / h:=by
  have h9:(fun z' => f (Z6 z' 0)*Zw k h g (Z6 z' 0))=fun z' => (f (Z6 z' 0)*g (Z6 (z' - v) 0) - f (Z6 z' 0)*g (Z6 z' 0)) / h:=by
   ext z';simp only [Zw,Xz,v];ring
  rw [h9,MeasureTheory.integral_div,MeasureTheory.integral_sub h7 h4]
 have hc:∫ z' in Z5 R_t,Yg k h f (Z6 z' 0)*g (Z6 z' 0)=((∫ z' in Z5 R_t,f (Z6 (z' + v) 0)*g (Z6 z' 0)) - ∫ z' in Z5 R_t,f (Z6 z' 0)*g (Z6 z' 0)) / h:=by
  have h9:(fun z' => Yg k h f (Z6 z' 0)*g (Z6 z' 0))=fun z' => (f (Z6 (z' + v) 0)*g (Z6 z' 0) - f (Z6 z' 0)*g (Z6 z' 0)) / h:=by
   ext z';simp only [Yg,W1,v];ring
  rw [h9,MeasureTheory.integral_div,MeasureTheory.integral_sub h5 h4]
 rw [hb,hc,h3]
lemma X5 {m:ℕ} :
 ∀ {q:ℕ} (ks:Fin q->Fin m) (hs:Fin q->ℝ) {r₁ R_t:ℝ} (hr₁ : 0 < r₁) (hsum:r₁ + ∑ ℓ : Fin q,|hs ℓ| < R_t)
  {f g:P1 m->ℝ}
  (hf:COn (fun z' : Pt m=>f (Z6 z' 0)) (closure (Z5 R_t)))
  (hg:COn (fun z' : Pt m=>g (Z6 z' 0)) (closure (Z5 R_t)))
  (hg_supp:∀ z' : Pt m,(∃ j:Fin m,r₁ ≤ |z' j|)->g (Z6 z' 0)=0),
  ∫ z' in Z5 R_t,f (Z6 z' 0)*Zx ks hs g (Z6 z' 0)=∫ z' in Z5 R_t,Z8 ks hs f (Z6 z' 0)*g (Z6 z' 0)
 | 0,_,_,_,_,_,_,_,_,_,_,_=>rfl
 | q+1,ks,hs,r₁,R_t,hr₁,hsum,f,g,hf,hg,hg_supp=>by
  rw [fUS] at hsum
  have hnn:0 ≤ ∑ j:Fin q,|hs j.succ| := fSN fun _ _=>aN _
  have hab_R:∀ _i:Fin m,-R_t < R_t:=fun _=>by linarith [aN (hs 0)]
  have hg1_cont:COn (fun z' : Pt m=>Zw (ks 0) (hs 0) g (Z6 z' 0)) (closure (Z5 R_t)):=by
   let v:Pt m:=hs 0•Zc (ks 0)
   have hsh:COn (fun z' : Pt m=>g (Z6 (z' - v) 0)) (closure (Z5 R_t)):=by
    intro z' hz'
    by_cases hbig:r₁ < |z' (ks 0) - hs 0|
    · have h8:IsOpen ({w' : Pt m | r₁ < |w' (ks 0) - hs 0|}) :=
       isOpen_Ioi.preimage (continuous_abs.comp ((ePr (ks 0)).continuous.sub cC))
      have hev:(fun w' => g (Z6 (w' - v) 0)) =ᶠ[𝓝 z'] fun _=>(0:ℝ):=by
       filter_upwards [h8.mem_nhds hbig] with w' hw'
       exact hg_supp _ ⟨ks 0,by simpa [v,pSB,pSA] using lL (Set.mem_Ioi.mp hw')⟩
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
    · push_neg at hbig
      have h8:IsOpen ({w' : Pt m | |w' (ks 0) - hs 0| < R_t}) :=
       isOpen_Iio.preimage (continuous_abs.comp ((ePr (ks 0)).continuous.sub cC))
      have hlt:|z' (ks 0) - hs 0| < R_t:=by linarith [aN (hs 0)]
      let S:=closure (Z5 R_t) ∩ {w' | |w' (ks 0) - hs 0| < R_t}
      have h7:MapsTo (fun w' => w' - v) S (closure (Z5 R_t)):=by
       intro w' ⟨hw_cl,hw_lt⟩;unfold Z5 at hw_cl ⊢;rw [Zb hab_R] at hw_cl ⊢;intro j
       by_cases hjk:j=ks 0
       · subst hjk;simp only [v,pSB,pSA,sEM,Zl,mul_one]
         exact ioS (abs_lt.mp hw_lt)
       · simp only [v,pSB,pSA,sEM,Zh hjk,mZ,sub_zero]
         exact hw_cl j
      exact ((hg _ (h7 ⟨hz',hlt⟩)).comp (g:=fun w' => g (Z6 w' 0)) (f:=fun w' => w' - v) (continuous_id.sub cC).continuousWithinAt h7).mono_of_mem_nhdsWithin
       (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (h8.mem_nhds hlt)))
   have heq:(fun z' : Pt m=>Zw (ks 0) (hs 0) g (Z6 z' 0))=fun z' => (g (Z6 (z' - v) 0) - g (Z6 z' 0)) / hs 0:=by
    ext z';simp [Zw,Xz,v]
   rw [heq];exact (hsh.sub hg).div_const (hs 0)
  have h5:∀ z' : Pt m,(∃ j:Fin m,r₁ + |hs 0| ≤ |z' j|)->Zw (ks 0) (hs 0) g (Z6 z' 0)=0:=by
   intro z' ⟨j,hj⟩;simp only [Zw,Xz]
   have h1:g (Z6 z' 0)=0:=hg_supp z' ⟨j,by linarith [aN (hs 0)]⟩
   have h2:g (Z6 (z' - hs 0•Zc (ks 0)) 0)=0:=by
    apply hg_supp;refine ⟨j,?_⟩
    by_cases hjk:j=ks 0
    · subst hjk
      simp only [pSB,pSA,sEM,Zl,mul_one]
      linarith [abs_sub_abs_le_abs_sub (z' (ks 0)) (hs 0)]
    · simp only [pSB,pSA,sEM,Zh hjk,mZ,sub_zero]
      linarith [aN (hs 0)]
   rw [h1,h2,sub_self,zero_div]
  simp only [Zx,Z8]
  rw [X5 (fun j=>ks j.succ) (fun j=>hs j.succ) (r₁ := r₁ + |hs 0|) (R_t:=R_t) (by linarith [aN (hs 0)]) (by linarith) hf hg1_cont h5]
  let h0:ℝ:=R_t - ∑ j:Fin q,|hs j.succ|
  have h6:r₁ + |hs 0| < h0:=by dsimp [h0];linarith
  have hRmid_le:h0 ≤ R_t:=by dsimp [h0];linarith
  have hd:Z5 (d:=m) h0 ⊆ Z5 (d:=m) R_t:=fun z' hz' j =>
   ⟨by linarith [(hz' j).1],by linarith [(hz' j).2]⟩
  have hb:closure (Z5 h0) ⊆ closure (Z5 R_t):=cM hd
  have h4:COn (fun z' : Pt m =>
   Z8 (fun j=>ks j.succ) (fun j=>hs j.succ) f (Z6 z' 0))
   (closure (Z5 h0)):=by
   have he:∀ {p:ℕ} (k' : Fin p->Fin m) (h' : Fin p->ℝ) {r' R' : ℝ}
    {F:P1 m->ℝ},0 < r' -> r' + ∑ ℓ : Fin p,|h' ℓ| ≤ R' →
    COn (fun z' : Pt m=>F (Z6 z' 0)) (closure (Z5 R')) →
    COn (fun z' : Pt m=>Z8 k' h' F (Z6 z' 0)) (closure (Z5 r')):=by
    intro p;induction p with
    | zero =>
     intro _ _ r' R' F hr' hle hF;simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero] at hle
     exact hF.mono (cM fun z' hz' j=>⟨by linarith [(hz' j).1],by linarith [(hz' j).2]⟩)
    | succ p ih =>
     intro k' h' r' R' F hr' hle hF;rw [fUS] at hle
     have hr1:=ih (fun j=>k' j.succ) (fun j=>h' j.succ) (r' := r' + |h' 0|) (R' := R') (by linarith [aN (h' 0)]) (by linarith) hF
     have heq:(fun z' : Pt m=>Z8 k' h' F (Z6 z' 0))=fun z' => (Z8 (fun j=>k' j.succ) (fun j=>h' j.succ) F (Z6 (z' + h' 0•Zc (k' 0)) 0) - Z8 (fun j=>k' j.succ) (fun j=>h' j.succ) F (Z6 z' 0)) / h' 0:=by
      ext z';simp [Z8,Yg,W1]
     rw [heq]
     have h7:MapsTo (fun z' : Pt m=>z' + h' 0•Zc (k' 0)) (closure (Z5 r')) (closure (Z5 (r' + |h' 0|))):=by
      intro z' hz';unfold Z5 at hz' ⊢
      rw [Zb (fun _=>by linarith:∀ _:Fin m,-r' < r')] at hz'
      rw [Zb (fun _=>by linarith [aN (h' 0)]:∀ _:Fin m,-(r' + |h' 0|) < r' + |h' 0|)]
      intro j;by_cases hjk:j=k' 0
      · subst hjk;simp only [pAA,pSA,sEM,Zl,mul_one]
        exact ⟨by linarith [(hz' (k' 0)).1,nAL (h' 0)],by linarith [(hz' (k' 0)).2,lAS (h' 0)]⟩
      · simp only [pAA,pSA,sEM,Zh hjk,mZ,add_zero]
        exact ⟨by linarith [(hz' j).1,aN (h' 0)],by linarith [(hz' j).2,aN (h' 0)]⟩
     have h1:=hr1.comp (continuous_id.add cC).continuousOn h7
     have hc:Z5 (d:=m) r' ⊆ Z5 (d:=m) (r' + |h' 0|):=fun z' hz' j =>
      ⟨by linarith [(hz' j).1,aN (h' 0)],by linarith [(hz' j).2,aN (h' 0)]⟩
     have h2:=hr1.mono (cM hc);exact (h1.sub h2).div_const (h' 0)
   exact he (fun j=>ks j.succ) (fun j=>hs j.succ) (by linarith [aN (hs 0)]) (by dsimp [h0];linarith) hf
  have h3:∀ z' ∈ Z5 R_t \ Z5 h0,∃ j:Fin m,r₁ + |hs 0| ≤ |z' j| := by
   intro z' ⟨_,hznM⟩;by_contra hall;push_neg at hall;apply hznM;intro j
   exact abs_lt.mp (lt_trans (hall j) h6)
  have h9:∫ z' in Z5 R_t,Z8 (fun j=>ks j.succ) (fun j=>hs j.succ) f (Z6 z' 0)*Zw (ks 0) (hs 0) g (Z6 z' 0)=∫ z' in Z5 h0,Z8 (fun j=>ks j.succ) (fun j=>hs j.succ) f (Z6 z' 0)*Zw (ks 0) (hs 0) g (Z6 z' 0):=by
   refine sAE (Z4 _ _).nullMeasurableSet hd (ae_of_all _ fun z' hz' => by rw [h5 z' (h3 z' hz'),mZ])
  have ha:∫ z' in Z5 R_t,Yg (ks 0) (hs 0) (Z8 (fun j=>ks j.succ) (fun j=>hs j.succ) f) (Z6 z' 0)*g (Z6 z' 0)=∫ z' in Z5 h0,Yg (ks 0) (hs 0) (Z8 (fun j=>ks j.succ) (fun j=>hs j.succ) f) (Z6 z' 0)*g (Z6 z' 0):=by
   refine sAE (Z4 _ _).nullMeasurableSet hd (ae_of_all _ fun z' hz' => by
    obtain ⟨j,hj⟩:=h3 z' hz'
    rw [hg_supp z' ⟨j,by linarith [aN (hs 0)]⟩,mZ])
  rw [h9,ha];exact Wr (ks 0) (hs 0) hr₁ h6 h4 (hg.mono hb) hg_supp
lemma Yl {m:ℕ} {U:Set (P1 m)} (hU:IsOpen U) :
 ∀ {q:ℕ} (ks:Fin q->Fin m) (hs:Fin q->ℝ)
  {a:P1 m->ℝ},CDO ℝ (⊤ : ℕ∞) a U →
  (∀ ℓ : Fin q,hs ℓ ≠ 0) →
  ∀ z:P1 m,(∀ t:Fin q->ℝ,(∀ ℓ,t ℓ ∈ Set.Icc (0:ℝ) 1) → z+∑ ℓ : Fin q,(t ℓ * hs ℓ)•Zc (Fin.castSucc (ks ℓ))∈U) → ∃ θ : Fin q->ℝ,(∀ ℓ,θ ℓ ∈ Set.Icc (0:ℝ) 1)∧Z8 ks hs a z=Y8 (fun ℓ => Fin.castSucc (ks ℓ)) a
   (z+∑ ℓ : Fin q,(θ ℓ * hs ℓ)•Zc (Fin.castSucc (ks ℓ)))
 | 0,_,_,a,_,_,z,_=>⟨Fin.elim0,fun ℓ => Fin.elim0 ℓ,by simp [Z8,Y8]⟩
 | q+1,ks,hs,a,ha_sm,hhs_ne,z,hbox=>by
  let ks' : Fin q->Fin m:=fun j=>ks j.succ
  let hs' : Fin q->ℝ:=fun j=>hs j.succ
  let φ : ℝ->P1 m:=fun t=>z+(t*hs 0)•Zc (Fin.castSucc (ks 0))
  have hφ_in:∀ t∈Set.Icc (0:ℝ) 1,∀ t' : Fin q->ℝ,(∀ j,t' j∈Set.Icc (0:ℝ) 1) → φ t+∑ j:Fin q,(t' j*hs' j)•Zc (Fin.castSucc (ks' j))∈U:=by
   intro t ht t' ht'
   have h1:=hbox (Fin.cons t t') (fun ℓ => Fin.cases ht ht' ℓ)
   rw [fUS] at h1;simpa [φ,ks',hs',add_assoc] using h1
  have h3:∀ t∈Set.Icc (0:ℝ) 1,HDA (fun s=>Z8 ks' hs' a (φ s)) (hs 0*Z8 ks' hs' (Z0 (Fin.castSucc (ks 0)) a) (φ t)) t:=by
   intro t ht
   have h6:∀ {p:ℕ} (k' : Fin p->Fin m) (h' : Fin p->ℝ) (v:P1 m),(∀ S:Finset (Fin p),v+∑ j∈S,(h' j)•Zc (Fin.castSucc (k' j))∈U) → HDA (fun s=>Z8 k' h' a (v+((s - t)*hs 0)•Zc (Fin.castSucc (ks 0))))
    (hs 0*Z8 k' h' (Z0 (Fin.castSucc (ks 0)) a) v) t:=by
    intro p;induction p with
    | zero =>
     intro _ _ v hv
     have hvU:v∈U:=by simpa using hv ∅
     have hda:=(ha_sm.contDiffAt (hU.mem_nhds hvU)).differentiableAt (by simp)
     have hl:HDA (fun s:ℝ=>v+((s - t)*hs 0)•Zc (Fin.castSucc (ks 0))) (hs 0•Zc (Fin.castSucc (ks 0))) t:=by
      have h1:HDA (fun s:ℝ=>(s - t)*hs 0) (hs 0) t:=by
       simpa using ((hasDerivAt_id t).sub_const t).mul_const (hs 0)
      simpa using (h1.smul_const (Zc (Fin.castSucc (ks 0)))).const_add v
     have hg:HasFDerivAt a (fderiv ℝ a v) (v+((t - t)*hs 0)•Zc (Fin.castSucc (ks 0))):=by
      simpa using hda.hasFDerivAt
     have hc:HDA (fun s=>a (v+((s - t)*hs 0)•Zc (Fin.castSucc (ks 0)))) ((fderiv ℝ a v) (hs 0•Zc (Fin.castSucc (ks 0)))) t :=
      hg.comp_hasDerivAt t hl
     rw [map_smul,sEM] at hc;exact hc
    | succ p ih =>
     intro k' h' v hv
     have hv1:∀ S:Finset (Fin p),(v+h' 0•Zc (Fin.castSucc (k' 0)))+∑ j∈S,(h' j.succ)•Zc (Fin.castSucc (k' j.succ))∈U:=by
      intro S;let emb:Fin p ↪ Fin (p+1):=⟨Fin.succ,Fin.succ_injective p⟩;have h7:=hv (insert 0 (S.map emb))
      have h0n:(0:Fin (p+1)) ∉ S.map emb:=by simp [emb]
      rw [Finset.sum_insert h0n,Finset.sum_map] at h7;simpa [emb,add_assoc] using h7
     have hv2:∀ S:Finset (Fin p),v+∑ j∈S,(h' j.succ)•Zc (Fin.castSucc (k' j.succ))∈U:=by
      intro S;let emb:Fin p ↪ Fin (p+1):=⟨Fin.succ,Fin.succ_injective p⟩;have h7:=hv (S.map emb);rw [Finset.sum_map] at h7;exact h7
     have hd1:=ih (fun j=>k' j.succ) (fun j=>h' j.succ) (v+h' 0•Zc (Fin.castSucc (k' 0))) hv1
     have hd2:=ih (fun j=>k' j.succ) (fun j=>h' j.succ) v hv2
     have hf:HDA (fun s=>(Z8 (fun j=>k' j.succ) (fun j=>h' j.succ) a ((v+h' 0•Zc (Fin.castSucc (k' 0)))+((s - t)*hs 0)•Zc (Fin.castSucc (ks 0))) - Z8 (fun j=>k' j.succ) (fun j=>h' j.succ) a (v+((s - t)*hs 0)•Zc (Fin.castSucc (ks 0)))) / h' 0)
      ((hs 0*Z8 (fun j=>k' j.succ) (fun j=>h' j.succ) (Z0 (Fin.castSucc (ks 0)) a) (v+h' 0•Zc (Fin.castSucc (k' 0))) - hs 0*Z8 (fun j=>k' j.succ) (fun j=>h' j.succ) (Z0 (Fin.castSucc (ks 0)) a) v) / h' 0) t :=
      (hd1.sub hd2).div_const (h' 0)
     have hfn:(fun s=>(Z8 (fun j=>k' j.succ) (fun j=>h' j.succ) a ((v+h' 0•Zc (Fin.castSucc (k' 0)))+((s - t)*hs 0)•Zc (Fin.castSucc (ks 0))) - Z8 (fun j=>k' j.succ) (fun j=>h' j.succ) a (v+((s - t)*hs 0)•Zc (Fin.castSucc (ks 0)))) / h' 0) =
      fun s=>Z8 k' h' a (v+((s - t)*hs 0)•Zc (Fin.castSucc (ks 0))):=by
      ext s;simp only [Z8,Yg,add_right_comm]
     have hh:(hs 0*Z8 (fun j=>k' j.succ) (fun j=>h' j.succ) (Z0 (Fin.castSucc (ks 0)) a) (v+h' 0•Zc (Fin.castSucc (k' 0))) - hs 0*Z8 (fun j=>k' j.succ) (fun j=>h' j.succ) (Z0 (Fin.castSucc (ks 0)) a) v) / h' 0 =
      hs 0*Z8 k' h' (Z0 (Fin.castSucc (ks 0)) a) v:=by
      simp only [Z8,Yg];ring
     rw [hfn,hh] at hf;exact hf
   have h8:∀ S:Finset (Fin q),φ t+∑ j∈S,(hs' j)•Zc (Fin.castSucc (ks' j))∈U:=by
    intro S
    let t' : Fin q->ℝ:=fun j=>if j∈S then 1 else 0
    have ht' : ∀ j,t' j∈Set.Icc (0:ℝ) 1:=fun j=>by
     dsimp [t'];split_ifs <;> constructor <;> norm_num
    have h7:=hφ_in t ht t' ht'
    have h4:∑ j:Fin q,(t' j*hs' j)•Zc (Fin.castSucc (ks' j))=∑ j∈S,(hs' j)•Zc (Fin.castSucc (ks' j)):=by
     rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j=>j∈S)]
     have h1:Finset.univ.filter (fun j:Fin q=>j∈S)=S:=by ext j;simp
     have h2:∑ j∈Finset.univ.filter (fun j:Fin q=>j ∉ S),(t' j*hs' j)•Zc (Fin.castSucc (ks' j))=0 :=
      Finset.sum_eq_zero fun j hj=>by simp [t',(Finset.mem_filter.mp hj).2]
     rw [h1,h2,add_zero]
     refine fSC rfl fun j hj=>by simp [t',hj]
    rwa [h4] at h7
   have hd:=h6 ks' hs' (φ t) h8
   have hfn:(fun s=>Z8 ks' hs' a (φ t+((s - t)*hs 0)•Zc (Fin.castSucc (ks 0))))=fun s=>Z8 ks' hs' a (φ s):=by
    ext s;dsimp [φ];rw [add_assoc,← add_smul];ring_nf
   rwa [hfn] at hd
  obtain ⟨θ₀,hθ₀_mem,he⟩:=exists_hasDerivAt_eq_slope (fun s=>Z8 ks' hs' a (φ s)) (fun s=>hs 0*Z8 ks' hs' (Z0 (Fin.castSucc (ks 0)) a) (φ s)) (by norm_num:(0:ℝ) < 1) (fun s hs_Icc=>(h3 s hs_Icc).continuousAt.continuousWithinAt) (fun s hs_Ioo=>h3 s (ioS hs_Ioo))
  have hθ₀_Icc : θ₀ ∈ Set.Icc (0:ℝ) 1:=ioS hθ₀_mem
  have ha:Z8 ks hs a z=Z8 ks' hs' (Z0 (Fin.castSucc (ks 0)) a) (φ θ₀):=by
   have h0 : φ 0=z:=by simp [φ]
   have h1 : φ 1=z+hs 0•Zc (Fin.castSucc (ks 0)):=by simp [φ]
   have hne:hs 0 ≠ 0:=hhs_ne 0;simp only [sub_zero,div_one,h0,h1] at he
   simp only [Z8,Yg]
   rw [← he,mul_div_cancel_left₀ _ hne]
  have hb:CDO ℝ (⊤ : ℕ∞) (Z0 (Fin.castSucc (ks 0)) a) U :=
   Zd (Fin.castSucc (ks 0)) hU ha_sm
  obtain ⟨θ',hθ'_Icc,hih⟩:=Yl hU ks' hs' hb (fun j=>hhs_ne j.succ) (φ θ₀) (hφ_in θ₀ hθ₀_Icc)
  refine ⟨@Fin.cons q (fun _=>ℝ) θ₀ θ',fun ℓ => Fin.cases hθ₀_Icc hθ'_Icc ℓ,?_⟩
  rw [ha,hih]
  have h4:z+∑ ℓ : Fin (q+1),(@Fin.cons q (fun _=>ℝ) θ₀ θ' ℓ * hs ℓ)•Zc (Fin.castSucc (ks ℓ)) = φ θ₀ + ∑ j:Fin q,(θ' j*hs' j)•Zc (Fin.castSucc (ks' j)):=by
   rw [fUS];simp [φ,ks',hs',add_assoc]
  rw [h4];have h5 : φ θ₀ + ∑ j:Fin q,(θ' j*hs' j)•Zc (Fin.castSucc (ks' j))∈U :=
   hφ_in θ₀ hθ₀_Icc θ' hθ'_Icc
  rw [Ye hU (fun j=>Fin.castSucc (ks' j)) hb _ h5,Ye hU (fun ℓ => Fin.castSucc (ks ℓ)) ha_sm _ h5]
  have h9:∀ w∈U,Z0 (Fin.castSucc (ks 0)) a w=Z3 (Pi.single (Fin.castSucc (ks 0)) (1:ℕ)) a w:=by
   intro w hw;have:=Zt hU (Fin.castSucc (ks 0)) 0 ha_sm w hw;rwa [Ya,zero_add] at this
  have hc:Z3 (Y3 (fun j=>Fin.castSucc (ks' j))) (Z0 (Fin.castSucc (ks 0)) a) (φ θ₀ + ∑ j:Fin q,(θ' j*hs' j)•Zc (Fin.castSucc (ks' j)))=Z3 (Y3 (fun j=>Fin.castSucc (ks' j))) (Z3 (Pi.single (Fin.castSucc (ks 0)) (1:ℕ)) a)
   (φ θ₀ + ∑ j:Fin q,(θ' j*hs' j)•Zc (Fin.castSucc (ks' j))):=by
   apply Y9
   filter_upwards [hU.mem_nhds h5] with w hw
   exact h9 w hw
  rw [hc,Y5 hU _ _ ha_sm _ h5]
  congr 1
  ext i
  simp only [Y3,Pi.add_apply,Finset.card_filter,fUS,ks']
  by_cases hi:i=Fin.castSucc (ks 0)
  · subst hi;simp [add_comm]
  · simp [pSE hi,Ne.symm hi]
lemma Xw {m:ℕ} {U K:Set (P1 m)} (hU:IsOpen U) (hK:IsCompact K)
 (hKU:K ⊆ U) {a:P1 m->ℝ} (ha:AnalyticOnNhd ℝ a U) :
 ∃ C A:ℝ,1 ≤ C∧1 ≤ A ∧
  ∀ {q:ℕ} (ks:Fin q->Fin m) (hs:Fin q->ℝ),(∀ ℓ,hs ℓ ≠ 0) → ∀ z:P1 m,(∀ t:Fin q->ℝ,(∀ ℓ,t ℓ ∈ Set.Icc (0:ℝ) 1) → z+∑ ℓ : Fin q,(t ℓ * hs ℓ)•Zc (Fin.castSucc (ks ℓ))∈K) →
   |Z8 ks hs a z| ≤ C*A^q*(q.factorial:ℝ):=by
 obtain ⟨C,A,hC,hA,h0⟩:=Yy hU ha hK hKU
 refine ⟨C,A,hC,hA,fun {q} ks hs hhs z hbox => ?_⟩
 have h1:CDO ℝ (⊤ : ℕ∞) a U:=fun w hw=>(ha w hw).contDiffAt.contDiffWithinAt
 obtain ⟨θ,hθ,heq⟩:=Yl hU ks hs h1 hhs z (fun t ht=>hKU (hbox t ht))
 rw [heq];set w:=z+∑ ℓ : Fin q,(θ ℓ * hs ℓ)•Zc (Fin.castSucc (ks ℓ));have hwK:w∈K:=hbox θ hθ
 rw [Ye hU (fun ℓ => Fin.castSucc (ks ℓ)) h1 w (hKU hwK)]
 have h2:Z2 (Y3 (fun ℓ : Fin q=>Fin.castSucc (ks ℓ)))=q :=
  Xl _
 simpa [h2] using h0 w hwK (Y3 (fun ℓ : Fin q=>Fin.castSucc (ks ℓ)))
lemma Wm {m q:ℕ} {U:Set (P1 m)} (hU:IsOpen U)
 {w:P1 m->ℝ} (hw:CDO ℝ (⊤ : ℕ∞) w U)
 (ks:Fin q->Fin m) {ε : ℕ->ℝ} (hε_ne:∀ n,ε n ≠ 0) (hε_tend:Tendsto ε atTop (𝓝 0))
 {z:P1 m} (hz:z∈U) :
 Tendsto (fun n=>Z8 ks (fun _ => ε n) w z) atTop (𝓝 (Y8 (fun ℓ => Fin.castSucc (ks ℓ)) w z)):=by
 obtain ⟨δ,hδ_pos,h9⟩:=Metric.isOpen_iff.mp hU z hz
 have h7:ContinuousAt (Y8 (fun ℓ => Fin.castSucc (ks ℓ)) w) z :=
  (Yw hU (fun ℓ => Fin.castSucc (ks ℓ)) hw).continuousOn.continuousAt (hU.mem_nhds hz)
 have h4:∀ᶠ n in atTop,|ε n| < δ / ((q:ℝ)+1):=by
  have h1:=hε_tend.norm;rw [norm_zero] at h1;simpa [rNE] using h1.eventually (Iio_mem_nhds (by positivity:0 < δ / ((q:ℝ)+1)))
 have h0:∀ n,|ε n| < δ / ((q:ℝ)+1) → ∃ y:P1 m,dist y z ≤ (q:ℝ)*|ε n| ∧ Z8 ks (fun _ => ε n) w z=Y8 (fun ℓ => Fin.castSucc (ks ℓ)) w y:=by
  intro n hn
  have hb:∀ t:Fin q->ℝ,(∀ ℓ,t ℓ ∈ Set.Icc (0:ℝ) 1) → z+∑ ℓ : Fin q,(t ℓ * ε n)•Zc (Fin.castSucc (ks ℓ))∈U:=by
   intro t ht
   apply h9
   rw [mMB,dist_eq_norm,add_sub_cancel_left]
   calc
    ‖∑ ℓ : Fin q,(t ℓ * ε n)•Zc (Fin.castSucc (ks ℓ))‖ ≤ ∑ ℓ : Fin q,‖(t ℓ * ε n)•Zc (Fin.castSucc (ks ℓ))‖ := norm_sum_le _ _
    _ ≤ ∑ _ℓ : Fin q,|ε n| := by
     refine fSLS fun ℓ _ => ?_
     rw [norm_smul,Wb,mul_one,rNE,abs_mul,aON (ht ℓ).1];exact mul_le_of_le_one_left (aN _) (ht ℓ).2
    _=(q:ℝ)*|ε n| := by simp
    _ < δ := by
     have h8:(q:ℝ) < (q:ℝ)+1:=by linarith
     have h1:(q:ℝ)*|ε n| ≤ (q:ℝ)*(δ / ((q:ℝ)+1)) :=
      mL (lL hn) (nCN q)
     have h2:(q:ℝ)*(δ / ((q:ℝ)+1)) < ((q:ℝ)+1)*(δ / ((q:ℝ)+1)) :=
      mul_lt_mul_of_pos_right h8 (by positivity)
     have h3:((q:ℝ)+1)*(δ / ((q:ℝ)+1)) = δ := by
      have:(q:ℝ)+1 ≠ 0:=by positivity
      field_simp
     linarith
  obtain ⟨θ,hθ,heq⟩:=Yl hU ks (fun _ => ε n) hw (fun _=>hε_ne n) z hb
  refine ⟨z+∑ ℓ : Fin q,(θ ℓ * ε n)•Zc (Fin.castSucc (ks ℓ)),?_,heq⟩
  rw [dist_eq_norm,add_sub_cancel_left]
  calc
   ‖∑ ℓ : Fin q,(θ ℓ * ε n)•Zc (Fin.castSucc (ks ℓ))‖ ≤ ∑ ℓ : Fin q,‖(θ ℓ * ε n)•Zc (Fin.castSucc (ks ℓ))‖ := norm_sum_le _ _
   _ ≤ ∑ _ℓ : Fin q,|ε n| := by
    refine fSLS fun ℓ _ => ?_
    rw [norm_smul,Wb,mul_one,rNE,abs_mul,aON (hθ ℓ).1];exact mul_le_of_le_one_left (aN _) (hθ ℓ).2
   _=(q:ℝ)*|ε n| := by simp
 rw [Metric.tendsto_atTop];intro η hη_pos
 obtain ⟨γ,hγ_pos,hγ⟩:=Metric.continuousAt_iff.mp h7 η hη_pos
 have h5:∀ᶠ n in atTop,|ε n| < δ / ((q:ℝ)+1)∧(q:ℝ)*|ε n| < γ := by
  have h2:Tendsto (fun n=>(q:ℝ)*|ε n|) atTop (𝓝 0):=by
   simpa [rNE] using tendsto_const_nhds.mul hε_tend.norm
  exact h4.and (h2.eventually (Iio_mem_nhds hγ_pos))
 obtain ⟨N,hN⟩:=Filter.eventually_atTop.mp h5
 refine ⟨N,fun n hn => ?_⟩
 obtain ⟨h1,h2⟩:=hN n hn
 obtain ⟨y,h6,ha⟩:=h0 n h1
 rw [ha];exact hγ (lt_of_le_of_lt h6 h2)
lemma Vx {m:ℕ} (k:Fin m) {h r R₀ : ℝ} (hh_ne:h ≠ 0) (hr:0 < r) (hsum:r+|h| ≤ R₀)
 {f:P1 m->ℝ} (hf:CDO ℝ 1 f (closure (Z1 R₀))) :
 ∫ z in Z1 r,(Yg k h f z)^2 ≤ ∫ z in Z1 (r+|h|),(Z0 (Fin.castSucc k) f z)^2:=by
 have hv:∀ i:F1 m,-R₀ < (if i=Fin.last m then 0 else R₀):=by
  intro i;split_ifs <;> linarith [aN h]
 have hk:∀ i:F1 m,-r < (if i=Fin.last m then 0 else r):=by
  intro i;split_ifs <;> linarith
 have hn:∀ i:F1 m,-(r+|h|) < (if i=Fin.last m then 0 else r+|h|):=by
  intro i;split_ifs <;> linarith [aN h]
 have hw:UniqueDiffOn ℝ (closure (Z1 R₀)):=Y0 hv
 let dfCl:P1 m->ℝ:=fun z =>
  fderivWithin ℝ f (closure (Z1 R₀)) z (Zc (Fin.castSucc k))
 have h0:COn dfCl (closure (Z1 R₀)) :=
  (hf.continuousOn_fderivWithin hw le_rfl).clm_apply cOC
 have h5:∀ z∈Z1 R₀,dfCl z=Z0 (Fin.castSucc k) f z:=by
  intro z hz;dsimp [dfCl,Z0];have ho:IsOpen (Z1 (m:=m) R₀):=Z7 _ _;rw [fderivWithin_of_mem_nhds (fMS (ho.mem_nhds hz) sC)]
 have h6:∀ t∈Set.Icc (0:ℝ) 1,∀ z∈Z1 r,z+(t*h)•Zc (Fin.castSucc k)∈Z1 (r+|h|):=by
  intro t ht z hz
  have hth:|t*h| ≤ |h| := by
   rw [abs_mul,aON ht.1];exact mul_le_of_le_one_left (aN h) ht.2
  exact Xd k (by linarith) hz
 have h3:∀ p∈Set.Icc (0:ℝ) 1 ×ˢ closure (Z1 r),p.2+(p.1*h)•Zc (Fin.castSucc k)∈closure (Z1 R₀):=by
  intro ⟨t,z⟩ ⟨ht,hz⟩
  have hth:|t*h| ≤ |h| := by
   rw [abs_mul,aON ht.1];exact mul_le_of_le_one_left (aN h) ht.2
  exact Xk hr k (by linarith) hz
 have h4:Z1 (m:=m) (r+|h|) ⊆ Z1 (m:=m) R₀ := fun z hz i=>by
  have hi:=hz i;dsimp [Z1,Ze] at hi ⊢
  split_ifs at hi ⊢ <;> constructor <;> linarith [hi.1,hi.2]
 have hpt:∀ z∈Z1 r,(Yg k h f z)^2 ≤ ∫ t in Set.Ioo (0:ℝ) 1,(dfCl (z+(t*h)•Zc (Fin.castSucc k)))^2:=by
  intro z hz
  have hy:f (z+h•Zc (Fin.castSucc k)) - f z=∫ t in (0:ℝ)..1,h*dfCl (z+(t*h)•Zc (Fin.castSucc k)):=by
   have h1:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num:(0:ℝ) ≤ 1) (hf.continuousOn.comp (continuous_const.add ((continuous_id.mul cC).smul cC)).continuousOn fun t ht=>h3 (t,z) ⟨ht,sC hz⟩) (fun t ht=>by
    have hm:z+(t*h)•Zc (Fin.castSucc k)∈Z1 R₀ :=
     h4 (h6 t (ioS ht) z hz)
    have hda:DAt ℝ f (z+(t*h)•Zc (Fin.castSucc k)) :=
     (hf.contDiffAt (fMS ((Z7 _ _).mem_nhds hm) sC)).differentiableAt (by simp)
    have hl:HDA (fun s:ℝ=>z+(s*h)•Zc (Fin.castSucc k)) (h•Zc (Fin.castSucc k)) t:=by
     have h1' : HDA (fun s:ℝ=>s*h) h t:=by simpa using (hasDerivAt_id t).mul_const h
     simpa using (h1'.smul_const (Zc (Fin.castSucc k))).const_add z
    have hc:=hda.hasFDerivAt.comp_hasDerivAt t hl
    have g0:fderiv ℝ f (z+(t*h)•Zc (Fin.castSucc k)) (h•Zc (Fin.castSucc k))=h*dfCl (z+(t*h)•Zc (Fin.castSucc k)):=by
     rw [map_smul,sEM,h5 _ hm];rfl
    rwa [g0] at hc)
    (by
     have h9:COn (fun t:ℝ=>h*dfCl (z+(t*h)•Zc (Fin.castSucc k))) (Set.uIcc 0 1):=by
      rw [Set.uIcc_of_le (by norm_num:(0:ℝ) ≤ 1)]
      exact continuousOn_const.mul (h0.comp (continuous_const.add ((continuous_id.mul cC).smul cC)).continuousOn fun t ht=>h3 (t,z) ⟨ht,sC hz⟩)
     exact h9.intervalIntegrable)
   simpa using h1.symm
  have ha:Yg k h f z=∫ t in Set.Ioo (0:ℝ) 1,dfCl (z+(t*h)•Zc (Fin.castSucc k)):=by
   dsimp [Yg];rw [hy,intervalIntegral.integral_const_mul,mul_div_cancel_left₀ _ hh_ne,intervalIntegral.integral_of_le (by norm_num:(0:ℝ) ≤ 1),MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [ha]
  have h7:COn (fun t:ℝ=>dfCl (z+(t*h)•Zc (Fin.castSucc k))) (Set.Icc 0 1) :=
   h0.comp (continuous_const.add ((continuous_id.mul cC).smul cC)).continuousOn fun t ht=>h3 (t,z) ⟨ht,sC hz⟩
  haveI:IsFiniteMeasure (volume.restrict (Set.Ioo (0:ℝ) 1)) :=
   ⟨by simpa only [Measure.restrict_apply_univ] using measure_Ioo_lt_top⟩
  have hx:ENNReal.ofReal 2=2:=by norm_num
  have hcs:=MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (Set.Ioo (0:ℝ) 1)) Real.HolderConjugate.two_two (ae_of_all _ fun _=>(zero_le_one:(0:ℝ) ≤ 1)) (ae_of_all _ fun _=>aN _)
   (by rw [hx];exact memLp_const (c:=(1:ℝ)) (p:=2) (μ := volume.restrict (Set.Ioo (0:ℝ) 1)))
   (by
    rw [hx,memLp_two_iff_integrable_sq_norm ((h7.mono ioS).abs.aestronglyMeasurable (μ := volume) measurableSet_Ioo)]
    have he:IOn (fun t:ℝ=>(dfCl (z+(t*h)•Zc (Fin.castSucc k)))^2) (Set.Ioo 0 1) :=
     ((h7.pow 2).integrableOn_Icc).mono_set ioS
    simp only [rNE,sq_abs];exact he)
  have hvol1:volume.real (Set.Ioo (0:ℝ) 1)=1:=by
   simp [Measure.real,Real.volume_Ioo]
  have hg:|∫ t in Set.Ioo (0:ℝ) 1,dfCl (z+(t*h)•Zc (Fin.castSucc k))| ≤ Real.sqrt (∫ t in Set.Ioo (0:ℝ) 1,(dfCl (z+(t*h)•Zc (Fin.castSucc k)))^2):=by
   calc
    |∫ t in Set.Ioo (0:ℝ) 1,dfCl (z+(t*h)•Zc (Fin.castSucc k))|
     ≤ ∫ t in Set.Ioo (0:ℝ) 1,|dfCl (z+(t*h)•Zc (Fin.castSucc k))| := by
      simpa only [rNE] using MeasureTheory.norm_integral_le_integral_norm (fun t=>dfCl (z+(t*h)•Zc (Fin.castSucc k)))
    _ ≤ Real.sqrt (∫ t in Set.Ioo (0:ℝ) 1,(dfCl (z+(t*h)•Zc (Fin.castSucc k)))^2):=by
     simpa [Real.rpow_two,one_mul,MeasureTheory.integral_const,Measure.real,Real.volume_Ioo,Real.sqrt_eq_rpow,sq_abs] using hcs
  have hp:0 ≤ ∫ t in Set.Ioo (0:ℝ) 1,(dfCl (z+(t*h)•Zc (Fin.castSucc k)))^2 :=
   iNN fun _=>sNN _
  calc
   (∫ t in Set.Ioo (0:ℝ) 1,dfCl (z+(t*h)•Zc (Fin.castSucc k)))^2=|∫ t in Set.Ioo (0:ℝ) 1,dfCl (z+(t*h)•Zc (Fin.castSucc k))| ^ 2:=(sq_abs _).symm
   _ ≤ (Real.sqrt (∫ t in Set.Ioo (0:ℝ) 1,(dfCl (z+(t*h)•Zc (Fin.castSucc k)))^2))^2 :=
    pLL (aN _) hg 2
   _=∫ t in Set.Ioo (0:ℝ) 1,(dfCl (z+(t*h)•Zc (Fin.castSucc k)))^2 :=
    Real.sq_sqrt hp
 have h2:Integrable (fun p:ℝ × P1 m =>
  (dfCl (p.2+(p.1*h)•Zc (Fin.castSucc k)))^2)
  ((volume.restrict (Set.Ioo (0:ℝ) 1)).prod (volume.restrict (Z1 r))):=by
  rw [Measure.prod_restrict];have hh:IsCompact (Set.Icc (0:ℝ) 1 ×ˢ closure (Z1 r)) :=
   isCompact_Icc.prod (Zj hk)
  have hj:COn (fun p:ℝ × P1 m =>
   (dfCl (p.2+(p.1*h)•Zc (Fin.castSucc k)))^2)
   (Set.Icc (0:ℝ) 1 ×ˢ closure (Z1 r)) :=
   (h0.comp (continuous_snd.add ((continuous_fst.mul cC).smul cC)).continuousOn h3).pow 2
  exact (hj.integrableOn_compact hh).mono_set (Set.prod_mono ioS sC)
 have hb:IOn (fun z=>(Yg k h f z)^2) (Z1 r):=by
  have h9:=(Wl k h hr hsum hf).continuousOn.pow 2;exact (h9.integrableOn_compact (Zj hk)).mono_set sC
 have hd:IOn (fun z=>(dfCl z)^2) (Z1 (r+|h|)) :=
  ((h0.mono (cM h4)).pow 2).integrableOn_compact (Zj hn) |>.mono_set sC
 have hstep1:∫ z in Z1 r,(Yg k h f z)^2 ≤ ∫ z in Z1 r,∫ t in Set.Ioo (0:ℝ) 1,(dfCl (z+(t*h)•Zc (Fin.castSucc k)))^2 :=
  sMO hb h2.integral_prod_right (Z4 _ _) hpt
 have hswap:∫ z in Z1 r,∫ t in Set.Ioo (0:ℝ) 1,(dfCl (z+(t*h)•Zc (Fin.castSucc k)))^2=∫ t in Set.Ioo (0:ℝ) 1,∫ z in Z1 r,(dfCl (z+(t*h)•Zc (Fin.castSucc k)))^2 :=
  (MeasureTheory.integral_prod_symm _ h2).symm.trans (MeasureTheory.integral_prod _ h2)
 have h8:∀ t∈Set.Ioo (0:ℝ) 1,∫ z in Z1 r,(dfCl (z+(t*h)•Zc (Fin.castSucc k)))^2 ≤ ∫ z in Z1 (r+|h|),(dfCl z)^2:=by
  intro t ht;let v:=(t*h)•Zc (Fin.castSucc k)
  have hq:∫ z in Z1 r,(dfCl (z+v))^2=∫ w in (fun z=>z+v) '' Z1 r,(dfCl w)^2:=by
   have h1:∫ z,(Z1 r).indicator (fun z=>(dfCl (z+v))^2) z=∫ w,((fun z=>z+v) '' Z1 r).indicator (fun w=>(dfCl w)^2) w:=by
    rw [← MeasureTheory.integral_add_right_eq_self (((fun z=>z+v) '' Z1 r).indicator (fun w=>(dfCl w)^2)) v]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz:z∈Z1 r
    · have g1:z+v∈(fun u=>u+v) '' Z1 r:=⟨z,hz,rfl⟩
      dsimp only;rw [Set.indicator_of_mem hz,Set.indicator_of_mem g1]
    · have g2:z+v ∉ (fun u=>u+v) '' Z1 r:=by
       rintro ⟨u,hu,heq⟩;apply hz;rwa [add_right_cancel heq] at hu
      dsimp only;rw [Set.indicator_of_notMem hz,Set.indicator_of_notMem g2]
   have hm1:MeasurableSet (Z1 (m:=m) r):=Z4 _ _
   have hm2:MeasurableSet ((fun z=>z+v) '' Z1 (m:=m) r) :=
    ((Homeomorph.addRight v).isOpenMap (Z1 (m:=m) r) (Z7 _ _)).measurableSet
   rw [← MeasureTheory.integral_indicator hm1,← MeasureTheory.integral_indicator hm2];exact h1
  rw [hq]
  refine sMS hd (ae_of_all _ fun _=>sNN _) (Eventually.of_forall ?_)
  rintro w ⟨z,hz,rfl⟩
  exact h6 t (ioS ht) z hz
 have hstep2:∫ t in Set.Ioo (0:ℝ) 1,∫ z in Z1 r,(dfCl (z+(t*h)•Zc (Fin.castSucc k)))^2 ≤ ∫ z in Z1 (r+|h|),(dfCl z)^2:=by
  have hle:=sMO h2.integral_prod_left (integrableOn_const (hs:=measure_Ioo_lt_top.ne)) measurableSet_Ioo h8;simpa [MeasureTheory.setIntegral_const,Measure.real,Real.volume_Ioo] using hle
 have hcongr:∫ z in Z1 (r+|h|),(dfCl z)^2=∫ z in Z1 (r+|h|),(Z0 (Fin.castSucc k) f z)^2 :=
  sIC (Z4 _ _) fun z hz=>by
   rw [h5 z (h4 hz)]
 linarith
end
end Mod3a

section Mod3b
open Filter MeasureTheory Set Topology BigOperators
open scoped ContDiff NNReal ENNReal InnerProductSpace Real
noncomputable section
def Zm {m:ℕ} (r:ℝ) (f:P1 m->ℝ):ℝ :=
 Real.sqrt (∫ z in Z1 r,(f z)^2)
def Zv {m:ℕ} (r:ℝ) (f:P1 m->ℝ):ℝ :=
 Real.sqrt (∑ i:F1 m,∫ z in Z1 r,(Z0 i f z)^2)
lemma Yc {m:ℕ} (r:ℝ) (f:P1 m->ℝ):0 ≤ Zm r f :=
 rSN _
lemma Yq {m:ℕ} (r:ℝ) (f:P1 m->ℝ):0 ≤ Zv r f :=
 rSN _
lemma Yh {m:ℕ} (r:ℝ) (f:P1 m->ℝ) (i:F1 m):Zm r (Z0 i f) ≤ Zv r f:=by
 apply rSL
 exact fSL (f:=fun j=>∫ z in Z1 r,(Z0 j f z)^2) (fun _ _=>iNN fun _=>sNN _) (fMU i)
lemma X6 {m:ℕ} {r:ℝ} (hr:0 < r)
 {f g:P1 m->ℝ}
 (hf:IOn (fun z=>(f z)^2) (Z1 r))
 (hg:IOn (fun z=>(g z)^2) (Z1 r))
 (hfm:aM f (volume.restrict (Z1 r)))
 (hgm:aM g (volume.restrict (Z1 r))) :
 |∫ z in Z1 r,f z*g z| ≤ Zm r f*Zm r g:=by
 have h1:|∫ z in Z1 r,f z*g z| ≤ ∫ z in Z1 r,|f z| * |g z| := by
  calc
   |∫ z in Z1 r,f z*g z|
    ≤ ∫ z in Z1 r,|f z*g z| := by
     simpa only [rNE] using MeasureTheory.norm_integral_le_integral_norm (fun z=>f z*g z)
   _=∫ z in Z1 r,|f z| * |g z| := by
    refine sIC (Z4 _ _) fun z _=>abs_mul _ _
 refine lT h1 ?_
 have h0:ENNReal.ofReal 2=2:=by norm_num
 have hcs:=MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (Z1 r)) Real.HolderConjugate.two_two (ae_of_all _ fun z=>aN (f z)) (ae_of_all _ fun z=>aN (g z)) (by
  rw [h0,memLp_two_iff_integrable_sq_norm (continuous_abs.comp_aestronglyMeasurable hfm)]
  simp only [rNE,sq_abs];exact hf)
  (by
   rw [h0,memLp_two_iff_integrable_sq_norm (continuous_abs.comp_aestronglyMeasurable hgm)]
   simp only [rNE,sq_abs];exact hg)
 simpa only [Zm,Real.rpow_two,Real.sqrt_eq_rpow,sq_abs] using hcs
lemma Y2 {m:ℕ} {r:ℝ} (hr:0 < r) {M:ℝ} (hM:0 ≤ M)
 {a f g:P1 m->ℝ}
 (ha_bd:∀ z∈Z1 r,|a z| ≤ M)
 (ham:aM a (volume.restrict (Z1 r)))
 (hf:IOn (fun z=>(f z)^2) (Z1 r))
 (hg:IOn (fun z=>(g z)^2) (Z1 r))
 (hfm:aM f (volume.restrict (Z1 r)))
 (hgm:aM g (volume.restrict (Z1 r))) :
 |∫ z in Z1 r,a z*f z*g z| ≤ M*Zm r f*Zm r g:=by
 have h1:IOn (fun z=>(a z*f z)^2) (Z1 r):=by
  refine (hf.const_mul (M^2)).mono' (ham.mul hfm |>.pow 2) ?_
  filter_upwards [aRM (Z4 _ _)] with z hz
  rw [rNE,aON (sNN _),mul_pow]
  have ha2:(a z)^2 ≤ M^2:=by
   rw [← sq_abs (a z)];exact pLL (aN _) (ha_bd z hz) 2
  exact mR ha2 (sNN _)
 have hcs:=X6 hr h1 hg (ham.mul hfm) hgm
 have h0:Zm r (fun z=>a z*f z) ≤ M*Zm r f:=by
  dsimp [Zm];rw [← Real.sqrt_sq hM,← Real.sqrt_mul (sNN M)]
  refine rSL ?_
  rw [← iCM]
  refine sMO h1 (hf.const_mul (M^2)) (Z4 _ _) fun z hz => ?_
  rw [mul_pow]
  have ha2:(a z)^2 ≤ M^2:=by
   rw [← sq_abs (a z)];exact pLL (aN _) (ha_bd z hz) 2
  exact mR ha2 (sNN _)
 calc
  |∫ z in Z1 r,a z*f z*g z|
   ≤ Zm r (fun z=>a z*f z)*Zm r g:=hcs
  _ ≤ (M*Zm r f)*Zm r g:=mR h0 (Yc _ _)
  _=M*Zm r f*Zm r g:=by ring
private lemma Zy {m:ℕ} {r M:ℝ} (hM:0 ≤ M)
 {a f g:P1 m->ℝ}
 (ha_bd:∀ z∈Z1 r,|a z| ≤ M)
 (ham:aM a (volume.restrict (Z1 r)))
 (hf:IOn (fun z=>(f z)^2) (Z1 r))
 (hg:IOn (fun z=>(g z)^2) (Z1 r))
 (hfm:aM f (volume.restrict (Z1 r)))
 (hgm:aM g (volume.restrict (Z1 r))) :
 IOn (fun z=>a z*f z*g z) (Z1 r):=by
 refine ((hf.add hg).const_mul M).mono' ((ham.mul hfm).mul hgm) ?_
 filter_upwards [aRM (Z4 _ _)] with z hz
 rw [rNE,abs_mul,abs_mul]
 have h0:|f z| * |g z| ≤ (f z)^2+(g z)^2:=by
  nlinarith [sNN (|f z| - |g z|),sq_abs (f z),sq_abs (g z)]
 calc
  |a z| * |f z| * |g z| = |a z| * (|f z| * |g z|):=by ring
  _ ≤ M*((f z)^2+(g z)^2):=mMM (ha_bd z hz) h0 (by positivity) hM
lemma Vm {lam₀ X S_X S_W W₀ C₀ : ℝ} (hlam₀ : 0 < lam₀) (hX:0 ≤ X) (hSX:0 ≤ S_X) (hSW:0 ≤ S_W) (hW₀ : 0 ≤ W₀) (hC₀ : 0 ≤ C₀) (hle:lam₀ * X^2 ≤ S_X*X+S_W*W₀ + C₀ * W₀ ^ 2) :
 X ≤ Real.sqrt (max (1 / lam₀ ^ 2) (max (1 / lam₀) ((2*C₀ + 1) / lam₀)))*(S_X+S_W+W₀):=by
 have ham1:S_X*X ≤ (lam₀ / 2)*X^2+S_X^2 / (2*lam₀):=by
  have hsq:0 ≤ (Real.sqrt lam₀ * X - S_X / Real.sqrt lam₀)^2:=sNN _;have hne:Real.sqrt lam₀ ≠ 0:=(Real.sqrt_pos.mpr hlam₀).ne';have h5:(Real.sqrt lam₀)^2=lam₀ := Real.sq_sqrt hlam₀.le
  have hexp:(Real.sqrt lam₀ * X - S_X / Real.sqrt lam₀)^2=lam₀ * X^2 - 2*S_X*X+S_X^2 / lam₀ := by
   field_simp;rw [h5];ring
  have hdiv2:S_X^2 / (2*lam₀)=(S_X^2 / lam₀) / 2:=by ring
  linarith
 have ham2:S_W*W₀ ≤ S_W^2 / 2+W₀ ^ 2 / 2:=by
  nlinarith [sNN (S_W - W₀)]
 have h1:(lam₀ / 2)*X^2 ≤ S_X^2 / (2*lam₀)+S_W^2 / 2+(C₀ + 1 / 2)*W₀ ^ 2:=by
  linarith
 have h2:X^2 ≤ (1 / lam₀ ^ 2)*S_X^2+(1 / lam₀)*S_W^2+((2*C₀ + 1) / lam₀)*W₀ ^ 2:=by
  have hdiv:=div_le_div_of_nonneg_right h1 (by positivity:0 ≤ lam₀ / 2)
  have hlhs:(lam₀ / 2)*X^2 / (lam₀ / 2)=X^2:=by field_simp
  have hrhs:(S_X^2 / (2*lam₀)+S_W^2 / 2+(C₀ + 1 / 2)*W₀ ^ 2) / (lam₀ / 2)=(1 / lam₀ ^ 2)*S_X^2+(1 / lam₀)*S_W^2+((2*C₀ + 1) / lam₀)*W₀ ^ 2:=by
   field_simp
  linarith
 set M:ℝ:=max (1 / lam₀ ^ 2) (max (1 / lam₀) ((2*C₀ + 1) / lam₀));have h4:0 ≤ M:=lT (by positivity) (lML _ _)
 have h3:X^2 ≤ M*(S_X+S_W+W₀)^2:=by
  have hm1:1 / lam₀ ^ 2 ≤ M:=lML _ _;have hm2:1 / lam₀ ≤ M:=lT (lML _ _) (lMR _ _);have hm3:(2*C₀ + 1) / lam₀ ≤ M:=lT (lMR _ _) (lMR _ _)
  have hsq_le:S_X^2+S_W^2+W₀ ^ 2 ≤ (S_X+S_W+W₀)^2:=by
   nlinarith [mN hSX hSW,mN hSX hW₀,mN hSW hW₀]
  nlinarith [sNN S_X,sNN S_W,sNN W₀]
 have h0:=rSL h3;rw [Real.sqrt_sq hX,Real.sqrt_mul h4,Real.sqrt_sq (by linarith)] at h0;exact h0
lemma Wu {m:ℕ} (P:Zo m):∃ K₀ A₀ : ℝ,1 ≤ K₀ ∧ 1 ≤ A₀ ∧
 (∀ (i j:F1 m) {q:ℕ} (ks:Fin q->Fin m) (hs:Fin q->ℝ),(∀ ℓ,hs ℓ ≠ 0) → ∀ z:P1 m,(∀ t:Fin q->ℝ,(∀ ℓ,t ℓ ∈ Set.Icc (0:ℝ) 1) → z+∑ ℓ : Fin q,(t ℓ * hs ℓ)•Zc (Fin.castSucc (ks ℓ))∈closure (Z1 P.R₀)) →
  |Z8 ks hs (P.G i j) z| ≤ K₀ * A₀ ^ q*(q.factorial:ℝ)) ∧
 (∀ {q:ℕ} (ks:Fin q->Fin m) (hs:Fin q->ℝ),(∀ ℓ,hs ℓ ≠ 0) → ∀ z:P1 m,(∀ t:Fin q->ℝ,(∀ ℓ,t ℓ ∈ Set.Icc (0:ℝ) 1) → z+∑ ℓ : Fin q,(t ℓ * hs ℓ)•Zc (Fin.castSucc (ks ℓ))∈closure (Z1 P.R₀)) →
  |Z8 ks hs (Zp P.c) z| ≤ K₀ * A₀ ^ q*(q.factorial:ℝ)):=by
 classical
 have h8:∀ i:F1 m,-P.R₀ < (if i=Fin.last m then 0 else P.R₀):=by
  intro i;split_ifs <;> linarith [P.hR₀]
 have hK:IsCompact (closure (Z1 P.R₀)):=Zj h8;have h5:∀ p:F1 m × F1 m,∃ C A:ℝ,1 ≤ C∧1 ≤ A ∧
  ∀ {q:ℕ} (ks:Fin q->Fin m) (hs:Fin q->ℝ),(∀ ℓ,hs ℓ ≠ 0) → ∀ z:P1 m,(∀ t:Fin q->ℝ,(∀ ℓ,t ℓ ∈ Set.Icc (0:ℝ) 1) → z+∑ ℓ : Fin q,(t ℓ * hs ℓ)•Zc (Fin.castSucc (ks ℓ))∈closure (Z1 P.R₀)) →
   |Z8 ks hs (P.G p.1 p.2) z| ≤ C*A^q*(q.factorial:ℝ):=fun p =>
  Xw P.hUo hK P.hUs (P.hGa p.1 p.2)
 let h2:Set (P1 m):=X9 ⁻¹' P.U_c;let h0:ContinuousLinearMap (RingHom.id ℝ) (P1 m) (Pt m) :=
  LinearMap.toContinuousLinearMap
   { toFun:=X9
     map_add' := fun x y=>by ext k;rfl
     map_smul' := fun r x=>by ext k;rfl }
 have h3:(h0:P1 m->Pt m)=X9:=rfl
 have h6:IsOpen h2:=by
  have:h2=(h0:P1 m->Pt m) ⁻¹' P.U_c:=by rw [h3]
  rw [this];exact P.hU_c_open.preimage h0.continuous
 have h7:closure (Z1 P.R₀) ⊆ h2:=by
  intro z hz;unfold Z1 at hz;rw [Zb h8] at hz
  apply P.hU_c_sub
  unfold Z5
  rw [Zb (fun _=>by linarith [P.hR₀]:∀ _:Fin m,-P.R₀ < P.R₀)]
  intro k;have hk:=hz (Fin.castSucc k);simp only [cSn,if_false] at hk
  exact hk
 have h4:AnalyticOnNhd ℝ (Zp P.c) h2:=fun z hz=>by
  have hpa:An ℝ X9 z:=by rw [← h3];exact h0.analyticAt z
  exact (P.hca (X9 z) hz).comp hpa
 obtain ⟨Cc,Ac,hCc,hAc,hd⟩:=Xw h6 hK h7 h4
 let C_G:F1 m × F1 m->ℝ:=fun p=>cCh (h5 p)
 let A_G:F1 m × F1 m->ℝ:=fun p=>cCh (cS0 (h5 p))
 let K₀ : ℝ:=max Cc (Finset.univ.sup' ⟨(0,0),fMU _⟩ C_G);let A₀ : ℝ:=max Ac (Finset.univ.sup' ⟨(0,0),fMU _⟩ A_G);have hK₀_ge1:1 ≤ K₀ := lT hCc (lML _ _);have hA₀_ge1:1 ≤ A₀ := lT hAc (lML _ _)
 refine ⟨K₀,A₀,hK₀_ge1,hA₀_ge1,?_,?_⟩
 · intro i j q ks hs hhs z hbox
   have hsp:=cS0 (cS0 (h5 (i,j)));have h1:=hsp.2.2 ks hs hhs z hbox;have h9:C_G (i,j) ≤ K₀ :=
    lT (Finset.le_sup' C_G (fMU (i,j))) (lMR _ _)
   have ha:A_G (i,j) ≤ A₀ :=
    lT (Finset.le_sup' A_G (fMU (i,j))) (lMR _ _)
   have hb:0 ≤ C_G (i,j):=lT zero_le_one hsp.1;have hc:0 ≤ A_G (i,j):=lT zero_le_one hsp.2.1;exact lT h1 (by gcongr)
 · intro q ks hs hhs z hbox
   have h1:=hd ks hs hhs z hbox;have h9:Cc ≤ K₀ := lML _ _;have ha:Ac ≤ A₀ := lML _ _;have hb:0 ≤ Cc:=lT zero_le_one hCc;have hc:0 ≤ Ac:=lT zero_le_one hAc;exact lT h1 (by gcongr)
private lemma Yk {m:ℕ} (r:ℝ):IsOpen (Z1 (m:=m) r):=by
 unfold Z1;exact Z7 _ _
private lemma Yf {m:ℕ}:Continuous (fun z' : Pt m=>Z6 z' 0) :=
 (LinearMap.toContinuousLinearMap
  { toFun:=fun z' => Z6 z' 0
    map_add' := fun a b=>by ext i;refine Fin.lastCases ?_ ?_ i <;> simp
    map_smul' := fun (r:ℝ) a=>by
     ext i;refine Fin.lastCases ?_ ?_ i <;> simp [pSA] }).continuous
private lemma Ys {m:ℕ} {r:ℝ} (hr:0 < r):MapsTo (fun z' : Pt m=>Z6 z' 0) (closure (Z5 r)) (closure (Z1 r)):=by
 intro z' hz';unfold Z5 at hz'
 rw [Zb (fun _=>by linarith:∀ _:Fin m,-r < r)] at hz'
 unfold Z1
 rw [Zb (fun i=>by split_ifs <;> linarith:∀ i:F1 m,-r < (if i=Fin.last m then 0 else r))]
 intro i;refine Fin.lastCases ?_ ?_ i
 · simp;linarith
 · intro k;simp [cSn];exact hz' k
private lemma X7 {m:ℕ} (P:Zo m):COn (Zp P.c) (closure (Z1 P.R₀)):=by
 have h0:Continuous (X9 (m:=m)) :=
  (LinearMap.toContinuousLinearMap
   { toFun:=X9,map_add' := fun _ _=>by ext;rfl,
     map_smul' := fun (_:ℝ) _=>by ext;rfl }).continuous
 refine P.hca.continuousOn.comp h0.continuousOn fun z hz => ?_
 unfold Z1 at hz
 rw [Zb (fun i=>by split_ifs <;> linarith [P.hR₀]:∀ i:F1 m,-P.R₀ < (if i=Fin.last m then 0 else P.R₀))] at hz
 apply P.hU_c_sub
 unfold Z5
 rw [Zb (fun _=>by linarith [P.hR₀]:∀ _:Fin m,-P.R₀ < P.R₀)]
 intro k;have hk:=hz (Fin.castSucc k);simp only [cSn,if_false] at hk;exact hk
private lemma W4 {m q:ℕ} {R₀ r₁ : ℝ} (ks:Fin q->Fin m) (hs:Fin q->ℝ) (S:Finset (Fin q)) (hr₁ : 0 < r₁) (hR₀ : 0 < R₀) (hsum:r₁ + ∑ ℓ : Fin q,|hs ℓ| < R₀):MapsTo (Zf S ks hs) (closure (Z1 r₁)) (closure (Zq (r₁ + ∑ ℓ ∈ S,|hs ℓ|) R₀)):=by
 have h2:∀ i:F1 m,-r₁ < (if i=Fin.last m then 0 else r₁):=by
  intro i;split_ifs <;> linarith
 have hS_nn:0 ≤ ∑ ℓ ∈ S,|hs ℓ| := fSN fun _ _=>aN _
 have h3:∀ l:F1 m,(if l=Fin.last m then -R₀ else -(r₁ + ∑ ℓ ∈ S,|hs ℓ|)) < (if l=Fin.last m then 0 else r₁ + ∑ ℓ ∈ S,|hs ℓ|):=by
  intro l;split_ifs <;> linarith
 intro z hz;unfold Z1 at hz;rw [Zb h2] at hz;unfold Zq;rw [Zb h3]
 have h0:∀ (i:F1 m) (f:Fin q->P1 m),(∑ ℓ ∈ S,f ℓ) i=∑ ℓ ∈ S,f ℓ i:=fun i f =>
  map_sum (ePr i:P1 m →L[ℝ] ℝ) f S
 intro l
 refine Fin.lastCases ?_ ?_ l
 · have hl:=hz (Fin.last m)
   simp only [if_true,Zf,pAA,h0,pSA,sEM,Zh (cSn _).symm,mZ,Finset.sum_const_zero,add_zero] at hl ⊢
   have hnn:0 ≤ ∑ ℓ : Fin q,|hs ℓ| := fSN fun _ _=>aN _
   exact ⟨by linarith [hl.1],hl.2⟩
 · intro k
   have hl:=hz (Fin.castSucc k);simp only [cSn,if_false,Zf,pAA,h0,pSA,sEM] at hl ⊢
   have h1:|∑ ℓ ∈ S,hs ℓ * Zc (Fin.castSucc (ks ℓ)) (Fin.castSucc k)| ≤ ∑ ℓ ∈ S,|hs ℓ| :=
    lT (fAS _ _) (fSLS fun ℓ _=>by
     rw [abs_mul];by_cases h:Fin.castSucc k=Fin.castSucc (ks ℓ)
     · rw [h,Zl,abs_one,mul_one]
     · rw [Zh h,abs_zero,mZ];exact aN _)
   exact ⟨by linarith [hl.1,nAL (∑ ℓ ∈ S,hs ℓ * Zc (Fin.castSucc (ks ℓ)) (Fin.castSucc k))],by linarith [hl.2,lAS (∑ ℓ ∈ S,hs ℓ * Zc (Fin.castSucc (ks ℓ)) (Fin.castSucc k))]⟩
private lemma Yd {m q:ℕ} {R₀ r₁ : ℝ} (ks:Fin q->Fin m) (hs:Fin q->ℝ) (S:Finset (Fin q)) (hr₁ : 0 < r₁) (hR₀ : 0 < R₀) (hsum:r₁ + ∑ ℓ : Fin q,|hs ℓ| < R₀)
 {f:P1 m->ℝ} (hf:COn f (closure (Z1 R₀))) :
 COn (fun z=>Z9 Sᶜ ks hs f (Zf S ks hs z)) (closure (Z1 r₁)):=by
 obtain ⟨ks1,hs1,h3,_,h2⟩:=Y7 Sᶜ ks hs
 rw [h3 f]
 have h0:=Yo ks1 hs1 (R_t1:=r₁ + ∑ ℓ ∈ S,|hs ℓ|) (R_t2:=R₀) (R_n:=R₀) (by linarith [fSN (s:=S) fun ℓ _=>aN (hs ℓ)]) hR₀ (by rw [h2,add_assoc,Finset.sum_add_sum_compl];linarith) (by rw [Wo];exact hf)
 have h1:Continuous (Zf S ks hs):=by unfold Zf;fun_prop
 exact h0.comp h1.continuousOn (W4 ks hs S hr₁ hR₀ hsum)
private lemma Vd {m q:ℕ} (P:Zo m)
 (ks:Fin q->Fin m) (hs:Fin q->ℝ) {r₁ : ℝ}
 (hr₁ : 0 < r₁) (hsum:r₁ + ∑ ℓ : Fin q,|hs ℓ| < P.R₀)
 (S:Finset (Fin q)) (j:F1 m) :
 IOn (fun z=>(Z0 j (Z9 S ks hs P.uT) z)^2) (Z1 r₁) ∧
 aM (Z0 j (Z9 S ks hs P.uT)) (volume.restrict (Z1 r₁)) ∧
 IOn (fun z=>(Z9 S ks hs P.uT z)^2) (Z1 r₁) ∧
 aM (Z9 S ks hs P.uT) (volume.restrict (Z1 r₁)):=by
 have h0:∀ i:F1 m,-r₁ < (if i=Fin.last m then 0 else r₁):=by
  intro i;split_ifs <;> linarith
 obtain ⟨ks2,hs2,h6,_,h5⟩:=Y7 S ks hs
 have h1:CDO ℝ 1 (Z9 S ks hs P.uT) (closure (Z1 r₁)):=by
  rw [h6 P.uT]
  exact Y6 ks2 hs2 hr₁ (by rw [h5];linarith [Finset.sum_le_univ_sum_of_nonneg (s:=S) fun (ℓ : Fin q)=>aN (hs ℓ)]) P.hC1
 have h3:COn (fun z=>fderivWithin ℝ (Z9 S ks hs P.uT) (closure (Z1 r₁)) z (Zc j)) (closure (Z1 r₁)) :=
  (h1.continuousOn_fderivWithin (Y0 h0) le_rfl).clm_apply cOC
 have h2:∀ z∈Z1 r₁,fderivWithin ℝ (Z9 S ks hs P.uT) (closure (Z1 r₁)) z (Zc j)=Z0 j (Z9 S ks hs P.uT) z:=fun z hz=>by
  dsimp [Z0];rw [fderivWithin_of_mem_nhds (fMS ((Yk r₁).mem_nhds hz) sC)]
 have h4:IsCompact (closure (Z1 (m:=m) r₁)):=Zj h0
 refine ⟨(((h3.pow 2).integrableOn_compact h4).mono_set sC).congr_fun (fun z hz=>by dsimp only [Pi.pow_apply];rw [h2 z hz]) (Z4 _ _),((h3.mono sC).aestronglyMeasurable (Z4 _ _)).congr ((aRM (Z4 _ _)).mono fun z hz=>h2 z hz),
  ((h1.continuousOn.pow 2).integrableOn_compact h4).mono_set sC,
  (h1.continuousOn.mono sC).aestronglyMeasurable (Z4 _ _)⟩
private lemma Wy {m q:ℕ} (P:Zo m)
 (ks:Fin q->Fin m) (hs:Fin q->ℝ) {r₁ δ : ℝ}
 (hr₁ : 0 < r₁) (hδ : 0 < δ) (hsum:r₁ + δ / 2 < P.R₀) (hsum_h:∑ ℓ : Fin q,|hs ℓ| < δ / 4)
 {η : P1 m->ℝ} (hη_cd:ContDiff ℝ (⊤ : ℕ∞) η)
 (hη_zero_out:∀ z:P1 m,((∃ k:Fin m,r₁ ≤ |z (Fin.castSucc k)|)∨z (Fin.last m) ≤ -r₁) -> η z=0)
 (hψ₀_C1:CDO ℝ 1 (fun z=>(η z)^2*Z8 ks hs P.uT z) (closure (Z1 P.R₀)))
 (hψ_pd:∀ (i:F1 m),∀ z∈Z1 P.R₀,Z0 i (Zx ks hs (fun z=>(η z)^2*Z8 ks hs P.uT z)) z=Zx ks hs (Z0 i (fun z=>(η z)^2*Z8 ks hs P.uT z)) z) :
 ∫ z in Z1 P.R₀,∑ i:F1 m,∑ j:F1 m,P.G i j z*Z0 j P.uT z*Z0 i (Zx ks hs (fun z=>(η z)^2*Z8 ks hs P.uT z)) z=∑ S:Finset (Fin q),∑ i:F1 m,∑ j:F1 m,∫ z in Z1 r₁,Z9 Sᶜ ks hs (P.G i j) (Zf S ks hs z)*Z0 j (Z9 S ks hs P.uT) z *
  ((η z)^2*Z0 i (Z8 ks hs P.uT) z+2 * η z*Z0 i η z*Z8 ks hs P.uT z):=by
 let w:P1 m->ℝ:=Z8 ks hs P.uT
 let ψ₀ : P1 m->ℝ:=fun z=>(η z)^2*w z
 have g6:r₁ + ∑ ℓ : Fin q,|hs ℓ| < P.R₀ := by linarith
 have hj:∀ i:F1 m,-P.R₀ < (if i=Fin.last m then 0 else P.R₀):=by
  intro i;split_ifs <;> linarith [P.hR₀]
 have h3:∀ i:F1 m,-r₁ < (if i=Fin.last m then 0 else r₁):=by
  intro i;split_ifs <;> linarith
 have gn:IsCompact (closure (Z1 (m:=m) P.R₀)):=Zj hj;have ge:IsCompact (closure (Z1 (m:=m) r₁)):=Zj h3;have hn:UniqueDiffOn ℝ (closure (Z1 P.R₀)):=Y0 hj;have h4:CDO ℝ 1 w (closure (Z1 (r₁ + δ / 4))) :=
  Y6 ks hs (by linarith) (by linarith) P.hC1
 have hψ₀_supp:∀ z:P1 m,((∃ k:Fin m,r₁ ≤ |z (Fin.castSucc k)|)∨z (Fin.last m) ≤ -r₁) -> ψ₀ z=0 :=
  fun z hz=>by simp [ψ₀,hη_zero_out z hz]
 let duCl:F1 m->P1 m->ℝ:=fun j z =>
  fderivWithin ℝ P.uT (closure (Z1 P.R₀)) z (Zc j)
 let dψ₀Cl:F1 m->P1 m->ℝ:=fun i z =>
  fderivWithin ℝ ψ₀ (closure (Z1 P.R₀)) z (Zc i)
 have he:∀ j,COn (duCl j) (closure (Z1 P.R₀)):=fun j =>
  (P.hC1.continuousOn_fderivWithin hn le_rfl).clm_apply cOC
 have hdψ₀Cl_cont:∀ i,COn (dψ₀Cl i) (closure (Z1 P.R₀)):=fun i =>
  (hψ₀_C1.continuousOn_fderivWithin hn le_rfl).clm_apply cOC
 have h5:∀ j,∀ z∈Z1 P.R₀,duCl j z=Z0 j P.uT z:=fun j z hz=>by
  dsimp [duCl,Z0];rw [fderivWithin_of_mem_nhds (fMS ((Yk P.R₀).mem_nhds hz) sC)]
 have hdψ₀Cl_open:∀ i,∀ z∈Z1 P.R₀,dψ₀Cl i z=Z0 i ψ₀ z:=fun i z hz=>by
  dsimp [dψ₀Cl,Z0];rw [fderivWithin_of_mem_nhds (fMS ((Yk P.R₀).mem_nhds hz) sC)]
 have hdψ₀_supp:∀ (i:F1 m) (z:P1 m),((∃ k:Fin m,r₁ < |z (Fin.castSucc k)|)∨z (Fin.last m) < -r₁) → Z0 i ψ₀ z=0∧dψ₀Cl i z=0:=by
  intro i z hz
  have ha:IsOpen ({u:P1 m |
   (∃ k:Fin m,r₁ < |u (Fin.castSucc k)|)∨u (Fin.last m) < -r₁}):=by
   convert ((isOpen_iUnion fun k:Fin m =>
    (isOpen_Ioi (a:=r₁)).preimage (continuous_abs.comp (ePr (Fin.castSucc k)).continuous)).union
    ((isOpen_Iio (a := -r₁)).preimage (ePr (Fin.last m)).continuous)) using 1
   ext u;simp
  have hψ₀_z : ψ₀ z=0 :=
   hψ₀_supp z (hz.elim (fun ⟨k,hk⟩=>Or.inl ⟨k,lL hk⟩) (fun hm=>Or.inr (lL hm)))
  have hev : ψ₀ =ᶠ[𝓝 z] fun _=>(0:ℝ):=by
   filter_upwards [ha.mem_nhds hz] with u hu
   apply hψ₀_supp u;rcases hu with ⟨k,hk⟩ | hm
   · exact Or.inl ⟨k,lL hk⟩
   · exact Or.inr (lL hm)
  refine ⟨by rw [Zr i hev];simp [Z0],?_⟩
  by_cases hz_cl:z∈closure (Z1 P.R₀)
  · dsimp [dψ₀Cl]
    have gf : ψ₀ =ᶠ[𝓝[closure (Z1 P.R₀)] z] fun _=>(0:ℝ):=hev.filter_mono nhdsWithin_le_nhds
    rw [gf.fderivWithin_eq hψ₀_z];simp [(hasFDerivWithinAt_const (0:ℝ) z (closure (Z1 P.R₀))).fderivWithin (hn z hz_cl)]
  · dsimp [dψ₀Cl];rw [fderivWithin_zero_of_notMem_closure (by rwa [closure_closure])];simp
 let r₁' : ℝ:=r₁ + (P.R₀ - (r₁ + ∑ ℓ : Fin q,|hs ℓ|)) / 2
 have hr₁'_gt:r₁ < r₁' := by dsimp [r₁'];linarith
 have hr₁'_lt:r₁' + ∑ ℓ : Fin q,|hs ℓ| < P.R₀ := by dsimp [r₁'];linarith
 have h6:∀ i j,COn (fun z=>P.G i j z*duCl j z) (closure (Z1 P.R₀)) :=
  fun i j=>((P.hGa i j).continuousOn.mono P.hUs).mul (he j)
 have g7:∫ z in Z1 P.R₀,∑ i:F1 m,∑ j:F1 m,P.G i j z*Z0 j P.uT z*Z0 i (Zx ks hs ψ₀) z=∑ i:F1 m,∑ j:F1 m,∫ z in Z1 P.R₀,(P.G i j z*duCl j z)*Zx ks hs (dψ₀Cl i) z:=by
  have g8:∫ z in Z1 P.R₀,∑ i:F1 m,∑ j:F1 m,P.G i j z*Z0 j P.uT z*Z0 i (Zx ks hs ψ₀) z=∫ z in Z1 P.R₀,∑ i:F1 m,∑ j:F1 m,(P.G i j z*duCl j z)*Zx ks hs (dψ₀Cl i) z:=by
   refine sIC (Z4 _ _) fun z hz => ?_
   refine fSC rfl fun i _=>fSC rfl fun j _ => ?_
   rw [h5 j z hz,hψ_pd i z hz];congr 1
   have hw:∀ {p:ℕ} (k' : Fin p->Fin m) (h' : Fin p->ℝ) (g₁ g₂ : P1 m->ℝ) (rs:ℝ),0 < rs->rs+∑ ℓ : Fin p,|h' ℓ| < P.R₀ → (∀ u∈Z1 P.R₀,g₁ u=g₂ u) → (∀ u,(∃ l:Fin m,rs ≤ |u (Fin.castSucc l)|)->g₁ u=0∧g₂ u=0) →
    ∀ u∈Z1 P.R₀,Zx k' h' g₁ u=Zx k' h' g₂ u:=by
    intro p;induction p with
    | zero=>intro _ _ g₁ g₂ _ _ _ heq _ u hu;exact heq u hu
    | succ p ih =>
     intro k' h' g₁ g₂ rs hrs hsm heq hsp u hu;rw [fUS] at hsm
     have go:0 ≤ ∑ l:Fin p,|h' l.succ| := fSN fun _ _=>aN _
     apply ih (fun l=>k' l.succ) (fun l=>h' l.succ) (Zw (k' 0) (h' 0) g₁) (Zw (k' 0) (h' 0) g₂) (rs+|h' 0|) (by linarith [aN (h' 0)]) (by linarith) ?_ ?_ u hu
     · intro v hv;dsimp [Zw];rw [heq v hv]
       by_cases hvm:v - h' 0•Zc (Fin.castSucc (k' 0))∈Z1 P.R₀
       · rw [heq _ hvm]
       · have hy:rs ≤ |(v - h' 0•Zc (Fin.castSucc (k' 0))) (Fin.castSucc (k' 0))| := by
          by_contra hlt;push_neg at hlt;apply hvm;intro l
          refine Fin.lastCases ?_ ?_ l
          · have hl:=hv (Fin.last m);dsimp [Z1,Ze] at hl ⊢
            simp only [if_pos rfl,pSB,pSA,sEM,Zh (cSn (k' 0)).symm,mZ,sub_zero] at hl ⊢;exact hl
          · intro k;have hl:=hv (Fin.castSucc k);dsimp [Z1,Ze] at hl ⊢
            simp only [cSn,if_false,pSB,pSA,sEM] at hl ⊢
            by_cases hkk:k=k' 0
            · subst hkk
              simp only [pSB,pSA,sEM,Zl,mul_one] at hlt ⊢
              exact abs_lt.mp (by linarith [aN (h' 0)])
            · have hne:Fin.castSucc k ≠ Fin.castSucc (k' 0):=fun e=>hkk (Fin.castSucc_inj.mp e)
              simp only [Zh hne,mZ,sub_zero];exact hl
         have hz0:=hsp _ ⟨k' 0,hy⟩;rw [hz0.1,hz0.2]
     · intro v ⟨l,hl⟩
       have hz1:=hsp v ⟨l,by linarith [aN (h' 0)]⟩
       have hz2:g₁ (v - h' 0•Zc (Fin.castSucc (k' 0)))=0∧g₂ (v - h' 0•Zc (Fin.castSucc (k' 0)))=0:=by
        apply hsp;refine ⟨l,?_⟩
        by_cases hlk:l=k' 0
        · subst hlk;simp only [pSB,pSA,sEM,Zl,mul_one]
          linarith [abs_sub_abs_le_abs_sub (v (Fin.castSucc (k' 0))) (h' 0)]
        · have hne:Fin.castSucc l ≠ Fin.castSucc (k' 0):=fun e=>hlk (Fin.castSucc_inj.mp e)
          simp only [pSB,pSA,sEM,Zh hne,mZ,sub_zero]
          linarith [aN (h' 0)]
       simp [Zw,hz1.1,hz1.2,hz2.1,hz2.2]
   exact hw ks hs (Z0 i ψ₀) (dψ₀Cl i) r₁' (by linarith) hr₁'_lt (fun u hu=>(hdψ₀Cl_open i u hu).symm) (fun u ⟨k,hk⟩=>hdψ₀_supp i u (Or.inl ⟨k,by linarith⟩)) z hz
  rw [g8]
  have h7:∀ i j,IOn (fun z=>(P.G i j z*duCl j z)*Zx ks hs (dψ₀Cl i) z) (Z1 P.R₀):=by
   intro i j
   have gp:∀ {p:ℕ} (k' : Fin p->Fin m) (h' : Fin p->ℝ) {rs:ℝ}
    (hrs:0 < rs) (hsm:rs+∑ ℓ : Fin p,|h' ℓ| < P.R₀) {g:P1 m->ℝ},
    COn g (closure (Z1 P.R₀)) →
    (∀ u,(∃ l:Fin m,rs ≤ |u (Fin.castSucc l)|)->g u=0) →
    COn (Zx k' h' g) (closure (Z1 P.R₀)):=by
    intro p;induction p with
    | zero=>intro _ _ _ _ _ _ hg _;exact hg
    | succ p ih =>
     intro k' h' rs hrs hsm g hg hsp;rw [fUS] at hsm
     have go:0 ≤ ∑ l:Fin p,|h' l.succ| := fSN fun _ _=>aN _
     have gg:COn (Zw (k' 0) (h' 0) g) (closure (Z1 P.R₀)):=by
      let v:=h' 0•Zc (Fin.castSucc (k' 0))
      have hsh:COn (fun u=>g (u - v)) (closure (Z1 P.R₀)):=by
       intro u hu
       by_cases hy:rs < |u (Fin.castSucc (k' 0)) - h' 0|
       · have ha:IsOpen ({x:P1 m | rs < |x (Fin.castSucc (k' 0)) - h' 0|}) :=
          isOpen_Ioi.preimage (continuous_abs.comp ((ePr (Fin.castSucc (k' 0))).continuous.sub cC))
         have hev:(fun x=>g (x - v)) =ᶠ[𝓝 u] fun _=>(0:ℝ):=by
          filter_upwards [ha.mem_nhds hy] with x hx
          exact hsp _ ⟨k' 0,by simpa [v,pSB,pSA] using lL (Set.mem_Ioi.mp hx)⟩
         exact (continuousAt_const.congr hev.symm).continuousWithinAt
       · push_neg at hy
         have ha:IsOpen ({x:P1 m | |x (Fin.castSucc (k' 0)) - h' 0| < P.R₀}) :=
          isOpen_Iio.preimage (continuous_abs.comp ((ePr (Fin.castSucc (k' 0))).continuous.sub cC))
         have hlt:|u (Fin.castSucc (k' 0)) - h' 0| < P.R₀ := by linarith [aN (h' 0)]
         let S:=closure (Z1 P.R₀) ∩ {x | |x (Fin.castSucc (k' 0)) - h' 0| < P.R₀}
         have g3:MapsTo (fun x=>x - v) S (closure (Z1 P.R₀)):=by
          intro x ⟨hx_cl,hx_lt⟩;unfold Z1 at hx_cl ⊢;rw [Zb hj] at hx_cl ⊢;intro l
          refine Fin.lastCases ?_ ?_ l
          · have hl:=hx_cl (Fin.last m)
            simp only [v,if_pos rfl,pSB,pSA,sEM,Zh (cSn (k' 0)).symm,mZ,sub_zero] at hl ⊢;exact hl
          · intro k;have hl:=hx_cl (Fin.castSucc k)
            simp only [v,cSn,if_false,pSB,pSA,sEM] at hl ⊢
            by_cases hkk:k=k' 0
            · subst hkk;simp only [Zl,mul_one];exact ioS (abs_lt.mp hx_lt)
            · have hne:Fin.castSucc k ≠ Fin.castSucc (k' 0):=fun e=>hkk (Fin.castSucc_inj.mp e)
              simp only [Zh hne,mZ,sub_zero];exact hl
         have g9:Continuous (fun x:P1 m=>x - v):=by fun_prop
         exact ((hg _ (g3 ⟨hu,hlt⟩)).comp (f:=fun x=>x - v) g9.continuousWithinAt g3).mono_of_mem_nhdsWithin
          (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ha.mem_nhds hlt)))
      exact (hsh.sub hg).div_const (h' 0)
     have gh:∀ u,(∃ l:Fin m,rs+|h' 0| ≤ |u (Fin.castSucc l)|)->Zw (k' 0) (h' 0) g u=0:=by
      intro u ⟨l,hl⟩;dsimp [Zw]
      rw [hsp u ⟨l,by linarith [aN (h' 0)]⟩]
      have h2:g (u - h' 0•Zc (Fin.castSucc (k' 0)))=0:=by
       apply hsp;refine ⟨l,?_⟩
       by_cases hlk:l=k' 0
       · subst hlk;simp only [pSB,pSA,sEM,Zl,mul_one]
         linarith [abs_sub_abs_le_abs_sub (u (Fin.castSucc (k' 0))) (h' 0)]
       · have hne:Fin.castSucc l ≠ Fin.castSucc (k' 0):=fun e=>hlk (Fin.castSucc_inj.mp e)
         simp only [pSB,pSA,sEM,Zh hne,mZ,sub_zero]
         linarith [aN (h' 0)]
      rw [h2,sub_self,zero_div]
     exact ih (fun l=>k' l.succ) (fun l=>h' l.succ) (by linarith [aN (h' 0)]) (by linarith) gg gh
   have hh:=gp ks hs (by linarith) hr₁'_lt (hdψ₀Cl_cont i) (fun u ⟨k,hk⟩=>(hdψ₀_supp i u (Or.inl ⟨k,by linarith⟩)).2)
   exact (((h6 i j).mul hh).integrableOn_compact gn).mono_set sC
  rw [iFS _ fun i _=>iFM _ fun j _=>h7 i j]
  refine fSC rfl fun i _=>iFS _ fun j _=>h7 i j
 rw [g7]
 have ga:∀ i j,∫ z in Z1 P.R₀,(P.G i j z*duCl j z)*Zx ks hs (dψ₀Cl i) z=∑ S:Finset (Fin q),∫ z in Z1 r₁,Z9 Sᶜ ks hs (P.G i j) (Zf S ks hs z)*Z0 j (Z9 S ks hs P.uT) z*((η z)^2*Z0 i w z+2 * η z*Z0 i η z*w z):=by
  intro i j
  rw [Wg ks hs (r₁ := r₁') (by linarith) hr₁'_lt (h6 i j) (hdψ₀Cl_cont i) (fun u ⟨k,hk⟩=>(hdψ₀_supp i u (Or.inl ⟨k,by linarith⟩)).2)]
  have hf:Z1 (m:=m) r₁ ⊆ Z1 (m:=m) P.R₀ := fun z hz l=>by
   have hl:=hz l;dsimp [Z1,Ze] at hl ⊢
   split_ifs at hl ⊢ <;> constructor <;> linarith [hl.1,hl.2]
  have gq:∫ z in Z1 P.R₀,Z8 ks hs (fun z=>P.G i j z*duCl j z) z*dψ₀Cl i z=∫ z in Z1 r₁,Z8 ks hs (fun z=>P.G i j z*duCl j z) z*dψ₀Cl i z:=by
   refine sAE (Z4 _ _).nullMeasurableSet hf ?_
   have h8:∀ z∈Z1 P.R₀,z ∉ closure (Z1 r₁)->dψ₀Cl i z=0:=by
    intro z hz hnot
    have gr:(∃ k:Fin m,r₁ < |z (Fin.castSucc k)|)∨z (Fin.last m) < -r₁ := by
     by_contra hall;push_neg at hall;apply hnot
     unfold Z1;rw [Zb h3];intro l;refine Fin.lastCases ?_ ?_ l
     · have hm:=hz (Fin.last m);simp only [if_pos rfl] at hm ⊢;exact ⟨hall.2,lL hm.2⟩
     · intro k;simp only [cSn,if_false];exact abs_le.mp (hall.1 k)
    exact (hdψ₀_supp i z gr).2
   have ho:∀ z∈Z1 P.R₀ \ Z1 r₁,dψ₀Cl i z=0:=by
    intro z ⟨hzR,hzn1⟩
    by_cases hcl:z∈closure (Z1 r₁)
    · have hb:¬ (∀ l,z l∈Set.Ioo (-r₁) (if l=Fin.last m then 0 else r₁)):=hzn1
      push_neg at hb;obtain ⟨l,hl⟩:=hb
      have gb:=hcl;unfold Z1 at gb;rw [Zb h3] at gb;have hp:=gb l;let dir:P1 m:=if z l = -r₁ then -(Zc l) else Zc l
      let seq:ℕ->P1 m:=fun n=>z+((P.R₀ - r₁) / (2*((n:ℝ)+2)))•dir
      have gc:Tendsto seq atTop (𝓝 z):=by
       have h0:Tendsto (fun n:ℕ=>(P.R₀ - r₁) / (2*((n:ℝ)+2))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop (by norm_num:(0:ℝ) < 2) (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
       simpa [seq] using tendsto_const_nhds.add (h0.smul_const dir)
      have hq:∀ n,seq n∈Z1 P.R₀ ∧ seq n ∉ closure (Z1 r₁):=by
       intro n;set ε := (P.R₀ - r₁) / (2*((n:ℝ)+2));have hε_pos:0 < ε := div_pos (by linarith) (by positivity)
       have hε_lt : ε < (P.R₀ - r₁) / 2:=by
        dsimp [ε];rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have:(1:ℝ) < (n:ℝ)+2:=by linarith [nCN (α := ℝ) n]
        nlinarith
       have g0:z (Fin.last m) < 0:=by have:=hzR (Fin.last m);simp only [if_pos rfl] at this;exact this.2
       have g4:z l = -r₁ ∨ (l ≠ Fin.last m∧z l=r₁):=by
        by_cases hlm:l=Fin.last m
        · subst hlm;simp only [if_pos rfl,Set.mem_Ioo,Set.mem_Icc] at hl hp
          left;by_contra hne;exact hl ⟨lt_of_le_of_ne hp.1 (Ne.symm hne),g0⟩
        · simp only [hlm,if_false,Set.mem_Ioo,Set.mem_Icc] at hl hp
          by_cases h1:z l = -r₁
          · exact Or.inl h1
          · refine Or.inr ⟨hlm,?_⟩
            by_contra hne
            exact hl ⟨lt_of_le_of_ne hp.1 (Ne.symm h1),lt_of_le_of_ne hp.2 hne⟩
       constructor
       · intro l';dsimp [Z1,Ze]
         by_cases hjl:l' = l
         · subst hjl;rcases g4 with hneg | ⟨hlm,hpos⟩
           · simp only [seq,dir,if_pos hneg,smul_neg,pAA,PiLp.neg_apply,pSA,sEM,Zl,mul_one,hneg]
             split_ifs <;> constructor <;> linarith
           · have hne:z l' ≠ -r₁ := by linarith
             simp only [seq,dir,if_neg hne,pAA,pSA,sEM,Zl,mul_one,hpos,hlm,if_false]
             constructor <;> linarith
         · have gi:dir l' = 0:=by dsimp [dir];split_ifs <;> simp [hjl]
           simpa [seq,pAA,pSA,gi] using hzR l'
       · intro hcl_s;unfold Z1 at hcl_s;rw [Zb h3] at hcl_s
         have g1:=hcl_s l
         rcases g4 with hneg | ⟨hlm,hpos⟩
         · simp only [seq,dir,if_pos hneg,smul_neg,pAA,PiLp.neg_apply,pSA,sEM,Zl,mul_one,hneg,Set.mem_Icc] at g1
           linarith [g1.1]
         · have hne:z l ≠ -r₁ := by linarith
           simp only [seq,dir,if_neg hne,pAA,pSA,sEM,Zl,mul_one,hpos,hlm,if_false,Set.mem_Icc] at g1
           linarith [g1.2]
      have g2:ContinuousAt (dψ₀Cl i) z :=
       (hdψ₀Cl_cont i).continuousAt (fMS ((Yk P.R₀).mem_nhds hzR) sC)
      have ht0:Tendsto (fun n=>dψ₀Cl i (seq n)) atTop (𝓝 0) :=
       tendsto_const_nhds.congr fun n=>(h8 (seq n) (hq n).1 (hq n).2).symm
      exact tendsto_nhds_unique (g2.tendsto.comp gc) ht0
    · exact h8 z hzR hcl
   exact ae_of_all _ fun z hz=>by rw [ho z hz,mZ]
  rw [gq]
  have hc:∫ z in Z1 r₁,Z8 ks hs (fun z=>P.G i j z*duCl j z) z*dψ₀Cl i z=∫ z in Z1 r₁,∑ S:Finset (Fin q),Z9 Sᶜ ks hs (P.G i j) (Zf S ks hs z)*Z0 j (Z9 S ks hs P.uT) z*((η z)^2*Z0 i w z+2 * η z*Z0 i η z*w z):=by
   refine sIC (Z4 _ _) fun z hz => ?_
   rw [V6 ks hs (P.G i j) (duCl j) z,Finset.sum_mul]
   have hdψ_val:dψ₀Cl i z=(η z)^2*Z0 i w z+2 * η z*Z0 i η z*w z:=by
    rw [hdψ₀Cl_open i z (hf hz)]
    have gd:z∈Z1 (r₁ + δ / 4):=fun l=>by
     have hl:=hz l;dsimp [Z1,Ze] at hl ⊢
     split_ifs at hl ⊢ <;> constructor <;> linarith [hl.1,hl.2]
    have hdw:DAt ℝ w z :=
     (h4.contDiffAt (fMS ((Yk (r₁ + δ / 4)).mem_nhds gd) sC)).differentiableAt (by simp)
    have hdη : DAt ℝ η z:=hη_cd.differentiable (by simp) z
    have hdη2:DAt ℝ (fun u=>(η u)^2) z:=by
     have:(fun u=>(η u)^2)=fun u => η u * η u:=funext fun u=>sq (η u)
     rw [this];exact hdη.fun_mul hdη
    have h1:=Wa i hdη2 hdw
    have h2:Z0 i (fun u=>(η u)^2) z=2 * η z*Z0 i η z:=by
     have:(fun u=>(η u)^2)=fun u => η u * η u:=funext fun u=>sq (η u)
     rw [this,Wa i hdη hdη];ring
    dsimp [ψ₀];rw [h1,h2];ring
   rw [hdψ_val]
   refine fSC rfl fun S _ => ?_
   congr 2
   obtain ⟨ks',hs',hfn,_,hsum'⟩:=Y7 S ks hs
   rw [hfn (duCl j),hfn P.uT]
   have g5:r₁ + ∑ ℓ : Fin S.card,|hs' ℓ| ≤ P.R₀ := by
    rw [hsum'];linarith [Finset.sum_le_univ_sum_of_nonneg (s:=S) fun (ℓ : Fin q)=>aN (hs ℓ)]
   rw [Xg ks' hs' j hr₁ g5 (P.hC1.mono sC) z hz]
   have ht:∀ {p:ℕ} (k' : Fin p->Fin m) (h' : Fin p->ℝ) {r' : ℝ},0 < r' -> r' + ∑ ℓ : Fin p,|h' ℓ| ≤ P.R₀ -> ∀ u∈Z1 r',Z8 k' h' (duCl j) u=Z8 k' h' (Z0 j P.uT) u:=by
    intro p;induction p with
    | zero =>
     intro _ _ r' _ hle u hu;simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero] at hle
     exact h5 j u fun l=>by
      have hl:=hu l;dsimp [Z1,Ze] at hl ⊢
      split_ifs at hl ⊢ <;> constructor <;> linarith [hl.1,hl.2]
    | succ p ih =>
     intro k' h' r' hr' hle u hu;rw [fUS] at hle;simp only [Z8,Yg]
     rw [ih (fun l=>k' l.succ) (fun l=>h' l.succ) (r' := r' + |h' 0|) (by linarith [aN (h' 0)]) (by linarith) _ (Xd (k' 0) le_rfl hu),ih (fun l=>k' l.succ) (fun l=>h' l.succ) (r' := r' + |h' 0|) (by linarith [aN (h' 0)]) (by linarith) u fun l=>by
      have hl:=hu l;dsimp [Z1,Ze] at hl ⊢
      split_ifs at hl ⊢ <;> constructor <;> linarith [hl.1,hl.2,aN (h' 0)]]
   exact ht ks' hs' hr₁ g5 z hz
  rw [hc]
  refine iFS _ fun S _ => ?_
  have gs:=Yd ks hs S hr₁ P.hR₀ g6 ((P.hGa i j).continuousOn.mono P.hUs)
  obtain ⟨ks2,hs2,gu,_,gm⟩:=Y7 S ks hs
  have gj:CDO ℝ 1 (Z9 S ks hs P.uT) (closure (Z1 r₁)):=by
   rw [gu P.uT]
   exact Y6 ks2 hs2 hr₁ (by rw [gm];linarith [Finset.sum_le_univ_sum_of_nonneg (s:=S) fun (ℓ : Fin q)=>aN (hs ℓ)]) P.hC1
  have gk:COn (fun z=>fderivWithin ℝ (Z9 S ks hs P.uT) (closure (Z1 r₁)) z (Zc j)) (closure (Z1 r₁)) :=
   (gj.continuousOn_fderivWithin (Y0 h3) le_rfl).clm_apply cOC
  have h9:Z1 (m:=m) r₁ ⊆ Z1 (m:=m) (r₁ + δ / 4):=fun z hz l=>by
   have hl:=hz l;dsimp [Z1,Ze] at hl ⊢
   split_ifs at hl ⊢ <;> constructor <;> linarith [hl.1,hl.2]
  have gl:COn (fun z=>fderivWithin ℝ w (closure (Z1 r₁)) z (Zc i)) (closure (Z1 r₁)) :=
   ((h4.mono (cM h9)).continuousOn_fderivWithin
    (Y0 h3) le_rfl).clm_apply cOC
  have gt:COn w (closure (Z1 r₁)) :=
   h4.continuousOn.mono (cM h9)
  have hηd_c:Continuous (Z0 i η) :=
   continuousOn_univ.mp (Zd i isOpen_univ hη_cd.contDiffOn).continuousOn
  have hi:COn (fun z =>
   Z9 Sᶜ ks hs (P.G i j) (Zf S ks hs z)*(fderivWithin ℝ (Z9 S ks hs P.uT) (closure (Z1 r₁)) z (Zc j))*((η z)^2*(fderivWithin ℝ w (closure (Z1 r₁)) z (Zc i))+2 * η z*Z0 i η z*w z)) (closure (Z1 r₁)) :=
   (gs.mul gk).mul (((hη_cd.continuous.pow 2).continuousOn.mul gl).add (((continuous_const.mul hη_cd.continuous).mul hηd_c).continuousOn.mul gt))
  refine ((hi.integrableOn_compact ge).mono_set sC).congr_fun (fun z hz => ?_) (Z4 _ _)
  have hnh:closure (Z1 r₁) ∈ 𝓝 z :=
   fMS ((Yk r₁).mem_nhds hz) sC
  simp only [Z0,fderivWithin_of_mem_nhds hnh]
 simp_rw [ga]
 exact (fSC rfl fun _ _=>Finset.sum_comm).trans Finset.sum_comm
private lemma Wx {m q:ℕ} (P:Zo m)
 (ks:Fin q->Fin m) (hs:Fin q->ℝ) {r₁ δ : ℝ}
 (hr₁ : 0 < r₁) (hδ : 0 < δ) (hsum:r₁ + δ / 2 < P.R₀) (hsum_h:∑ ℓ : Fin q,|hs ℓ| < δ / 4)
 {η : P1 m->ℝ} (hη_cd:ContDiff ℝ (⊤ : ℕ∞) η)
 (hη_zero_out:∀ z:P1 m,((∃ k:Fin m,r₁ ≤ |z (Fin.castSucc k)|)∨z (Fin.last m) ≤ -r₁) -> η z=0)
 (hψ₀_C1:CDO ℝ 1 (fun z=>(η z)^2*Z8 ks hs P.uT z) (closure (Z1 P.R₀))) :
 ∫ z' in Z5 P.R₀,P.c z' * P.uT (Z6 z' 0)*Zx ks hs (fun z=>(η z)^2*Z8 ks hs P.uT z) (Z6 z' 0)=∑ S:Finset (Fin q),∫ z in Z1 r₁,Z9 Sᶜ ks hs (Zp P.c) (Zf S ks hs z)*(Z0 (Fin.last m) (Z9 S ks hs P.uT) z*(η z)^2*Z8 ks hs P.uT z +
  Z9 S ks hs P.uT z*(2 * η z*Z0 (Fin.last m) η z)*Z8 ks hs P.uT z +
  Z9 S ks hs P.uT z*(η z)^2*Z0 (Fin.last m) (Z8 ks hs P.uT) z):=by
 let w:P1 m->ℝ:=Z8 ks hs P.uT
 let ψ₀ : P1 m->ℝ:=fun z=>(η z)^2*w z
 have h7:r₁ + ∑ ℓ : Fin q,|hs ℓ| < P.R₀ := by linarith
 have hn:∀ i:F1 m,-r₁ < (if i=Fin.last m then 0 else r₁):=by
  intro i;split_ifs <;> linarith
 have h3:CDO ℝ 1 w (closure (Z1 (r₁ + δ / 4))) :=
  Y6 ks hs (by linarith) (by linarith) P.hC1
 have hψ₀_supp:∀ z:P1 m,((∃ k:Fin m,r₁ ≤ |z (Fin.castSucc k)|)∨z (Fin.last m) ≤ -r₁) -> ψ₀ z=0 :=
  fun z hz=>by simp [ψ₀,hη_zero_out z hz]
 have hf:COn (fun z' : Pt m=>Zp P.c (Z6 z' 0)*P.uT (Z6 z' 0)) (closure (Z5 P.R₀)):=by
  refine ((P.hca.continuousOn.mono P.hU_c_sub).mul (P.hC1.continuousOn.comp Yf.continuousOn (Ys P.hR₀))).congr fun z' _=>by simp
 have hcont_ψ₀ : COn (fun z' : Pt m => ψ₀ (Z6 z' 0)) (closure (Z5 P.R₀)) :=
  hψ₀_C1.continuousOn.comp Yf.continuousOn (Ys P.hR₀)
 have hg:=X5 ks hs hr₁ h7 (f:=fun z=>Zp P.c z*P.uT z) (g := ψ₀) hf hcont_ψ₀ (fun z' ⟨k,hk⟩=>hψ₀_supp (Z6 z' 0) (Or.inl ⟨k,by simpa using hk⟩))
 have hh:∫ z' in Z5 P.R₀,P.c z' * P.uT (Z6 z' 0)*Zx ks hs ψ₀ (Z6 z' 0)=∫ z' in Z5 P.R₀,(Zp P.c (Z6 z' 0)*P.uT (Z6 z' 0))*Zx ks hs ψ₀ (Z6 z' 0) :=
  sIC (Z4 _ _) fun z' _=>by simp
 rw [hh,hg]
 have ho:Z5 (d:=m) r₁ ⊆ Z5 P.R₀ := fun z' hz' k =>
  ⟨by linarith [(hz' k).1],by linarith [(hz' k).2]⟩
 have hi:∫ z' in Z5 P.R₀,Z8 ks hs (fun z=>Zp P.c z*P.uT z) (Z6 z' 0) * ψ₀ (Z6 z' 0)=∫ z' in Z5 r₁,Z8 ks hs (fun z=>Zp P.c z*P.uT z) (Z6 z' 0) * ψ₀ (Z6 z' 0):=by
  refine sAE (Z4 _ _).nullMeasurableSet ho (ae_of_all _ fun z' ⟨_,hzn1⟩ => ?_)
  have hx:∃ k:Fin m,r₁ ≤ |z' k| := by
   by_contra hall;push_neg at hall;apply hzn1;intro k;exact abs_lt.mp (hall k)
  obtain ⟨k,hk⟩:=hx
  rw [hψ₀_supp (Z6 z' 0) (Or.inl ⟨k,by simpa using hk⟩),mZ]
 rw [hi];have h0:=Ys (m:=m) hr₁
 have ha:∫ z' in Z5 r₁,Z8 ks hs (fun z=>Zp P.c z*P.uT z) (Z6 z' 0) * ψ₀ (Z6 z' 0)=∑ S:Finset (Fin q),∫ z' in Z5 r₁,Z9 Sᶜ ks hs (Zp P.c) (Zf S ks hs (Z6 z' 0))*Z9 S ks hs P.uT (Z6 z' 0)*(η (Z6 z' 0))^2*w (Z6 z' 0):=by
  have hp:∫ z' in Z5 r₁,Z8 ks hs (fun z=>Zp P.c z*P.uT z) (Z6 z' 0) * ψ₀ (Z6 z' 0)=∫ z' in Z5 r₁,∑ S:Finset (Fin q),Z9 Sᶜ ks hs (Zp P.c) (Zf S ks hs (Z6 z' 0))*Z9 S ks hs P.uT (Z6 z' 0)*(η (Z6 z' 0))^2*w (Z6 z' 0):=by
   refine sIC (Z4 _ _) fun z' _ => ?_
   rw [V6 ks hs (Zp P.c) P.uT (Z6 z' 0),Finset.sum_mul]
   exact fSC rfl fun S _=>by dsimp [ψ₀];ring
  rw [hp]
  refine iFS _ fun S _ => ?_
  have hy:=Yd ks hs S hr₁ P.hR₀ h7 (X7 P)
  obtain ⟨ks2,hs2,hu,_,hm⟩:=Y7 S ks hs
  have hv:CDO ℝ 1 (Z9 S ks hs P.uT) (closure (Z1 r₁)):=by
   rw [hu P.uT]
   exact Y6 ks2 hs2 hr₁ (by rw [hm];linarith [Finset.sum_le_univ_sum_of_nonneg (s:=S) fun (ℓ : Fin q)=>aN (hs ℓ)]) P.hC1
  have hb:Z1 (m:=m) r₁ ⊆ Z1 (m:=m) (r₁ + δ / 4):=fun z hz l=>by
   have hl:=hz l;dsimp [Z1,Ze] at hl ⊢
   split_ifs at hl ⊢ <;> constructor <;> linarith [hl.1,hl.2]
  have h8:COn (fun z' : Pt m =>
   Z9 Sᶜ ks hs (Zp P.c) (Zf S ks hs (Z6 z' 0))*Z9 S ks hs P.uT (Z6 z' 0)*(η (Z6 z' 0))^2*w (Z6 z' 0))
   (closure (Z5 r₁)) :=
   (((hy.comp Yf.continuousOn h0).mul (hv.continuousOn.comp Yf.continuousOn h0)).mul ((hη_cd.continuous.pow 2).comp Yf).continuousOn).mul ((h3.continuousOn.mono (cM hb)).comp Yf.continuousOn h0)
  exact (h8.integrableOn_compact (Zj (fun _=>by linarith:∀ _:Fin m,-r₁ < r₁))).mono_set sC
 rw [ha]
 refine fSC rfl fun S _ => ?_
 let aS:P1 m->ℝ:=fun z=>Z9 Sᶜ ks hs (Zp P.c) (Zf S ks hs z)
 let vS:P1 m->ℝ:=Z9 S ks hs P.uT
 have he:∀ (z:P1 m) (s:ℝ),aS (z+s•Zc (Fin.last m))=aS z:=by
  have g0:∀ {p:ℕ} (k' : Fin p->Fin m) (h' : Fin p->ℝ) (u:P1 m) (s:ℝ),Z8 k' h' (Zp P.c) (u+s•Zc (Fin.last m))=Z8 k' h' (Zp P.c) u:=by
   intro p;induction p with
   | zero=>intro _ _ u s;dsimp [Z8,Zp];congr 1;ext k;simp [X9,cSn]
   | succ p ih=>intro k' h' u s;simp only [Z8,Yg];rw [add_right_comm,ih,ih]
  intro z s
  obtain ⟨ks1,hs1,g3,_,_⟩:=Y7 Sᶜ ks hs
  dsimp [aS];rw [g3 (Zp P.c)]
  have hsh:Zf S ks hs (z+s•Zc (Fin.last m))=Zf S ks hs z+s•Zc (Fin.last m):=by
   dsimp [Zf];abel
  rw [hsh,g0]
 have h4:COn aS (closure (Z1 r₁)) :=
  Yd ks hs S hr₁ P.hR₀ h7 (X7 P)
 obtain ⟨ks2,hs2,hu,_,hm⟩:=Y7 S ks hs
 have h1:CDO ℝ 1 vS (closure (Z1 r₁)):=by
  dsimp [vS];rw [hu P.uT]
  exact Y6 ks2 hs2 hr₁ (by rw [hm];linarith [Finset.sum_le_univ_sum_of_nonneg (s:=S) fun (ℓ : Fin q)=>aN (hs ℓ)]) P.hC1
 have h9:Z1 (m:=m) r₁ ⊆ Z1 (m:=m) (r₁ + δ / 4):=fun z hz l=>by
  have hl:=hz l;dsimp [Z1,Ze] at hl ⊢
  split_ifs at hl ⊢ <;> constructor <;> linarith [hl.1,hl.2]
 have h5:CDO ℝ 1 w (closure (Z1 r₁)) :=
  h3.mono (cM h9)
 have hj:UniqueDiffOn ℝ (closure (Z1 r₁)):=Y0 hn
 let h2:P1 m->ℝ:=fun z=>fderivWithin ℝ vS (closure (Z1 r₁)) z (Zc (Fin.last m))
 let h6:P1 m->ℝ:=fun z=>fderivWithin ℝ w (closure (Z1 r₁)) z (Zc (Fin.last m))
 have hq:COn h2 (closure (Z1 r₁)) :=
  (h1.continuousOn_fderivWithin hj le_rfl).clm_apply cOC
 have hw:COn h6 (closure (Z1 r₁)) :=
  (h5.continuousOn_fderivWithin hj le_rfl).clm_apply cOC
 have hηd_c:Continuous (Z0 (Fin.last m) η) :=
  continuousOn_univ.mp (Zd (Fin.last m) isOpen_univ hη_cd.contDiffOn).continuousOn
 have g1:=Xy hr₁ (w:=fun z=>aS z*vS z*(η z)^2*w z) (w' := fun z=>aS z*(h2 z*(η z)^2*w z+vS z*(2 * η z*Z0 (Fin.last m) η z)*w z+vS z*(η z)^2*h6 z)) (((h4.mul h1.continuousOn).mul (hη_cd.continuous.pow 2).continuousOn).mul h5.continuousOn)
  (h4.mul (((hq.mul (hη_cd.continuous.pow 2).continuousOn).mul h5.continuousOn).add ((h1.continuousOn.mul ((continuous_const.mul hη_cd.continuous).mul hηd_c).continuousOn).mul h5.continuousOn) |>.add ((h1.continuousOn.mul (hη_cd.continuous.pow 2).continuousOn).mul hw)))
  (fun z hz=>by
   have hnh:closure (Z1 r₁) ∈ 𝓝 z :=
    fMS ((Yk r₁).mem_nhds hz) sC
   have hl:HDA (fun t:ℝ=>z+(t - z (Fin.last m))•Zc (Fin.last m)) (Zc (Fin.last m)) (z (Fin.last m)):=by
    simpa using (((hasDerivAt_id (z (Fin.last m))).sub_const _).smul_const (Zc (Fin.last m))).const_add z
   have hz0:z+(z (Fin.last m) - z (Fin.last m))•Zc (Fin.last m)=z:=by simp
   have hdv:HDA (fun t=>vS (z+(t - z (Fin.last m))•Zc (Fin.last m))) (h2 z) (z (Fin.last m)):=by
    have hda:=(h1.contDiffAt hnh).differentiableAt (by simp)
    have hfd:HasFDerivAt vS (fderiv ℝ vS z) (z+(z (Fin.last m) - z (Fin.last m))•Zc (Fin.last m)):=by
     rw [hz0];exact hda.hasFDerivAt
    have hc:HDA (fun t=>vS (z+(t - z (Fin.last m))•Zc (Fin.last m))) ((fderiv ℝ vS z) (Zc (Fin.last m))) (z (Fin.last m)) :=
     hfd.comp_hasDerivAt (z (Fin.last m)) hl
    dsimp [h2];rwa [fderivWithin_of_mem_nhds hnh]
   have hdw:HDA (fun t=>w (z+(t - z (Fin.last m))•Zc (Fin.last m))) (h6 z) (z (Fin.last m)):=by
    have hda:=(h5.contDiffAt hnh).differentiableAt (by simp)
    have hfd:HasFDerivAt w (fderiv ℝ w z) (z+(z (Fin.last m) - z (Fin.last m))•Zc (Fin.last m)):=by
     rw [hz0];exact hda.hasFDerivAt
    have hc:HDA (fun t=>w (z+(t - z (Fin.last m))•Zc (Fin.last m))) ((fderiv ℝ w z) (Zc (Fin.last m))) (z (Fin.last m)) :=
     hfd.comp_hasDerivAt (z (Fin.last m)) hl
    dsimp [h6];rwa [fderivWithin_of_mem_nhds hnh]
   have hdη : HDA (fun t => η (z+(t - z (Fin.last m))•Zc (Fin.last m))) (Z0 (Fin.last m) η z) (z (Fin.last m)):=by
    have hda:=hη_cd.differentiable (by simp) z
    have hfd:HasFDerivAt η (fderiv ℝ η z) (z+(z (Fin.last m) - z (Fin.last m))•Zc (Fin.last m)):=by
     rw [hz0];exact hda.hasFDerivAt
    exact hfd.comp_hasDerivAt (z (Fin.last m)) hl
   have g2:HDA (fun t=>aS (z+(t - z (Fin.last m))•Zc (Fin.last m))) 0 (z (Fin.last m)):=by
    have ht:(fun t=>aS (z+(t - z (Fin.last m))•Zc (Fin.last m)))=fun _=>aS z :=
     funext fun t=>he z _
    rw [ht];exact hasDerivAt_const _ _
   exact (((g2.mul hdv).mul (hdη.pow 2)).mul hdw).congr_deriv (by simp only [Pi.mul_apply,Pi.pow_apply,hz0];ring))
  (fun z' _=>by rw [hη_zero_out _ (Or.inr (by simp))];ring)
 rw [g1]
 refine sIC (Z4 _ _) fun z hz => ?_
 have hnh:closure (Z1 r₁) ∈ 𝓝 z :=
  fMS ((Yk r₁).mem_nhds hz) sC
 simp only [h2,h6,Z0,fderivWithin_of_mem_nhds hnh];rfl
private lemma Wd {m q:ℕ} (P:Zo m)
 (ks:Fin q->Fin m) (hs:Fin q->ℝ) {r₁ δ K₀ A₀ C_η X W₀ W₁ : ℝ}
 (hr₁_pos:0 < r₁) (hδ : 0 < δ) (hK₀ : 1 ≤ K₀) (hA₀ : 1 ≤ A₀) (hCη_pos:0 < C_η)
 (hX_nn:0 ≤ X) (hW₀_nn:0 ≤ W₀) (hCδ_W:(C_η / δ)*W₀ ≤ max 1 C_η * W₁)
 {η : P1 m->ℝ} (hη_cd:ContDiff ℝ (⊤ : ℕ∞) η)
 (hη_01:∀ z,0 ≤ η z ∧ η z ≤ 1) (hη_d:∀ z i,|Z0 i η z| ≤ C_η / δ)
 (hηd_c:∀ i:F1 m,Continuous (Z0 i η))
 (hG_sub_bd:∀ (S:Finset (Fin q)) (i j:F1 m),∀ z∈closure (Z1 r₁),
  |Z9 Sᶜ ks hs (P.G i j) (Zf S ks hs z)| ≤ K₀ * A₀ ^ (q - S.card)*((q - S.card).factorial:ℝ))
 (hG_cm:∀ S i j,aM (fun z=>Z9 Sᶜ ks hs (P.G i j) (Zf S ks hs z)) (volume.restrict (Z1 r₁)))
 (hL2_int_sub:∀ (S:Finset (Fin q)) (j:F1 m),IOn (fun z=>(Z0 j (Z9 S ks hs P.uT) z)^2) (Z1 r₁)∧aM (Z0 j (Z9 S ks hs P.uT)) (volume.restrict (Z1 r₁))∧IOn (fun z=>(Z9 S ks hs P.uT z)^2) (Z1 r₁)∧aM (Z9 S ks hs P.uT) (volume.restrict (Z1 r₁)))
 (hηdw_int:∀ i:F1 m,IOn (fun z=>(η z*Z0 i (Z8 ks hs P.uT) z)^2) (Z1 r₁)∧aM (fun z => η z*Z0 i (Z8 ks hs P.uT) z) (volume.restrict (Z1 r₁)))
 (hηdw_le_X:∀ i:F1 m,Zm r₁ (fun z => η z*Z0 i (Z8 ks hs P.uT) z) ≤ X)
 (hw_L2:IOn (fun z=>(Z8 ks hs P.uT z)^2) (Z1 r₁)∧aM (Z8 ks hs P.uT) (volume.restrict (Z1 r₁)))
 (hW₀_def:W₀ = Zm r₁ (Z8 ks hs P.uT)) :
 let d:ℝ:=((m+1:ℕ):ℝ);let w:P1 m->ℝ:=Z8 ks hs P.uT
 let T_sub:Finset (Fin q)->ℝ:=fun S =>
  A₀ ^ (q - S.card)*((q - S.card).factorial:ℝ)*(Zv r₁ (Z9 S ks hs P.uT)+(1 + δ⁻¹)*Zm r₁ (Z9 S ks hs P.uT))
 let S_sub:ℝ:=∑ S∈Finset.univ.erase (Finset.univ:Finset (Fin q)),T_sub S
 |∑ S∈Finset.univ.erase (Finset.univ:Finset (Fin q)),∑ i:F1 m,∑ j:F1 m,∫ z in Z1 r₁,Z9 Sᶜ ks hs (P.G i j) (Zf S ks hs z)*Z0 j (Z9 S ks hs P.uT) z*((η z)^2*Z0 i w z+2 * η z*Z0 i η z*w z)| ≤
  (2*d^2*K₀ * max 1 C_η * S_sub)*X+(2*d^2*K₀ * max 1 C_η * S_sub)*W₁ := by
 intro d w T_sub S_sub;have h6:∀ S∈Finset.univ.erase (Finset.univ:Finset (Fin q)),
  |∑ i:F1 m,∑ j:F1 m,∫ z in Z1 r₁,Z9 Sᶜ ks hs (P.G i j) (Zf S ks hs z)*Z0 j (Z9 S ks hs P.uT) z*((η z)^2*Z0 i w z+2 * η z*Z0 i η z*w z)| ≤
  2*d^2*K₀ * max 1 C_η * T_sub S*X+2*d^2*K₀ * max 1 C_η * T_sub S*W₁ := by
  intro S _;set cS:ℝ:=K₀ * A₀ ^ (q - S.card)*((q - S.card).factorial:ℝ)
  have h0:0 ≤ cS:=by positivity
  have hij:∀ i j:F1 m,
   |∫ z in Z1 r₁,Z9 Sᶜ ks hs (P.G i j) (Zf S ks hs z)*Z0 j (Z9 S ks hs P.uT) z*((η z)^2*Z0 i w z+2 * η z*Z0 i η z*w z)| ≤
   cS*Zv r₁ (Z9 S ks hs P.uT)*X+2*cS*(C_η / δ)*Zv r₁ (Z9 S ks hs P.uT)*W₀ := by
   intro i j;have hdv:=hL2_int_sub S j
   have h3:∀ z∈Z1 r₁,|Z9 Sᶜ ks hs (P.G i j) (Zf S ks hs z) * η z| ≤ cS :=
    fun z hz=>by
     rw [abs_mul,aON (hη_01 z).1];exact lT (mLO (aN _) (hη_01 z).2) (hG_sub_bd S i j z (sC hz))
   have h7:aM (fun z=>Z9 Sᶜ ks hs (P.G i j) (Zf S ks hs z) * η z) (volume.restrict (Z1 r₁)):=(hG_cm S i j).mul hη_cd.continuous.aestronglyMeasurable
   have h5:∀ z∈Z1 r₁,
    |2*Z9 Sᶜ ks hs (P.G i j) (Zf S ks hs z) * η z*Z0 i η z| ≤ 2*cS*(C_η / δ) :=
    fun z hz=>by
     rw [mul_assoc 2,abs_mul,abs_mul,aOP (by norm_num:(0:ℝ) < 2)];exact mMM (mL (h3 z hz) (by norm_num)) (hη_d z i) (aN _) (by positivity)
   have h8:aM (fun z =>
    2*Z9 Sᶜ ks hs (P.G i j) (Zf S ks hs z) * η z*Z0 i η z)
    (volume.restrict (Z1 r₁)) :=
    ((aestronglyMeasurable_const.mul (hG_cm S i j)).mul hη_cd.continuous.aestronglyMeasurable).mul (hηd_c i).aestronglyMeasurable
   have h1:=Zy h0 h3 h7 hdv.1 (hηdw_int i).1 hdv.2.1 (hηdw_int i).2;have h2:=Zy (by positivity) h5 h8 hdv.1 hw_L2.1 hdv.2.1 hw_L2.2
   have hsp:∫ z in Z1 r₁,Z9 Sᶜ ks hs (P.G i j) (Zf S ks hs z)*Z0 j (Z9 S ks hs P.uT) z*((η z)^2*Z0 i w z+2 * η z*Z0 i η z*w z)=(∫ z in Z1 r₁,(Z9 Sᶜ ks hs (P.G i j) (Zf S ks hs z) * η z)*Z0 j (Z9 S ks hs P.uT) z*(η z*Z0 i w z)) +
    (∫ z in Z1 r₁,(2*Z9 Sᶜ ks hs (P.G i j) (Zf S ks hs z) * η z*Z0 i η z)*Z0 j (Z9 S ks hs P.uT) z*w z):=by
    rw [← iAd h1 h2]
    exact sIC (Z4 _ _) fun z _=>by ring
   rw [hsp];have hw1:=lT (Y2 hr₁_pos h0 h3 h7 hdv.1 (hηdw_int i).1 hdv.2.1 (hηdw_int i).2) (mMM (mL (Yh r₁ _ j) h0) (hηdw_le_X i) (Yc _ _) (mN h0 (Yq _ _)))
   have hw2:|∫ z in Z1 r₁,(2*Z9 Sᶜ ks hs (P.G i j) (Zf S ks hs z) * η z*Z0 i η z)*Z0 j (Z9 S ks hs P.uT) z*w z| ≤ 2*cS*(C_η / δ)*Zv r₁ (Z9 S ks hs P.uT)*W₀ := by
    have h9:=Y2 hr₁_pos (by positivity) h5 h8 hdv.1 hw_L2.1 hdv.2.1 hw_L2.2;rw [← hW₀_def] at h9;exact lT h9 (mR (mL (Yh r₁ _ j) (by positivity)) hW₀_nn)
   exact lT (aAL _ _) (aLA hw1 hw2)
  have h4:A₀ ^ (q - S.card)*((q - S.card).factorial:ℝ)*Zv r₁ (Z9 S ks hs P.uT) ≤ T_sub S:=by
   dsimp [T_sub];exact mL (le_add_of_nonneg_right (mN (by positivity) (Yc _ _))) (by positivity)
  have ha:0 ≤ T_sub S:=by
   dsimp [T_sub];exact mN (by positivity) (aNN (Yq _ _) (mN (by positivity) (Yc _ _)))
  calc
   |∑ i:F1 m,∑ j:F1 m,_|
    ≤ ∑ _i:F1 m,∑ _j:F1 m,(cS*Zv r₁ (Z9 S ks hs P.uT)*X+2*cS*(C_η / δ)*Zv r₁ (Z9 S ks hs P.uT)*W₀) :=
     lT (fAS _ _) (fSLS fun i _=>lT (fAS _ _) (fSLS fun j _=>hij i j))
   _=d^2*K₀ * (A₀ ^ (q - S.card)*((q - S.card).factorial:ℝ)*Zv r₁ (Z9 S ks hs P.uT))*X+2*d^2*K₀ * (A₀ ^ (q - S.card)*((q - S.card).factorial:ℝ)*Zv r₁ (Z9 S ks hs P.uT))*((C_η / δ)*W₀):=by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,d,cS];ring
   _ ≤ 2*d^2*K₀ * max 1 C_η * T_sub S*X+2*d^2*K₀ * max 1 C_η * T_sub S*W₁ := by
    have ht1:d^2*K₀ * (A₀ ^ (q - S.card)*((q - S.card).factorial:ℝ)*Zv r₁ (Z9 S ks hs P.uT))*X ≤ 2*d^2*K₀ * max 1 C_η * T_sub S*X:=by
     have hb:d^2*K₀ ≤ 2*d^2*K₀ * max 1 C_η := by
      have h1:(1:ℝ) ≤ 2*max 1 C_η := by linarith [lML (1:ℝ) C_η]
      have h2:=mL h1 (by positivity:0 ≤ d^2*K₀);linarith
     exact mR (mMM hb h4 (mN (by positivity) (Yq _ _)) (by positivity)) hX_nn
    have ht2:=mMM (mL h4 (by positivity:0 ≤ 2*d^2*K₀)) hCδ_W (mN (by positivity) hW₀_nn) (mN (by positivity) ha)
    have ht2_eq:2*d^2*K₀ * T_sub S*(max 1 C_η * W₁)=2*d^2*K₀ * max 1 C_η * T_sub S*W₁ := by ring
    linarith
 calc
  |∑ S∈Finset.univ.erase (Finset.univ:Finset (Fin q)),_|
   ≤ ∑ S∈Finset.univ.erase (Finset.univ:Finset (Fin q)),(2*d^2*K₀ * max 1 C_η * T_sub S*X+2*d^2*K₀ * max 1 C_η * T_sub S*W₁) :=
    lT (fAS _ _) (fSLS h6)
  _=(2*d^2*K₀ * max 1 C_η * S_sub)*X+(2*d^2*K₀ * max 1 C_η * S_sub)*W₁ := by
   rw [fSA,← Finset.sum_mul,← Finset.sum_mul];dsimp [S_sub];rw [← Finset.mul_sum]
private lemma We {m q:ℕ} (P:Zo m)
 (ks:Fin q->Fin m) (hs:Fin q->ℝ) {r₁ δ K₀ A₀ C_η X W₀ W₁ : ℝ}
 (hr₁_pos:0 < r₁) (hδ : 0 < δ) (hK₀ : 1 ≤ K₀) (hA₀ : 1 ≤ A₀) (hCη_pos:0 < C_η)
 (hW₀_nn:0 ≤ W₀) (hW₀_le_W₁ : W₀ ≤ W₁) (hCδ_W:(C_η / δ)*W₀ ≤ max 1 C_η * W₁)
 {η : P1 m->ℝ} (hη_cd:ContDiff ℝ (⊤ : ℕ∞) η)
 (hη_01:∀ z,0 ≤ η z ∧ η z ≤ 1) (hη_d:∀ z i,|Z0 i η z| ≤ C_η / δ)
 (hηd_c:∀ i:F1 m,Continuous (Z0 i η))
 (hc_sub_bd:∀ (S:Finset (Fin q)),∀ z∈closure (Z1 r₁),
  |Z9 Sᶜ ks hs (Zp P.c) (Zf S ks hs z)| ≤ K₀ * A₀ ^ (q - S.card)*((q - S.card).factorial:ℝ))
 (hc_cm:∀ S,aM (fun z=>Z9 Sᶜ ks hs (Zp P.c) (Zf S ks hs z)) (volume.restrict (Z1 r₁)))
 (hL2_int_sub:∀ (S:Finset (Fin q)) (j:F1 m),IOn (fun z=>(Z0 j (Z9 S ks hs P.uT) z)^2) (Z1 r₁)∧aM (Z0 j (Z9 S ks hs P.uT)) (volume.restrict (Z1 r₁))∧IOn (fun z=>(Z9 S ks hs P.uT z)^2) (Z1 r₁)∧aM (Z9 S ks hs P.uT) (volume.restrict (Z1 r₁)))
 (hηdw_int:∀ i:F1 m,IOn (fun z=>(η z*Z0 i (Z8 ks hs P.uT) z)^2) (Z1 r₁)∧aM (fun z => η z*Z0 i (Z8 ks hs P.uT) z) (volume.restrict (Z1 r₁)))
 (hηdw_le_X:∀ i:F1 m,Zm r₁ (fun z => η z*Z0 i (Z8 ks hs P.uT) z) ≤ X)
 (hw_L2:IOn (fun z=>(Z8 ks hs P.uT z)^2) (Z1 r₁)∧aM (Z8 ks hs P.uT) (volume.restrict (Z1 r₁)))
 (hW₀_def:W₀ = Zm r₁ (Z8 ks hs P.uT)) :
 let w:P1 m->ℝ:=Z8 ks hs P.uT
 let T_sub:Finset (Fin q)->ℝ:=fun S =>
  A₀ ^ (q - S.card)*((q - S.card).factorial:ℝ)*(Zv r₁ (Z9 S ks hs P.uT)+(1 + δ⁻¹)*Zm r₁ (Z9 S ks hs P.uT))
 let S_sub:ℝ:=∑ S∈Finset.univ.erase (Finset.univ:Finset (Fin q)),T_sub S
 |∑ S∈Finset.univ.erase (Finset.univ:Finset (Fin q)),∫ z in Z1 r₁,Z9 Sᶜ ks hs (Zp P.c) (Zf S ks hs z)*(Z0 (Fin.last m) (Z9 S ks hs P.uT) z*(η z)^2*w z+Z9 S ks hs P.uT z*(2 * η z*Z0 (Fin.last m) η z)*w z +
  Z9 S ks hs P.uT z*(η z)^2*Z0 (Fin.last m) w z)| ≤
  (K₀ * S_sub)*X+((2*K₀ * max 1 C_η + K₀)*S_sub)*W₁ := by
 intro w T_sub S_sub;have h6:∀ S∈Finset.univ.erase (Finset.univ:Finset (Fin q)),
  |∫ z in Z1 r₁,Z9 Sᶜ ks hs (Zp P.c) (Zf S ks hs z)*(Z0 (Fin.last m) (Z9 S ks hs P.uT) z*(η z)^2*w z+Z9 S ks hs P.uT z*(2 * η z*Z0 (Fin.last m) η z)*w z+Z9 S ks hs P.uT z*(η z)^2*Z0 (Fin.last m) w z)| ≤
  K₀ * T_sub S*X+(2*K₀ * max 1 C_η + K₀)*T_sub S*W₁ := by
  intro S _;set cS:ℝ:=K₀ * A₀ ^ (q - S.card)*((q - S.card).factorial:ℝ)
  have h0:0 ≤ cS:=by positivity
  have hdv:=hL2_int_sub S (Fin.last m);have h3:∀ z∈Z1 r₁,
   |Z9 Sᶜ ks hs (Zp P.c) (Zf S ks hs z)*(η z)^2| ≤ cS :=
   fun z hz=>by
    rw [abs_mul,aON (sNN (η z))]
    have hη2:(η z)^2 ≤ 1:=by rw [sq];exact mul_le_one₀ (hη_01 z).2 (hη_01 z).1 (hη_01 z).2
    exact lT (mLO (aN _) hη2) (hc_sub_bd S z (sC hz))
  have h8:aM (fun z=>Z9 Sᶜ ks hs (Zp P.c) (Zf S ks hs z)*(η z)^2) (volume.restrict (Z1 r₁)):=(hc_cm S).mul (hη_cd.continuous.pow 2).aestronglyMeasurable
  have h1:∀ z∈Z1 r₁,
   |Z9 Sᶜ ks hs (Zp P.c) (Zf S ks hs z) * η z| ≤ cS :=
   fun z hz=>by
    rw [abs_mul,aON (hη_01 z).1];exact lT (mLO (aN _) (hη_01 z).2) (hc_sub_bd S z (sC hz))
  have h9:aM (fun z=>Z9 Sᶜ ks hs (Zp P.c) (Zf S ks hs z) * η z) (volume.restrict (Z1 r₁)):=(hc_cm S).mul hη_cd.continuous.aestronglyMeasurable
  have h4:∀ z∈Z1 r₁,
   |2*Z9 Sᶜ ks hs (Zp P.c) (Zf S ks hs z) * η z*Z0 (Fin.last m) η z| ≤ 2*cS*(C_η / δ) :=
   fun z hz=>by
    rw [mul_assoc 2,abs_mul,abs_mul,aOP (by norm_num:(0:ℝ) < 2)];exact mMM (mL (h1 z hz) (by norm_num)) (hη_d z (Fin.last m)) (aN _) (by positivity)
  have hc:aM (fun z =>
   2*Z9 Sᶜ ks hs (Zp P.c) (Zf S ks hs z) * η z*Z0 (Fin.last m) η z)
   (volume.restrict (Z1 r₁)) :=
   ((aestronglyMeasurable_const.mul (hc_cm S)).mul hη_cd.continuous.aestronglyMeasurable).mul (hηd_c (Fin.last m)).aestronglyMeasurable
  have hi1:=Zy h0 h3 h8 hdv.1 hw_L2.1 hdv.2.1 hw_L2.2;have hi2:=Zy (by positivity) h4 hc hdv.2.2.1 hw_L2.1 hdv.2.2.2 hw_L2.2;have hi3:=Zy h0 h1 h9 hdv.2.2.1 (hηdw_int (Fin.last m)).1 hdv.2.2.2 (hηdw_int (Fin.last m)).2
  have hsp:∫ z in Z1 r₁,Z9 Sᶜ ks hs (Zp P.c) (Zf S ks hs z)*(Z0 (Fin.last m) (Z9 S ks hs P.uT) z*(η z)^2*w z+Z9 S ks hs P.uT z*(2 * η z*Z0 (Fin.last m) η z)*w z+Z9 S ks hs P.uT z*(η z)^2*Z0 (Fin.last m) w z) =
   (∫ z in Z1 r₁,(Z9 Sᶜ ks hs (Zp P.c) (Zf S ks hs z)*(η z)^2)*Z0 (Fin.last m) (Z9 S ks hs P.uT) z*w z) +
   (∫ z in Z1 r₁,(2*Z9 Sᶜ ks hs (Zp P.c) (Zf S ks hs z) * η z*Z0 (Fin.last m) η z)*Z9 S ks hs P.uT z*w z) +
   (∫ z in Z1 r₁,(Z9 Sᶜ ks hs (Zp P.c) (Zf S ks hs z) * η z)*Z9 S ks hs P.uT z*(η z*Z0 (Fin.last m) w z)):=by
   have hd:IOn (fun z =>
    (Z9 Sᶜ ks hs (Zp P.c) (Zf S ks hs z)*(η z)^2)*Z0 (Fin.last m) (Z9 S ks hs P.uT) z*w z +
    (2*Z9 Sᶜ ks hs (Zp P.c) (Zf S ks hs z) * η z*Z0 (Fin.last m) η z)*Z9 S ks hs P.uT z*w z) (Z1 r₁) :=
    hi1.add hi2
   rw [← iAd hi1 hi2,← iAd hd hi3]
   exact sIC (Z4 _ _) fun z _=>by ring
  rw [hsp];have hb1:=Y2 hr₁_pos h0 h3 h8 hdv.1 hw_L2.1 hdv.2.1 hw_L2.2;have hb2:=Y2 hr₁_pos (by positivity) h4 hc hdv.2.2.1 hw_L2.1 hdv.2.2.2 hw_L2.2;have hb3:=Y2 hr₁_pos h0 h1 h9 hdv.2.2.1 (hηdw_int (Fin.last m)).1 hdv.2.2.2 (hηdw_int (Fin.last m)).2
  rw [← hW₀_def] at hb1 hb2
  have h5:0 ≤ T_sub S:=by
   dsimp [T_sub];exact mN (by positivity) (aNN (Yq _ _) (mN (by positivity) (Yc _ _)))
  have h7:A₀ ^ (q - S.card)*((q - S.card).factorial:ℝ)*Zv r₁ (Z9 S ks hs P.uT) ≤ T_sub S:=by
   dsimp [T_sub];exact mL (le_add_of_nonneg_right (mN (by positivity) (Yc _ _))) (by positivity)
  have h2:A₀ ^ (q - S.card)*((q - S.card).factorial:ℝ)*Zm r₁ (Z9 S ks hs P.uT) ≤ T_sub S:=by
   dsimp [T_sub]
   refine mL ?_ (by positivity)
   exact le_add_of_nonneg_of_le (Yq _ _) (le_mul_of_one_le_left (Yc _ _) (by linarith [inv_pos.mpr hδ]))
  have h1' : cS*Zm r₁ (Z0 (Fin.last m) (Z9 S ks hs P.uT))*W₀ ≤ K₀ * T_sub S*W₁ := by
   have ha:=mR (mL (Yh r₁ (Z9 S ks hs P.uT) (Fin.last m)) h0) hW₀_nn
   have hcG:cS*Zv r₁ (Z9 S ks hs P.uT) ≤ K₀ * T_sub S:=by
    dsimp [cS];rw [mul_assoc K₀,mul_assoc K₀];exact mL h7 (by positivity)
   have hb:=mMM hcG hW₀_le_W₁ hW₀_nn (mN (by positivity) h5);linarith
  have h2' : 2*cS*(C_η / δ)*Zm r₁ (Z9 S ks hs P.uT)*W₀ ≤ 2*K₀ * max 1 C_η * T_sub S*W₁ := by
   have hcL:2*cS*Zm r₁ (Z9 S ks hs P.uT) ≤ 2*K₀ * T_sub S:=by
    dsimp [cS]
    have heq:2*(K₀ * A₀ ^ (q - S.card)*((q - S.card).factorial:ℝ))*Zm r₁ (Z9 S ks hs P.uT)=(2*K₀)*(A₀ ^ (q - S.card)*((q - S.card).factorial:ℝ)*Zm r₁ (Z9 S ks hs P.uT)):=by ring
    rw [heq];exact mL h2 (by positivity)
   have hmul:=mMM hcL hCδ_W (mN (by positivity) hW₀_nn) (mN (by positivity) h5)
   have hlhs_eq:2*cS*(C_η / δ)*Zm r₁ (Z9 S ks hs P.uT)*W₀ = (2*cS*Zm r₁ (Z9 S ks hs P.uT))*((C_η / δ)*W₀):=by ring
   have hrhs_eq:2*K₀ * T_sub S*(max 1 C_η * W₁)=2*K₀ * max 1 C_η * T_sub S*W₁ := by ring
   linarith
  have h3' : cS*Zm r₁ (Z9 S ks hs P.uT)*Zm r₁ (fun z => η z*Z0 (Fin.last m) w z) ≤ K₀ * T_sub S*X:=by
   have hcL:cS*Zm r₁ (Z9 S ks hs P.uT) ≤ K₀ * T_sub S:=by
    dsimp [cS];rw [mul_assoc K₀,mul_assoc K₀];exact mL h2 (by positivity)
   exact mMM hcL (hηdw_le_X (Fin.last m)) (Yc _ _) (mN (by positivity) h5)
  have htri:=lT (aAL _ _) (aLA (lT (aAL _ _) (aLA hb1 hb2)) hb3);linarith
 calc
  |∑ S∈Finset.univ.erase (Finset.univ:Finset (Fin q)),_|
   ≤ ∑ S∈Finset.univ.erase (Finset.univ:Finset (Fin q)),(K₀ * T_sub S*X+(2*K₀ * max 1 C_η + K₀)*T_sub S*W₁) :=
    lT (fAS _ _) (fSLS h6)
  _=(K₀ * S_sub)*X+((2*K₀ * max 1 C_η + K₀)*S_sub)*W₁ := by
   rw [fSA,← Finset.sum_mul,← Finset.sum_mul];dsimp [S_sub];rw [← Finset.mul_sum,← Finset.mul_sum]
private lemma W3 {m q:ℕ} (P:Zo m)
 (ks:Fin q->Fin m) (hs:Fin q->ℝ) {r₁ δ K₀ C_η X W₀ W₁ : ℝ}
 (hr₁_pos:0 < r₁) (hδ : 0 < δ) (hK₀ : 1 ≤ K₀) (hCη_pos:0 < C_η)
 (hr₁_sum_lt:r₁ + ∑ ℓ : Fin q,|hs ℓ| < P.R₀)
 (hX_nn:0 ≤ X) (hW₀_nn:0 ≤ W₀) (hW₀_le_W₁ : W₀ ≤ W₁)
 (hW₀_def:W₀ = Zm r₁ (Z8 ks hs P.uT))
 (hW₁_def:W₁ = (1 + δ⁻¹)*W₀)
 {η : P1 m->ℝ}
 (hX_sq:X^2=∑ i:F1 m,∫ z in Z1 r₁,(η z*Z0 i (Z8 ks hs P.uT) z)^2)
 (hη_cd:ContDiff ℝ (⊤ : ℕ∞) η)
 (hη_01:∀ z,0 ≤ η z ∧ η z ≤ 1) (hη_d:∀ z i,|Z0 i η z| ≤ C_η / δ)
 (hηd_c:∀ i:F1 m,Continuous (Z0 i η))
 (hG_univ_bd:∀ i j,∀ z∈Z1 r₁,|P.G i j (Zf Finset.univ ks hs z)| ≤ K₀)
 (hc_univ_bd:∀ z∈Z1 r₁,|Zp P.c (Zf Finset.univ ks hs z)| ≤ K₀)
 (hG_univ_m:∀ i j,aM (fun z=>P.G i j (Zf Finset.univ ks hs z)) (volume.restrict (Z1 r₁)))
 (hc_univ_m:aM (fun z=>Zp P.c (Zf Finset.univ ks hs z)) (volume.restrict (Z1 r₁)))
 (hηdw_int:∀ i:F1 m,IOn (fun z=>(η z*Z0 i (Z8 ks hs P.uT) z)^2) (Z1 r₁)∧aM (fun z => η z*Z0 i (Z8 ks hs P.uT) z) (volume.restrict (Z1 r₁)))
 (hηdw_le_X:∀ i:F1 m,Zm r₁ (fun z => η z*Z0 i (Z8 ks hs P.uT) z) ≤ X)
 (hw_L2:IOn (fun z=>(Z8 ks hs P.uT z)^2) (Z1 r₁)∧aM (Z8 ks hs P.uT) (volume.restrict (Z1 r₁))) :
 let w:P1 m->ℝ:=Z8 ks hs P.uT;let d:ℝ:=((m+1:ℕ):ℝ)
 (P.lam₀ * X^2 ≤ ∑ i:F1 m,∑ j:F1 m,∫ z in Z1 r₁,P.G i j (Zf Finset.univ ks hs z)*(η z*Z0 j w z)*(η z*Z0 i w z)) ∧
 ((∑ i:F1 m,∑ j:F1 m,∫ z in Z1 r₁,Z9 (Finset.univ:Finset (Fin q))ᶜ ks hs (P.G i j) (Zf Finset.univ ks hs z)*Z0 j (Z9 Finset.univ ks hs P.uT) z*((η z)^2*Z0 i w z+2 * η z*Z0 i η z*w z))=(∑ i:F1 m,∑ j:F1 m,
  ∫ z in Z1 r₁,P.G i j (Zf Finset.univ ks hs z)*(η z*Z0 j w z)*(η z*Z0 i w z)) +
  (∑ i:F1 m,∑ j:F1 m,∫ z in Z1 r₁,(2*P.G i j (Zf Finset.univ ks hs z)*Z0 i η z)*(η z*Z0 j w z)*w z)) ∧
 (|∑ i:F1 m,∑ j:F1 m,∫ z in Z1 r₁,(2*P.G i j (Zf Finset.univ ks hs z)*Z0 i η z)*(η z*Z0 j w z)*w z| ≤ 2*d^2*K₀ * max 1 C_η * W₁ * X) ∧
 (|∫ z in Z1 r₁,Z9 (Finset.univ:Finset (Fin q))ᶜ ks hs (Zp P.c) (Zf Finset.univ ks hs z)*(Z0 (Fin.last m) (Z9 Finset.univ ks hs P.uT) z*(η z)^2*w z+Z9 Finset.univ ks hs P.uT z*(2 * η z*Z0 (Fin.last m) η z)*w z +
  Z9 Finset.univ ks hs P.uT z*(η z)^2*Z0 (Fin.last m) w z)| ≤
  2*K₀ * W₁ * X+2*K₀ * max 1 C_η * W₁ ^ 2):=by
 intro w d
 have h7:∀ z∈Z1 r₁,Zf Finset.univ ks hs z∈closure (Z1 P.R₀):=by
  intro z hz;have h1:=W4 ks hs Finset.univ hr₁_pos P.hR₀ hr₁_sum_lt (sC hz)
  have ha:Zq (m:=m) (r₁ + ∑ ℓ : Fin q,|hs ℓ|) P.R₀ ⊆ Z1 (m:=m) P.R₀ := by
   intro u hu l;have hl:=hu l;dsimp [Zq,Z1,Ze] at hl ⊢
   split_ifs at hl ⊢ <;> constructor <;> linarith [hl.1,hl.2]
  exact cM ha h1
 have h0:∀ i j:F1 m,IOn (fun z =>
  P.G i j (Zf Finset.univ ks hs z)*(η z*Z0 j w z)*(η z*Z0 i w z)) (Z1 r₁) :=
  fun i j=>Zy (by linarith) (hG_univ_bd i j) (hG_univ_m i j) (hηdw_int j).1 (hηdw_int i).1 (hηdw_int j).2 (hηdw_int i).2
 have h5:P.lam₀ * X^2 ≤ ∑ i:F1 m,∑ j:F1 m,∫ z in Z1 r₁,P.G i j (Zf Finset.univ ks hs z)*(η z*Z0 j w z)*(η z*Z0 i w z):=by
  rw [hX_sq,← iFS _ fun i _=>(hηdw_int i).1,← iCM]
  have hc:∑ i:F1 m,∑ j:F1 m,∫ z in Z1 r₁,P.G i j (Zf Finset.univ ks hs z)*(η z*Z0 j w z)*(η z*Z0 i w z)=∫ z in Z1 r₁,∑ i:F1 m,∑ j:F1 m,P.G i j (Zf Finset.univ ks hs z)*(η z*Z0 j w z)*(η z*Z0 i w z):=by
   rw [iFS _ fun i _=>iFM _ fun j _=>h0 i j]
   exact fSC rfl fun i _=>(iFS _ fun j _=>h0 i j).symm
  rw [hc]
  refine sMO ((iFM _ fun i _=>(hηdw_int i).1).const_mul P.lam₀) (iFM _ fun i _=>iFM _ fun j _=>h0 i j) (Z4 _ _) fun z hz => ?_
  refine lT (P.hGe (Zf Finset.univ ks hs z) (h7 z hz) (fun i => η z*Z0 i w z)) (le_of_eq ?_)
  rw [Finset.sum_comm]
  exact fSC rfl fun i _=>fSC rfl fun j _=>by rw [P.hGs j i]
 have h4:(∑ i:F1 m,∑ j:F1 m,∫ z in Z1 r₁,Z9 (Finset.univ:Finset (Fin q))ᶜ ks hs (P.G i j) (Zf Finset.univ ks hs z)*Z0 j (Z9 Finset.univ ks hs P.uT) z*((η z)^2*Z0 i w z+2 * η z*Z0 i η z*w z))=(∑ i:F1 m,∑ j:F1 m,
  ∫ z in Z1 r₁,P.G i j (Zf Finset.univ ks hs z)*(η z*Z0 j w z)*(η z*Z0 i w z)) +
  (∑ i:F1 m,∑ j:F1 m,∫ z in Z1 r₁,(2*P.G i j (Zf Finset.univ ks hs z)*Z0 i η z)*(η z*Z0 j w z)*w z):=by
  rw [← fSA]
  refine fSC rfl fun i _ => ?_
  rw [← fSA]
  refine fSC rfl fun j _ => ?_
  have h2:=Zy (by positivity:0 ≤ 2*K₀ * (C_η / δ)) (a:=fun z=>2*P.G i j (Zf Finset.univ ks hs z)*Z0 i η z) (fun z hz=>by
   rw [abs_mul,abs_mul,aOP (by norm_num:(0:ℝ) < 2)]
   exact mMM (mL (hG_univ_bd i j z hz) (by norm_num)) (hη_d z i) (aN _) (by positivity))
   ((aestronglyMeasurable_const.mul (hG_univ_m i j)).mul (hηd_c i).aestronglyMeasurable)
   (hηdw_int j).1 hw_L2.1 (hηdw_int j).2 hw_L2.2
  rw [← iAd (h0 i j) h2]
  refine sIC (Z4 _ _) fun z _ => ?_
  simp only [Finset.compl_univ,Yv,Xn];dsimp [w];ring
 have hB1:|∑ i:F1 m,∑ j:F1 m,∫ z in Z1 r₁,(2*P.G i j (Zf Finset.univ ks hs z)*Z0 i η z)*(η z*Z0 j w z)*w z| ≤ 2*d^2*K₀ * max 1 C_η * W₁ * X:=by
  calc
   |∑ i:F1 m,∑ j:F1 m,_|
    ≤ ∑ i:F1 m,∑ j:F1 m,
     |∫ z in Z1 r₁,(2*P.G i j (Zf Finset.univ ks hs z)*Z0 i η z)*(η z*Z0 j w z)*w z| :=
     lT (fAS _ _) (fSLS fun i _=>fAS _ _)
   _ ≤ ∑ _i:F1 m,∑ _j:F1 m,(2*K₀ * (C_η / δ))*X * W₀ :=
    fSLS fun i _=>fSLS fun j _=>by
     have hw1:=Y2 hr₁_pos (by positivity:0 ≤ 2*K₀ * (C_η / δ)) (a:=fun z=>2*P.G i j (Zf Finset.univ ks hs z)*Z0 i η z) (fun z hz=>by
      rw [abs_mul,abs_mul,aOP (by norm_num:(0:ℝ) < 2)]
      exact mMM (mL (hG_univ_bd i j z hz) (by norm_num)) (hη_d z i) (aN _) (by positivity))
      ((aestronglyMeasurable_const.mul (hG_univ_m i j)).mul (hηd_c i).aestronglyMeasurable)
      (hηdw_int j).1 hw_L2.1 (hηdw_int j).2 hw_L2.2
     rw [← hW₀_def] at hw1;exact lT hw1 (mR (mL (hηdw_le_X j) (by positivity)) hW₀_nn)
   _=2*d^2*K₀ * (C_η / δ)*(W₀ * X):=by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,d];ring
   _ ≤ 2*d^2*K₀ * max 1 C_η * W₁ * X:=by
    have h1:C_η / δ ≤ max 1 C_η * (1 + δ⁻¹):=by
     rw [div_eq_mul_inv];exact mMM (lMR _ _) (by linarith) (by positivity) (by positivity)
    have h2:2*d^2*K₀ * (C_η / δ) ≤ 2*d^2*K₀ * max 1 C_η * (1 + δ⁻¹):=by
     rw [mul_assoc (2*d^2*K₀)];exact mL h1 (by positivity)
    have h3:=mR h2 (mN hW₀_nn hX_nn);rw [hW₁_def]
    have heq:2*d^2*K₀ * max 1 C_η * (1 + δ⁻¹)*(W₀ * X)=2*d^2*K₀ * max 1 C_η * ((1 + δ⁻¹)*W₀)*X:=by ring
    linarith
 have hB2:|∫ z in Z1 r₁,Z9 (Finset.univ:Finset (Fin q))ᶜ ks hs (Zp P.c) (Zf Finset.univ ks hs z)*(Z0 (Fin.last m) (Z9 Finset.univ ks hs P.uT) z*(η z)^2*w z+Z9 Finset.univ ks hs P.uT z*(2 * η z*Z0 (Fin.last m) η z)*w z +
  Z9 Finset.univ ks hs P.uT z*(η z)^2*Z0 (Fin.last m) w z)| ≤
  2*K₀ * W₁ * X+2*K₀ * max 1 C_η * W₁ ^ 2:=by
  have h6:∀ z∈Z1 r₁,|2*Zp P.c (Zf Finset.univ ks hs z) * η z| ≤ 2*K₀ :=
   fun z hz=>by
    rw [abs_mul,abs_mul,aOP (by norm_num:(0:ℝ) < 2),aON (hη_01 z).1];exact lT (mLO (mN (by norm_num) (aN _)) (hη_01 z).2) (mL (hc_univ_bd z hz) (by norm_num))
  have h8:aM (fun z=>2*Zp P.c (Zf Finset.univ ks hs z) * η z) (volume.restrict (Z1 r₁)) :=
   (aestronglyMeasurable_const.mul hc_univ_m).mul hη_cd.continuous.aestronglyMeasurable
  have h9:∀ z∈Z1 r₁,
   |2*Zp P.c (Zf Finset.univ ks hs z) * η z*Z0 (Fin.last m) η z| ≤ 2*K₀ * (C_η / δ) :=
   fun z hz=>by
    rw [abs_mul];exact mMM (h6 z hz) (hη_d z (Fin.last m)) (aN _) (by positivity)
  have hb:aM (fun z =>
   2*Zp P.c (Zf Finset.univ ks hs z) * η z*Z0 (Fin.last m) η z)
   (volume.restrict (Z1 r₁)) :=
   h8.mul (hηd_c (Fin.last m)).aestronglyMeasurable
  have h1:=Zy (by positivity) h6 h8 (hηdw_int (Fin.last m)).1 hw_L2.1 (hηdw_int (Fin.last m)).2 hw_L2.2;have h2:=Zy (by positivity) h9 hb hw_L2.1 hw_L2.1 hw_L2.2 hw_L2.2
  have hsp:∫ z in Z1 r₁,Z9 (Finset.univ:Finset (Fin q))ᶜ ks hs (Zp P.c) (Zf Finset.univ ks hs z)*(Z0 (Fin.last m) (Z9 Finset.univ ks hs P.uT) z*(η z)^2*w z+Z9 Finset.univ ks hs P.uT z*(2 * η z*Z0 (Fin.last m) η z)*w z +
   Z9 Finset.univ ks hs P.uT z*(η z)^2*Z0 (Fin.last m) w z) =
   (∫ z in Z1 r₁,(2*Zp P.c (Zf Finset.univ ks hs z) * η z)*(η z*Z0 (Fin.last m) w z)*w z) +
   (∫ z in Z1 r₁,(2*Zp P.c (Zf Finset.univ ks hs z) * η z*Z0 (Fin.last m) η z)*w z*w z):=by
   rw [← iAd h1 h2]
   refine sIC (Z4 _ _) fun z _ => ?_
   simp only [Finset.compl_univ,Yv,Xn];dsimp [w];ring
  rw [hsp]
  have ht1:|∫ z in Z1 r₁,(2*Zp P.c (Zf Finset.univ ks hs z) * η z)*(η z*Z0 (Fin.last m) w z)*w z| ≤ 2*K₀ * W₁ * X:=by
   have hw1:=Y2 hr₁_pos (by positivity) h6 h8 (hηdw_int (Fin.last m)).1 hw_L2.1 (hηdw_int (Fin.last m)).2 hw_L2.2;rw [← hW₀_def] at hw1;have hle:=lT hw1 (mR (mL (hηdw_le_X (Fin.last m)) (by positivity)) hW₀_nn)
   calc
    |∫ z in Z1 r₁,_| ≤ 2*K₀ * X*W₀ := hle
    _ ≤ 2*K₀ * X*W₁ := mL hW₀_le_W₁ (by positivity)
    _=2*K₀ * W₁ * X:=by ring
  have ht2:|∫ z in Z1 r₁,(2*Zp P.c (Zf Finset.univ ks hs z) * η z*Z0 (Fin.last m) η z)*w z*w z| ≤ 2*K₀ * max 1 C_η * W₁ ^ 2:=by
   have hw2:=Y2 hr₁_pos (by positivity) h9 hb hw_L2.1 hw_L2.1 hw_L2.2 hw_L2.2;rw [← hW₀_def] at hw2
   have hCδ : C_η / δ ≤ max 1 C_η * (1 + δ⁻¹)^2:=by
    rw [div_eq_mul_inv]
    have hsq : δ⁻¹ ≤ (1 + δ⁻¹)^2:=by
     have h1:(1 + δ⁻¹)^2=1+2 * δ⁻¹ + (δ⁻¹)^2:=by ring
     linarith [sNN (δ⁻¹),inv_pos.mpr hδ]
    exact mMM (lMR _ _) hsq (by positivity) (by positivity)
   calc
    |∫ z in Z1 r₁,_| ≤ 2*K₀ * (C_η / δ)*W₀ * W₀ := hw2
    _=2*K₀ * (C_η / δ)*W₀ ^ 2:=by ring
    _ ≤ 2*K₀ * (max 1 C_η * (1 + δ⁻¹)^2)*W₀ ^ 2 :=
     mR (mL hCδ (by positivity)) (sNN _)
    _=2*K₀ * max 1 C_η * W₁ ^ 2:=by rw [hW₁_def];ring
  exact lT (aAL _ _) (aLA ht1 ht2)
 exact ⟨h5,h4,hB1,hB2⟩
lemma Vu {m:ℕ} (P:Zo m) {K₀ A₀ : ℝ} (hK₀ : 1 ≤ K₀) (hA₀ : 1 ≤ A₀)
 (hG_bd:∀ (i j:F1 m) {q:ℕ} (ks:Fin q->Fin m) (hs:Fin q->ℝ),(∀ ℓ,hs ℓ ≠ 0) → ∀ z:P1 m,(∀ t:Fin q->ℝ,(∀ ℓ,t ℓ ∈ Set.Icc (0:ℝ) 1) → z+∑ ℓ : Fin q,(t ℓ * hs ℓ)•Zc (Fin.castSucc (ks ℓ))∈closure (Z1 P.R₀)) →
  |Z8 ks hs (P.G i j) z| ≤ K₀ * A₀ ^ q*(q.factorial:ℝ))
 (hc_bd:∀ {q:ℕ} (ks:Fin q->Fin m) (hs:Fin q->ℝ),(∀ ℓ,hs ℓ ≠ 0) → ∀ z:P1 m,(∀ t:Fin q->ℝ,(∀ ℓ,t ℓ ∈ Set.Icc (0:ℝ) 1) → z+∑ ℓ : Fin q,(t ℓ * hs ℓ)•Zc (Fin.castSucc (ks ℓ))∈closure (Z1 P.R₀)) →
  |Z8 ks hs (Zp P.c) z| ≤ K₀ * A₀ ^ q*(q.factorial:ℝ)) :
 ∃ C_E:ℝ,1 ≤ C_E ∧
  ∀ {q:ℕ} (ks:Fin q->Fin m) (hs:Fin q->ℝ),(∀ ℓ,hs ℓ ≠ 0) →
   ∀ {r δ : ℝ},0 < r->0 < δ -> r + δ < P.R₀ -> (∑ ℓ : Fin q,|hs ℓ| < δ / 4) → Zv r (Z8 ks hs P.uT) ≤ C_E*((1 + δ⁻¹)*Zm (r + δ / 2) (Z8 ks hs P.uT)+∑ S∈Finset.univ.erase (Finset.univ:Finset (Fin q)),A₀ ^ (q - S.card)*((q - S.card).factorial:ℝ) *
    (Zv (r + δ / 2) (Z9 S ks hs P.uT)+(1 + δ⁻¹)*Zm (r + δ / 2) (Z9 S ks hs P.uT))):=by
 obtain ⟨C_η,hCη_pos,gp⟩:=V1 (m+1)
 let d:ℝ:=((m+1:ℕ):ℝ);let h0:ℝ:=(2*d^2*K₀ * max 1 C_η + 2*K₀ * max 1 C_η + 2*K₀);let h8:ℝ:=Real.sqrt (max (1 / P.lam₀ ^ 2) (max (1 / P.lam₀) ((2*(2*K₀ * max 1 C_η)+1) / P.lam₀)));let C_E:ℝ:=max 1 (h8*(2*h0+2*K₀ * max 1 C_η + 1))
 refine ⟨C_E,lML _ _,fun {q} ks hs hhs {r δ} hr hδ hrδ hsum_h => ?_⟩
 set r₁ : ℝ:=r + δ / 2 with hr₁_def
 have hr₁_pos:0 < r₁ := by linarith
 have hr₁_sum_lt:r₁ + ∑ ℓ : Fin q,|hs ℓ| < P.R₀ := by linarith
 obtain ⟨η,hη_cd,hη_01,hη_1,hη_0,hη_d⟩:=gp r δ hr hδ
 let w:P1 m->ℝ:=Z8 ks hs P.uT
 let ψ₀ : P1 m->ℝ:=fun z=>(η z)^2*w z
 let ψ : P1 m->ℝ:=Zx ks hs ψ₀
 have gb:∀ i:F1 m,-P.R₀ < (if i=Fin.last m then 0 else P.R₀):=by
  intro i;split_ifs <;> linarith [P.hR₀]
 have gg:∀ i:F1 m,-r₁ < (if i=Fin.last m then 0 else r₁):=by
  intro i;split_ifs <;> linarith
 have hη_zero_out:∀ z:P1 m,((∃ k:Fin m,r₁ ≤ |z (Fin.castSucc k)|)∨z (Fin.last m) ≤ -r₁) -> η z=0:=by
  intro z hz;rcases hz with ⟨k,hk⟩ | hm
  · exact hη_0 z ⟨Fin.castSucc k,hk⟩
  · exact hη_0 z ⟨Fin.last m,by rw [abs_of_nonpos (by linarith)];linarith⟩
 have hψ₀_supp:∀ z:P1 m,((∃ k:Fin m,r₁ ≤ |z (Fin.castSucc k)|)∨z (Fin.last m) ≤ -r₁) -> ψ₀ z=0 :=
  fun z hz=>by simp [ψ₀,hη_zero_out z hz]
 have hy:CDO ℝ 1 w (closure (Z1 (r₁ + δ / 4))) :=
  Y6 ks hs (by linarith) (by linarith) P.hC1
 have hψ₀_C1:CDO ℝ 1 ψ₀ (closure (Z1 P.R₀)):=by
  intro z hz
  by_cases hout:(∃ k:Fin m,r₁ < |z (Fin.castSucc k)|)∨z (Fin.last m) < -r₁
  · have g0:IsOpen ({u:P1 m |
     (∃ k:Fin m,r₁ < |u (Fin.castSucc k)|)∨u (Fin.last m) < -r₁}):=by
     convert ((isOpen_iUnion fun k:Fin m =>
      (isOpen_Ioi (a:=r₁)).preimage (continuous_abs.comp (ePr (Fin.castSucc k)).continuous)).union
      ((isOpen_Iio (a := -r₁)).preimage (ePr (Fin.last m)).continuous)) using 1
     ext u;simp
    have hev : ψ₀ =ᶠ[𝓝 z] fun _=>(0:ℝ):=by
     filter_upwards [g0.mem_nhds hout] with u hu
     apply hψ₀_supp u;rcases hu with ⟨k,hk⟩ | hm
     · exact Or.inl ⟨k,lL hk⟩
     · exact Or.inr (lL hm)
    exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  · push Not at hout
    have g0:IsOpen ({u:P1 m |
     (∀ k:Fin m,|u (Fin.castSucc k)| < r₁ + δ / 4) ∧ -(r₁ + δ / 4) < u (Fin.last m)}):=by
     convert ((isOpen_iInter_of_finite fun k:Fin m =>
      (isOpen_Iio (a:=r₁ + δ / 4)).preimage (continuous_abs.comp (ePr (Fin.castSucc k)).continuous)).inter
      ((isOpen_Ioi (a := -(r₁ + δ / 4))).preimage (ePr (Fin.last m)).continuous)) using 1
     ext u;simp
    have gc:z∈{u:P1 m |
     (∀ k:Fin m,|u (Fin.castSucc k)| < r₁ + δ / 4) ∧ -(r₁ + δ / 4) < u (Fin.last m)} :=
     ⟨fun k=>by linarith [hout.1 k],by linarith [hout.2]⟩
    let S:=closure (Z1 P.R₀) ∩ {u |
     (∀ k:Fin m,|u (Fin.castSucc k)| < r₁ + δ / 4) ∧ -(r₁ + δ / 4) < u (Fin.last m)}
    have g1:S ⊆ closure (Z1 (r₁ + δ / 4)):=by
     intro u ⟨hu_cl,hu_in⟩;unfold Z1 at hu_cl ⊢;rw [Zb gb] at hu_cl
     rw [Zb (fun i=>by split_ifs <;> linarith:∀ i:F1 m,-(r₁ + δ / 4) < (if i=Fin.last m then 0 else r₁ + δ / 4))]
     intro i;refine Fin.lastCases ?_ ?_ i
     · have hm:=hu_cl (Fin.last m);simp only at hm ⊢;exact ⟨lL hu_in.2,hm.2⟩
     · intro k;simp only [cSn,if_false];exact ioS (abs_lt.mp (hu_in.1 k))
    have gj:ContDiffWithinAt ℝ 1 ψ₀ S z :=
     (((hη_cd.pow 2).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt).mul ((hy z (g1 ⟨hz,gc⟩)).mono g1)
    exact gj.mono_of_mem_nhdsWithin (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (g0.mem_nhds gc)))
 obtain ⟨hψ_C1,hψ_supp,hψ_pd⟩:=Xo ks hs hr₁_pos hr₁_sum_lt hψ₀_C1 hψ₀_supp
 have hi:=P.hWk ψ (r₁ + ∑ ℓ : Fin q,|hs ℓ|) (by linarith [fSN (s:=Finset.univ) fun (ℓ : Fin q) _=>aN (hs ℓ)]) hr₁_sum_lt hψ_C1
  (fun z _ hz=>hψ_supp z (by rcases hz with h | hm;exact Or.inl h;exact Or.inr (by linarith [fSN (s:=Finset.univ) fun (ℓ : Fin q) _=>aN (hs ℓ)])))
 have g6:=Wy P ks hs hr₁_pos hδ (by linarith) hsum_h hη_cd hη_zero_out hψ₀_C1 hψ_pd;have g7:=Wx P ks hs hr₁_pos hδ (by linarith) hsum_h hη_cd hη_zero_out hψ₀_C1;rw [g6,g7] at hi
 have hn:∀ (S:Finset (Fin q)),∀ z∈closure (Z1 r₁),∀ (ks' : Fin (Sᶜ.card)->Fin m) (hs' : Fin (Sᶜ.card)->ℝ),(∑ i,|hs' i| = ∑ ℓ ∈ Sᶜ,|hs ℓ|) → ∀ t:Fin (Sᶜ.card)->ℝ,(∀ i,t i∈Set.Icc (0:ℝ) 1) → Zf S ks hs z+∑ i,(t i*hs' i)•Zc (Fin.castSucc (ks' i)) ∈
  closure (Z1 P.R₀):=by
  intro S z hz ks' hs' hsum' t ht;unfold Z1 at hz ⊢;rw [Zb gg] at hz;rw [Zb gb]
  have hb:∀ (i:F1 m) (f:Fin q->P1 m),(∑ a∈S,f a) i=∑ a∈S,f a i:=fun i f =>
   map_sum (ePr i:P1 m →L[ℝ] ℝ) f S
  have hc:∀ (i:F1 m) (f:Fin Sᶜ.card->P1 m),(∑ a:Fin Sᶜ.card,f a) i=∑ a:Fin Sᶜ.card,f a i:=fun i f =>
   map_sum (ePr i:P1 m →L[ℝ] ℝ) f Finset.univ
  intro j;refine Fin.lastCases ?_ ?_ j
  · have hj:=hz (Fin.last m)
    simp only [if_true,Zf,pAA,hb,hc,pSA,sEM,Zh (cSn _).symm,mZ,Finset.sum_const_zero,add_zero] at hj ⊢
    exact ⟨by linarith [hj.1],hj.2⟩
  · intro k;have hj:=hz (Fin.castSucc k)
    simp only [cSn,if_false,Zf,pAA,hb,hc,pSA,sEM] at hj ⊢
    have h1:|∑ ℓ ∈ S,hs ℓ * Zc (Fin.castSucc (ks ℓ)) (Fin.castSucc k)| ≤ ∑ ℓ ∈ S,|hs ℓ| :=
     lT (fAS _ _) (fSLS fun ℓ _=>by
      rw [abs_mul];by_cases h:Fin.castSucc k=Fin.castSucc (ks ℓ)
      · rw [h,Zl,abs_one,mul_one]
      · rw [Zh h,abs_zero,mZ];exact aN _)
    have h2:|∑ i:Fin Sᶜ.card,t i*hs' i*Zc (Fin.castSucc (ks' i)) (Fin.castSucc k)| ≤ ∑ ℓ ∈ Sᶜ,|hs ℓ| := by
     rw [← hsum']
     refine lT (fAS _ _) (fSLS fun i _ => ?_)
     rw [abs_mul,abs_mul,aON (ht i).1]
     have he:|Zc (Fin.castSucc (ks' i)) (Fin.castSucc k)| ≤ 1:=by
      by_cases h:Fin.castSucc k=Fin.castSucc (ks' i)
      · rw [h,Zl,abs_one]
      · rw [Zh h,abs_zero];norm_num
     calc
      t i*|hs' i| * |Zc (Fin.castSucc (ks' i)) (Fin.castSucc k)|
       ≤ 1*|hs' i| * 1:=by gcongr;exact (ht i).2
      _=|hs' i| := by ring
    have hsum_part:∑ ℓ ∈ S,|hs ℓ| + ∑ ℓ ∈ Sᶜ,|hs ℓ| = ∑ ℓ : Fin q,|hs ℓ| :=
     Finset.sum_add_sum_compl S _
    have:=nAL (∑ ℓ ∈ S,hs ℓ * Zc (Fin.castSucc (ks ℓ)) (Fin.castSucc k));have:=lAS (∑ ℓ ∈ S,hs ℓ * Zc (Fin.castSucc (ks ℓ)) (Fin.castSucc k));have:=nAL (∑ i:Fin Sᶜ.card,t i*hs' i*Zc (Fin.castSucc (ks' i)) (Fin.castSucc k))
    have:=lAS (∑ i:Fin Sᶜ.card,t i*hs' i*Zc (Fin.castSucc (ks' i)) (Fin.castSucc k))
    constructor <;> linarith [hj.1,hj.2]
 have h9:∀ (S:Finset (Fin q)) (i j:F1 m),∀ z∈closure (Z1 r₁),
  |Z9 Sᶜ ks hs (P.G i j) (Zf S ks hs z)| ≤ K₀ * A₀ ^ (q - S.card)*((q - S.card).factorial:ℝ):=by
  intro S i j z hz
  obtain ⟨ks',hs',hfn,gi,hsum'⟩:=Y7 Sᶜ ks hs
  have g2:Sᶜ.card=q - S.card:=by simp [Finset.card_compl,Fintype.card_fin]
  rw [hfn (P.G i j),← g2]
  exact hG_bd i j ks' hs' (fun ℓ => by obtain ⟨ℓ₀,_,heq⟩:=gi ℓ;rw [heq];exact hhs ℓ₀) (Zf S ks hs z) (hn S z hz ks' hs' hsum')
 have ha:∀ (S:Finset (Fin q)),∀ z∈closure (Z1 r₁),
  |Z9 Sᶜ ks hs (Zp P.c) (Zf S ks hs z)| ≤ K₀ * A₀ ^ (q - S.card)*((q - S.card).factorial:ℝ):=by
  intro S z hz
  obtain ⟨ks',hs',hfn,gi,hsum'⟩:=Y7 Sᶜ ks hs
  have g2:Sᶜ.card=q - S.card:=by simp [Finset.card_compl,Fintype.card_fin]
  rw [hfn (Zp P.c),← g2]
  exact hc_bd ks' hs' (fun ℓ => by obtain ⟨ℓ₀,_,heq⟩:=gi ℓ;rw [heq];exact hhs ℓ₀) (Zf S ks hs z) (hn S z hz ks' hs' hsum')
 let X:ℝ:=Real.sqrt (∑ i:F1 m,∫ z in Z1 r₁,(η z*Z0 i w z)^2);have hd:0 ≤ X:=rSN _;have gk:X^2=∑ i:F1 m,∫ z in Z1 r₁,(η z*Z0 i w z)^2 :=
  Real.sq_sqrt (fSN fun _ _=>iNN fun _=>sNN _)
 have hηdw_le_X:∀ i:F1 m,Zm r₁ (fun z => η z*Z0 i w z) ≤ X:=fun i =>
  rSL (fSL (f:=fun j=>∫ z in Z1 r₁,(η z*Z0 j w z)^2) (fun _ _=>iNN fun _=>sNN _) (fMU i))
 let W₀ : ℝ:=Zm r₁ w;have hW₀_nn:0 ≤ W₀ := Yc _ _;have h4:=Vd P ks hs hr₁_pos hr₁_sum_lt
 have hηdw_int:∀ i:F1 m,IOn (fun z=>(η z*Z0 i w z)^2) (Z1 r₁)∧aM (fun z => η z*Z0 i w z) (volume.restrict (Z1 r₁)):=by
  intro i;have h:=h4 Finset.univ i;rw [Xn] at h
  refine ⟨(h.1).mono' ((hη_cd.continuous.aestronglyMeasurable).mul h.2.1 |>.pow 2) ?_,(hη_cd.continuous.aestronglyMeasurable).mul h.2.1⟩
  filter_upwards [aRM (Z4 _ _)] with z _
  rw [rNE,aON (sNN _),mul_pow]
  have hη2:(η z)^2 ≤ 1:=by rw [sq];exact mul_le_one₀ (hη_01 z).2 (hη_01 z).1 (hη_01 z).2
  exact mul_le_of_le_one_left (sNN _) hη2
 have g3:IOn (fun z=>(w z)^2) (Z1 r₁)∧aM w (volume.restrict (Z1 r₁)):=by
  have h:=h4 Finset.univ 0;rw [Xn] at h;exact ⟨h.2.2.1,h.2.2.2⟩
 let W₁ : ℝ:=(1 + δ⁻¹)*W₀;have hW₁_nn:0 ≤ W₁ := mN (by positivity) hW₀_nn
 have hW₀_le_W₁ : W₀ ≤ W₁ := by
  dsimp [W₁];exact le_mul_of_one_le_left hW₀_nn (by linarith [inv_pos.mpr hδ])
 let gd:Finset (Fin q)->ℝ:=fun S =>
  A₀ ^ (q - S.card)*((q - S.card).factorial:ℝ)*(Zv r₁ (Z9 S ks hs P.uT)+(1 + δ⁻¹)*Zm r₁ (Z9 S ks hs P.uT))
 let h3:ℝ:=∑ S∈Finset.univ.erase (Finset.univ:Finset (Fin q)),gd S
 have ho:0 ≤ h3:=fSN fun S _=>by
  dsimp [gd];exact mN (by positivity) (aNN (Yq _ _) (mN (by positivity) (Yc _ _)))
 have hηd_c:∀ i:F1 m,Continuous (Z0 i η):=fun i =>
  continuousOn_univ.mp (Zd i isOpen_univ hη_cd.contDiffOn).continuousOn
 have ge:∀ S i j,aM (fun z=>Z9 Sᶜ ks hs (P.G i j) (Zf S ks hs z)) (volume.restrict (Z1 r₁)) :=
  fun S i j=>((Yd ks hs S hr₁_pos P.hR₀ hr₁_sum_lt ((P.hGa i j).continuousOn.mono P.hUs)).mono sC).aestronglyMeasurable (Z4 _ _)
 have gf:∀ S,aM (fun z=>Z9 Sᶜ ks hs (Zp P.c) (Zf S ks hs z)) (volume.restrict (Z1 r₁)) :=
  fun S=>((Yd ks hs S hr₁_pos P.hR₀ hr₁_sum_lt (X7 P)).mono sC).aestronglyMeasurable (Z4 _ _)
 have hf:∀ i j,∀ z∈Z1 r₁,|P.G i j (Zf Finset.univ ks hs z)| ≤ K₀ :=
  fun i j z hz=>by have:=h9 Finset.univ i j z (sC hz);simpa [Yv] using this
 have hg:∀ z∈Z1 r₁,|Zp P.c (Zf Finset.univ ks hs z)| ≤ K₀ :=
  fun z hz=>by have:=ha Finset.univ z (sC hz);simpa [Yv] using this
 have hp:∀ i j,aM (fun z=>P.G i j (Zf Finset.univ ks hs z)) (volume.restrict (Z1 r₁)) :=
  fun i j=>by simpa [Yv] using ge Finset.univ i j
 have hq:aM (fun z=>Zp P.c (Zf Finset.univ ks hs z)) (volume.restrict (Z1 r₁)):=by
  simpa [Yv] using gf Finset.univ
 have g4:P.lam₀ * X^2 ≤ (h0*(W₁ + h3))*X+(h0*h3)*W₁ + (2*K₀ * max 1 C_η)*W₁ ^ 2:=by
  have h6:∀ F:Finset (Fin q)->ℝ,∑ S:Finset (Fin q),F S=F Finset.univ+∑ S∈Finset.univ.erase Finset.univ,F S :=
   fun F=>(Finset.add_sum_erase Finset.univ F (fMU _)).symm
  rw [h6,h6] at hi
  obtain ⟨h7,h5,hB1,hB2⟩ :=
   W3 P ks hs hr₁_pos hδ hK₀ hCη_pos hr₁_sum_lt hd hW₀_nn hW₀_le_W₁ rfl rfl gk hη_cd hη_01 hη_d hηd_c hf hg hp hq hηdw_int hηdw_le_X g3
  have hCδ_W:(C_η / δ)*W₀ ≤ max 1 C_η * W₁ := by
   dsimp [W₁];rw [div_eq_mul_inv,mul_assoc];have hle : δ⁻¹ * W₀ ≤ (1 + δ⁻¹)*W₀ := mR (by linarith) hW₀_nn;exact mMM (lMR _ _) hle (by positivity) (by positivity)
  have hB3:=Wd P ks hs hr₁_pos hδ hK₀ hA₀ hCη_pos hd hW₀_nn hCδ_W hη_cd hη_01 hη_d hηd_c h9 ge h4 hηdw_int hηdw_le_X g3 rfl;have hB4:=We P ks hs hr₁_pos hδ hK₀ hA₀ hCη_pos hW₀_nn hW₀_le_W₁ hCδ_W hη_cd hη_01 hη_d hηd_c ha gf h4 hηdw_int hηdw_le_X g3 rfl;rw [h5] at hi
  have h1:P.lam₀ * X^2 ≤
   |∑ i:F1 m,∑ j:F1 m,∫ z in Z1 r₁,(2*P.G i j (Zf Finset.univ ks hs z)*Z0 i η z)*(η z*Z0 j w z)*w z| +
   |∑ S∈Finset.univ.erase (Finset.univ:Finset (Fin q)),∑ i:F1 m,∑ j:F1 m,∫ z in Z1 r₁,Z9 Sᶜ ks hs (P.G i j) (Zf S ks hs z)*Z0 j (Z9 S ks hs P.uT) z*((η z)^2*Z0 i w z+2 * η z*Z0 i η z*w z)| +
   |∫ z in Z1 r₁,Z9 (Finset.univ:Finset (Fin q))ᶜ ks hs (Zp P.c) (Zf Finset.univ ks hs z)*(Z0 (Fin.last m) (Z9 Finset.univ ks hs P.uT) z*(η z)^2*w z+Z9 Finset.univ ks hs P.uT z*(2 * η z*Z0 (Fin.last m) η z)*w z +
    Z9 Finset.univ ks hs P.uT z*(η z)^2*Z0 (Fin.last m) w z)| +
   |∑ S∈Finset.univ.erase (Finset.univ:Finset (Fin q)),∫ z in Z1 r₁,Z9 Sᶜ ks hs (Zp P.c) (Zf S ks hs z)*(Z0 (Fin.last m) (Z9 S ks hs P.uT) z*(η z)^2*w z+Z9 S ks hs P.uT z*(2 * η z*Z0 (Fin.last m) η z)*w z +
    Z9 S ks hs P.uT z*(η z)^2*Z0 (Fin.last m) w z)| := by
   linarith only [h7,hi,nAL (∑ i:F1 m,∑ j:F1 m,∫ z in Z1 r₁,(2*P.G i j (Zf Finset.univ ks hs z)*Z0 i η z)*(η z*Z0 j w z)*w z),nAL (∑ S∈Finset.univ.erase (Finset.univ:Finset (Fin q)),∑ i:F1 m,∑ j:F1 m,∫ z in Z1 r₁,
    Z9 Sᶜ ks hs (P.G i j) (Zf S ks hs z)*Z0 j (Z9 S ks hs P.uT) z*((η z)^2*Z0 i w z+2 * η z*Z0 i η z*w z)),
    lAS (∫ z in Z1 r₁,Z9 (Finset.univ:Finset (Fin q))ᶜ ks hs (Zp P.c) (Zf Finset.univ ks hs z)*(Z0 (Fin.last m) (Z9 Finset.univ ks hs P.uT) z*(η z)^2*w z+Z9 Finset.univ ks hs P.uT z*(2 * η z*Z0 (Fin.last m) η z)*w z +
     Z9 Finset.univ ks hs P.uT z*(η z)^2*Z0 (Fin.last m) w z)),
    lAS (∑ S∈Finset.univ.erase (Finset.univ:Finset (Fin q)),∫ z in Z1 r₁,Z9 Sᶜ ks hs (Zp P.c) (Zf S ks hs z)*(Z0 (Fin.last m) (Z9 S ks hs P.uT) z*(η z)^2*w z+Z9 S ks hs P.uT z*(2 * η z*Z0 (Fin.last m) η z)*w z +
     Z9 S ks hs P.uT z*(η z)^2*Z0 (Fin.last m) w z))]
  have g5:2*d^2*K₀ * max 1 C_η + 2*K₀ ≤ h0:=by
   dsimp [h0]
   have gl:0 ≤ 2*K₀ * max 1 C_η := by positivity
   linarith
  have hv:2*d^2*K₀ * max 1 C_η + K₀ ≤ h0:=by
   dsimp [h0]
   have gl:0 ≤ 2*K₀ * max 1 C_η := by positivity
   linarith
  have hw:2*d^2*K₀ * max 1 C_η + (2*K₀ * max 1 C_η + K₀) ≤ h0:=by
   dsimp [h0];linarith
  have g8:=aLA (aLA (aLA hB1 hB3) hB2) hB4;have hWX:(2*d^2*K₀ * max 1 C_η + 2*K₀)*(W₁ * X) ≤ h0*(W₁ * X) :=
   mR g5 (mN hW₁_nn hd)
  have hSX:(2*d^2*K₀ * max 1 C_η + K₀)*(h3*X) ≤ h0*(h3*X) :=
   mR hv (mN ho hd)
  have hSW:(2*d^2*K₀ * max 1 C_η + (2*K₀ * max 1 C_η + K₀))*(h3*W₁) ≤ h0*(h3*W₁) :=
   mR hw (mN ho hW₁_nn)
  have g9:(h0*(W₁ + h3))*X+(h0*h3)*W₁ + (2*K₀ * max 1 C_η)*W₁ ^ 2=h0*(W₁ * X)+h0*(h3*X)+h0*(h3*W₁)+2*K₀ * max 1 C_η * W₁ ^ 2:=by ring
  have gh:2*d^2*K₀ * max 1 C_η * W₁ * X+((2*d^2*K₀ * max 1 C_η * h3)*X+(2*d^2*K₀ * max 1 C_η * h3)*W₁)+(2*K₀ * W₁ * X+2*K₀ * max 1 C_η * W₁ ^ 2)+((K₀ * h3)*X+((2*K₀ * max 1 C_η + K₀)*h3)*W₁) =
   (2*d^2*K₀ * max 1 C_η + 2*K₀)*(W₁ * X)+(2*d^2*K₀ * max 1 C_η + K₀)*(h3*X)+(2*d^2*K₀ * max 1 C_η + (2*K₀ * max 1 C_η + K₀))*(h3*W₁)+2*K₀ * max 1 C_η * W₁ ^ 2:=by ring
  linarith only [h1,g8,gh,hWX,hSX,hSW,g9]
 have gm:=Vm P.hlam₀ hd (by positivity) (by positivity) hW₁_nn (by positivity) g4
 have hh:Zv r w ≤ X:=by
  apply rSL
  refine fSLS fun i _ => ?_
  have gn:Z1 (m:=m) r ⊆ Z1 (m:=m) r₁ := fun z hz l=>by
   have hl:=hz l;dsimp [Z1,Ze] at hl ⊢
   split_ifs at hl ⊢ <;> constructor <;> linarith [hl.1,hl.2]
  have h1:∫ z in Z1 r,(Z0 i w z)^2=∫ z in Z1 r,(η z*Z0 i w z)^2:=by
   refine sIC (Z4 _ _) fun z hz => ?_
   have hη1 : η z=1:=hη_1 z fun l=>by
    have hl:=hz l;dsimp [Z1,Ze] at hl;rw [abs_le]
    split_ifs at hl <;> constructor <;> linarith [hl.1,hl.2]
   rw [hη1,one_mul]
  rw [h1]
  exact sMS (hηdw_int i).1 (ae_of_all _ fun _=>sNN _) (Eventually.of_forall gn)
 have ga:h8*(2*h0+2*K₀ * max 1 C_η + 1) ≤ C_E:=lMR _ _
 have go:h0*(W₁ + h3)+h0*h3+W₁ ≤ (2*h0+2*K₀ * max 1 C_η + 1)*(W₁ + h3):=by
  have h1:0 ≤ (2*K₀ * max 1 C_η)*(W₁ + h3):=mN (by positivity) (aNN hW₁_nn ho);have h2:0 ≤ h0*W₁ := mN (by positivity) hW₁_nn;linarith [ho]
 have hx:0 ≤ h8:=rSN _
 calc
  Zv r w ≤ X:=hh
  _ ≤ h8*(h0*(W₁ + h3)+h0*h3+W₁):=gm
  _ ≤ h8*((2*h0+2*K₀ * max 1 C_η + 1)*(W₁ + h3)) :=
   mL go hx
  _=(h8*(2*h0+2*K₀ * max 1 C_η + 1))*(W₁ + h3):=by ring
  _ ≤ C_E*(W₁ + h3):=mR ga (by linarith)
lemma Vf {q:ℕ} (hq:1 ≤ q):((q+1:ℝ) / (q:ℝ))^q ≤ Real.exp 1:=by
 have h0:(0:ℝ) < (q:ℝ):=by positivity
 have h1:(q+1:ℝ) / (q:ℝ)=1+(q:ℝ)⁻¹ := by field_simp
 rw [h1]
 calc
  (1+(q:ℝ)⁻¹)^q ≤ (Real.exp ((q:ℝ)⁻¹))^q :=
   pLL (by positivity) (by linarith [Real.add_one_le_exp ((q:ℝ)⁻¹)]) q
  _=Real.exp ((q:ℝ)*(q:ℝ)⁻¹):=by rw [← Real.exp_nat_mul]
  _=Real.exp 1:=by rw [mul_inv_cancel₀ h0.ne']
lemma U3 {t:ℝ} (ht0:0 ≤ t) (ht1:t ≤ 1 / 2):∀ q:ℕ,∑ s∈Finset.range q,t^(q - s) ≤ 2*t:=by
 intro q
 induction q with
 | zero=>simp;linarith
 | succ q ih =>
  rw [Finset.sum_range_succ]
  have h0:∑ s∈Finset.range q,t^(q+1 - s)=t*∑ s∈Finset.range q,t^(q - s):=by
   rw [Finset.mul_sum]
   refine fSC rfl fun s hs => ?_
   have hsq:s < q:=Finset.mem_range.mp hs
   have heq:q+1 - s=(q - s)+1:=by omega
   rw [heq,pow_succ']
  have h2:q+1 - q=1:=by omega
  rw [h0,h2,pow_one];have h1:t*∑ s∈Finset.range q,t^(q - s) ≤ t*(2*t) :=
   mL ih ht0
  nlinarith
private lemma V4 {q:ℕ} {R₀ r K₁ B A₀ R₁ : ℝ} (hR₀ : 0 < R₀) (hRr:0 < R₀ - r) (hK₁ : 1 ≤ K₁) (hB:1 ≤ B) (hA₀ : 1 ≤ A₀) (hR₁ : 1 ≤ R₁) (hB_geom:2*A₀ * R₁ ≤ B) (g:Finset (Fin q)->ℝ) (hg:∀ S∈Finset.univ.erase (Finset.univ:Finset (Fin q)),
 g S ≤ Real.exp 1*(R₀ + 2)*A₀ ^ (q - S.card)*((q - S.card).factorial:ℝ)*K₁ * B^(S.card+1)*((q:ℝ)+1)*(S.card.factorial:ℝ)*R₁ ^ (q - S.card) / (R₀ - r)^(q+1)) :
 ∑ S∈Finset.univ.erase (Finset.univ:Finset (Fin q)),g S ≤ (4*Real.exp 1*(R₀ + 2)*A₀ * R₁ / B)*(K₁ * B^(q+1)*((q+1).factorial:ℝ) / (R₀ - r)^(q+1)):=by
 let h0:ℕ->ℝ:=fun s =>
  Real.exp 1*(R₀ + 2)*A₀ ^ (q - s)*((q - s).factorial:ℝ)*K₁ * B^(s+1)*((q:ℝ)+1)*(s.factorial:ℝ)*R₁ ^ (q - s) / (R₀ - r)^(q+1)
 have h8:∑ S∈Finset.univ.erase (Finset.univ:Finset (Fin q)),h0 S.card=∑ s∈Finset.range q,((q.choose s:ℝ)*h0 s):=by
  have h4:∀ S∈Finset.univ.erase (Finset.univ:Finset (Fin q)),S.card∈Finset.range q:=by
   intro S hS;rw [fMR]
   have hle:S.card ≤ q:=by simpa using Finset.card_le_univ S
   have hne:S.card ≠ q:=fun hc =>
    Finset.ne_of_mem_erase hS (Finset.eq_univ_of_card S (by simpa using hc))
   omega
  rw [← Finset.sum_fiberwise_of_maps_to h4]
  refine fSC rfl fun s hs => ?_
  have hsq:s < q:=Finset.mem_range.mp hs
  have h5:(Finset.univ.erase (Finset.univ:Finset (Fin q))).filter (fun S=>S.card=s)=Finset.powersetCard s (Finset.univ:Finset (Fin q)):=by
   ext S;simp only [fMF,Finset.mem_erase,fMU,and_true,Finset.mem_powersetCard,Finset.subset_univ,true_and]
   constructor
   · exact fun h=>h.2
   · intro hcard;refine ⟨?_,hcard⟩
     intro hu;subst hu;simp at hcard;omega
  rw [h5,fSC rfl (fun S hS=>by rw [(Finset.mem_powersetCard.mp hS).2]),Finset.sum_const,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
 have h1:∀ s∈Finset.range q,(q.choose s:ℝ)*h0 s=(Real.exp 1*(R₀ + 2)*(K₁ * B^(q+1)*((q+1).factorial:ℝ) / (R₀ - r)^(q+1)))*(A₀ * R₁ / B)^(q - s):=by
  intro s hs;have hsq:s ≤ q:=lL (Finset.mem_range.mp hs)
  have hch:((q.choose s:ℝ)*(s.factorial:ℝ)*((q - s).factorial:ℝ))=(q.factorial:ℝ):=by
   exact_mod_cast Nat.choose_mul_factorial_mul_factorial hsq
  have h9:((q+1).factorial:ℝ)=((q:ℝ)+1)*(q.factorial:ℝ):=by
   rw [Nat.factorial_succ];push_cast;ring
  have h2:B^(s+1)*B^(q - s)=B^(q+1):=by
   rw [← pow_add];congr 1;omega
  have h6:B^(q - s) ≠ 0:=pow_ne_zero _ (by linarith);dsimp [h0];rw [div_pow,mul_pow,h9,← h2,← hch]
  field_simp [h6]
 have h3:0 < B:=by linarith
 have hK₁_pos:0 < K₁ := by linarith
 have hA₀_pos:0 < A₀ := by linarith
 have hR₁_pos:0 < R₁ := by linarith
 have h7:=U3 (t:=A₀ * R₁ / B) (by positivity) (by rw [div_le_iff₀ h3];linarith) q
 calc
  ∑ S∈Finset.univ.erase (Finset.univ:Finset (Fin q)),g S ≤ ∑ S∈Finset.univ.erase (Finset.univ:Finset (Fin q)),h0 S.card :=
   fSLS hg
  _=∑ s∈Finset.range q,((q.choose s:ℝ)*h0 s):=h8
  _=(Real.exp 1*(R₀ + 2)*(K₁ * B^(q+1)*((q+1).factorial:ℝ) / (R₀ - r)^(q+1)))*∑ s∈Finset.range q,(A₀ * R₁ / B)^(q - s):=by
   rw [Finset.mul_sum];exact fSC rfl h1
  _ ≤ (Real.exp 1*(R₀ + 2)*(K₁ * B^(q+1)*((q+1).factorial:ℝ) / (R₀ - r)^(q+1)))*(2*(A₀ * R₁ / B)) :=
   mL h7 (by positivity)
  _ ≤ (4*Real.exp 1*(R₀ + 2)*A₀ * R₁ / B)*(K₁ * B^(q+1)*((q+1).factorial:ℝ) / (R₀ - r)^(q+1)):=by
   have hnn:0 ≤ (Real.exp 1*(R₀ + 2)*A₀ * R₁ / B)*(K₁ * B^(q+1)*((q+1).factorial:ℝ) / (R₀ - r)^(q+1)):=by positivity
   have h2_eq:(Real.exp 1*(R₀ + 2)*(K₁ * B^(q+1)*((q+1).factorial:ℝ) / (R₀ - r)^(q+1)))*(2*(A₀ * R₁ / B))=2*((Real.exp 1*(R₀ + 2)*A₀ * R₁ / B)*(K₁ * B^(q+1)*((q+1).factorial:ℝ) / (R₀ - r)^(q+1))):=by ring
   have h4_eq:(4*Real.exp 1*(R₀ + 2)*A₀ * R₁ / B)*(K₁ * B^(q+1)*((q+1).factorial:ℝ) / (R₀ - r)^(q+1))=4*((Real.exp 1*(R₀ + 2)*A₀ * R₁ / B)*(K₁ * B^(q+1)*((q+1).factorial:ℝ) / (R₀ - r)^(q+1))):=by ring
   linarith
private lemma W2 {m q:ℕ} (P:Zo m)
 {A₀ K₁ B R₁ r δ r₁ : ℝ}
 (hA₀ : 1 ≤ A₀) (hK₁_ge1:1 ≤ K₁) (hB_ge1:1 ≤ B) (hR₁_ge1:1 ≤ R₁)
 (hRr_pos:0 < P.R₀ - r) (hRr_le:P.R₀ - r ≤ R₁)
 (hδ_pos:0 < δ) (hr₁_def:r₁ = r + δ / 2) (hr₁_pos:0 < r₁) (hr₁_lt:r₁ < P.R₀)
 (hδ4_eq : δ / 4=(P.R₀ - r) / (4*((q:ℝ)+1)))
 (h1_add_inv:1 + δ⁻¹ ≤ (P.R₀ + 1)*((q:ℝ)+1) / (P.R₀ - r))
 (hratio_pow:∀ {ρ : ℝ} {s:ℕ},ρ ≤ r+3 * δ / 4->s ≤ q → 1 / (P.R₀ - ρ)^s ≤ Real.exp 1 / (P.R₀ - r)^s)
 (hbudget_mono:∀ {ρ : ℝ} {s:ℕ},ρ ≤ r+3 * δ / 4->s < q → (P.R₀ - r) / (4*((q:ℝ)+1)) ≤ (P.R₀ - ρ) / (4*((s:ℝ)+1)))
 (ih:∀ s < q,∀ {r' : ℝ} (ks' : Fin s->Fin m) (hs' : Fin s->ℝ),0 < r' -> r' < P.R₀ -> (∀ ℓ,hs' ℓ ≠ 0) → ∑ ℓ : Fin s,|hs' ℓ| < (P.R₀ - r') / (4*((s:ℝ)+1)) → Zv r' (Z8 ks' hs' P.uT) ≤ K₁ * B^(s+1)*((s+1).factorial:ℝ) / (P.R₀ - r')^(s+1))
 (hL2_of_order:∀ {s:ℕ} (k' : Fin s->Fin m) (h' : Fin s->ℝ),s ≤ q → (∀ ℓ,h' ℓ ≠ 0)->(∑ ℓ : Fin s,|h' ℓ| < δ / 4) → Zm r₁ (Z8 k' h' P.uT) ≤ Real.exp 1*K₁ * B^s*(s.factorial:ℝ) / (P.R₀ - r)^s)
 (ks:Fin q->Fin m) (hs:Fin q->ℝ) (hhs:∀ ℓ,hs ℓ ≠ 0) (hsum_δ4:∑ ℓ : Fin q,|hs ℓ| < δ / 4)
 (S:Finset (Fin q)) (hS:S∈Finset.univ.erase (Finset.univ:Finset (Fin q))) :
 A₀ ^ (q - S.card)*((q - S.card).factorial:ℝ)*(Zv r₁ (Z9 S ks hs P.uT)+(1 + δ⁻¹)*Zm r₁ (Z9 S ks hs P.uT)) ≤
 Real.exp 1*(P.R₀ + 2)*A₀ ^ (q - S.card)*((q - S.card).factorial:ℝ)*K₁ * B^(S.card+1)*((q:ℝ)+1)*(S.card.factorial:ℝ)*R₁ ^ (q - S.card) / (P.R₀ - r)^(q+1):=by
 have hR₀_pos:0 < P.R₀ := P.hR₀
 have hK₁_pos:0 < K₁ := by linarith
 have hB_pos:0 < B:=by linarith
 have hA₀_pos:0 < A₀ := by linarith
 have hR₁_pos:0 < R₁ := by linarith
 have h9:S ≠ Finset.univ:=Finset.ne_of_mem_erase hS
 have h0:S.card < q:=by
  have hle:S.card ≤ q:=by simpa using Finset.card_le_univ S
  have hne:S.card ≠ q:=fun hc=>h9 (Finset.eq_univ_of_card S (by simpa using hc))
  omega
 obtain ⟨ks',hs',hfn,hi,hsum'⟩:=Y7 S ks hs
 rw [hfn P.uT]
 have ha:∀ ℓ,hs' ℓ ≠ 0:=fun ℓ => by
  obtain ⟨ℓ₀,_,heq⟩:=hi ℓ;rw [heq];exact hhs ℓ₀
 have h2:∑ ℓ : Fin S.card,|hs' ℓ| < δ / 4:=by
  rw [hsum']
  exact lt_of_le_of_lt (Finset.sum_le_univ_sum_of_nonneg fun _=>aN _) hsum_δ4
 have h3:Zv r₁ (Z8 ks' hs' P.uT) ≤ Real.exp 1*K₁ * B^(S.card+1)*((S.card+1).factorial:ℝ) / (P.R₀ - r)^(S.card+1):=by
  have hd:∑ ℓ : Fin S.card,|hs' ℓ| < (P.R₀ - r₁) / (4*((S.card:ℝ)+1)):=by
   have h1:∑ ℓ : Fin S.card,|hs' ℓ| < (P.R₀ - r) / (4*((q:ℝ)+1)):=by rwa [← hδ4_eq]
   exact lt_of_lt_of_le h1 (hbudget_mono (by linarith) h0)
  have hih:=ih S.card h0 ks' hs' hr₁_pos hr₁_lt ha hd;have he:=hratio_pow (ρ := r₁) (s:=S.card+1) (by linarith) (by omega)
  have hf:Zv r₁ (Z8 ks' hs' P.uT) ≤ (K₁ * B^(S.card+1)*((S.card+1).factorial:ℝ))*(1 / (P.R₀ - r₁)^(S.card+1)):=by
   rw [← mul_div_assoc,mul_one];exact hih
  calc
   Zv r₁ (Z8 ks' hs' P.uT) ≤ (K₁ * B^(S.card+1)*((S.card+1).factorial:ℝ))*(1 / (P.R₀ - r₁)^(S.card+1)):=hf
   _ ≤ (K₁ * B^(S.card+1)*((S.card+1).factorial:ℝ))*(Real.exp 1 / (P.R₀ - r)^(S.card+1)) :=
    mL he (by positivity)
   _=Real.exp 1*K₁ * B^(S.card+1)*((S.card+1).factorial:ℝ) / (P.R₀ - r)^(S.card+1):=by ring
 have hL2_S:(1 + δ⁻¹)*Zm r₁ (Z8 ks' hs' P.uT) ≤ Real.exp 1*(P.R₀ + 1)*K₁ * B^(S.card+1)*((q:ℝ)+1)*(S.card.factorial:ℝ) / (P.R₀ - r)^(S.card+1):=by
  have hW:=hL2_of_order ks' hs' (lL h0) ha h2;have hb:=mMM h1_add_inv hW (Yc _ _) (by positivity);have h5:B^S.card ≤ B^(S.card+1) :=
   pLR hB_ge1 (Nat.le_succ S.card)
  have hg:((P.R₀ + 1)*((q:ℝ)+1) / (P.R₀ - r))*(Real.exp 1*K₁ * B^S.card*(S.card.factorial:ℝ) / (P.R₀ - r)^S.card)=Real.exp 1*(P.R₀ + 1)*K₁ * B^S.card*((q:ℝ)+1)*(S.card.factorial:ℝ) / (P.R₀ - r)^(S.card+1):=by
   rw [div_mul_div_comm,← pow_succ'];ring
  rw [hg] at hb
  refine lT hb (div_le_div_of_nonneg_right ?_ (by positivity))
  exact mR (mR (mL h5 (by positivity)) (by positivity)) (nCN _)
 have h4:((S.card+1).factorial:ℝ) ≤ ((q:ℝ)+1)*(S.card.factorial:ℝ):=by
  rw [Nat.factorial_succ];push_cast;exact mR (by exact_mod_cast Nat.succ_le_succ (lL h0)) (nCN _)
 have hGrad_S2:Zv r₁ (Z8 ks' hs' P.uT) ≤ Real.exp 1*K₁ * B^(S.card+1)*((q:ℝ)+1)*(S.card.factorial:ℝ) / (P.R₀ - r)^(S.card+1):=by
  refine lT h3 ?_
  have:Real.exp 1*K₁ * B^(S.card+1)*((S.card+1).factorial:ℝ) ≤ Real.exp 1*K₁ * B^(S.card+1)*(((q:ℝ)+1)*(S.card.factorial:ℝ)) :=
   mL h4 (by positivity)
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)
 have h6:Zv r₁ (Z8 ks' hs' P.uT)+(1 + δ⁻¹)*Zm r₁ (Z8 ks' hs' P.uT) ≤ Real.exp 1*(P.R₀ + 2)*K₁ * B^(S.card+1)*((q:ℝ)+1)*(S.card.factorial:ℝ) / (P.R₀ - r)^(S.card+1):=by
  have heq:Real.exp 1*K₁ * B^(S.card+1)*((q:ℝ)+1)*(S.card.factorial:ℝ) / (P.R₀ - r)^(S.card+1)+Real.exp 1*(P.R₀ + 1)*K₁ * B^(S.card+1)*((q:ℝ)+1)*(S.card.factorial:ℝ) / (P.R₀ - r)^(S.card+1) =
   Real.exp 1*(P.R₀ + 2)*K₁ * B^(S.card+1)*((q:ℝ)+1)*(S.card.factorial:ℝ) / (P.R₀ - r)^(S.card+1):=by ring
  linarith
 have h7:1 / (P.R₀ - r)^(S.card+1) ≤ R₁ ^ (q - S.card) / (P.R₀ - r)^(q+1):=by
  have hh:(S.card+1)+(q - S.card)=q+1:=by omega
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← hh,pow_add,mul_comm (R₁ ^ (q - S.card))];have hle:(P.R₀ - r)^(q - S.card) ≤ R₁ ^ (q - S.card) :=
   pLL hRr_pos.le hRr_le (q - S.card)
  exact mL hle (by positivity)
 have h8:=mL h6 (by positivity:0 ≤ A₀ ^ (q - S.card)*((q - S.card).factorial:ℝ))
 calc
  A₀ ^ (q - S.card)*((q - S.card).factorial:ℝ)*(Zv r₁ (Z8 ks' hs' P.uT)+(1 + δ⁻¹)*Zm r₁ (Z8 ks' hs' P.uT)) ≤ (A₀ ^ (q - S.card)*((q - S.card).factorial:ℝ)*(Real.exp 1*(P.R₀ + 2)*K₁ * B^(S.card+1)*((q:ℝ)+1)*(S.card.factorial:ℝ))) *
   (1 / (P.R₀ - r)^(S.card+1)):=by
   refine lT h8 (le_of_eq ?_);ring
  _ ≤ (A₀ ^ (q - S.card)*((q - S.card).factorial:ℝ)*(Real.exp 1*(P.R₀ + 2)*K₁ * B^(S.card+1)*((q:ℝ)+1)*(S.card.factorial:ℝ)))*(R₁ ^ (q - S.card) / (P.R₀ - r)^(q+1)) :=
   mL h7 (by positivity)
  _=Real.exp 1*(P.R₀ + 2)*A₀ ^ (q - S.card)*((q - S.card).factorial:ℝ)*K₁ * B^(S.card+1)*((q:ℝ)+1)*(S.card.factorial:ℝ)*R₁ ^ (q - S.card) / (P.R₀ - r)^(q+1):=by ring
private lemma Xu {m:ℕ} (P:Zo m)
 {A₀ C_E K₁ B R₁ : ℝ}
 (hA₀ : 1 ≤ A₀) (hCE:1 ≤ C_E) (hK₁_ge1:1 ≤ K₁) (hK₁_L2:Zm P.R₀ P.uT ≤ K₁)
 (hB_ge1:1 ≤ B) (hB_geom:2*A₀ * R₁ ≤ B)
 (hB_big:16*C_E*Real.exp 1*(P.R₀ + 1)*A₀ * R₁ ≤ B)
 (hR₁_ge1:1 ≤ R₁) (hR₁_geR:P.R₀ ≤ R₁)
 (henergy:∀ {q:ℕ} (ks:Fin q->Fin m) (hs:Fin q->ℝ),(∀ ℓ,hs ℓ ≠ 0) →
  ∀ {r δ : ℝ},0 < r->0 < δ -> r + δ < P.R₀ -> (∑ ℓ : Fin q,|hs ℓ| < δ / 4) → Zv r (Z8 ks hs P.uT) ≤ C_E*((1 + δ⁻¹)*Zm (r + δ / 2) (Z8 ks hs P.uT)+∑ S∈Finset.univ.erase (Finset.univ:Finset (Fin q)),A₀ ^ (q - S.card)*((q - S.card).factorial:ℝ) *
   (Zv (r + δ / 2) (Z9 S ks hs P.uT)+(1 + δ⁻¹)*Zm (r + δ / 2) (Z9 S ks hs P.uT))))
 {q:ℕ} (hq_ge1:1 ≤ q)
 (ih:∀ s < q,∀ {r:ℝ} (ks:Fin s->Fin m) (hs:Fin s->ℝ),0 < r->r < P.R₀ -> (∀ ℓ,hs ℓ ≠ 0) → ∑ ℓ : Fin s,|hs ℓ| < (P.R₀ - r) / (4*((s:ℝ)+1)) → Zv r (Z8 ks hs P.uT) ≤ K₁ * B^(s+1)*((s+1).factorial:ℝ) / (P.R₀ - r)^(s+1))
 {r:ℝ} (ks:Fin q->Fin m) (hs:Fin q->ℝ)
 (hr:0 < r) (hrR:r < P.R₀) (hhs:∀ ℓ,hs ℓ ≠ 0)
 (hsum:∑ ℓ : Fin q,|hs ℓ| < (P.R₀ - r) / (4*((q:ℝ)+1))) :
 Zv r (Z8 ks hs P.uT) ≤ K₁ * B^(q+1)*((q+1).factorial:ℝ) / (P.R₀ - r)^(q+1):=by
 have hR₀_pos:0 < P.R₀ := P.hR₀
 have hK₁_pos:0 < K₁ := by linarith
 have ht:0 < B:=by linarith
 have hA₀_pos:0 < A₀ := by linarith
 have hR₁_pos:0 < R₁ := by linarith
 have hf:(1:ℝ) ≤ Real.exp 1:=by linarith [Real.add_one_le_exp (1:ℝ)]
 have h0:0 < P.R₀ - r:=sub_pos.mpr hrR;have hu:P.R₀ - r ≤ R₁ := lT (by linarith) hR₁_geR
 have hg:(0:ℝ) < (q:ℝ):=by exact_mod_cast hq_ge1
 set δ : ℝ:=(P.R₀ - r) / ((q:ℝ)+1) with hδ_def
 have hδ_pos:0 < δ := div_pos h0 (by positivity)
 have hrδ_lt:r + δ < P.R₀ := by
  have hlt : δ < P.R₀ - r:=by
   dsimp [δ];rw [div_lt_iff₀ (by positivity)]
   have:(1:ℝ) < (q:ℝ)+1:=by linarith
   nlinarith
  linarith
 have hδ4_eq : δ / 4=(P.R₀ - r) / (4*((q:ℝ)+1)):=by
  dsimp [δ];rw [div_div];ring_nf
 have hsum_δ4:∑ ℓ : Fin q,|hs ℓ| < δ / 4:=by rwa [hδ4_eq]
 set r₁ : ℝ:=r + δ / 2 with hr₁_def
 have hr₁_pos:0 < r₁ := by linarith
 have hr₁_lt:r₁ < P.R₀ := by linarith
 have h9:1 + δ⁻¹ ≤ (P.R₀ + 1)*((q:ℝ)+1) / (P.R₀ - r):=by
  have hy : δ⁻¹ = ((q:ℝ)+1) / (P.R₀ - r):=by dsimp [δ];field_simp
  rw [hy]
  have h1:(1:ℝ) ≤ P.R₀ * ((q:ℝ)+1) / (P.R₀ - r):=by
   rw [le_div_iff₀ h0]
   have:(1:ℝ) ≤ (q:ℝ)+1:=by linarith
   nlinarith
  have h2:P.R₀ * ((q:ℝ)+1) / (P.R₀ - r)+((q:ℝ)+1) / (P.R₀ - r)=(P.R₀ + 1)*((q:ℝ)+1) / (P.R₀ - r):=by ring
  linarith
 have ha:∀ {ρ : ℝ} {s:ℕ},ρ ≤ r+3 * δ / 4->s ≤ q → 1 / (P.R₀ - ρ)^s ≤ Real.exp 1 / (P.R₀ - r)^s:=by
  intro ρ s hρ hq
  have hRρ_ge:(P.R₀ - r)*((q:ℝ) / ((q:ℝ)+1)) ≤ P.R₀ - ρ := by
   have h1:P.R₀ - (r+3 * δ / 4)=(P.R₀ - r)*(1 - 3 / (4*((q:ℝ)+1))):=by
    dsimp [δ];field_simp;ring
   have h2:(q:ℝ) / ((q:ℝ)+1) ≤ 1 - 3 / (4*((q:ℝ)+1)):=by
    rw [div_le_iff₀ (by positivity)]
    have:0 < (q:ℝ)+1:=by positivity
    field_simp;linarith
   have h3:=mL h2 h0.le;linarith
  have hRρ_pos:0 < P.R₀ - ρ := lt_of_lt_of_le (by positivity) hRρ_ge
  have ho:(P.R₀ - ρ)⁻¹ ≤ ((q:ℝ)+1) / (q:ℝ)*(P.R₀ - r)⁻¹ := by
   have h1:(P.R₀ - r)*((q:ℝ) / ((q:ℝ)+1)) > 0:=by positivity
   have h2:=inv_anti₀ h1 hRρ_ge
   have h3:((P.R₀ - r)*((q:ℝ) / ((q:ℝ)+1)))⁻¹ = ((q:ℝ)+1) / (q:ℝ)*(P.R₀ - r)⁻¹ := by
    field_simp
   linarith
  have hp:(((q:ℝ)+1) / (q:ℝ))^s ≤ Real.exp 1:=by
   have g0:(1:ℝ) ≤ ((q:ℝ)+1) / (q:ℝ):=by
    rw [le_div_iff₀ hg];linarith
   exact lT (pLR g0 hq) (Vf hq_ge1)
  calc
   1 / (P.R₀ - ρ)^s=((P.R₀ - ρ)⁻¹)^s:=by rw [one_div,inv_pow]
   _ ≤ (((q:ℝ)+1) / (q:ℝ)*(P.R₀ - r)⁻¹)^s :=
    pLL (by positivity) ho s
   _=(((q:ℝ)+1) / (q:ℝ))^s*(1 / (P.R₀ - r)^s):=by
    rw [mul_pow,one_div,inv_pow]
   _ ≤ Real.exp 1*(1 / (P.R₀ - r)^s) :=
    mR hp (by positivity)
   _=Real.exp 1 / (P.R₀ - r)^s:=by ring
 have h6:∀ {ρ : ℝ} {s:ℕ},ρ ≤ r+3 * δ / 4->s < q → (P.R₀ - r) / (4*((q:ℝ)+1)) ≤ (P.R₀ - ρ) / (4*((s:ℝ)+1)):=by
  intro ρ s hρ hsq
  have hq:((s:ℝ)+1) ≤ (q:ℝ):=by exact_mod_cast hsq
  have hRρ_ge:(P.R₀ - r)*((q:ℝ) / ((q:ℝ)+1)) ≤ P.R₀ - ρ := by
   have h1:P.R₀ - (r+3 * δ / 4)=(P.R₀ - r)*(1 - 3 / (4*((q:ℝ)+1))):=by
    dsimp [δ];field_simp;ring
   have h2:(q:ℝ) / ((q:ℝ)+1) ≤ 1 - 3 / (4*((q:ℝ)+1)):=by
    rw [div_le_iff₀ (by positivity)];field_simp;linarith
   linarith [mL h2 h0.le]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hx:(P.R₀ - r)*(4*((s:ℝ)+1)) ≤ (P.R₀ - r)*(4*(q:ℝ)):=by nlinarith
  have hmul2:(P.R₀ - r)*(4*(q:ℝ))=(P.R₀ - r)*((q:ℝ) / ((q:ℝ)+1))*(4*((q:ℝ)+1)):=by
   field_simp
  nlinarith [mR hRρ_ge (by positivity:0 ≤ 4*((q:ℝ)+1))]
 have h7:∀ {s:ℕ} (k' : Fin s->Fin m) (h' : Fin s->ℝ),s ≤ q → (∀ ℓ,h' ℓ ≠ 0)->(∑ ℓ : Fin s,|h' ℓ| < δ / 4) → Zm r₁ (Z8 k' h' P.uT) ≤ Real.exp 1*K₁ * B^s*(s.factorial:ℝ) / (P.R₀ - r)^s:=by
  intro s k' h' hsq hh' hsum'
  rcases s with _ | s'
  · simp only [Z8,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one]
    have g1:Z1 (m:=m) r₁ ⊆ Z1 (m:=m) P.R₀ := fun z hz i=>by
     have hi:=hz i;dsimp [Z1,Ze] at hi ⊢
     split_ifs at hi ⊢ <;> constructor <;> linarith [hi.1,hi.2]
    have hv:∀ i:F1 m,-P.R₀ < (if i=Fin.last m then 0 else P.R₀):=by
     intro i;split_ifs <;> linarith [P.hR₀]
    have g2:IOn (fun z=>(P.uT z)^2) (Z1 P.R₀) :=
     ((P.hC1.continuousOn.pow 2).integrableOn_compact (Zj hv)).mono_set sC
    have hmono:Zm r₁ P.uT ≤ Zm P.R₀ P.uT :=
     rSL (sMS g2 (ae_of_all _ fun _=>sNN _) (Eventually.of_forall g1))
    nlinarith [hK₁_L2,hf,hK₁_ge1]
  · have hh:s' < q:=by omega
    rw [fUS] at hsum'
    have hnn' : 0 ≤ ∑ j:Fin s',|h' j.succ| := fSN fun _ _=>aN _
    have h0_lt:|h' 0| < δ / 4:=by linarith
    set ρ : ℝ:=r₁ + |h' 0| with hρ_def
    have hρ_le : ρ ≤ r+3 * δ / 4:=by dsimp [ρ,r₁];linarith
    have hρ_lt : ρ < P.R₀ := by linarith
    have hj:CDO ℝ 1 (Z8 (fun j=>k' j.succ) (fun j=>h' j.succ) P.uT) (closure (Z1 ρ)) :=
     Y6 (fun j=>k' j.succ) (fun j=>h' j.succ) (by linarith [aN (h' 0)]) (by dsimp [ρ,r₁];linarith) P.hC1
    have hk:=Vx (k' 0) (hh' 0) hr₁_pos le_rfl hj
    have hb:Zm r₁ (Z8 k' h' P.uT) ≤ Zv ρ (Z8 (fun j=>k' j.succ) (fun j=>h' j.succ) P.uT) :=
     lT (rSL hk) (Yh ρ _ (Fin.castSucc (k' 0)))
    have hl:∑ j:Fin s',|h' j.succ| < (P.R₀ - ρ) / (4*((s' : ℝ)+1)):=by
     have h1:∑ j:Fin s',|h' j.succ| < (P.R₀ - r) / (4*((q:ℝ)+1)):=by
      linarith [aN (h' 0),hδ4_eq]
     exact lt_of_lt_of_le h1 (h6 hρ_le hh)
    have hih:=ih s' hh (fun j=>k' j.succ) (fun j=>h' j.succ) (by linarith [aN (h' 0)]) hρ_lt (fun j=>hh' j.succ) hl
    have g3:=ha (ρ := ρ) (s:=s' + 1) hρ_le hsq
    have g4:K₁ * B^(s' + 1)*((s' + 1).factorial:ℝ) / (P.R₀ - ρ)^(s' + 1)=(K₁ * B^(s' + 1)*((s' + 1).factorial:ℝ))*(1 / (P.R₀ - ρ)^(s' + 1)):=by ring
    calc
     Zm r₁ (Z8 k' h' P.uT) ≤ K₁ * B^(s' + 1)*((s' + 1).factorial:ℝ) / (P.R₀ - ρ)^(s' + 1) :=
      lT hb hih
     _=(K₁ * B^(s' + 1)*((s' + 1).factorial:ℝ))*(1 / (P.R₀ - ρ)^(s' + 1)):=g4
     _ ≤ (K₁ * B^(s' + 1)*((s' + 1).factorial:ℝ))*(Real.exp 1 / (P.R₀ - r)^(s' + 1)) :=
      mL g3 (by positivity)
     _=Real.exp 1*K₁ * B^(s' + 1)*((s' + 1).factorial:ℝ) / (P.R₀ - r)^(s' + 1):=by ring
 have hw:(1 + δ⁻¹)*Zm r₁ (Z8 ks hs P.uT) ≤ (Real.exp 1*(P.R₀ + 1) / B)*(K₁ * B^(q+1)*((q+1).factorial:ℝ) / (P.R₀ - r)^(q+1)):=by
  have hW:=h7 ks hs le_rfl hhs hsum_δ4;have hx:=mMM h9 hW (Yc _ _) (by positivity)
  have g5:((q+1).factorial:ℝ)=((q:ℝ)+1)*(q.factorial:ℝ):=by
   rw [Nat.factorial_succ];push_cast;ring
  have hB_ne:B ≠ 0:=by linarith
  have hRr_ne:P.R₀ - r ≠ 0:=h0.ne'
  refine lT hx (le_of_eq ?_)
  rw [g5,pow_succ',pow_succ'];field_simp
 have hm:=W2 P hA₀ hK₁_ge1 hB_ge1 hR₁_ge1 h0 hu hδ_pos hr₁_def hr₁_pos hr₁_lt hδ4_eq h9 ha h6 ih h7 ks hs hhs hsum_δ4;have hn:=V4 hR₀_pos h0 hK₁_ge1 hB_ge1 hA₀ hR₁_ge1 hB_geom _ hm;have he:=henergy ks hs hhs hr hδ_pos hrδ_lt hsum_δ4
 have hd:C_E*(Real.exp 1*(P.R₀ + 1) / B+4*Real.exp 1*(P.R₀ + 2)*A₀ * R₁ / B) ≤ 1:=by
  rw [← add_div,← mul_div_assoc,div_le_iff₀ ht,one_mul]
  have h1:P.R₀ + 2 ≤ 2*(P.R₀ + 1):=by linarith [P.hR₀]
  have h2:(1:ℝ) ≤ A₀ * R₁ := one_le_mul_of_one_le_of_one_le hA₀ hR₁_ge1
  have h3:Real.exp 1*(P.R₀ + 1) ≤ Real.exp 1*(P.R₀ + 1)*A₀ * R₁ := by
   have:=le_mul_of_one_le_right (by positivity:0 ≤ Real.exp 1*(P.R₀ + 1)) h2;linarith
  have h4:4*Real.exp 1*(P.R₀ + 2)*A₀ * R₁ ≤ 8*Real.exp 1*(P.R₀ + 1)*A₀ * R₁ := by
   have:=mL (mR h1 (by positivity:0 ≤ A₀ * R₁)) (by positivity:0 ≤ 4*Real.exp 1);linarith
  have h5:C_E*(Real.exp 1*(P.R₀ + 1)+4*Real.exp 1*(P.R₀ + 2)*A₀ * R₁) ≤ 9*C_E*Real.exp 1*(P.R₀ + 1)*A₀ * R₁ := by
   have:=mL (show Real.exp 1*(P.R₀ + 1)+4*Real.exp 1*(P.R₀ + 2)*A₀ * R₁ ≤ 9*Real.exp 1*(P.R₀ + 1)*A₀ * R₁ by linarith) (by positivity:0 ≤ C_E)
   linarith
  have h16:9*C_E*Real.exp 1*(P.R₀ + 1)*A₀ * R₁ ≤ 16*C_E*Real.exp 1*(P.R₀ + 1)*A₀ * R₁ := by
   have:0 ≤ C_E*Real.exp 1*(P.R₀ + 1)*A₀ * R₁ := by positivity
   linarith
  linarith [hB_big]
 set h8:ℝ:=K₁ * B^(q+1)*((q+1).factorial:ℝ) / (P.R₀ - r)^(q+1)
 have hc:0 ≤ h8:=by positivity
 calc
  Zv r (Z8 ks hs P.uT) ≤ C_E*((Real.exp 1*(P.R₀ + 1) / B)*h8+(4*Real.exp 1*(P.R₀ + 2)*A₀ * R₁ / B)*h8) :=
   lT he (mL (aLA hw hn) (by linarith))
  _=(C_E*(Real.exp 1*(P.R₀ + 1) / B+4*Real.exp 1*(P.R₀ + 2)*A₀ * R₁ / B))*h8:=by ring
  _ ≤ 1*h8:=mR hd hc
  _=h8:=one_mul _
lemma Wi {m:ℕ} (P:Zo m):∃ K₁ B:ℝ,1 ≤ K₁ ∧ 1 ≤ B ∧
 ∀ (q:ℕ) {r:ℝ} (ks:Fin q->Fin m) (hs:Fin q->ℝ),0 < r->r < P.R₀ -> (∀ ℓ,hs ℓ ≠ 0) → ∑ ℓ : Fin q,|hs ℓ| < (P.R₀ - r) / (4*((q:ℝ)+1)) → Zv r (Z8 ks hs P.uT) ≤ K₁ * B^(q+1)*((q+1).factorial:ℝ) / (P.R₀ - r)^(q+1):=by
 obtain ⟨K₀,A₀,hK₀,hA₀,ha,hb⟩:=Wu P
 obtain ⟨C_E,hCE,h7⟩:=Vu P hK₀ hA₀ ha hb
 let K₁ : ℝ:=max 1 (max (Zm P.R₀ P.uT) (Zv P.R₀ P.uT*P.R₀));have hK₁_ge1:1 ≤ K₁ := lML _ _;have hK₁_L2:Zm P.R₀ P.uT ≤ K₁ := lT (lML _ _) (lMR _ _);have hK₁_Grad:Zv P.R₀ P.uT*P.R₀ ≤ K₁ := lT (lMR _ _) (lMR _ _);let R₁ : ℝ:=max 1 P.R₀
 let B:ℝ:=max 1 (max (2*A₀ * R₁) (16*C_E*Real.exp 1*(P.R₀ + 1)*A₀ * R₁));have h0:1 ≤ B:=lML _ _;have h5:2*A₀ * R₁ ≤ B:=lT (lML _ _) (lMR _ _);have h8:16*C_E*Real.exp 1*(P.R₀ + 1)*A₀ * R₁ ≤ B :=
  lT (lMR _ _) (lMR _ _)
 have hR₁_ge1:1 ≤ R₁ := lML _ _;have hR₁_geR:P.R₀ ≤ R₁ := lMR _ _
 refine ⟨K₁,B,hK₁_ge1,h0,?_⟩
 intro q
 induction q using Nat.strong_induction_on with
 | h q ih =>
  intro r ks hs hr hrR hhs hsum
  by_cases hq0:q=0
  · subst hq0
    have h6:0 < P.R₀ - r:=sub_pos.mpr hrR;simp only [Z8,Nat.zero_add,pow_one,Nat.factorial_one,Nat.cast_one,mul_one]
    have h4:∀ i:F1 m,-P.R₀ < (if i=Fin.last m then 0 else P.R₀):=by
     intro i;split_ifs <;> linarith [P.hR₀]
    have hc:Z1 (m:=m) r ⊆ Z1 (m:=m) P.R₀ := fun z hz i=>by
     have hi:=hz i;dsimp [Z1,Ze] at hi ⊢
     split_ifs at hi ⊢ <;> constructor <;> linarith [hi.1,hi.2]
    have hmono:Zv r P.uT ≤ Zv P.R₀ P.uT:=by
     apply rSL
     refine fSLS fun i _ => ?_
     have h9:COn (fun z=>(fderivWithin ℝ P.uT (closure (Z1 P.R₀)) z (Zc i))^2) (closure (Z1 P.R₀)) :=
      ((P.hC1.continuousOn_fderivWithin (Y0 h4) le_rfl).clm_apply cOC).pow 2
     have hd:IOn (fun z=>(Z0 i P.uT z)^2) (Z1 P.R₀) :=
      ((h9.integrableOn_compact (Zj h4)).mono_set sC).congr_fun (fun z hz=>by
       dsimp [Z0]
       rw [fderivWithin_of_mem_nhds (fMS ((Yk P.R₀).mem_nhds hz) sC)])
       (Z4 _ _)
     exact sMS hd (ae_of_all _ fun _=>sNN _) (Eventually.of_forall hc)
    have h1:Zv P.R₀ P.uT ≤ K₁ / P.R₀ := (le_div_iff₀ P.hR₀).mpr hK₁_Grad;have h2:K₁ / P.R₀ ≤ K₁ / (P.R₀ - r) :=
     div_le_div_of_nonneg_left (by linarith) h6 (by linarith)
    have h3:K₁ / (P.R₀ - r) ≤ K₁ * B / (P.R₀ - r):=by gcongr;nlinarith
    linarith
  · exact Xu P hA₀ hCE hK₁_ge1 hK₁_L2 h0 h5 h8 hR₁_ge1 hR₁_geR h7 (Nat.one_le_iff_ne_zero.mpr hq0) ih ks hs hr hrR hhs hsum
def Zu {m:ℕ} (β : Fin m->ℕ):F1 m->ℕ :=
 Fin.snoc β 0
@[simp] lemma Vw {m:ℕ} (β : Fin m->ℕ) (k:Fin m):Zu β (Fin.castSucc k) = β k:=by simp [Zu]
@[simp] lemma Uj {m:ℕ} (β : Fin m->ℕ):Zu β (Fin.last m)=0:=by simp [Zu]
lemma Vo {m:ℕ} (β : Fin m->ℕ):Z2 (Zu β)=∑ k:Fin m,β k:=by
 simp [Z2,fSU]
lemma Wt {m:ℕ} (β : Fin m->ℕ):∃ ks:Fin (∑ k:Fin m,β k)->Fin m,Y3 (fun ℓ => Fin.castSucc (ks ℓ))=Zu β := by
 have h4:∀ (q:ℕ) (β : Fin m->ℕ),(∑ k:Fin m,β k=q) → ∃ ks:Fin q->Fin m,Y3 (fun ℓ => Fin.castSucc (ks ℓ))=Zu β := by
  intro q
  induction q with
  | zero =>
   intro β hq
   refine ⟨Fin.elim0,?_⟩
   ext i;refine Fin.lastCases ?_ ?_ i
   · simp [Y3]
   · intro k
     have hk0 : β k=0:=by
      have hle : β k ≤ ∑ j:Fin m,β j:=fSL (fun _ _=>Nat.zero_le _) (fMU k)
      omega
     simp [Y3,hk0]
  | succ q ih =>
   intro β hq
   have hex:∃ k:Fin m,0 < β k:=by
    by_contra hall;push_neg at hall
    have:∑ j:Fin m,β j=0:=Finset.sum_eq_zero fun j _=>Nat.eq_zero_of_le_zero (hall j)
    omega
   obtain ⟨k0,hk0⟩:=hex
   let β' : Fin m->ℕ:=Function.update β k0 (β k0 - 1)
   have hq' : ∑ j:Fin m,β' j=q:=by
    have h1:∑ j:Fin m,β j = β k0+∑ j∈Finset.univ.erase k0,β j :=
     (Finset.add_sum_erase _ _ (fMU k0)).symm
    have h2:∑ j:Fin m,β' j = β' k0+∑ j∈Finset.univ.erase k0,β' j :=
     (Finset.add_sum_erase _ _ (fMU k0)).symm
    have h3:∑ j∈Finset.univ.erase k0,β' j=∑ j∈Finset.univ.erase k0,β j :=
     fSC rfl fun j hj=>by simp [β',Finset.ne_of_mem_erase hj]
    have hβ'0 : β' k0 = β k0 - 1:=Function.update_self k0 _ β;omega
   obtain ⟨ks',hks'⟩:=ih β' hq'
   refine ⟨@Fin.cons q (fun _=>Fin m) k0 ks',?_⟩
   ext i
   simp only [Y3,Finset.card_filter,fUS,Fin.cons_zero,Fin.cons_succ]
   have h0:∑ x:Fin q,(if Fin.castSucc (ks' x)=i then 1 else 0)=Zu β' i:=by
    have h:=congrFun hks' i;simp only [Y3,Finset.card_filter] at h
    exact h
   rw [h0]
   refine Fin.lastCases ?_ ?_ i
   · simp [cSn]
   · intro k
     simp only [Vw,Fin.castSucc_inj]
     by_cases hk:k=k0
     · subst hk;simp [β'];omega
     · have hne:k0 ≠ k:=Ne.symm hk
       simp [β',hk,hne]
 exact h4 (∑ k:Fin m,β k) β rfl
theorem W9 {m:ℕ} (P:Zo m):∃ K₂ B₁ : ℝ,1 ≤ K₂ ∧ 1 ≤ B₁ ∧ (IOn (fun z=>(P.uT z)^2) (Z1 (P.R₀ / 2))∧Zm (P.R₀ / 2) P.uT ≤ K₂)∧∀ (β : Fin m->ℕ) (j:F1 m),IOn (fun z=>(Z0 j (Z3 (Zu β) P.uT) z)^2) (Z1 (P.R₀ / 2))∧Zm (P.R₀ / 2) (Z0 j (Z3 (Zu β) P.uT)) ≤
 K₂ * B₁ ^ (Z2 (Zu β)+1)*((Z2 (Zu β)+1).factorial:ℝ):=by
 obtain ⟨K₁,B,hK₁,hB,g1⟩:=Wi P
 let K₂ : ℝ:=max K₁ (Zm (P.R₀ / 2) P.uT);let B₁ : ℝ:=max 1 (2*B / P.R₀);have hK₂_ge1:1 ≤ K₂ := lT hK₁ (lML _ _);have hB₁_ge1:1 ≤ B₁ := lML _ _;have hR₀_pos:0 < P.R₀ := P.hR₀
 have ho:∀ i:F1 m,-P.R₀ < (if i=Fin.last m then 0 else P.R₀):=by
  intro i;split_ifs <;> linarith [P.hR₀]
 have h0:Z1 (m:=m) (P.R₀ / 2) ⊆ Z1 (m:=m) P.R₀ := fun z hz i=>by
  have hi:=hz i;dsimp [Z1,Ze] at hi ⊢
  split_ifs at hi ⊢ <;> constructor <;> linarith [hi.1,hi.2,P.hR₀]
 have hs:IOn (fun z=>(P.uT z)^2) (Z1 (P.R₀ / 2)) :=
  (((P.hC1.continuousOn.pow 2).integrableOn_compact (Zj ho)).mono_set sC).mono_set h0
 refine ⟨K₂,B₁,hK₂_ge1,hB₁_ge1,⟨hs,lMR _ _⟩,fun β j => ?_⟩
 set q:ℕ:=∑ k:Fin m,β k with hq_def
 obtain ⟨ks,hks⟩:=Wt β
 have g2:Z2 (Zu β)=q:=Vo β
 let ε : ℕ->ℝ:=fun n=>P.R₀ / (16*((q:ℝ)+1)^2*((n:ℝ)+1))
 have hε_pos:∀ n,0 < ε n:=fun n=>div_pos P.hR₀ (by positivity)
 have hε_ne:∀ n,ε n ≠ 0:=fun n=>(hε_pos n).ne'
 have hε_tend:Tendsto ε atTop (𝓝 0):=by
  have h1:Tendsto (fun n:ℕ=>16*((q:ℝ)+1)^2*((n:ℝ)+1)) atTop atTop :=
   Filter.Tendsto.const_mul_atTop (by positivity) (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact tendsto_const_nhds.div_atTop h1
 have hε_sum:∀ n,∑ _ℓ : Fin q,|ε n| < (P.R₀ - P.R₀ / 2) / (4*((q:ℝ)+1)):=by
  intro n;simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,aOP (hε_pos n),ε]
  have h1:P.R₀ - P.R₀ / 2=P.R₀ / 2:=by ring
  rw [h1]
  have hu:(q:ℝ) < 2*((q:ℝ)+1)*((n:ℝ)+1):=by
   have hn1:(1:ℝ) ≤ (n:ℝ)+1:=by linarith [nCN (α := ℝ) n]
   nlinarith [nCN (α := ℝ) q]
  have g3:0 < 16*((q:ℝ)+1)^2*((n:ℝ)+1):=by positivity
  rw [← mul_div_assoc,div_lt_div_iff₀ g3 (by positivity)]
  have g4:0 < P.R₀ * (4*((q:ℝ)+1)):=by positivity
  have hp:P.R₀ / 2*(16*((q:ℝ)+1)^2*((n:ℝ)+1))=(2*((q:ℝ)+1)*((n:ℝ)+1))*(P.R₀ * (4*((q:ℝ)+1))):=by ring
  have g5:(q:ℝ)*P.R₀ * (4*((q:ℝ)+1))=(q:ℝ)*(P.R₀ * (4*((q:ℝ)+1))):=by ring
  rw [hp,g5];exact mul_lt_mul_of_pos_right hu g4
 set M_bd:ℝ:=K₁ * B^(q+1)*((q+1).factorial:ℝ) / (P.R₀ / 2)^(q+1) with hM_def
 have hv:0 ≤ M_bd:=by positivity
 have ha:∀ n:ℕ,∫⁻ z in Z1 (P.R₀ / 2),ENNReal.ofReal ((Z8 ks (fun _ => ε n) (Z0 j P.uT) z)^2) ≤ ENNReal.ofReal (M_bd^2):=by
  intro n
  have h9:=g1 q ks (fun _ => ε n) (by linarith [P.hR₀]) (by linarith [P.hR₀]) (fun _=>hε_ne n) (hε_sum n)
  have hh:P.R₀ - P.R₀ / 2=P.R₀ / 2:=by ring
  rw [hh] at h9
  have hx:Zm (P.R₀ / 2) (Z0 j (Z8 ks (fun _ => ε n) P.uT)) ≤ M_bd :=
   lT (Yh (P.R₀ / 2) _ j) h9
  have hsq_n:∫ z in Z1 (P.R₀ / 2),(Z0 j (Z8 ks (fun _ => ε n) P.uT) z)^2 ≤ M_bd^2:=by
   have h1:=pLL (Yc _ _) hx 2
   rwa [Zm,Real.sq_sqrt (iNN fun _=>sNN _)] at h1
  have h4:∀ z∈Z1 (P.R₀ / 2),Z8 ks (fun _ => ε n) (Z0 j P.uT) z=Z0 j (Z8 ks (fun _ => ε n) P.uT) z:=by
   intro z hz;symm
   refine Xg ks (fun _ => ε n) j (by linarith [P.hR₀]) ?_ (P.hC1.mono sC) z hz
   have h1:=hε_sum n
   have h2:(P.R₀ - P.R₀ / 2) / (4*((q:ℝ)+1)) ≤ P.R₀ / 2:=by
    rw [div_le_iff₀ (by positivity)]
    have:(1:ℝ) ≤ 4*((q:ℝ)+1):=by linarith [nCN (α := ℝ) q]
    nlinarith [P.hR₀]
   linarith
  have hq:IOn (fun z=>(Z8 ks (fun _ => ε n) (Z0 j P.uT) z)^2) (Z1 (P.R₀ / 2)):=by
   have hy:CDO ℝ 1 (Z8 ks (fun _ => ε n) P.uT) (closure (Z1 (P.R₀ / 2))) :=
    Y6 ks (fun _ => ε n) (by linarith [P.hR₀]) (by
     have h1:=hε_sum n
     have h2:(P.R₀ - P.R₀ / 2) / (4*((q:ℝ)+1)) ≤ P.R₀ / 2:=by
      rw [div_le_iff₀ (by positivity)]
      have:(1:ℝ) ≤ 4*((q:ℝ)+1):=by linarith [nCN (α := ℝ) q]
      nlinarith [P.hR₀]
     linarith) P.hC1
   have hd:∀ i:F1 m,-(P.R₀ / 2) < (if i=Fin.last m then 0 else P.R₀ / 2):=by
    intro i;split_ifs <;> linarith [P.hR₀]
   have g0:COn (fun z=>(fderivWithin ℝ (Z8 ks (fun _ => ε n) P.uT) (closure (Z1 (P.R₀ / 2))) z (Zc j))^2) (closure (Z1 (P.R₀ / 2))) :=
    ((hy.continuousOn_fderivWithin (Y0 hd) le_rfl).clm_apply cOC).pow 2
   refine ((g0.integrableOn_compact (Zj hd)).mono_set sC).congr_fun (fun z hz => ?_) (Z4 _ _)
   rw [h4 z hz];dsimp [Z0];rw [fderivWithin_of_mem_nhds (fMS ((Yk (P.R₀ / 2)).mem_nhds hz) sC)]
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hq (ae_of_all _ fun _=>sNN _)]
  apply ENNReal.ofReal_le_ofReal
  have hj:∫ z in Z1 (P.R₀ / 2),(Z8 ks (fun _ => ε n) (Z0 j P.uT) z)^2=∫ z in Z1 (P.R₀ / 2),(Z0 j (Z8 ks (fun _ => ε n) P.uT) z)^2 :=
   sIC (Z4 _ _) fun z hz=>by rw [h4 z hz]
  rwa [hj]
 have he:∀ z∈Z1 (P.R₀ / 2),Tendsto (fun n=>ENNReal.ofReal ((Z8 ks (fun _ => ε n) (Z0 j P.uT) z)^2)) atTop (𝓝 (ENNReal.ofReal ((Z0 j (Z3 (Zu β) P.uT) z)^2))):=by
  intro z hz;have hf:CDO ℝ (⊤ : ℕ∞) (Z0 j P.uT) (Z1 P.R₀) :=
   Zd j (Z7 _ _) P.hsm
  have ht:=Wm (Z7 _ _) hf ks hε_ne hε_tend (h0 hz)
  have hk:Y8 (fun ℓ => Fin.castSucc (ks ℓ)) (Z0 j P.uT) z=Z0 j (Z3 (Zu β) P.uT) z:=by
   rw [Ye (Z7 _ _) (fun ℓ => Fin.castSucc (ks ℓ)) hf z (h0 hz),hks]
   have h6:∀ w∈Z1 P.R₀,Z0 j P.uT w=Z3 (Pi.single j (1:ℕ)) P.uT w:=by
    intro w hw;have:=Zt (Z7 _ _) j 0 P.hsm w hw;rwa [Ya,zero_add] at this
   have hc:Z3 (Zu β) (Z0 j P.uT) z=Z3 (Zu β) (Z3 (Pi.single j (1:ℕ)) P.uT) z:=by
    apply Y9
    filter_upwards [(Z7 _ _).mem_nhds (h0 hz)] with w hw
    exact h6 w hw
   rw [hc,Y5 (Z7 _ _) (Zu β) _ P.hsm z (h0 hz),← Zt (Z7 _ _) j (Zu β) P.hsm z (h0 hz)]
  rw [hk] at ht;exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht.pow 2)
 have hl:∀ n:ℕ,AEMeasurable (fun z=>ENNReal.ofReal ((Z8 ks (fun _ => ε n) (Z0 j P.uT) z)^2)) (volume.restrict (Z1 (P.R₀ / 2))):=by
  intro n
  have hsm:=(X1 ks (fun _ => ε n) (r:=P.R₀ / 2) (R₀ := P.R₀) (by linarith [P.hR₀]) (by
   have h1:=hε_sum n
   have h2:(P.R₀ - P.R₀ / 2) / (4*((q:ℝ)+1)) ≤ P.R₀ / 2:=by
    rw [div_le_iff₀ (by positivity)]
    have:(1:ℝ) ≤ 4*((q:ℝ)+1):=by linarith [nCN (α := ℝ) q]
    nlinarith [P.hR₀]
   linarith) (Zd j (Z7 _ _) P.hsm)).continuousOn.pow 2
  exact (ENNReal.continuous_ofReal.comp_continuousOn hsm).aemeasurable (Z4 _ _)
 have hr:∫⁻ z in Z1 (P.R₀ / 2),liminf (fun n=>ENNReal.ofReal ((Z8 ks (fun _ => ε n) (Z0 j P.uT) z)^2)) atTop ≤ liminf (fun n=>∫⁻ z in Z1 (P.R₀ / 2),ENNReal.ofReal ((Z8 ks (fun _ => ε n) (Z0 j P.uT) z)^2)) atTop :=
  MeasureTheory.lintegral_liminf_le' hl
 have h7:(fun z=>liminf (fun n=>ENNReal.ofReal ((Z8 ks (fun _ => ε n) (Z0 j P.uT) z)^2)) atTop) =ᵐ[volume.restrict (Z1 (P.R₀ / 2))] fun z=>ENNReal.ofReal ((Z0 j (Z3 (Zu β) P.uT) z)^2):=by
  filter_upwards [aRM (Z4 _ _)] with z hz
  exact (he z hz).liminf_eq
 have h3:∫⁻ z in Z1 (P.R₀ / 2),ENNReal.ofReal ((Z0 j (Z3 (Zu β) P.uT) z)^2) ≤ ENNReal.ofReal (M_bd^2):=by
  rw [← MeasureTheory.lintegral_congr_ae h7]
  refine lT hr ?_
  exact liminf_le_of_le (by isBoundedDefault) fun b hb=>by
   obtain ⟨n,hn⟩:=hb.exists;exact lT hn (ha n)
 have hm:aM (fun z=>(Z0 j (Z3 (Zu β) P.uT) z)^2) (volume.restrict (Z1 (P.R₀ / 2))) :=
  (((Zd j (Z7 _ _) (Zn (Z7 _ _) (Zu β) P.hsm)).mono h0).continuousOn.pow 2).aestronglyMeasurable (Z4 _ _)
 have h5:IOn (fun z=>(Z0 j (Z3 (Zu β) P.uT) z)^2) (Z1 (P.R₀ / 2)):=by
  refine ⟨hm,?_⟩
  rw [HasFiniteIntegral]
  have heq:(fun z=>‖(Z0 j (Z3 (Zu β) P.uT) z)^2‖ₑ)=fun z=>ENNReal.ofReal ((Z0 j (Z3 (Zu β) P.uT) z)^2):=by
   ext z;exact Real.enorm_eq_ofReal (sNN _)
  rw [heq];exact lt_of_le_of_lt h3 ENNReal.ofReal_lt_top
 refine ⟨h5,?_⟩
 have h8:∫ z in Z1 (P.R₀ / 2),(Z0 j (Z3 (Zu β) P.uT) z)^2 ≤ M_bd^2:=by
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal h5 (ae_of_all _ fun _=>sNN _)] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (sNN M_bd)).mp h3
 have hg:Zm (P.R₀ / 2) (Z0 j (Z3 (Zu β) P.uT)) ≤ M_bd:=by
  dsimp [Zm];rw [← Real.sqrt_sq hv];exact rSL h8
 rw [g2]
 refine lT hg ?_
 have hp:M_bd=K₁ * (2*B / P.R₀)^(q+1)*((q+1).factorial:ℝ):=by
  dsimp [M_bd];rw [div_pow,div_pow];field_simp;ring
 rw [hp];have hK12:K₁ ≤ K₂ := lML _ _;have hB12:2*B / P.R₀ ≤ B₁ := lMR _ _
 gcongr
end
end Mod3b

section Mod4
open Filter MeasureTheory Set Topology BigOperators
open scoped ContDiff NNReal ENNReal InnerProductSpace Real
noncomputable section
def Y1 {d:ℕ} (γ δ : Fin d->ℕ):ℕ :=
 ∏ i:Fin d,(γ i).choose (δ i)
lemma Xj :
 ∀ {d:ℕ} (γ : Fin d->ℕ) (s:ℕ),∑ δ ∈ (Zz γ).filter (fun δ => Z2 δ = s),Y1 γ δ = (Z2 γ).choose s
 | 0,γ,s=>by
  have hγ0:Z2 γ = 0:=by simp [Z2]
  have h2:Zz γ = {0}:=by
   ext δ;simp only [Zz,fMP,fMR,Finset.mem_singleton]
   constructor
   · intro _;ext i;exact Fin.elim0 i
   · rintro rfl i;exact Fin.elim0 i
  rw [hγ0,h2]
  rcases s with _ | s'
  · simp [Z2,Y1]
  · simp [Z2]
 | m+1,γ,s=>by
  let γ' : Fin m->ℕ:=fun k => γ (Fin.castSucc k)
  let γm:ℕ := γ (Fin.last m)
  have hord_γ : Z2 γ = Z2 γ' + γm:=by
   simp [Z2,γ',γm,fSU]
  rw [hord_γ,Nat.add_choose_eq]
  have h0:∑ δ ∈ (Zz γ).filter (fun δ => Z2 δ = s),Y1 γ δ = ∑ p∈Finset.HasAntidiagonal.antidiagonal s,∑ δ ∈ ((Zz γ).filter (fun δ => Z2 δ = s)).filter (fun δ => (∑ k:Fin m,δ (Fin.castSucc k),δ (Fin.last m))=p),Y1 γ δ := by
   symm
   refine Finset.sum_fiberwise_of_maps_to (fun δ hδ => ?_) _
   rw [Finset.HasAntidiagonal.mem_antidiagonal];have h3:=(Finset.mem_filter.mp hδ).2;simpa [Z2,fSU] using h3
  rw [h0]
  refine fSC rfl fun p hp => ?_
  rcases p with ⟨p1,p2⟩
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  by_cases hp2:p2 ≤ γm
  · have h4:∑ δ ∈ ((Zz γ).filter (fun δ => Z2 δ = s)).filter (fun δ => (∑ k:Fin m,δ (Fin.castSucc k),δ (Fin.last m))=(p1,p2)),Y1 γ δ = ∑ δ' ∈ (Zz γ').filter (fun δ' => Z2 δ' = p1),Y1 γ' δ' * γm.choose p2:=by
     refine Finset.sum_bij (fun δ _=>fun k:Fin m => δ (Fin.castSucc k)) ?_ ?_ ?_ ?_
     · intro δ hδ
       simp only [fMF,Zz,fMP,fMR,Prod.mk.injEq] at hδ ⊢
       exact ⟨fun k=>hδ.1.1 (Fin.castSucc k),hδ.2.1⟩
     · intro δ1 hδ1 δ2 hδ2 heq
       simp only [fMF,Prod.mk.injEq] at hδ1 hδ2
       ext i;refine Fin.lastCases ?_ ?_ i
       · rw [hδ1.2.2,hδ2.2.2]
       · intro k;exact congrFun heq k
     · intro δ' hδ'
       simp only [fMF,Zz,fMP,fMR] at hδ'
       refine ⟨Fin.snoc δ' p2,?_,by ext k;simp⟩
       simp only [fMF,Zz,fMP,fMR,Prod.mk.injEq]
       refine ⟨⟨?_,?_⟩,?_,?_⟩
       · intro i;refine Fin.lastCases ?_ ?_ i
         · simp only [Fin.snoc_last];dsimp [γm] at hp2;omega
         · intro k;simp only [Fin.snoc_castSucc];exact hδ'.1 k
       · simp only [Z2,fSU,Fin.snoc_castSucc,Fin.snoc_last]
         rw [show ∑ k:Fin m,δ' k=Z2 δ' from rfl,hδ'.2];exact hp
       · simp only [Fin.snoc_castSucc];exact hδ'.2
       · simp only [Fin.snoc_last]
     · intro δ hδ
       simp only [fMF,Prod.mk.injEq] at hδ
       simp only [Y1,Fin.prod_univ_castSucc,γ',γm,hδ.2.2]
    rw [h4,← Finset.sum_mul,Xj γ' p1]
  · push Not at hp2
    have h1:(((Zz γ).filter (fun δ => Z2 δ = s)).filter (fun δ => (∑ k:Fin m,δ (Fin.castSucc k),δ (Fin.last m))=(p1,p2))) = ∅ := by
     rw [Finset.eq_empty_iff_forall_notMem];intro δ hδ;simp only [fMF,Zz,fMP,fMR,Prod.mk.injEq] at hδ
     have hlt:=hδ.1.1 (Fin.last m);have heq:=hδ.2.2;dsimp [γm] at hp2;omega
    rw [h1,Finset.sum_empty,Nat.choose_eq_zero_of_lt hp2,mZ]
lemma X2 {m:ℕ} {ι : Type} (s:Finset ι) {r:ℝ} (hr:0 < r)
 {f : ι -> P1 m->ℝ}
 (hint:∀ i∈s,IOn (fun z=>(f i z)^2) (Z1 r))
 (hmeas:∀ i∈s,aM (f i) (volume.restrict (Z1 r))) :
 IOn (fun z=>(∑ i∈s,f i z)^2) (Z1 r)∧Zm r (fun z=>∑ i∈s,f i z) ≤ ∑ i∈s,Zm r (f i):=by
 classical
 induction s using Finset.induction_on with
 | empty =>
  refine ⟨by simp,by simp [Zm]⟩
 | insert a s ha ih =>
  have h0:=hint a (Finset.mem_insert_self a s);have h3:=hmeas a (Finset.mem_insert_self a s)
  obtain ⟨h2,hle_s⟩:=ih (fun i hi=>hint i (Finset.mem_insert_of_mem hi)) (fun i hi=>hmeas i (Finset.mem_insert_of_mem hi))
  have h4:aM (fun z=>∑ i∈s,f i z) (volume.restrict (Z1 r)) :=
   fAM s fun i hi=>hmeas i (Finset.mem_insert_of_mem hi)
  have h9:(fun z=>∑ i∈insert a s,f i z)=fun z=>f a z+∑ i∈s,f i z :=
   funext fun z=>Finset.sum_insert ha
  have h8:(fun z=>(∑ i∈insert a s,f i z)^2)=fun z=>(f a z+∑ i∈s,f i z)^2 :=
   funext fun z=>by rw [Finset.sum_insert ha]
  rw [h8,h9,Finset.sum_insert ha]
  have h5:IOn (fun z=>f a z*∑ i∈s,f i z) (Z1 r):=by
   refine (h0.add h2).mono' (h3.mul h4) ?_
   filter_upwards with z
   dsimp only [Pi.add_apply];rw [rNE,abs_mul]
   nlinarith [sNN (|f a z| - |∑ i∈s,f i z|),sq_abs (f a z),sq_abs (∑ i∈s,f i z)]
  have h12:IOn (fun z=>(f a z)^2+2*(f a z*∑ i∈s,f i z)) (Z1 r) :=
   h0.add (h5.const_mul 2)
  have h6:IOn (fun z=>(f a z+∑ i∈s,f i z)^2) (Z1 r):=by
   have heq:(fun z=>(f a z+∑ i∈s,f i z)^2)=fun z=>(f a z)^2+2*(f a z*∑ i∈s,f i z)+(∑ i∈s,f i z)^2 :=
    funext fun z=>by ring
   rw [heq];exact h12.add h2
  refine ⟨h6,?_⟩
  have h7:∫ z in Z1 r,(f a z+∑ i∈s,f i z)^2 ≤ (Zm r (f a)+Zm r (fun z=>∑ i∈s,f i z))^2:=by
   have hb:∫ z in Z1 r,(f a z+∑ i∈s,f i z)^2=(∫ z in Z1 r,(f a z)^2)+2*(∫ z in Z1 r,f a z*∑ i∈s,f i z)+∫ z in Z1 r,(∑ i∈s,f i z)^2:=by
    have heq:(fun z=>(f a z+∑ i∈s,f i z)^2)=fun z=>(f a z)^2+2*(f a z*∑ i∈s,f i z)+(∑ i∈s,f i z)^2 :=
     funext fun z=>by ring
    rw [heq,iAd h12 h2,iAd h0 (h5.const_mul 2),iCM]
   have hcs:=lT (lAS _) (X6 hr h0 h2 h3 h4);have ha_sq:(Zm r (f a))^2=∫ z in Z1 r,(f a z)^2 :=
    Real.sq_sqrt (iNN fun _=>sNN _)
   have hs_sq:(Zm r (fun z=>∑ i∈s,f i z))^2=∫ z in Z1 r,(∑ i∈s,f i z)^2 :=
    Real.sq_sqrt (iNN fun _=>sNN _)
   rw [hb]
   nlinarith
  have h1:Zm r (fun z=>f a z+∑ i∈s,f i z) ≤ Zm r (f a)+Zm r (fun z=>∑ i∈s,f i z):=by
   rw [Zm,← Real.sqrt_sq (aNN (Yc _ _) (Yc _ _))];exact rSL h7
  linarith
lemma Vy {m:ℕ} {r M:ℝ} (hM:0 ≤ M)
 {a f:P1 m->ℝ}
 (ha_bd:∀ z∈Z1 r,|a z| ≤ M)
 (ham:aM a (volume.restrict (Z1 r)))
 (hf:IOn (fun z=>(f z)^2) (Z1 r))
 (hfm:aM f (volume.restrict (Z1 r))) :
 IOn (fun z=>(a z*f z)^2) (Z1 r)∧Zm r (fun z=>a z*f z) ≤ M*Zm r f:=by
 have h0:IOn (fun z=>(a z*f z)^2) (Z1 r):=by
  refine (hf.const_mul (M^2)).mono' ((ham.mul hfm).pow 2) ?_
  filter_upwards [aRM (Z4 _ _)] with z hz
  rw [rNE,aON (sNN _),mul_pow]
  have ha2:(a z)^2 ≤ M^2:=by
   rw [← sq_abs (a z)];exact pLL (aN _) (ha_bd z hz) 2
  exact mR ha2 (sNN _)
 refine ⟨h0,?_⟩
 dsimp [Zm];rw [← Real.sqrt_sq hM,← Real.sqrt_mul (sNN M)]
 refine rSL ?_
 rw [← iCM]
 refine sMO h0 (hf.const_mul (M^2)) (Z4 _ _) fun z hz => ?_
 rw [mul_pow]
 have ha2:(a z)^2 ≤ M^2:=by
  rw [← sq_abs (a z)];exact pLL (aN _) (ha_bd z hz) 2
 exact mR ha2 (sNN _)
private lemma Xv {m:ℕ} {r K_c A_c K₂ B₂ Λ : ℝ} (hr:0 < r) (hKc:0 ≤ K_c) (hAc:0 ≤ A_c) (hK₂ : 0 ≤ K₂) (hB₂ : 1 ≤ B₂) (hB₂_2A:2*A_c ≤ B₂) (hΛ : 1 ≤ Λ)
 {cFun u:P1 m->ℝ}
 (hc_sm:CDO ℝ (⊤ : ℕ∞) cFun (Z1 r))
 (hu_sm:CDO ℝ (⊤ : ℕ∞) u (Z1 r))
 (hc_bd:∀ β : F1 m->ℕ,∀ z∈closure (Z1 r),
  |Z3 β cFun z| ≤ K_c*A_c^Z2 β * ((Z2 β).factorial:ℝ))
 (γ σ : F1 m->ℕ) (k' : ℕ)
 (hord_α : ℕ) (hα_eq:hord_α = Z2 γ + 2)
 (hu_bound:∀ δ ∈ Zz γ,IOn (fun z=>(Z3 (δ + σ) u z)^2) (Z1 r)∧Zm r (Z3 (δ + σ) u) ≤ K₂ * B₂ ^ (Z2 δ + 2) * Λ ^ (k' + 1)*((Z2 δ + 2).factorial:ℝ)) :
 IOn (fun z=>(∑ δ ∈ Zz γ,(Y1 γ δ : ℝ)*Z3 (γ - δ) cFun z*Z3 (δ + σ) u z)^2) (Z1 r) ∧
 Zm r (fun z=>∑ δ ∈ Zz γ,(Y1 γ δ : ℝ)*Z3 (γ - δ) cFun z*Z3 (δ + σ) u z) ≤ 2*K_c*K₂ * B₂ ^ hord_α * Λ ^ (k' + 1)*(hord_α.factorial:ℝ):=by
 have h3:∀ N:ℕ,∑ s∈Finset.range (N+1),(A_c / B₂)^(N - s) ≤ 2:=by
  intro N
  induction N with
  | zero=>simp
  | succ N ih =>
   rw [Finset.sum_range_succ]
   have hc:∑ s∈Finset.range (N+1),(A_c / B₂)^(N+1 - s)=(A_c / B₂)*∑ s∈Finset.range (N+1),(A_c / B₂)^(N - s):=by
    rw [Finset.mul_sum]
    refine fSC rfl fun s hs => ?_
    have hsN:s ≤ N:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have heq:N+1 - s=(N - s)+1:=by omega
    rw [heq,pow_succ']
   have h5:A_c / B₂ ≤ 1 / 2:=by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)];linarith
   rw [hc,Nat.sub_self,pow_zero];have h1:(A_c / B₂)*∑ s∈Finset.range (N+1),(A_c / B₂)^(N - s) ≤ (1 / 2)*2 :=
    mMM h5 ih (fSN fun _ _=>by positivity) (by norm_num)
   linarith
 have hterm_δ : ∀ δ ∈ Zz γ,IOn (fun z=>((Y1 γ δ : ℝ)*Z3 (γ - δ) cFun z*Z3 (δ + σ) u z)^2) (Z1 r)∧aM (fun z=>(Y1 γ δ : ℝ)*Z3 (γ - δ) cFun z*Z3 (δ + σ) u z) (volume.restrict (Z1 r))∧Zm r (fun z=>(Y1 γ δ : ℝ)*Z3 (γ - δ) cFun z*Z3 (δ + σ) u z) ≤
  (Y1 γ δ : ℝ)*(K_c*A_c^Z2 (γ - δ)*((Z2 (γ - δ)).factorial:ℝ))*(K₂ * B₂ ^ (Z2 δ + 2) * Λ ^ (k' + 1)*((Z2 δ + 2).factorial:ℝ)):=by
  intro δ hδ
  obtain ⟨hf,hj⟩:=hu_bound δ hδ
  have h0:aM (fun z=>(Y1 γ δ : ℝ)*Z3 (γ - δ) cFun z) (volume.restrict (Z1 r)) :=
   (continuousOn_const.mul (Zn (Z7 _ _) (γ - δ) hc_sm).continuousOn).aestronglyMeasurable (Z4 _ _)
  have h2:aM (Z3 (δ + σ) u) (volume.restrict (Z1 r)) :=
   (Zn (Z7 _ _) (δ + σ) hu_sm).continuousOn.aestronglyMeasurable (Z4 _ _)
  obtain ⟨hg,hk⟩:=Vy (M:=(Y1 γ δ : ℝ)*(K_c*A_c^Z2 (γ - δ)*((Z2 (γ - δ)).factorial:ℝ))) (by positivity) (fun z hz=>by
   rw [abs_mul,aON (nCN _)]
   exact mL (hc_bd (γ - δ) z (sC hz)) (nCN _))
   h0 hf h2
  exact ⟨hg,h0.mul h2,lT hk (mL hj (by positivity))⟩
 obtain ⟨hh,hn⟩:=X2 (Zz γ) hr (fun δ hδ => (hterm_δ δ hδ).1) (fun δ hδ => (hterm_δ δ hδ).2.1)
 refine ⟨hh,lT hn ?_⟩
 have h6:∀ δ ∈ Zz γ,Z2 (γ - δ)=Z2 γ - Z2 δ := by
  intro δ hδ
  have hle:∀ i,δ i ≤ γ i:=fun i=>Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hδ i))
  have hl:(γ - δ) + δ = γ := by ext i;simp [Nat.sub_add_cancel (hle i)]
  have h1:Z2 (γ - δ)+Z2 δ = Z2 γ := by rw [← Yi,hl]
  omega
 have h7:∀ δ ∈ Zz γ,Z2 δ ≤ Z2 γ := fun δ hδ =>
  fSLS fun i _=>Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hδ i))
 let fOrd:ℕ->ℝ:=fun s =>
  (K_c*A_c^(Z2 γ - s)*((Z2 γ - s).factorial:ℝ))*(K₂ * B₂ ^ (s+2) * Λ ^ (k' + 1)*((s+2).factorial:ℝ))
 have h8:∑ δ ∈ Zz γ,Zm r (fun z=>(Y1 γ δ : ℝ)*Z3 (γ - δ) cFun z*Z3 (δ + σ) u z) ≤ ∑ s∈Finset.range (Z2 γ + 1),((Z2 γ).choose s:ℝ)*fOrd s:=by
  calc
   ∑ δ ∈ Zz γ,_ ≤ ∑ δ ∈ Zz γ,(Y1 γ δ : ℝ)*fOrd (Z2 δ) :=
    fSLS fun δ hδ => by
     dsimp [fOrd];have h1:=(hterm_δ δ hδ).2.2;rw [h6 δ hδ,mul_assoc] at h1;exact h1
   _=∑ s∈Finset.range (Z2 γ + 1),∑ δ ∈ (Zz γ).filter (fun δ => Z2 δ = s),(Y1 γ δ : ℝ)*fOrd (Z2 δ) :=
    (Finset.sum_fiberwise_of_maps_to (fun δ hδ => Finset.mem_range.mpr (Nat.lt_succ_of_le (h7 δ hδ))) _).symm
   _=∑ s∈Finset.range (Z2 γ + 1),((Z2 γ).choose s:ℝ)*fOrd s:=by
    refine fSC rfl fun s _ => ?_
    have hd:∑ δ ∈ (Zz γ).filter (fun δ => Z2 δ = s),(Y1 γ δ : ℝ)*fOrd (Z2 δ)=(∑ δ ∈ (Zz γ).filter (fun δ => Z2 δ = s),(Y1 γ δ : ℝ))*fOrd s:=by
     rw [Finset.sum_mul]
     refine fSC rfl fun δ hδ => by rw [(Finset.mem_filter.mp hδ).2]
    rw [hd];congr 1;exact_mod_cast Xj γ s
 refine lT h8 ?_
 have h9:∀ s∈Finset.range (Z2 γ + 1),((Z2 γ).choose s:ℝ)*fOrd s ≤ (K_c*K₂ * B₂ ^ hord_α * Λ ^ (k' + 1)*(hord_α.factorial:ℝ))*(A_c / B₂)^(Z2 γ - s):=by
  intro s hs;have hb:s ≤ Z2 γ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hch:(((Z2 γ).choose s:ℝ)*(s.factorial:ℝ)*((Z2 γ - s).factorial:ℝ))=((Z2 γ).factorial:ℝ):=by
   exact_mod_cast Nat.choose_mul_factorial_mul_factorial hb
  have ha:((s+2).factorial:ℝ)=((s:ℝ)+2)*((s:ℝ)+1)*(s.factorial:ℝ):=by
   rw [Nat.factorial_succ,Nat.factorial_succ];push_cast;ring
  have hfac_α : (hord_α.factorial:ℝ)=((Z2 γ : ℝ)+2)*((Z2 γ : ℝ)+1)*((Z2 γ).factorial:ℝ):=by
   rw [hα_eq,Nat.factorial_succ,Nat.factorial_succ];push_cast;ring
  have h4:((Z2 γ).choose s:ℝ)*((Z2 γ - s).factorial:ℝ)*((s+2).factorial:ℝ) ≤ (hord_α.factorial:ℝ):=by
   rw [ha,hfac_α]
   have h1:((Z2 γ).choose s:ℝ)*((Z2 γ - s).factorial:ℝ)*(((s:ℝ)+2)*((s:ℝ)+1)*(s.factorial:ℝ))=((s:ℝ)+2)*((s:ℝ)+1)*((Z2 γ).factorial:ℝ):=by
    rw [← hch];ring
   rw [h1]
   have hs_r:(s:ℝ) ≤ (Z2 γ : ℝ):=by exact_mod_cast hb
   exact mR (by nlinarith) (nCN _)
  have he:B₂ ^ (s+2)*B₂ ^ (Z2 γ - s)=B₂ ^ hord_α := by
   rw [← pow_add,hα_eq];congr 1;omega
  have hi:B₂ ^ (Z2 γ - s) ≠ 0:=pow_ne_zero _ (by linarith);dsimp [fOrd]
  have hm:((Z2 γ).choose s:ℝ)*(K_c*A_c^(Z2 γ - s)*((Z2 γ - s).factorial:ℝ)*(K₂ * B₂ ^ (s+2) * Λ ^ (k' + 1)*((s+2).factorial:ℝ)))=(K_c*K₂ * B₂ ^ hord_α * Λ ^ (k' + 1)*(A_c / B₂)^(Z2 γ - s))*(((Z2 γ).choose s:ℝ)*((Z2 γ - s).factorial:ℝ) *
   ((s+2).factorial:ℝ)):=by
   rw [div_pow,← he];field_simp [hi]
  rw [hm]
  calc
   (K_c*K₂ * B₂ ^ hord_α * Λ ^ (k' + 1)*(A_c / B₂)^(Z2 γ - s))*(((Z2 γ).choose s:ℝ)*((Z2 γ - s).factorial:ℝ)*((s+2).factorial:ℝ)) ≤ (K_c*K₂ * B₂ ^ hord_α * Λ ^ (k' + 1)*(A_c / B₂)^(Z2 γ - s))*(hord_α.factorial:ℝ) :=
    mL h4 (by positivity)
   _=(K_c*K₂ * B₂ ^ hord_α * Λ ^ (k' + 1)*(hord_α.factorial:ℝ))*(A_c / B₂)^(Z2 γ - s):=by ring
 calc
  ∑ s∈Finset.range (Z2 γ + 1),((Z2 γ).choose s:ℝ)*fOrd s ≤ ∑ s∈Finset.range (Z2 γ + 1),(K_c*K₂ * B₂ ^ hord_α * Λ ^ (k' + 1)*(hord_α.factorial:ℝ))*(A_c / B₂)^(Z2 γ - s):=fSLS h9
  _=(K_c*K₂ * B₂ ^ hord_α * Λ ^ (k' + 1)*(hord_α.factorial:ℝ))*∑ s∈Finset.range (Z2 γ + 1),(A_c / B₂)^(Z2 γ - s) :=
   (Finset.mul_sum _ _ _).symm
  _ ≤ (K_c*K₂ * B₂ ^ hord_α * Λ ^ (k' + 1)*(hord_α.factorial:ℝ))*2 :=
   mL (h3 (Z2 γ)) (by positivity)
  _=2*K_c*K₂ * B₂ ^ hord_α * Λ ^ (k' + 1)*(hord_α.factorial:ℝ):=by ring
theorem V7 {m:ℕ} (P:Zo m):∃ K₃ M₃ : ℝ,1 ≤ K₃ ∧ 1 ≤ M₃ ∧ ∀ α : F1 m->ℕ,IOn (fun z=>(Z3 α P.uT z)^2) (Z1 (P.R₀ / 2))∧Zm (P.R₀ / 2) (Z3 α P.uT) ≤ K₃ * M₃ ^ Z2 α * ((Z2 α).factorial:ℝ):=by
 classical
 obtain ⟨K₂,B₁,hK₂,hB₁,⟨hu_L2,hu_bd⟩,htang⟩:=W9 P
 have hb:0 < P.R₀ / 2:=by linarith [P.hR₀]
 have gh:∀ i:F1 m,-(P.R₀ / 2) < (if i=Fin.last m then 0 else P.R₀ / 2):=by
  intro i;split_ifs <;> linarith [P.hR₀]
 have hhab_R:∀ i:F1 m,-P.R₀ < (if i=Fin.last m then 0 else P.R₀):=by
  intro i;split_ifs <;> linarith [P.hR₀]
 have h8:Z1 (m:=m) (P.R₀ / 2) ⊆ Z1 (m:=m) P.R₀ := fun z hz i=>by
  have hi:=hz i;dsimp [Z1,Ze] at hi ⊢
  split_ifs at hi ⊢ <;> constructor <;> linarith [hi.1,hi.2,P.hR₀]
 have hx:closure (Z1 (P.R₀ / 2)) ⊆ closure (Z1 P.R₀):=cM h8
 have hKh:IsCompact (closure (Z1 (m:=m) (P.R₀ / 2))):=by
  unfold Z1;exact Zj gh
 have hf:∀ z∈closure (Z1 P.R₀),P.lam₀ ≤ P.G (Fin.last m) (Fin.last m) z:=by
  intro z hz
  have h1:=P.hGe z hz (Pi.single (M:=fun _=>ℝ) (Fin.last m) (1:ℝ))
  have gs:∑ i:F1 m,(Pi.single (M:=fun _=>ℝ) (Fin.last m) (1:ℝ) i)^2=(1:ℝ):=by
   rw [Finset.sum_eq_single (Fin.last m)]
   · simp
   · intro i _ hi;simp [pSE hi]
   · intro h;exact absurd (fMU _) h
  have gt:∑ i:F1 m,∑ j:F1 m,P.G i j z*Pi.single (M:=fun _=>ℝ) (Fin.last m) (1:ℝ) i*Pi.single (M:=fun _=>ℝ) (Fin.last m) (1:ℝ) j=P.G (Fin.last m) (Fin.last m) z:=by
   rw [Finset.sum_eq_single (Fin.last m)]
   · rw [Finset.sum_eq_single (Fin.last m)]
     · simp
     · intro j _ hj;simp [pSE hj]
     · intro h;exact absurd (fMU _) h
   · intro i _ hi;refine Finset.sum_eq_zero fun j _=>by simp [pSE hi]
   · intro h;exact absurd (fMU _) h
  rw [gs,mul_one,gt] at h1;exact h1
 let U_c:Set (P1 m):={z∈P.U_G | P.G (Fin.last m) (Fin.last m) z ≠ 0}
 have hg:IsOpen U_c:=by
  rw [isOpen_iff_mem_nhds];intro z ⟨hzG,hne⟩;have hc:=(P.hGa (Fin.last m) (Fin.last m) z hzG).continuousAt;exact Filter.inter_mem (P.hUo.mem_nhds hzG) (hc.eventually (isOpen_ne.mem_nhds hne))
 have ha:closure (Z1 (P.R₀ / 2)) ⊆ U_c:=fun z hz =>
  ⟨P.hUs (hx hz),by linarith [P.hlam₀,hf z (hx hz)]⟩
 let h5:F1 m->F1 m->P1 m->ℝ:=fun i j z =>
  - P.G i j z / P.G (Fin.last m) (Fin.last m) z
 let h6:F1 m->P1 m->ℝ:=fun j z =>
  - (∑ i:F1 m,Z0 i (P.G i j) z) / P.G (Fin.last m) (Fin.last m) z
 have gd:∀ i j,AnalyticOnNhd ℝ (h5 i j) U_c:=fun i j z ⟨hzG,hne⟩ =>
  ((P.hGa i j z hzG).neg).div (P.hGa (Fin.last m) (Fin.last m) z hzG) hne
 have ge:∀ j,AnalyticOnNhd ℝ (h6 j) U_c:=by
  intro j z ⟨hzG,hne⟩
  have g6:An ℝ (fun w=>∑ i:F1 m,Z0 i (P.G i j) w) z :=
   Xc _ fun i _ =>
    ((ContinuousLinearMap.apply ℝ ℝ (Zc i)).analyticAt _).comp (P.hGa i j z hzG).fderiv
  exact g6.neg.div (P.hGa (Fin.last m) (Fin.last m) z hzG) hne
 have hy:∀ p:F1 m × F1 m,∃ C A:ℝ,1 ≤ C∧1 ≤ A∧∀ γ : F1 m->ℕ,∀ z∈closure (Z1 (P.R₀ / 2)),
  |Z3 γ (h5 p.1 p.2) z| ≤ C*A^Z2 γ * ((Z2 γ).factorial:ℝ):=by
  intro p
  obtain ⟨C,A,hC,hA,hbd⟩:=Yy hg (gd p.1 p.2) hKh ha
  exact ⟨C,A,hC,hA,fun γ z hz=>hbd z hz γ⟩
 have hh:∀ j:F1 m,∃ C A:ℝ,1 ≤ C∧1 ≤ A∧∀ γ : F1 m->ℕ,∀ z∈closure (Z1 (P.R₀ / 2)),
  |Z3 γ (h6 j) z| ≤ C*A^Z2 γ * ((Z2 γ).factorial:ℝ):=by
  intro j
  obtain ⟨C,A,hC,hA,hbd⟩:=Yy hg (ge j) hKh ha
  exact ⟨C,A,hC,hA,fun γ z hz=>hbd z hz γ⟩
 let Ca:F1 m × F1 m->ℝ:=fun p=>cCh (hy p)
 let Aa:F1 m × F1 m->ℝ:=fun p=>cCh (cS0 (hy p))
 let Cb:F1 m->ℝ:=fun j=>cCh (hh j)
 let Ab:F1 m->ℝ:=fun j=>cCh (cS0 (hh j))
 let K_c:ℝ:=max (Finset.univ.sup' ⟨(0,0),fMU _⟩ Ca) (Finset.univ.sup' ⟨0,fMU _⟩ Cb);let A_c:ℝ:=max (Finset.univ.sup' ⟨(0,0),fMU _⟩ Aa) (Finset.univ.sup' ⟨0,fMU _⟩ Ab);have hKc_ge1:1 ≤ K_c :=
  lT (cS0 (cS0 (hh 0))).1 (lT (Finset.le_sup' Cb (fMU 0)) (lMR _ _))
 have hAc_ge1:1 ≤ A_c :=
  lT (cS0 (cS0 (hh 0))).2.1 (lT (Finset.le_sup' Ab (fMU 0)) (lMR _ _))
 have gu:∀ i j γ,∀ z∈closure (Z1 (P.R₀ / 2)),
  |Z3 γ (h5 i j) z| ≤ K_c*A_c^Z2 γ * ((Z2 γ).factorial:ℝ):=by
  intro i j γ z hz;have hsp:=cS0 (cS0 (hy (i,j)));have hC:Ca (i,j) ≤ K_c:=lT (Finset.le_sup' Ca (fMU (i,j))) (lML _ _);have hA:Aa (i,j) ≤ A_c:=lT (Finset.le_sup' Aa (fMU (i,j))) (lML _ _);have h1:=hsp.2.2 γ z hz
  have hC0:0 ≤ Ca (i,j):=lT zero_le_one hsp.1;have hA0:0 ≤ Aa (i,j):=lT zero_le_one hsp.2.1;exact lT h1 (mR (mMM hC (pLL hA0 hA _) (pNN hA0 _) (by linarith)) (nCN _))
 have gv:∀ j γ,∀ z∈closure (Z1 (P.R₀ / 2)),
  |Z3 γ (h6 j) z| ≤ K_c*A_c^Z2 γ * ((Z2 γ).factorial:ℝ):=by
  intro j γ z hz;have hsp:=cS0 (cS0 (hh j));have hC:Cb j ≤ K_c:=lT (Finset.le_sup' Cb (fMU j)) (lMR _ _);have hA:Ab j ≤ A_c:=lT (Finset.le_sup' Ab (fMU j)) (lMR _ _);have h1:=hsp.2.2 γ z hz;have hC0:0 ≤ Cb j:=lT zero_le_one hsp.1
  have hA0:0 ≤ Ab j:=lT zero_le_one hsp.2.1;exact lT h1 (mR (mMM hC (pLL hA0 hA _) (pNN hA0 _) (by linarith)) (nCN _))
 let h3:Finset (F1 m × F1 m) :=
  Finset.univ.erase (Fin.last m,Fin.last m)
 have hk:∀ z∈Z1 (P.R₀ / 2),Z0 (Fin.last m) (Z0 (Fin.last m) P.uT) z=(∑ p∈h3,h5 p.1 p.2 z*Z0 p.1 (Z0 p.2 P.uT) z)+∑ j:F1 m,h6 j z*Z0 j P.uT z:=by
  intro z hz;have hzR:z∈Z1 P.R₀ := h8 hz
  have g7:P.G (Fin.last m) (Fin.last m) z ≠ 0:=by
   linarith [P.hlam₀,hf z (sC hzR)]
  have h0:=P.hPd z hzR
  have q2:∀ i:F1 m,Z0 i (fun w=>∑ j:F1 m,P.G i j w*Z0 j P.uT w) z=(∑ j:F1 m,P.G i j z*Z0 i (Z0 j P.uT) z)+∑ j:F1 m,Z0 i (P.G i j) z*Z0 j P.uT z:=by
   intro i
   have gf:∀ j,DAt ℝ (P.G i j) z:=fun j =>
    (P.hGa i j z (P.hUs (sC hzR))).differentiableAt
   have g0:∀ j,DAt ℝ (Z0 j P.uT) z:=fun j =>
    ((Zd j (Z7 _ _) P.hsm).contDiffAt ((Z7 _ _).mem_nhds hzR)).differentiableAt (by simp)
   rw [Wp Finset.univ i (F:=fun j w=>P.G i j w*Z0 j P.uT w) fun j _=>(gf j).fun_mul (g0 j)]
   rw [← fSA]
   refine fSC rfl fun j _ => ?_
   rw [Wa i (gf j) (g0 j)];ring
  simp_rw [q2] at h0;rw [fSA] at h0
  have hv:∑ i:F1 m,∑ j:F1 m,P.G i j z*Z0 i (Z0 j P.uT) z=P.G (Fin.last m) (Fin.last m) z*Z0 (Fin.last m) (Z0 (Fin.last m) P.uT) z+∑ p∈h3,P.G p.1 p.2 z*Z0 p.1 (Z0 p.2 P.uT) z:=by
   rw [← Fintype.sum_prod_type',← Finset.add_sum_erase _ _ (fMU (Fin.last m,Fin.last m))]
  have gi:∑ i:F1 m,∑ j:F1 m,Z0 i (P.G i j) z*Z0 j P.uT z=∑ j:F1 m,(∑ i:F1 m,Z0 i (P.G i j) z)*Z0 j P.uT z:=by
   rw [Finset.sum_comm]
   exact fSC rfl fun j _=>(Finset.sum_mul _ _ _).symm
  rw [hv,gi] at h0
  have q3:Z0 (Fin.last m) (Z0 (Fin.last m) P.uT) z=(- ∑ p∈h3,P.G p.1 p.2 z*Z0 p.1 (Z0 p.2 P.uT) z - ∑ j:F1 m,(∑ i:F1 m,Z0 i (P.G i j) z)*Z0 j P.uT z) / P.G (Fin.last m) (Fin.last m) z:=by
   rw [eq_div_iff g7];linarith
  rw [q3,sub_div,neg_div,Finset.sum_div,Finset.sum_div,← Finset.sum_neg_distrib,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  · refine fSC rfl fun p _=>by dsimp [h5];ring
  · refine fSC rfl fun j _=>by dsimp [h6];ring
 let B₂ : ℝ:=max B₁ (2*A_c);let Λ : ℝ:=max 1 (2*(((m+1:ℕ):ℝ)^2+((m+1:ℕ):ℝ))*K_c);have hB₂_ge1:1 ≤ B₂ := lT hB₁ (lML _ _);have hB₂_geB₁ : B₁ ≤ B₂ := lML _ _;have hB₂_ge2A:2*A_c ≤ B₂ := lMR _ _;have hΛ_ge1:1 ≤ Λ := lML _ _
 have hΛ_big:2*(((m+1:ℕ):ℝ)^2+((m+1:ℕ):ℝ))*K_c ≤ Λ := lMR _ _
 have q4:∀ (k:ℕ) (α : F1 m->ℕ),α (Fin.last m)=k → IOn (fun z=>(Z3 α P.uT z)^2) (Z1 (P.R₀ / 2))∧Zm (P.R₀ / 2) (Z3 α P.uT) ≤ K₂ * B₂ ^ Z2 α * Λ ^ k*((Z2 α).factorial:ℝ):=by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
   intro α hαk
   rcases k with _ | _ | k'
   ·
    simp only [pow_zero,mul_one]
    by_cases hα0 : α = 0
    · subst hα0
      refine ⟨by simpa [Ya] using hu_L2,?_⟩
      simpa [Ya,Z2] using hu_bd
    · have hex:∃ j:Fin m,0 < α (Fin.castSucc j):=by
       by_contra hall;push Not at hall;apply hα0
       ext i;refine Fin.lastCases ?_ ?_ i
       · exact hαk
       · intro j;exact Nat.eq_zero_of_le_zero (hall j)
      obtain ⟨j0,hj0⟩:=hex
      let β : Fin m->ℕ:=Function.update (fun j => α (Fin.castSucc j)) j0 (α (Fin.castSucc j0) - 1)
      have hα_eq : α = Zu β + Pi.single (Fin.castSucc j0) (1:ℕ):=by
       ext i;refine Fin.lastCases ?_ ?_ i
       · simp [hαk,pSE (cSn j0).symm]
       · intro j;by_cases hjj:j=j0
         · subst hjj;simp [β];omega
         · have hne:Fin.castSucc j ≠ Fin.castSucc j0:=fun e=>hjj (Fin.castSucc_inj.mp e)
           simp [β,hjj,pSE hne]
      have gj:Z2 α = Z2 (Zu β)+1:=by
       rw [hα_eq,Yi,Yn]
      obtain ⟨ht,gg⟩:=htang β (Fin.castSucc j0)
      have hd:∀ z∈Z1 (P.R₀ / 2),Z3 α P.uT z=Z0 (Fin.castSucc j0) (Z3 (Zu β) P.uT) z:=by
       intro z hz;rw [hα_eq,← Zt (Z7 _ _) (Fin.castSucc j0) (Zu β) P.hsm z (h8 hz)]
      refine ⟨ht.congr_fun (fun z hz=>by rw [hd z hz]) (Z4 _ _),?_⟩
      have he:Zm (P.R₀ / 2) (Z3 α P.uT)=Zm (P.R₀ / 2) (Z0 (Fin.castSucc j0) (Z3 (Zu β) P.uT)):=by
       dsimp [Zm];congr 1
       exact sIC (Z4 _ _) fun z hz=>by rw [hd z hz]
      rw [he,gj]
      refine lT gg ?_
      exact mR (mL (pLL (by linarith) hB₂_geB₁ _) (by linarith)) (nCN _)
   ·
    let β : Fin m->ℕ:=fun j => α (Fin.castSucc j)
    have hα_eq : α = Zu β + Pi.single (Fin.last m) (1:ℕ):=by
     ext i;refine Fin.lastCases ?_ ?_ i
     · simp [hαk]
     · intro j;simp [β,pSE (cSn j)]
    have gj:Z2 α = Z2 (Zu β)+1:=by
     rw [hα_eq,Yi,Yn]
    obtain ⟨ht,gg⟩:=htang β (Fin.last m)
    have hd:∀ z∈Z1 (P.R₀ / 2),Z3 α P.uT z=Z0 (Fin.last m) (Z3 (Zu β) P.uT) z:=by
     intro z hz;rw [hα_eq,← Zt (Z7 _ _) (Fin.last m) (Zu β) P.hsm z (h8 hz)]
    refine ⟨ht.congr_fun (fun z hz=>by rw [hd z hz]) (Z4 _ _),?_⟩
    have he:Zm (P.R₀ / 2) (Z3 α P.uT)=Zm (P.R₀ / 2) (Z0 (Fin.last m) (Z3 (Zu β) P.uT)):=by
     dsimp [Zm];congr 1
     exact sIC (Z4 _ _) fun z hz=>by rw [hd z hz]
    rw [he,gj,pow_one];have h1:K₂ * B₁ ^ (Z2 (Zu β)+1)*((Z2 (Zu β)+1).factorial:ℝ) ≤ K₂ * B₂ ^ (Z2 (Zu β)+1)*((Z2 (Zu β)+1).factorial:ℝ) :=
     mR (mL (pLL (by linarith) hB₂_geB₁ _) (by linarith)) (nCN _)
    have h2:K₂ * B₂ ^ (Z2 (Zu β)+1)*((Z2 (Zu β)+1).factorial:ℝ) ≤ K₂ * B₂ ^ (Z2 (Zu β)+1) * Λ * ((Z2 (Zu β)+1).factorial:ℝ) :=
     mR (le_mul_of_one_le_right (mN (by linarith) (pNN (by linarith) _)) hΛ_ge1) (nCN _)
    linarith
   ·
    let γ : F1 m->ℕ:=Function.update α (Fin.last m) k'
    have hα_eq : α = γ + Pi.single (Fin.last m) (1:ℕ)+Pi.single (Fin.last m) (1:ℕ):=by
     ext i;by_cases hi:i=Fin.last m
     · subst hi;simp [γ,hαk]
     · simp [γ,hi,pSE hi]
    have hord_α : Z2 α = Z2 γ + 2:=by
     rw [hα_eq,Yi,Yi,Yn]
    have h4:CDO ℝ (⊤ : ℕ∞) P.uT (Z1 (P.R₀ / 2)):=P.hsm.mono h8
    have hl:∀ i j,CDO ℝ (⊤ : ℕ∞) (h5 i j) (Z1 (P.R₀ / 2)):=fun i j z hz =>
     (gd i j z (ha (sC hz))).contDiffAt.contDiffWithinAt
    have hm:∀ j,CDO ℝ (⊤ : ℕ∞) (h6 j) (Z1 (P.R₀ / 2)):=fun j z hz =>
     (ge j z (ha (sC hz))).contDiffAt.contDiffWithinAt
    have g1:∀ z∈Z1 (P.R₀ / 2),Z3 α P.uT z=(∑ p∈h3,∑ δ ∈ Zz γ,(Y1 γ δ : ℝ)*Z3 (γ - δ) (h5 p.1 p.2) z*Z3 (δ + Pi.single p.1 1+Pi.single p.2 1) P.uT z)+(∑ j:F1 m,∑ δ ∈ Zz γ,(Y1 γ δ : ℝ)*Z3 (γ - δ) (h6 j) z*Z3 (δ + Pi.single j 1) P.uT z):=by
     intro z hz
     have h1:Z3 α P.uT z=Z3 γ (Z0 (Fin.last m) (Z0 (Fin.last m) P.uT)) z:=by
      have gk:∀ w∈Z1 (P.R₀ / 2),Z0 (Fin.last m) (Z0 (Fin.last m) P.uT) w=Z3 (Pi.single (Fin.last m) (1:ℕ)+Pi.single (Fin.last m) (1:ℕ)) P.uT w:=by
       intro w hw;rw [← Zt (Z7 _ _) (Fin.last m) (Pi.single (Fin.last m) 1) h4 w hw]
       have q5:∀ u∈Z1 (P.R₀ / 2),Z0 (Fin.last m) P.uT u=Z3 (Pi.single (Fin.last m) (1:ℕ)) P.uT u:=by
        intro u hu;have:=Zt (Z7 _ _) (Fin.last m) 0 h4 u hu;rwa [Ya,zero_add] at this
       exact Zr (Fin.last m) (by
        filter_upwards [(Z7 _ _).mem_nhds hw] with u hu;exact q5 u hu)
      have hc:Z3 γ (Z0 (Fin.last m) (Z0 (Fin.last m) P.uT)) z=Z3 γ (Z3 (Pi.single (Fin.last m) 1+Pi.single (Fin.last m) 1) P.uT) z:=by
       apply Y9
       filter_upwards [(Z7 _ _).mem_nhds hz] with w hw;exact gk w hw
      rw [hc,Y5 (Z7 _ _) γ _ h4 z hz,hα_eq,add_assoc]
     rw [h1]
     have gl:Z3 γ (Z0 (Fin.last m) (Z0 (Fin.last m) P.uT)) z=Z3 γ (fun w=>(∑ p∈h3,h5 p.1 p.2 w*Z0 p.1 (Z0 p.2 P.uT) w)+∑ j:F1 m,h6 j w*Z0 j P.uT w) z:=by
      apply Y9
      filter_upwards [(Z7 _ _).mem_nhds hz] with w hw;exact hk w hw
     rw [gl]
     have q6:CDO ℝ (⊤ : ℕ∞) (fun w=>∑ p∈h3,h5 p.1 p.2 w*Z0 p.1 (Z0 p.2 P.uT) w) (Z1 (P.R₀ / 2)) :=
      ContDiffOn.sum fun p _=>(hl p.1 p.2).mul (Zd p.1 (Z7 _ _) (Zd p.2 (Z7 _ _) h4))
     have q7:CDO ℝ (⊤ : ℕ∞) (fun w=>∑ j:F1 m,h6 j w*Z0 j P.uT w) (Z1 (P.R₀ / 2)) :=
      ContDiffOn.sum fun j _=>(hm j).mul (Zd j (Z7 _ _) h4)
     rw [Ua (Z7 _ _) γ q6 q7 z hz,Xb (Z7 _ _) γ (fun p _=>(hl p.1 p.2).mul (Zd p.1 (Z7 _ _) (Zd p.2 (Z7 _ _) h4))) z hz,Xb (Z7 _ _) γ (fun j _=>(hm j).mul (Zd j (Z7 _ _) h4)) z hz]
     congr 1
     · refine fSC rfl fun p _ => ?_
       have gw:=Zd p.1 (Z7 _ _) (Zd p.2 (Z7 _ _) h4)
       have g3:Z3 γ (fun w=>h5 p.1 p.2 w*Z0 p.1 (Z0 p.2 P.uT) w) z=Z3 γ (fun w=>Z0 p.1 (Z0 p.2 P.uT) w*h5 p.1 p.2 w) z:=by
        congr 1;ext w;exact mul_comm _ _
       rw [g3,Vp (Z7 _ _) γ gw (hl p.1 p.2) z hz]
       refine fSC rfl fun δ _ => ?_
       have hq:Z3 δ (Z0 p.1 (Z0 p.2 P.uT)) z=Z3 (δ + Pi.single p.1 1+Pi.single p.2 1) P.uT z:=by
        have gk:∀ w∈Z1 (P.R₀ / 2),Z0 p.1 (Z0 p.2 P.uT) w=Z3 (Pi.single p.1 (1:ℕ)+Pi.single p.2 (1:ℕ)) P.uT w:=by
         intro w hw;rw [add_comm (Pi.single p.1 1),← Zt (Z7 _ _) p.1 (Pi.single p.2 1) h4 w hw]
         exact Zr p.1 (by
          filter_upwards [(Z7 _ _).mem_nhds hw] with u hu
          have:=Zt (Z7 _ _) p.2 0 h4 u hu
          rwa [Ya,zero_add] at this)
        have hc:=Y9 δ (x:=z) (by
         filter_upwards [(Z7 _ _).mem_nhds hz] with w hw;exact gk w hw)
        rw [hc,Y5 (Z7 _ _) δ _ h4 z hz,add_assoc]
       rw [hq];simp only [Y1,Nat.cast_prod];ring
     · refine fSC rfl fun j _ => ?_
       have gx:=Zd j (Z7 _ _) h4
       have g3:Z3 γ (fun w=>h6 j w*Z0 j P.uT w) z=Z3 γ (fun w=>Z0 j P.uT w*h6 j w) z:=by
        congr 1;ext w;exact mul_comm _ _
       rw [g3,Vp (Z7 _ _) γ gx (hm j) z hz]
       refine fSC rfl fun δ _ => ?_
       have hq:Z3 δ (Z0 j P.uT) z=Z3 (δ + Pi.single j 1) P.uT z:=by
        have hc:Z3 δ (Z0 j P.uT) z=Z3 δ (Z3 (Pi.single j (1:ℕ)) P.uT) z :=
         Y9 δ (by
          filter_upwards [(Z7 _ _).mem_nhds hz] with w hw
          have h0:=Zt (Z7 _ _) j 0 h4 w hw
          rwa [Ya,zero_add] at h0)
        rw [hc,Y5 (Z7 _ _) δ _ h4 z hz]
       rw [hq];simp only [Y1,Nat.cast_prod];ring
    have h9:∀ p∈h3,IOn (fun z=>(∑ δ ∈ Zz γ,(Y1 γ δ : ℝ)*Z3 (γ - δ) (h5 p.1 p.2) z*Z3 (δ + Pi.single p.1 1+Pi.single p.2 1) P.uT z)^2) (Z1 (P.R₀ / 2))∧Zm (P.R₀ / 2) (fun z=>∑ δ ∈ Zz γ,(Y1 γ δ : ℝ)*Z3 (γ - δ) (h5 p.1 p.2) z *
     Z3 (δ + Pi.single p.1 1+Pi.single p.2 1) P.uT z) ≤
     2*K_c*K₂ * B₂ ^ Z2 α * Λ ^ (k' + 1)*((Z2 α).factorial:ℝ):=by
     intro p hp;have gy:p ≠ (Fin.last m,Fin.last m):=Finset.ne_of_mem_erase hp
     have hcl:=Xv (K_c:=K_c) (A_c:=A_c) (K₂ := K₂) (B₂ := B₂) (Λ := Λ) hb (by linarith) (by linarith) (by linarith) hB₂_ge1 hB₂_ge2A hΛ_ge1 (hl p.1 p.2) h4 (gu p.1 p.2) γ (Pi.single p.1 1+Pi.single p.2 1) k' (Z2 α) hord_α (fun δ hδ => by
      have hδ_le:∀ i,δ i ≤ γ i:=fun i =>
       Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hδ i))
      let β_p:F1 m->ℕ := δ + (Pi.single p.1 1+Pi.single p.2 1)
      have hβ_last_le : β_p (Fin.last m) ≤ k' + 1:=by
       have hδm : δ (Fin.last m) ≤ k' := by simpa [γ] using hδ_le (Fin.last m)
       dsimp [β_p]
       by_cases h1:p.1=Fin.last m
       · have h2:p.2 ≠ Fin.last m:=fun hc=>gy (Prod.ext h1 hc)
         simp [h1,pSE (Ne.symm h2)];omega
       · by_cases h2:p.2=Fin.last m
         · simp [h2,pSE (Ne.symm h1)];omega
         · simp [pSE (Ne.symm h1),pSE (Ne.symm h2)];omega
      have hβ_ord:Z2 β_p=Z2 δ + 2:=by
       dsimp [β_p];rw [Yi,Yi,Yn,Yn]
      obtain ⟨hint_β,hbd_β⟩:=ih (β_p (Fin.last m)) (by omega) β_p rfl
      rw [hβ_ord] at hbd_β;have hΛ_pow : Λ ^ β_p (Fin.last m) ≤ Λ ^ (k' + 1):=pLR hΛ_ge1 hβ_last_le
      exact ⟨hint_β,lT hbd_β (mR (mL hΛ_pow (mN (by linarith:(0:ℝ) ≤ K₂) (pNN (by linarith:(0:ℝ) ≤ B₂) _))) (nCN _))⟩)
     simp_rw [← add_assoc] at hcl;exact hcl
    have h7:∀ j:F1 m,IOn (fun z=>(∑ δ ∈ Zz γ,(Y1 γ δ : ℝ)*Z3 (γ - δ) (h6 j) z*Z3 (δ + Pi.single j 1) P.uT z)^2) (Z1 (P.R₀ / 2))∧Zm (P.R₀ / 2) (fun z=>∑ δ ∈ Zz γ,(Y1 γ δ : ℝ)*Z3 (γ - δ) (h6 j) z*Z3 (δ + Pi.single j 1) P.uT z) ≤
     2*K_c*K₂ * B₂ ^ Z2 α * Λ ^ (k' + 1)*((Z2 α).factorial:ℝ):=by
     intro j
     exact Xv (K_c:=K_c) (A_c:=A_c) (K₂ := K₂) (B₂ := B₂) (Λ := Λ) hb (by linarith) (by linarith) (by linarith) hB₂_ge1 hB₂_ge2A hΛ_ge1 (hm j) h4 (gv j) γ (Pi.single j 1) k' (Z2 α) hord_α (fun δ hδ => by
      have hδ_le:∀ i,δ i ≤ γ i:=fun i =>
       Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hδ i))
      let β_j:F1 m->ℕ := δ + Pi.single j 1
      have hβ_last_le : β_j (Fin.last m) ≤ k' + 1:=by
       have hδm : δ (Fin.last m) ≤ k' := by simpa [γ] using hδ_le (Fin.last m)
       dsimp [β_j];by_cases hj:j=Fin.last m
       · subst hj;simp;omega
       · simp [pSE (Ne.symm hj)];omega
      have hβ_ord:Z2 β_j=Z2 δ + 1:=by
       dsimp [β_j];rw [Yi,Yn]
      obtain ⟨hint_β,hbd_β⟩:=ih (β_j (Fin.last m)) (by omega) β_j rfl
      rw [hβ_ord] at hbd_β;have gm:B₂ ^ (Z2 δ + 1) ≤ B₂ ^ (Z2 δ + 2) :=
       pLR hB₂_ge1 (by omega)
      have hΛ_pow : Λ ^ β_j (Fin.last m) ≤ Λ ^ (k' + 1):=pLR hΛ_ge1 hβ_last_le
      have g8:((Z2 δ + 1).factorial:ℝ) ≤ ((Z2 δ + 2).factorial:ℝ):=by
       exact_mod_cast Nat.factorial_le (by omega)
      exact ⟨hint_β,lT hbd_β (mMM (mMM (mL gm (by linarith:(0:ℝ) ≤ K₂)) hΛ_pow (pNN (by linarith:(0:ℝ) ≤ Λ) _) (mN (by linarith:(0:ℝ) ≤ K₂) (pNN (by linarith:(0:ℝ) ≤ B₂) _))) g8 (nCN _)
       (mN (mN (by linarith:(0:ℝ) ≤ K₂) (pNN (by linarith:(0:ℝ) ≤ B₂) _)) (pNN (by linarith:(0:ℝ) ≤ Λ) _)))⟩)
    let fA:(F1 m × F1 m)->P1 m->ℝ:=fun p z =>
     ∑ δ ∈ Zz γ,(Y1 γ δ : ℝ)*Z3 (γ - δ) (h5 p.1 p.2) z*Z3 (δ + Pi.single p.1 1+Pi.single p.2 1) P.uT z
    let fB:F1 m->P1 m->ℝ:=fun j z =>
     ∑ δ ∈ Zz γ,(Y1 γ δ : ℝ)*Z3 (γ - δ) (h6 j) z*Z3 (δ + Pi.single j 1) P.uT z
    have hn:∀ p∈h3,aM (fA p) (volume.restrict (Z1 (P.R₀ / 2))):=fun p _ =>
     fAM _ fun δ _ =>
      ((continuousOn_const.mul (Zn (Z7 _ _) (γ - δ) (hl p.1 p.2)).continuousOn).mul (Zn (Z7 _ _) (δ + Pi.single p.1 1+Pi.single p.2 1) h4).continuousOn).aestronglyMeasurable (Z4 _ _)
    have ho:∀ j∈(Finset.univ:Finset (F1 m)),aM (fB j) (volume.restrict (Z1 (P.R₀ / 2))):=fun j _ =>
     fAM _ fun δ _ =>
      ((continuousOn_const.mul (Zn (Z7 _ _) (γ - δ) (hm j)).continuousOn).mul (Zn (Z7 _ _) (δ + Pi.single j 1) h4).continuousOn).aestronglyMeasurable (Z4 _ _)
    obtain ⟨go,gp⟩:=X2 h3 hb (fun p hp=>(h9 p hp).1) hn
    obtain ⟨gq,gr⟩:=X2 Finset.univ hb (fun j _=>(h7 j).1) ho
    have hr:aM (fun z=>∑ p∈h3,fA p z) (volume.restrict (Z1 (P.R₀ / 2))) :=
     fAM h3 hn
    have hs:aM (fun z=>∑ j:F1 m,fB j z) (volume.restrict (Z1 (P.R₀ / 2))) :=
     fAM Finset.univ ho
    have g4:IOn (fun z=>((∑ p∈h3,fA p z)+∑ j:F1 m,fB j z)^2) (Z1 (P.R₀ / 2))∧Zm (P.R₀ / 2) (fun z=>(∑ p∈h3,fA p z)+∑ j:F1 m,fB j z) ≤ Zm (P.R₀ / 2) (fun z=>∑ p∈h3,fA p z)+Zm (P.R₀ / 2) (fun z=>∑ j:F1 m,fB j z):=by
     let g2:Bool->P1 m->ℝ:=fun b z =>
      if b then ∑ p∈h3,fA p z else ∑ j:F1 m,fB j z
     have h2:=X2 (Finset.univ:Finset Bool) hb (f:=g2) (fun b _=>by cases b;exact gq;exact go) (fun b _=>by cases b;exact hs;exact hr)
     have g9:(fun z=>∑ b:Bool,g2 b z)=fun z=>(∑ p∈h3,fA p z)+∑ j:F1 m,fB j z:=by
      ext z;rw [Fintype.sum_bool];rfl
     have gn:(fun z=>(∑ b:Bool,g2 b z)^2)=fun z=>((∑ p∈h3,fA p z)+∑ j:F1 m,fB j z)^2:=by
      ext z;rw [Fintype.sum_bool];rfl
     have ga:∑ b:Bool,Zm (P.R₀ / 2) (g2 b)=Zm (P.R₀ / 2) (fun z=>∑ p∈h3,fA p z)+Zm (P.R₀ / 2) (fun z=>∑ j:F1 m,fB j z):=by
      rw [Fintype.sum_bool];rfl
     exact ⟨gn ▸ h2.1,by rw [← g9,← ga];exact h2.2⟩
    refine ⟨g4.1.congr_fun (fun z hz=>by rw [g1 z hz]) (Z4 _ _),?_⟩
    have he:Zm (P.R₀ / 2) (Z3 α P.uT)=Zm (P.R₀ / 2) (fun z=>(∑ p∈h3,fA p z)+∑ j:F1 m,fB j z):=by
     dsimp [Zm];congr 1
     exact sIC (Z4 _ _) fun z hz=>by rw [g1 z hz]
    rw [he]
    have gb:(h3.card:ℝ) ≤ ((m+1:ℕ):ℝ)^2:=by
     have hle:h3.card ≤ (Finset.univ:Finset (F1 m × F1 m)).card :=
      Finset.card_le_card (Finset.erase_subset _ _)
     have gz:(Finset.univ:Finset (F1 m × F1 m)).card=(m+1)*(m+1):=by
      simp [Fintype.card_prod]
     rw [sq];exact_mod_cast (gz ▸ hle)
    set Unit:=K₂ * B₂ ^ Z2 α * Λ ^ (k' + 1)*((Z2 α).factorial:ℝ)
    have g5:0 ≤ Unit:=by positivity
    have q0:Zm (P.R₀ / 2) (fun z=>∑ p∈h3,fA p z) ≤ ((m+1:ℕ):ℝ)^2*(2*K_c*Unit):=by
     calc
      Zm (P.R₀ / 2) (fun z=>∑ p∈h3,fA p z) ≤ ∑ p∈h3,Zm (P.R₀ / 2) (fA p):=gp
      _ ≤ ∑ _p∈h3,(2*K_c*Unit):=fSLS fun p hp =>
       lT (h9 p hp).2 (le_of_eq (by dsimp [Unit];ring))
      _=(h3.card:ℝ)*(2*K_c*Unit):=by simp [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ((m+1:ℕ):ℝ)^2*(2*K_c*Unit) :=
       mR gb (by positivity)
    have q1:Zm (P.R₀ / 2) (fun z=>∑ j:F1 m,fB j z) ≤ ((m+1:ℕ):ℝ)*(2*K_c*Unit):=by
     calc
      Zm (P.R₀ / 2) (fun z=>∑ j:F1 m,fB j z) ≤ ∑ j:F1 m,Zm (P.R₀ / 2) (fB j):=gr
      _ ≤ ∑ _j:F1 m,(2*K_c*Unit):=fSLS fun j _ =>
       lT (h7 j).2 (le_of_eq (by dsimp [Unit];ring))
      _=((m+1:ℕ):ℝ)*(2*K_c*Unit):=by
       simp [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    calc
     Zm (P.R₀ / 2) (fun z=>(∑ p∈h3,fA p z)+∑ j:F1 m,fB j z) ≤ (2*(((m+1:ℕ):ℝ)^2+((m+1:ℕ):ℝ))*K_c)*Unit:=by
      linarith [g4.2,q0,q1]
     _ ≤ Λ * Unit:=mR hΛ_big g5
     _=K₂ * B₂ ^ Z2 α * Λ ^ (k' + 2)*((Z2 α).factorial:ℝ):=by
      dsimp [Unit];rw [pow_succ'];ring
 refine ⟨K₂,B₂ * Λ,hK₂,by nlinarith,fun α => ?_⟩
 obtain ⟨q9,hbd⟩:=q4 (α (Fin.last m)) α rfl
 refine ⟨q9,lT hbd ?_⟩
 have gc : α (Fin.last m) ≤ Z2 α :=
  fSL (fun _ _=>Nat.zero_le _) (fMU (Fin.last m))
 have q8 : Λ ^ α (Fin.last m) ≤ Λ ^ Z2 α := pLR hΛ_ge1 gc;rw [mul_pow]
 calc
  K₂ * B₂ ^ Z2 α * Λ ^ α (Fin.last m)*((Z2 α).factorial:ℝ) ≤ K₂ * B₂ ^ Z2 α * Λ ^ Z2 α * ((Z2 α).factorial:ℝ) :=
   mR (mL q8 (mN (by linarith) (pNN (by linarith) _))) (nCN _)
  _=K₂ * (B₂ ^ Z2 α * Λ ^ Z2 α)*((Z2 α).factorial:ℝ):=by ring
theorem Xf {m:ℕ} (P:Zo m):∃ ρ > (0:ℝ),∃ W:P1 m->ℝ,(∀ z∈Metric.ball (0:P1 m) ρ,An ℝ W z)∧Set.EqOn W P.uT (Metric.ball (0:P1 m) ρ ∩ closure (Z1 (P.R₀ / 2))):=by
 obtain ⟨K₃,M₃,hK₃,hM₃,hL2⟩:=V7 P
 have h6:0 < P.R₀ / 2:=by linarith [P.hR₀]
 have h0:Z1 (m:=m) (P.R₀ / 2) ⊆ Z1 (m:=m) P.R₀ := fun z hz i=>by
  have hi:=hz i;dsimp [Z1,Ze] at hi ⊢
  split_ifs at hi ⊢ <;> constructor <;> linarith [hi.1,hi.2,P.hR₀]
 have hf:∀ i:F1 m,P.R₀ / 2 ≤ (if i=Fin.last m then 0 else P.R₀ / 2) - -(P.R₀ / 2):=by
  intro i;split_ifs <;> linarith [P.hR₀]
 let Cs:ℝ:=(max 1 (2 / (P.R₀ / 2)))^(m+1)*Real.sqrt (volume.real (Z1 (m:=m) (P.R₀ / 2)))
 have h7:0 ≤ Cs:=by positivity
 let K_pt:ℝ:=max 1 (Cs*(4:ℝ)^(m+1)*K₃ * M₃ ^ (m+1)*((m+1).factorial:ℝ));let M_pt:ℝ:=max 1 (2*M₃);have h3:∀ α : F1 m->ℕ,∀ z∈Z1 (P.R₀ / 2),
  |Z3 α P.uT z| ≤ K_pt*M_pt^Z2 α * ((Z2 α).factorial:ℝ):=by
  intro α z hz;have h9:CDO ℝ (⊤ : ℕ∞) (Z3 α P.uT) (Z1 (P.R₀ / 2)) :=
   (Zn (Z7 _ _) α P.hsm).mono h0
  have ha:∀ S:Finset (F1 m),IOn (fun x=>(Z3 (Zk S) (Z3 α P.uT) x)^2) (Z1 (P.R₀ / 2)):=by
   intro S
   refine (hL2 (Zk S + α)).1.congr_fun (fun x hx => ?_) (Z4 _ _)
   rw [Y5 (Z7 _ _) (Zk S) α P.hsm x (h0 hx)]
  have hg:=W8 h6 hf h9 ha hz
  have hb:∀ S:Finset (F1 m),Real.sqrt (∫ x in Z1 (P.R₀ / 2),(Z3 (Zk S) (Z3 α P.uT) x)^2) ≤ (2:ℝ)^(m+1)*K₃ * M₃ ^ (m+1)*((m+1).factorial:ℝ)*(2*M₃)^Z2 α * ((Z2 α).factorial:ℝ):=by
   intro S;have h8:∫ x in Z1 (P.R₀ / 2),(Z3 (Zk S) (Z3 α P.uT) x)^2=∫ x in Z1 (P.R₀ / 2),(Z3 (Zk S + α) P.uT x)^2 :=
    sIC (Z4 _ _) fun x hx=>by
     rw [Y5 (Z7 _ _) (Zk S) α P.hsm x (h0 hx)]
   rw [h8];have hc:=(hL2 (Zk S + α)).2
   have hh:Z2 (Zk S + α)=S.card+Z2 α := by
    rw [Yi];congr 1;simp [Z2,Zk]
   rw [Zm,hh] at hc
   have h2:S.card ≤ m+1:=by have:=Finset.card_le_univ S;simpa using this
   have hfac_split:((S.card+Z2 α).factorial:ℝ) ≤ (2:ℝ)^(S.card+Z2 α)*(S.card.factorial:ℝ)*((Z2 α).factorial:ℝ):=by
    have hch:=Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right S.card (Z2 α));have hj:S.card+Z2 α - S.card=Z2 α := Nat.add_sub_cancel_left _ _;rw [hj] at hch;have hch_le:(S.card+Z2 α).choose S.card ≤ 2^(S.card+Z2 α) :=
     Nat.choose_le_two_pow _ _
    have h1:(S.card+Z2 α).factorial ≤ 2^(S.card+Z2 α)*S.card.factorial*(Z2 α).factorial:=by
     calc
      (S.card+Z2 α).factorial=(S.card+Z2 α).choose S.card*S.card.factorial*(Z2 α).factorial:=hch.symm
      _ ≤ 2^(S.card+Z2 α)*S.card.factorial*(Z2 α).factorial:=by gcongr
    exact_mod_cast h1
   have hcard_fac:(S.card.factorial:ℝ) ≤ ((m+1).factorial:ℝ):=by
    exact_mod_cast Nat.factorial_le h2
   have hpowM:M₃ ^ S.card ≤ M₃ ^ (m+1):=pLR hM₃ h2;have hpow2:(2:ℝ)^S.card ≤ (2:ℝ)^(m+1):=pLR (by norm_num) h2
   calc
    Real.sqrt (∫ x in Z1 (P.R₀ / 2),(Z3 (Zk S + α) P.uT x)^2) ≤ K₃ * M₃ ^ (S.card+Z2 α)*((S.card+Z2 α).factorial:ℝ):=hc
    _ ≤ K₃ * M₃ ^ (S.card+Z2 α)*((2:ℝ)^(S.card+Z2 α)*(S.card.factorial:ℝ)*((Z2 α).factorial:ℝ)):=by gcongr
    _=(2:ℝ)^S.card*K₃ * M₃ ^ S.card*(S.card.factorial:ℝ)*(2*M₃)^Z2 α * ((Z2 α).factorial:ℝ):=by
     rw [pow_add,pow_add,mul_pow];ring
    _ ≤ (2:ℝ)^(m+1)*K₃ * M₃ ^ (m+1)*((m+1).factorial:ℝ)*(2*M₃)^Z2 α * ((Z2 α).factorial:ℝ):=by gcongr
  have h5:∑ S:Finset (F1 m),Real.sqrt (∫ x in Z1 (P.R₀ / 2),(Z3 (Zk S) (Z3 α P.uT) x)^2) ≤ (4:ℝ)^(m+1)*K₃ * M₃ ^ (m+1)*((m+1).factorial:ℝ)*(2*M₃)^Z2 α * ((Z2 α).factorial:ℝ):=by
   calc
    ∑ S:Finset (F1 m),_ ≤ ∑ _S:Finset (F1 m),((2:ℝ)^(m+1)*K₃ * M₃ ^ (m+1)*((m+1).factorial:ℝ)*(2*M₃)^Z2 α * ((Z2 α).factorial:ℝ)) :=
     fSLS fun S _=>hb S
    _=(2:ℝ)^(m+1)*((2:ℝ)^(m+1)*K₃ * M₃ ^ (m+1)*((m+1).factorial:ℝ)*(2*M₃)^Z2 α * ((Z2 α).factorial:ℝ)):=by
     rw [Finset.sum_const,Finset.card_univ,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul];push_cast;rfl
    _=(4:ℝ)^(m+1)*K₃ * M₃ ^ (m+1)*((m+1).factorial:ℝ)*(2*M₃)^Z2 α * ((Z2 α).factorial:ℝ):=by
     have h4:(2:ℝ)^(m+1)*(2:ℝ)^(m+1)=(4:ℝ)^(m+1):=by
      rw [← mul_pow];norm_num
     calc
      (2:ℝ)^(m+1)*((2:ℝ)^(m+1)*K₃ * M₃ ^ (m+1)*((m+1).factorial:ℝ)*(2*M₃)^Z2 α * ((Z2 α).factorial:ℝ))=((2:ℝ)^(m+1)*(2:ℝ)^(m+1))*K₃ * M₃ ^ (m+1)*((m+1).factorial:ℝ) *
       (2*M₃)^Z2 α * ((Z2 α).factorial:ℝ):=by ring
      _=_:=by rw [h4]
  have hK_le:Cs*(4:ℝ)^(m+1)*K₃ * M₃ ^ (m+1)*((m+1).factorial:ℝ) ≤ K_pt :=
   lMR _ _
  have hM_le:2*M₃ ≤ M_pt:=lMR _ _
  calc
   |Z3 α P.uT z|
    ≤ Cs*∑ S:Finset (F1 m),Real.sqrt (∫ x in Z1 (P.R₀ / 2),(Z3 (Zk S) (Z3 α P.uT) x)^2):=hg
   _ ≤ Cs*((4:ℝ)^(m+1)*K₃ * M₃ ^ (m+1)*((m+1).factorial:ℝ)*(2*M₃)^Z2 α * ((Z2 α).factorial:ℝ)) :=
    mL h5 h7
   _=(Cs*(4:ℝ)^(m+1)*K₃ * M₃ ^ (m+1)*((m+1).factorial:ℝ))*(2*M₃)^Z2 α * ((Z2 α).factorial:ℝ):=by ring
   _ ≤ K_pt*M_pt^Z2 α * ((Z2 α).factorial:ℝ):=by gcongr
 have hd:(0:P1 m)∈closure (Z1 (P.R₀ / 2)):=by
  unfold Z1
  rw [Zb (fun i=>by split_ifs <;> linarith [P.hR₀]:∀ i:F1 m,-(P.R₀ / 2) < (if i=Fin.last m then 0 else P.R₀ / 2))]
  intro i;simp only [PiLp.zero_apply];split_ifs <;> constructor <;> linarith [P.hR₀]
 have he:∀ z∈Z1 (m:=m) (P.R₀ / 2),∀ t∈Set.Ioc (0:ℝ) 1,t•z∈Z1 (m:=m) (P.R₀ / 2):=by
  intro z hz t ⟨ht0,ht1⟩ i;have hi:=hz i;dsimp [Z1,Ze] at hi;change t*z i∈Set.Ioo (-(P.R₀ / 2)) (if i=Fin.last m then 0 else P.R₀ / 2)
  split_ifs at hi ⊢
  · exact ⟨by nlinarith [hi.1,hi.2],mul_neg_of_pos_of_neg ht0 hi.2⟩
  · exact ⟨by nlinarith [hi.1,hi.2],by nlinarith [hi.1,hi.2]⟩
 exact Ym (Nat.succ_pos m) (Ω := Z1 (P.R₀ / 2)) (Z7 _ _) (Wv _ _) hd he (P.hsm.mono h0) (P.hC1.continuousOn.mono (cM h0)) (lT zero_le_one (lML _ _)) (lML _ _) (fun z hz α => h3 α z hz)
theorem mo_93456_main:∀ (d:ℕ) (D:Set (OMA.S_mo_93456.Point d)) (u:OMA.S_mo_93456.Point d->ℝ) (lam:ℝ),0 < d->IsOpen D->CDO ℝ 1 u (closure D)->CDO ℝ 2 u D → (∀ x∈D,InnerProductSpace.laplacianWithin u D x=0) → OMA.S_mo_93456.hasRobinData D u lam →
 ∃ (U:Set (OMA.S_mo_93456.Point d)) (v:OMA.S_mo_93456.Point d->ℝ),IsOpen U∧closure D ⊆ U∧Set.EqOn v u (closure D)∧∀ x∈U,An ℝ v x:=by
 intro d D u lam hd hD hu1 hu2 hharm hrobin
 rcases d with _ | m
 · omega
 rcases m with _ | m'
 · exact Uc D u lam hD hu1 hu2 hharm hrobin
 · apply Yx hD
   intro x₀ hx₀
   by_cases hx₀D:x₀ ∈ D
   · obtain ⟨R,h9,he⟩:=Metric.isOpen_iff.mp hD x₀ hx₀D
     exact ⟨R,h9,u,fun y hy=>Vg hD hu2 hharm (he hy),fun _ _=>rfl⟩
   · have hx₀F:x₀ ∈ frontier D:=⟨hx₀,by rwa [hD.interior_eq]⟩
     obtain ⟨P,Ψ_back,r_ret,h5,hΨ_an,hΨ0,hΨ_pull⟩ :=
      Xr D u lam hD hu1 hu2 hharm hrobin hx₀F
     obtain ⟨ρ,hρ_pos,W,hf,hg⟩:=Xf P
     have hΨ_cont:ContinuousAt Ψ_back x₀ := (hΨ_an x₀ (mBS h5)).continuousAt
     have hev:∀ᶠ x in 𝓝 x₀,x∈Metric.ball x₀ r_ret ∧ Ψ_back x∈Metric.ball (0:Pt (m' + 2)) (min ρ (P.R₀ / 4)):=by
      have h1:=Metric.isOpen_ball.mem_nhds (mBS (x:=x₀) h5)
      have h2:=hΨ_cont.eventually (by
       rw [hΨ0];exact Metric.isOpen_ball.mem_nhds (mBS (x:=(0:Pt (m' + 2))) (lt_min hρ_pos (by linarith [P.hR₀]:(0:ℝ) < P.R₀ / 4))))
      exact Filter.Eventually.and h1 h2
     obtain ⟨r_fin,h4,h6⟩:=Metric.eventually_nhds_iff_ball.mp hev
     refine ⟨r_fin,h4,fun x=>W (Ψ_back x),?_,?_⟩
     · intro x hx
       have hxp:=h6 x hx;have ha:=hf (Ψ_back x) (mBB (min_le_left _ _) hxp.2);exact ha.comp (g:=W) (f := Ψ_back) (hΨ_an x hxp.1)
     · intro x ⟨hx_b,hx_cl⟩
       have hxp:=h6 x hx_b
       obtain ⟨h0,hh⟩:=hΨ_pull x ⟨hxp.1,hx_cl⟩
       have h3 : Ψ_back x∈closure (Z1 (P.R₀ / 2)):=by
        have h7:∀ i:Fin (m' + 2),-P.R₀ < (if i=Fin.last (m' + 1) then 0 else P.R₀):=by
         intro i;split_ifs <;> linarith [P.hR₀]
        have h8:∀ i:Fin (m' + 2),-(P.R₀ / 2) < (if i=Fin.last (m' + 1) then 0 else P.R₀ / 2):=by
         intro i;split_ifs <;> linarith [P.hR₀]
        unfold Z1 at h0 ⊢;rw [Zb h7] at h0;rw [Zb h8]
        have hb:‖Ψ_back x‖ < P.R₀ / 4:=by
         have:=Metric.mem_ball.mp (mBB (min_le_right _ _) hxp.2);rwa [dist_zero_right] at this
        intro i
        have hci:|Ψ_back x i| < P.R₀ / 4 :=
         lt_of_le_of_lt (by simpa [rNE] using PiLp.norm_apply_le (Ψ_back x) i) hb
        rw [abs_lt] at hci;have hc:=h0 i
        split_ifs at hc ⊢
        · exact ⟨by linarith [hci.1,P.hR₀],hc.2⟩
        · exact ⟨by linarith [hci.1,P.hR₀],by linarith [hci.2,P.hR₀]⟩
       dsimp only;rw [hg ⟨mBB (min_le_left _ _) hxp.2,h3⟩,hh]
end
end Mod4

end
end OMA.Mo93456

theorem OMA.solution : type_of% @OMA.S_mo_93456.main :=
  OMA.Mo93456.mo_93456_main
