import OMAStatements.S_mo_440115
import Mathlib

/-!
# Conformal Normalization of Mean Curvatures of Small Geodesic Spheres (`mo-440115`, Disproof)

Author: Stylianos Iordanis, National Technical University of Athens (NTUA),
ORCID 0000-0002-1217-5591, stjordanis@mail.ntua.gr.
-/

namespace OMA.Mo440115
open Bundle Manifold MeasureTheory Set Filter Topology Real
open scoped BigOperators ContDiff ENNReal Manifold Matrix RealInnerProductSpace
noncomputable section
universe u
abbrev O:=ℝ
abbrev Pi:=Real.pi
abbrev T:=Fin 3
abbrev X:=OMA.S_mo_440115.E 3
abbrev R3:=𝓡 3
abbrev B3:=𝓡∂ 3
abbrev ep(i:T):=EuclideanSpace.proj (𝕜:=O) i
abbrev es(i:T):X:=EuclideanSpace.single i (1:O)
abbrev rD:=@OMA.S_mo_440115.radialDistance
abbrev sT:=Real.smoothTransition
lemma s0{x:O}(h:x<=0):sT x=0:=Real.smoothTransition.zero_of_nonpos h
lemma s1{x:O}(h:1<=x):sT x=1:=Real.smoothTransition.one_of_one_le h
abbrev nh:=@nhds
abbrev DA:=@DifferentiableAt O _
abbrev CO:=@ContinuousOn
lemma tL{n:ℕ∞}:(n:WithTop ℕ∞)<=((⊤:ℕ∞):WithTop ℕ∞):=WithTop.coe_le_coe.mpr le_top
section
variable{τ σ:Type*}[NormedAddCommGroup τ][NormedSpace O τ][NormedAddCommGroup σ][NormedSpace O σ]
abbrev C7(f:τ->σ):=ContDiff O ∞ f
abbrev C8(f:τ->σ)(s:Set τ):=ContDiffOn O ∞ f s
abbrev C9(f:τ->σ)(x:τ):=ContDiffAt O ∞ f x
lemma dA{n:WithTop ℕ∞}{f:τ->σ}{x:τ}(h:ContDiffAt O n f x)(hn:n≠0:=by simp):DA f x:=h.differentiableAt hn
lemma dF{n:WithTop ℕ∞}{f:τ->σ}(h:ContDiff O n f)(hn:n≠0:=by simp):Differentiable O f:=h.differentiable hn
lemma cL{f:τ->σ}{x:τ}{n:ℕ∞}(h:C7 f):ContDiffAt O n f x:=h.contDiffAt.of_le tL
end
section
variable{τ σ:Type*}[TopologicalSpace τ][TopologicalSpace σ]
lemma cO{f:τ->σ}{s:Set τ}(h:Continuous f):CO f s:=h.continuousOn
lemma cW{f:τ->σ}{s:Set τ}{x:τ}(h:ContinuousAt f x):ContinuousWithinAt f s x:=h.continuousWithinAt
lemma cA{f:τ->σ}{x:τ}(h:Continuous f):ContinuousAt f x:=h.continuousAt
lemma mN{s:Set τ}{a:τ}(h:IsOpen s)(ha:a∈s):s∈nh a:=h.mem_nhds ha
end
lemma p2:(0:O)<2:=by norm_num
lemma q2:(0:O)<=2:=by norm_num
lemma r2:(1:O)<=2:=by norm_num
lemma ph:(0:O)<1/2:=by norm_num
lemma n2:(2:O)≠0:=by norm_num
abbrev Q:=X->O
abbrev M3:=Matrix T T O
abbrev LF:=List T
lemma V{φ:Prop}(h:φ:=by linarith):φ:=h
lemma J{φ:Prop}(h:φ:=by positivity):φ:=h
lemma Y{φ:Prop}(h:φ:=by norm_num):φ:=h
lemma oo{φ:Prop}(h:φ:=by omega):φ:=h
lemma rr{φ:Prop}(h:φ:=by ring):φ:=h
lemma ss{φ:Prop}(h:φ:=by simp):φ:=h
lemma nl{φ:Prop}(h:φ:=by nlinarith):φ:=h
lemma nc{φ:Prop}(h:φ:=by norm_cast):φ:=h
lemma dP(i:T){x:X}:DA (ep i) x:=(ep i).differentiableAt
lemma aN{x:O}:0<=|x|:=abs_nonneg x
lemma sN{x:O}:0<=x^2:=sq_nonneg x
lemma aL{a b:O}:|a+b|<=|a|+|b|:=abs_add_le a b
lemma aT{a b c:O}(h:|a|+|b|<=c):|a+b|<=c:=aL.trans h
lemma sC{ι β:Type*}[AddCommMonoid β]{s:Finset ι}{f g:ι->β}(h:∀x∈s,f x=g x):∑x∈s,f x=∑x∈s,g x:=Finset.sum_congr rfl h
section
variable{τ:Type*}[NormedAddGroup τ]{x:τ}
lemma nP(h:x≠0):0<‖x‖:=norm_pos_iff.mpr h
lemma nQ(h:0<‖x‖):x≠0:=norm_pos_iff.mp h
lemma nZ(h:x≠0):‖x‖≠0:=norm_ne_zero_iff.mpr h
end
lemma aM{a b:O}(h:|a|<=b):-b<=a ∧ a<=b:=abs_le.mp h
section
variable{τ:Type*}[PseudoMetricSpace τ]{x y:τ}{r:O}
lemma mB(h:dist x y<r):x∈Metric.ball y r:=Metric.mem_ball.mpr h
lemma mB'(h:x∈Metric.ball y r):dist x y<r:=Metric.mem_ball.mp h
end
abbrev fR(n:ℕ):O:=(Nat.factorial n:O)
abbrev cH(n k:ℕ):O:=(n.choose k:O)
def a6:=@intervalIntegral.integral_const_mul
def a8:=@intervalIntegral.integral_nonneg
def a9:=@intervalIntegral.integral_congr
def aa:=@intervalIntegral.integral_const
def ac:=@intervalIntegral.integral_zero
def ad:=@intervalIntegral.integral_add
def ae:=@intervalIntegral.integral_sub
abbrev af:=@IntervalIntegrable
def ag:=@intervalIntegrable_const
abbrev ah:=@OMA.S_mo_440115.SmoothMetric
def ai:=@OpenPartialHomeomorph.extend_coe_symm
def aj:=@iteratedFDerivWithin_of_isOpen
def ak:=@Finset.sum_eq_single
def al:=@contDiff_infty_iff_deriv
def am:=@Real.smoothTransition.nonneg
def an:=@Real.smoothTransition.le_one
def ao:=@Real.smoothTransition.contDiffAt
def ap:=@Real.smoothTransition.contDiff
def aq:=@contDiffAt_rpow_const_of_ne
def ar:=@rpow_le_rpow_of_exponent_le
def au:=@rpow_le_rpow_of_exponent_ge
def av:=@rpow_pos_of_pos
def aw:=@rpow_nonneg
def ax:=@rpow_natCast
def ay:=@rpow_neg_one
def az:=@rpow_le_rpow
def aA:=@rpow_ofNat
def aB:=@rpow_neg
def aC:=@rpow_add
def aD:=@rpow_mul
def aE:=@mul_rpow
def aF:=@inv_rpow
def aG:=@norm_eq_abs
def aH:=@le_sqrt_of_sq_le
def aI:=@sqrt_nonneg
def aJ:=@sqrt_pos
def aK:=@sq_sqrt
def aO:=@sqrt_sq
def aQ:=@sqrt_mul
def aR:=@mul_self_sqrt
def aS:=@hasDerivAt_sqrt
def aU:=@exp_pos
def aV:=@pi_pos
def aW:=@log_one
def aX:=@continuous_sin
def aY:=@continuous_cos
def aZ:=@sin_sq_add_cos_sq
def b3:=@hasDerivAt_cos
abbrev bf:=@ContinuousLinearMap.apply
abbrev bg:=@ContinuousLinearMap.id
def bh:=@innerSL_apply_apply
def bi:=@Complex.abs_re_le_norm
def bj:=@Complex.re_ofReal_mul
def bk:=@Complex.ofReal_mul
def bl:=@Complex.ofReal_pow
abbrev bm:=@Complex.ofRealCLM
abbrev bn:=@Complex.reCLM
def bo:=@PiLp.continuous_toLp
def bp:=@PiLp.single_apply
abbrev bu:=@ENNReal.ofReal
def bv:=@ofReal_norm_eq_enorm
def bI:=@Matrix.transpose_apply
def bJ:=@Matrix.one_apply
def bK:=@Matrix.smul_apply
def bL:=@Matrix.mul_apply
def bM:=@Nat.factorial_ne_zero
def bN:=@Nat.lt_succ_iff
def bO:=@extChartAt_model_space_eq_id
def bQ:=@fderivWithin_of_mem_nhds
def bR:=@fderiv_comp_add_right
def bS:=@fderiv_comp
def bT:=@RCLike.conj_to_real
def bU:=@inner_add_left
def bV:=@inner_add_right
def bW:=@inner_sub_left
def bX:=@inner_smul_left
def bY:=@inner_smul_right
def bZ:=@real_inner_comm
def c2:=@mul_le_mul_of_nonneg_left
def c3:=@mul_le_mul_of_nonneg_right
def c4:=@mul_le_of_le_one_right
def c5:=@mul_le_of_le_one_left
def c6:=@le_of_mul_le_mul_left
def c7:=@mul_le_one₀
def c8:=@mul_le_mul
def c9:=@mul_nonneg
def ca:=@mul_pos
def cb:=@add_nonneg
def cc:=@add_le_add
def cd:=@abs_sub_abs_le_abs_sub
def ce:=@abs_real_inner_le_norm
def cf:=@real_inner_self_eq_norm_sq
def cg:=@abs_of_nonneg
def ch:=@abs_of_pos
def ci:=@abs_nonneg
def cj:=@abs_add_le
def ck:=@abs_sub
def cl:=@abs_mul
def cn:=@abs_neg
def co:=@abs_div
def cp:=@abs_pow
def cq:=@abs_zero
def cr:=@abs_abs
def cs:=@abs_le
def cu:=@sq_abs
def cv:=@sq_nonneg
def cw:=@sq_pos_of_pos
def cx:=@le_of_sq_le_sq
def cy:=@pow_le_pow_of_le_one
def cz:=@pow_le_pow_left₀
def cB:=@pow_le_pow_right₀
def cC:=@pow_le_one₀
def cD:=@one_le_pow₀
def cE:=@pow_nonneg
def cI:=@pow_pos
def cJ:=@pow_succ'
def cK:=@pow_succ
def cM:=@pow_zero
def cN:=@pow_one
def cP:=@pow_add
def cQ:=@pow_mul
def cR:=@mul_pow
def cT:=@div_pow
def cV:=@zero_pow
def cX:=@one_pow
def cY:=@zpow_le_zpow_right₀
def cZ:=@zpow_add₀
def d0:=@zpow_natCast
def d1:=@zpow_neg
def d2:=@hasDerivAt_zpow
def d3:=@hasDerivAt_pow
def d4:=@hasDerivAt_id
def d5:=@deriv_const
def d6:=@norm_sub_norm_le
def d7:=@norm_add_sq_real
def d8:=@norm_nonneg
def da:=@norm_smul
def db:=@norm_zero
def dc:=@le_abs_self
def dd:=@le_trans
def de:=@le_of_lt
def df:=@le_of_not_gt
def dg:=@lt_of_le_of_lt
def dh:=@lt_of_lt_of_le
def di:=@eq_or_lt_of_le
def dj:=@le_antisymm
def dk:=@lt_min
def dl:=@le_max_left
def dm:=@le_max_right
def dn:=@min_le_left
def dp:=@min_le_right
def dq:=@inv_le_comm₀
def dr:=@inv_anti₀
def ds:=@inv_pos
def dt:=@inv_nonneg
def dv:=@inv_ne_zero
def dw:=@inv_mul_cancel₀
def dx:=@mul_inv_cancel₀
def dy:=@inv_mul_eq_div
def dz:=@inv_pow
def dB:=@div_le_div_iff₀
def dC:=@div_le_div_of_nonneg_left
def dD:=@div_le_div_of_nonneg_right
def dE:=@div_eq_mul_inv
def dG:=@div_mul_eq_mul_div
def dH:=@mul_one_div
def dI:=@div_le_iff₀
def dJ:=@le_div_iff₀
def dK:=@div_le_one
def dL:=@one_le_div
def dM:=@div_nonneg
def dN:=@div_pos
def dO:=@sub_nonpos
def dQ:=@sub_pos
def dR:=@le_sub_iff_add_le
def dS:=@sub_eq_add_neg
def dT:=@sub_neg_eq_add
def dU:=@sub_self
def dV:=@sub_zero
def dW:=@zero_sub
def dX:=@neg_neg
def dY:=@zero_le_one
def e0:=@zero_lt_one
def e3:=@two_ne_zero
def e4:=@mul_ne_zero
def e5:=@mul_zero
def e6:=@zero_mul
def e7:=@add_zero
def e8:=@zero_add
def e9:=@one_mul
def ea:=@mul_one
def eb:=@mul_add
def ec:=@add_mul
def ed:=@mul_comm
def ee:=@mul_assoc
def ef:=@mul_left_comm
def eg:=@not_le
def eh:=@not_or
def ei:=@Finset.mem_insert_self
def ej:=@Finset.mem_insert_of_mem
def ek:=@Finset.sum_insert
def el:=@Finset.mem_range
abbrev em:=@Finset.range
def en:=@Finset.abs_sum_le_sum_abs
def eo:=@Finset.sum_add_distrib
def er:=@Finset.sum_sub_distrib
def et:=@Finset.single_le_sum
def eu:=@Finset.sum_le_sum
def ev:=@Finset.sum_nonneg
def ex:=@Finset.sum_const_zero
def ey:=@Finset.sum_const
def ez:=@Finset.sum_eq_zero
def eA:=@Finset.sum_ite_eq'
def eB:=@Finset.sum_comm
def eC:=@Finset.prod_le_prod
def eD:=@Finset.card_univ
def eE:=@Finset.mem_univ
abbrev eF:=@Finset.univ
def eG:=@Finset.mul_sum
def eH:=@Finset.sum_mul
def eI:=@Fintype.card_fin
def eJ:=@Fin.sum_univ_three
def eK:=@nsmul_eq_mul
def eL:=@smul_eq_mul
def eM:=@Nat.cast_nonneg
def eN:=@Nat.cast_ne_zero
def eO:=@Nat.cast_ofNat
def eP:=@Nat.cast_one
def eQ:=@Nat.cast_pow
def eS:=@eventually_of_mem
def eT:=@Filter.Eventually.of_forall
def eV:=@inter_mem
def eW:=@tendsto_pow_atTop_nhds_zero_of_lt_one
def eX:=@tendsto_const_nhds
def eY:=@tendsto_nhds_unique
def eZ:=@indicator_of_notMem
def g0:=@indicator_of_mem
def g1:=@uIcc_subset_uIcc
def g3:=@uIcc_of_le
def g4:=@left_mem_Icc
def g5:=@right_mem_Icc
def g6:=@uniqueDiffOn_Icc
def g7:=@isCompact_Icc
def g8:=@isOpen_Ioi
def g9:=@isOpen_Iio
def ga:=@Iio_mem_nhds
def gb:=@Metric.ball_subset_ball
def gc:=@Metric.ball_mem_nhds
def gd:=@Metric.mem_ball_self
def ge:=@Metric.mem_closedBall
def gf:=@Metric.isOpen_ball
def gg:=@Metric.mem_ball
abbrev gh:=@Metric.closedBall
abbrev gi:=@Metric.ball
def gj:=@isCompact_closedBall
def gk:=@dist_zero_right
def gl:=@dist_eq_norm
def gm:=@PiLp.norm_apply_le
def gn:=@PiLp.smul_apply
def go:=@PiLp.add_apply
def gp:=@PiLp.sub_apply
def gq:=@continuous_const
def gr:=@continuousOn_const
def gs:=@continuousOn_finsetSum
def gt:=@continuousOn_finset_sum
def gu:=@continuous_iff_continuousAt
def gv:=@iteratedFDeriv_succ_const
abbrev gw:=@Complex.I
abbrev gx:=@Or.inl
abbrev gy:=@Or.inr
def gz:=@one_ne_zero
def gA:=@map_sum
def gB:=@congrArg
def gC:=@add_sub_cancel_right
def gD:=@continuousAt_const
def gE:=@continuous_norm
def gF:=@continuous_id
def gG:=@continuous_fst
def gH:=@continuous_snd
def gI:=@continuous_pi
def gJ:=@differentiableAt_const
def gK:=@differentiableAt_id
def gL:=@DifferentiableAt.fun_sum
def gM:=@ContDiffOn.sum
def gN:=@ContDiff.sum
def gO:=@contDiffAt_const
def gQ:=@contDiffAt_id
def gR:=@contDiff_const
def gS:=@contDiff_id
def gT:=@contDiffOn_const
def gU:=@contDiffOn_id
def gV:=@hasFDerivAt_const
def gW:=@isOpen_ne
def gX:=@isOpen_lt
def gY:=@expNegInvGlue.nonneg
def h9:=@contDiff_iff_contDiffAt
def ho:=@contMDiffAt_iff
def hE:=@mul_eq_zero
def hJ:=@le_rfl
def hO:=@if_neg
def hT:=@if_pos
def hV:=@norm_iteratedFDeriv_zero
def hX:=@norm_iteratedFDerivWithin_mul_le
def hY:=@iteratedFDeriv_const_smul_apply'
def i0:=@Finset.sum_range_succ'
def i1:=@Finset.le_sup'
def i2:=@Nat.pow_le_pow_right
def i3:=@ModelWithCorners.left_inv
def i4:=@sin_nonneg_of_nonneg_of_le_pi
def i5:=@rpow_intCast
def i6:=@Metric.continuousWithinAt_iff
def i7:=@congr_fun
def i8:=@congrFun
def i9:=@abs_lt
def ia:=@smul_smul
def ib:=@map_mul
def ic:=@star_trivial
def ie:=@squeeze_zero
def ig:=@zpow_mul
def ii:=@pow_ne_zero
def ij:=@log_le_sub_one_of_pos
def ik:=@pi_gt_three
def il:=@List.length_cons
def im:=@List.length_nil
def io:=@List.ofFn_get
def ip:=@List.ofFn_succ
def iq:=@List.length_singleton
def ir:=@Finset.sum_range_one
def it:=@Finset.sum_mul_sq_le_sq_mul_sq
def iu:=@Nat.le_induction
def iv:=@Nat.add_sub_cancel
def iw:=@mul_left_cancel₀
def ix:=@zpow_neg_one
def iy:=@not_and_or
def iz:=@continuousOn_id
def iA:=@tsum_eq_single
def iB:=@Complex.mul_re
def iC:=@Complex.sq_norm
def iD:=@Complex.normSq_apply
def iE:=@norm_iteratedFDeriv_one
def iF:=@norm_pow
def iG:=@mem_univ
def iH:=@Fin.zero_eta
def iI:=@Fin.mk_one
def iJ:=@integral_indicator
abbrev iK:=@ContDiffAt
abbrev iL:=@ContinuousAt
abbrev iM:=@HasDerivAt
abbrev iN:=@ContDiffOn
abbrev iO:=@IsOpen
def iP:=@IsCompact
def iQ:=@IsClosed
abbrev iR:=@Tendsto
abbrev iS:=@EuclideanHalfSpace
abbrev iT:=@TangentSpace
abbrev iU:=@trivializationAt
abbrev iV:=@IsContinuousRiemannianBundle
def iW:=@Nat.strong_induction_on
def iX:=@Complex.ofReal_re
abbrev iY:=@SecondCountableTopology
section
open MvPolynomial
def bw:=@pderiv_C_mul
def bx:=@pderiv_mul
def bz:=@pderiv_X
abbrev bA:=@pderiv
def bB:=@eval_C
def bC:=@eval_X
def bD:=@C_mul_monomial
def bE:=@monomial_mul
def bF:=@isHomogeneous_X
def bG:=@isHomogeneous_zero
abbrev bH:=@C
def gZ:=@pderiv_monomial
def h8:=@IsHomogeneous.sum
end
section
open ContinuousLinearMap
def b7:=@smulRight_apply
def b8:=@opNorm_le_bound
def b9:=@smul_apply
def ba:=@add_apply
def bb:=@sub_apply
def bc:=@zero_apply
def bd:=@comp_apply
def be:=@id_apply
end
section
open EuclideanSpace
def b4:=@inner_eq_star_dotProduct
def b5:=@inner_single_right
def b6:=@single_apply
end
section
open ENNReal
def bq:=@ofReal_le_ofReal
def br:=@ofReal_ne_top
def bs:=@toReal_ofReal
def bt:=@toReal_mono
end
section
open intervalIntegral
def a3:=@continuous_parametric_intervalIntegral_of_continuous'
def a4:=@integral_eq_sub_of_hasDerivAt
def a5:=@integral_add_adjacent_intervals
def a7:=@integral_mono_on
def ab:=@integral_of_le
end
def V4 (t:O): O:=expNegInvGlue t*expNegInvGlue (1-t)
lemma U4:C7 V4:=expNegInvGlue.contDiff.mul (expNegInvGlue.contDiff.comp (gR.sub gS))
lemma Sg (t:O): 0<=V4 t:=c9 (gY t) (gY (1-t))
lemma Rs (t:O): expNegInvGlue t<=1:=by
 unfold expNegInvGlue;split_ifs with h
 . norm_num
 . have a:0<t:=lt_of_not_ge h;rw[Real.exp_le_one_iff];exact neg_nonpos.mpr (dt.mpr a.le)
lemma N0 (t:O): V4 t<=1:=by have h1:=Rs t;have h2:=Rs (1-t);have a:=gY t;have b:=gY (1-t);unfold V4;nlinarith
lemma Uf {t:O}(a:t<=0): V4 t=0:=by simp[V4,expNegInvGlue.zero_of_nonpos a]
lemma Vr {t:O}(ht:1<=t): V4 t=0:=by have a:1-t<=0:=V;simp[V4,expNegInvGlue.zero_of_nonpos a]
lemma QO {t:O}(a:(1/4:O)<=t)(b:t<=3/4): exp (-8)<=V4 t:=by have c:0<t:=V;have d:0<1-t:=V;have e:expNegInvGlue t=exp (-t⁻¹):=(by simp[expNegInvGlue,eg.mpr c]);have f:expNegInvGlue (1-t)=exp (-(1-t)⁻¹):=(by simp[expNegInvGlue,eg.mpr d]);rw[V4,e,f,<-Real.exp_add];apply Real.exp_le_exp.mpr;have g:t⁻¹<=4:=(by rw[dq c (Y:(0:O)<4)];linarith);have h:(1-t)⁻¹<=4:=(by rw[dq d (Y:(0:O)<4)];linarith);linarith
lemma UF (k:ℕ){t:O}(a:t<0): iteratedFDeriv O k V4 t=0:=by
 have b:V4 =ᶠ[nh t] λ_=>(0:O):=by filter_upwards[gt_mem_nhds a] with s c;exact Uf c.le
 rw[(b.iteratedFDeriv O k).eq_of_nhds];cases k with
 | zero =>
  ext
  simp
 | succ k=>exact i7 (gv k (0:O)) t
lemma UM (k:ℕ){t:O}(a:1<t): iteratedFDeriv O k V4 t=0:=by
 have b:V4 =ᶠ[nh t] λ_=>(0:O):=by filter_upwards[lt_mem_nhds a] with s c;exact Vr c.le
 rw[(b.iteratedFDeriv O k).eq_of_nhds];cases k with
 | zero =>
  ext
  simp
 | succ k=>exact i7 (gv k (0:O)) t
lemma VW (k:ℕ): ∃C:O,0<=C/\∀t:O,‖iteratedFDeriv O k V4 t‖<=C:=by
 have c:Continuous (λt=>‖iteratedFDeriv O k V4 t‖):= (U4.continuous_iteratedFDeriv (m:=k) (tL)).norm;obtain ⟨M,h⟩:=g7 (a:=(0:O)) (b:=1).exists_bound_of_continuousOn c.continuousOn;refine ⟨max M 0,dm _ _,λt=>?_⟩;by_cases e:t<0
 . rw[UF k e,db];exact dm _ _
 . by_cases f:1<t
   . rw[UM k f,db];exact dm _ _
   . have g:t∈Set.Icc (0:O) 1:=⟨df e,df f⟩;have d:=h t g;rw[Real.norm_of_nonneg (d8 _)]at d;exact d.trans (dl _ _)
def m0 (m:ℕ): ℕ:=m+5
def D (m:ℕ): O:=(2:O)^(-(2*((m0 m)^2:ℤ)))
def H (m:ℕ): ℕ:=2^((m0 m)^2)
def ZN (m:ℕ): ℕ:=2^((m0 m)^2-1)
def YW (m:ℕ): O:=(2:O)^(-((2^((m0 m)^2-2): ℕ): ℤ))
def ZI (m:ℕ): O:=sqrt (((H m:O)*((H m:O)+1))/2)
lemma Mk (m:ℕ): 5<=m0 m:=by unfold m0;omega
lemma Rq (m:ℕ): 25<=(m0 m)^2:=by have h:=Mk m;nlinarith
lemma Zd (m:ℕ): 0<D m:=by unfold D;exact J
lemma YO (m:ℕ): H m=2*ZN m:=by
 unfold H ZN;have h:=Rq m;have a:(m0 m)^2=((m0 m)^2-1)+1:=oo
 conv_lhs=>rw[a,cJ]
lemma PJ (m:ℕ): 0<H m:=by unfold H;exact J
lemma Kr (m:ℕ): 2^25<=H m:=by unfold H;exact i2 Y (Rq m)
lemma ZE (m:ℕ): (1000:O)<=(H m:O):=by have h:1000<=H m:=dd Y (Kr m);exact_mod_cast h
lemma Yz (m:ℕ): 0<YW m:=by unfold YW;exact J
lemma Yd (m:ℕ): D m<=1/4:=by unfold D;have h:(2:ℤ)<=2*((m0 m)^2:ℤ):=(by have hm:(25:ℤ)<=((m0 m)^2:ℤ):=(by exact_mod_cast Rq m);omega);have a:(2:O)^(-(2*((m0 m)^2:ℤ)))<=(2:O)^(-(2:ℤ)):= cY r2 oo;have b:(2:O)^(-(2:ℤ))=1/4:=Y;exact a.trans_eq b
lemma Up (m:ℕ): 16*D (m+1)<=D m:=by unfold D;have a:(m0 (m+1))^2=(m0 m)^2+2*(m0 m)+1:=(by unfold m0;ring);have b:(4:ℤ)<=2*((m0 (m+1))^2:ℤ)-2*((m0 m)^2:ℤ):=(by have hm:=Mk m;have d:((m0 (m+1))^2:ℤ)=((m0 m)^2:ℤ)+2*(m0 m:ℤ)+1:=(by exact_mod_cast a);omega);have c:(16:O)=(2:O)^(4:ℤ):= Y;rw[c,<-cZ n2];exact cY r2 oo
lemma YX:StrictAnti D:=by
 refine strictAnti_nat_of_succ_lt λm=>?_
 have h1:=Up m;have h2:=Zd (m+1);linarith
lemma ST (m:ℕ): (D m)^2*(1/2:O)<(D m)^2*(1-((H m:O))⁻¹):=by have b:0<(D m)^2:=cw (Zd m);apply mul_lt_mul_of_pos_left _ b;have c:(2:O)<(H m:O):= dh Y (ZE m);have a:((H m:O))⁻¹<1/2:=(by rw[one_div];exact inv_strictAnti₀ Y c);linarith
lemma Mr (m:ℕ): YW m<=(1/4:O)*(2:O)^(-(m:ℤ)):=by unfold YW;have h1:(m:ℤ)+2<=(2^((m0 m)^2-2): ℕ):=(by have c:m+20<=(m0 m)^2-2:=(by unfold m0;have d:m+22<=(m+5)^2:=nl;omega);have b:m+20<2^(m+20):= Nat.lt_two_pow_self;have a:2^(m+20)<=2^((m0 m)^2-2):= i2 Y c;omega);have e:(1/4:O)*(2:O)^(-(m:ℤ))=(2:O)^(-((m:ℤ)+2)):=(by rw[(Y:(1/4:O)=(2:O)^(-(2:ℤ))),<-cZ n2];congr 1;ring);rw[e];exact cY r2 oo
lemma Mq (m:ℕ): YW m<=1/4:=by have h1:=Mr m;have h2:(2:O)^(-(m:ℤ))<=1:=(by exact zpow_le_one_of_nonpos₀ r2 oo);linarith
def Zp (l:ℕ)(x:X): O:=(((x 0:ℂ)+(x 1:ℂ)*gw)^l).re
def o (x:X): O:=‖x‖^2
lemma Zy (x:X): o x=(x 0)^2+(x 1)^2+(x 2)^2:=by rw[o,EuclideanSpace.norm_sq_eq];simp[eJ,aG,cu]
lemma Z3:C7 o:=by have h:o=λx:X=>(x 0)^2+(x 1)^2+(x 2)^2:=funext Zy;rw[h];have a:∀i:T,C7 (λx:X=>x i):= (λi=>(ep i).contDiff);exact (((a 0).pow 2).add ((a 1).pow 2)).add ((a 2).pow 2)
lemma cS:Continuous o:=Z3.continuous
lemma Yf (l:ℕ): C7 (Zp l):=by unfold Zp;have a:C7 (λx:X=>(x 0:ℂ)):= bm.contDiff.comp (ep (0:T)).contDiff;have b:C7 (λx:X=>(x 1:ℂ)):= bm.contDiff.comp (ep (1:T)).contDiff;exact bn.contDiff.comp ((a.add (b.mul gR)).pow l)
lemma P6 (l:ℕ)(x:X): |Zp l x|<=‖x‖^l:=by unfold Zp;have c:|(((x 0:ℂ)+(x 1:ℂ)*gw)^l).re|<=‖((x 0:ℂ)+(x 1:ℂ)*gw)^l‖:=bi _;rw[iF]at c;have d:‖(x 0:ℂ)+(x 1:ℂ)*gw‖<=‖x‖:=(by have b:‖(x 0:ℂ)+(x 1:ℂ)*gw‖^2<=‖x‖^2:=(by have a:‖(x 0:ℂ)+(x 1:ℂ)*gw‖^2=(x 0)^2+(x 1)^2:=(by rw[iC,iD];simp[sq]);rw[a,<-o,Zy];nlinarith[cv (x 2)]);exact cx b (d8 x));exact c.trans (cz (d8 _) d l)
def Vg (m:ℕ)(x:X): O:=(H m:O)*(1-o x/(D m)^2)
def Vh (m:ℕ)(x:X): O:=V4 (Vg m x)
def Zj (m:ℕ)(x:X): O:=Zp (H m) x/(o x)^(ZN m)
def Zk (m:ℕ)(x:X): O:=YW m*Vh m x*Zj m x
lemma QN (m:ℕ): C7 (Vg m):= gR.mul (gR.sub (Z3.div_const _))
lemma S0 (m:ℕ): C7 (Vh m):= U4.comp (QN m)
lemma V1 (m:ℕ){x:X}(hx:o x<=(D m)^2*(1-((H m:O))⁻¹)): Vh m x=0:=by
 apply Vr
 unfold Vg;have b:0<(D m)^2:=cw (Zd m);have d:0<(H m:O):=(by exact_mod_cast PJ m);have c:o x/(D m)^2<=1-((H m:O))⁻¹:=(dI b).mpr V;have a:((H m:O))⁻¹<=1-o x/(D m)^2:=V
 calc
  (1:O)=(H m:O)*((H m:O))⁻¹:=by field_simp
  _<=(H m:O)*(1-o x/(D m)^2):= c2 a d.le
lemma UB (m:ℕ){x:X}(a:(D m)^2<=o x): Vh m x=0:=by
 apply Uf
 unfold Vg;have b:0<(D m)^2:=cw (Zd m);have hd:0<(H m:O):=(by exact_mod_cast PJ m);have h1:1<=o x/(D m)^2:=(dL b).mpr a;nlinarith
lemma Za (m:ℕ){x:X}(a:o x<=(D m)^2/2\/(D m)^2<=o x): Zk m x=0:=by
 rcases a with h1 | d
 . have c:=ST m;have b:o x<=(D m)^2*(1-((H m:O))⁻¹):= V;simp[Zk,V1 m b]
 . simp[Zk,UB m d]
lemma Un (m:ℕ){x:X}(a:x≠0): |Zj m x|<=1:=by
 unfold Zj;have b:0<(o x)^(ZN m):=by
  apply cI
  rw[o];exact cw (nP a)
 rw[co,ch b,dK b];have c:(o x)^(ZN m)=‖x‖^(H m):=(by rw[o,<-cQ,<-YO m]);rw[c];exact P6 (H m) x
lemma SM (m:ℕ)(x:X): |Zk m x|<=YW m:=by
 by_cases c:x=0
 . subst c;have d:o (0:X)<=(D m)^2/2:=(by have e:o (0:X)=0:=(by simp[o]);rw[e];exact dM sN Y);rw[Za m (gx d),cq];exact (Yz m).le
 . unfold Zk Vh;rw[cl,cl,ch (Yz m),cg (Sg (Vg m x))];have f:V4 (Vg m x)<=1:=N0 _;have g:|Zj m x|<=1:=Un m c;have b:0<=YW m:=(Yz m).le;have a:YW m*V4 (Vg m x)<=YW m:=c4 b f
   calc
    YW m*V4 (Vg m x)*|Zj m x|
     ≤ YW m*V4 (Vg m x)*1:=c2 g (c9 b (Sg _))
    _=YW m*V4 (Vg m x):= ea _
    _<=YW m:=a
lemma VN (m:ℕ): ContDiff O ∞ (Zk m):=by
 rw[h9];intro x;by_cases f:o x<(D m)^2/2
 . have a:iO {y:X | o y<(D m)^2/2}:=gX cS gq;have d:Zk m =ᶠ[nh x] λ_=>(0:O):=(by filter_upwards[mN a f] with y g;exact Za m (gx g.le));exact gO.congr_of_eventuallyEq d
 . have c:0<o x:=dh (dN (cw (Zd m)) Y) (df f);have e:(o x)^(ZN m)≠0:=(cI c _).ne';have b:C9 (Zj m) x:=(Yf (H m)).contDiffAt.div ((Z3.pow (ZN m)).contDiffAt) e;exact ((gR.mul (S0 m)).contDiffAt).mul b
lemma M5 {m j:ℕ}(a:m≠j){x:X}(b:Zk m x≠0): Zk j x=0:=by
 have c:(D m)^2/2<o x/\o x<(D m)^2:=by
  constructor
  . by_contra d;exact b (Za m (gx (df d)))
  . by_contra i;exact b (Za m (gy (df i)))
 rcases lt_or_gt_of_ne a with k | l
 . have d:m+1<=j:=k;have n:D j<=D (m+1):= YX.antitone d;have h:=Up m;have e:=Zd j;have f:=Zd m;have g:(D j)^2<=(D m)^2/2:=(by have p:4*D j<=D m:=V;nlinarith);exact Za j (gy (dd g c.1.le))
 . have d:j+1<=m:=l;have q:D m<=D (j+1):= YX.antitone d;have h:=Up j;have f:=Zd m;have e:=Zd j;have g:(D m)^2<=(D j)^2/2:=(by have p:4*D m<=D j:=V;nlinarith);exact Za j (gx (dd c.2.le g))
def YF (x:X): O:=∑' m:ℕ,Zk m x
def ZG (x:X): O:=if x=0 then 0 else YF x/o x
lemma QH:YF 0=0:=by
 unfold YF
 have h:∀m:ℕ,Zk m 0=0:=λm =>
  Za m (gx (by have a:o (0:X)=0:=(by simp[o]);rw[a];exact J))
 simp[h]
lemma RA (m:ℕ){x:X}(a:(D m)^2/4<o x)(b:o x<4*(D m)^2): YF x=Zk m x:=by
 unfold YF;rw[iA m];intro j p;rcases lt_or_gt_of_ne p with h | i
 . have c:j+1<=m:=h;have k:D m<=D (j+1):= YX.antitone c;have e:=Up j;have l:16*D m<=D j:=V;have d:4*(D m)^2<=(D j)^2/2:=(by have f:=Zd m;have g:=Zd j;nlinarith);exact Za j (gx (dd b.le d))
 . have c:m+1<=j:=i;have n:D j<=D (m+1):= YX.antitone c;have e:=Up m;have l:16*D j<=D m:=V;have d:(D j)^2<=(D m)^2/4:=(by have f:=Zd j;have g:=Zd m;nlinarith);exact Za j (gy (dd d a.le))
lemma Sr (m:ℕ){x:X}(a:(D (m+1))^2<=o x)(b:o x<=(D m)^2/2): YF x=0:=by
 unfold YF;have f:∀j:ℕ,Zk j x=0:=by
  intro j;by_cases e:j<=m
  . have g:D m<=D j:=YX.antitone e;have c:(D m)^2/2<=(D j)^2/2:=(by have:=Zd m;have:=Zd j;nlinarith);exact Za j (gx (b.trans c))
  . have d:m+1<=j:=oo;have g:D j<=D (m+1):= YX.antitone d;have c:(D j)^2<=(D (m+1))^2:=(by have:=Zd j;have:=Zd (m+1);nlinarith);exact Za j (gy (c.trans a))
 simp[f]
lemma Ut {x:X}(a:(D 0)^2<=o x): YF x=0:=by unfold YF;have c:∀j:ℕ,Zk j x=0:=(λj=>(by have hr:D j<=D 0:=YX.antitone (Nat.zero_le j);have b:(D j)^2<=(D 0)^2:=(by have:=Zd j;have:=Zd 0;nlinarith);exact Za j (gy (b.trans a))));simp[c]
lemma R8 {x:X}(hx:1/4<=‖x‖): YF x=0:=by
 apply Ut
 have h0:=Yd 0;have hp:=Zd 0;rw[o];nlinarith
lemma V3 (x:X): |YF x|<=1/4:=by
 by_cases h:∃m:ℕ,Zk m x≠0
 . rcases h with ⟨m,d⟩
   have a:YF x=Zk m x:=(by unfold YF;rw[iA m];intro j c;exact M5 c.symm d);rw[a];exact (SM m x).trans (Mq m)
 . push Not at h;have b:YF x=0:=(by simp[YF,h]);rw[b,cq];norm_num
lemma Vt {x:X}(a:x≠0): (∃m:ℕ,YF =ᶠ[nh x] Zk m)\/(YF =ᶠ[nh x] λ_=>(0:O)):=by
 have p:0<o x:=(by rw[o];exact cw (nP a));by_cases c:(D 0)^2<o x
 . right
   have b:iO {y:X | (D 0)^2<o y}:=gX gq cS;filter_upwards[mN b c] with y l;exact Ut l.le
 . have e:∃m:ℕ,(D m)^2/4<o x/\o x<4*(D m)^2\/((D (m+1))^2<o x/\o x<(D m)^2/2):=by
    have g:∃m:ℕ,(D m)^2<=2*o x:=by
     have w:iR (λm:ℕ=>(D m)^2) atTop (nh 0):=by
      have h:∀m:ℕ,(D m)^2<=(1/2:O)^m:=by
       intro m;unfold D;rw[<-d0 ((2:O)^_) 2,<-ig,one_div,<-ix,<-d0 ((2:O)^(-1:ℤ)) m,<-ig];refine cY r2 ?_
       have q:m<=(m0 m)^2:=(by unfold m0;nlinarith);have v:(m:ℤ)<=((m0 m)^2:ℤ):=(by exact_mod_cast q);omega
      exact ie (λm=>sN) h (eW Y Y)
     exact (w.eventually (Iic_mem_nhds V)).exists
    let m:=Nat.find g;have i:(D m)^2<=2*o x:=Nat.find_spec g;by_cases u:m=0
    . refine ⟨0,gx ⟨?_,?_⟩⟩
      . rw[u]at i;have n:o x<=(D 0)^2:=df c;have j:=cw (Zd 0);linarith
      . have n:o x<=(D 0)^2:=df c;have j:=cw (Zd 0);linarith
    . have r:2*o x<(D (m-1))^2:=eg.mp (Nat.find_min g (oo:m-1 < m));have s:m-1+1=m:=oo;by_cases d:(D m)^2/4<o x/\o x<4*(D m)^2
      . exact ⟨m,gx d⟩
      . have f:(D m)^2<o x:=(by have t:=cw (Zd m);by_contra h;push Not at h;exact d ⟨ V,V⟩);refine ⟨m-1,gy ⟨?_,?_⟩⟩
        . rwa[s]
        . linarith
   rcases e with ⟨m,⟨f,k⟩ | ⟨f,k⟩⟩
   . left
     refine ⟨m,?_⟩
     have b:iO {y:X | (D m)^2/4<o y/\o y<4*(D m)^2}:=(gX gq cS).inter (gX cS gq);filter_upwards[mN b ⟨f,k⟩] with y l;exact RA m l.1 l.2
   . right
     have b:iO {y:X | (D (m+1))^2<o y/\o y<(D m)^2/2}:=(gX gq cS).inter (gX cS gq);filter_upwards[mN b ⟨f,k⟩] with y l;exact Sr m l.1.le l.2.le
lemma S4 {x:X}(a:x≠0): C9 YF x:=by
 rcases Vt a with ⟨m,b⟩ | c
 . exact (VN m).contDiffAt.congr_of_eventuallyEq b
 . exact gO.congr_of_eventuallyEq c
lemma Rh {x:X}(a:x≠0): C9 ZG x:=by have b:ZG =ᶠ[nh x] λy=>YF y/o y:=(by filter_upwards[mN gW a] with y d;simp[ZG,d]);have c:o x≠0:=(cw (nP a)).ne';exact ((S4 a).div Z3.contDiffAt c).congr_of_eventuallyEq b
lemma Vl {F:Type*} [NormedAddCommGroup F] [NormedSpace O F] {f:X->F}(a:∀x:X,x≠0->C9 f x)(e:f 0=0)(b:∀k:ℕ,∀d:ℕ,∃C:O,0<=C/\∀x:X,x≠0->‖iteratedFDeriv O k f x‖<=C*‖x‖^d): C7 f/\∀k:ℕ,iteratedFDeriv O k f 0=0:=by
 have g:∀k:ℕ,iteratedFDeriv O k f 0=0->HasFDerivAt (iteratedFDeriv O k f) (0:X →L[O] ContinuousMultilinearMap O (λ_:Fin k=>X) F) 0:=by
  intro k p;rw[hasFDerivAt_iff_isLittleO_nhds_zero];rw[Asymptotics.isLittleO_iff];intro c w;obtain ⟨C,hC,v⟩:=b k 2;filter_upwards[gc (0:X) (dN w (V:(0:O)<C+1))] with y t;rw[gg,gk]at t;rw[e8,p,dV,bc,dV];by_cases l:y=0
  . subst l;simp[p]
  . have u:=v y l
    calc
     ‖iteratedFDeriv O k f y‖<=C*‖y‖^2:=u
     _<=(C+1)*‖y‖*‖y‖:=by nlinarith[cv ‖y‖,d8 y]
     _<=(C+1)*(c/(C+1))*‖y‖:=by
      apply c3 _ (d8 y)
      exact c2 t.le V
     _=c*‖y‖:=by field_simp
 have h:∀k:ℕ,iteratedFDeriv O k f 0=0:=by
  intro k;induction k with
  | zero =>
   ext
   simp[e]
  | succ k ih=>have q:HasFDerivAt (iteratedFDeriv O k f) 0 0:=g k ih;rw[iteratedFDeriv_succ_eq_comp_left];change (continuousMultilinearCurryLeftEquiv O (λ_:Fin (k+1)=>X) F).symm (fderiv O (iteratedFDeriv O k f) 0)=0;rw[q.fderiv];exact LinearIsometryEquiv.map_zero _
 have i:∀k:ℕ,Differentiable O (iteratedFDeriv O k f):=by
  intro k x;by_cases s:x=0
  . subst s;exact (g k (h k)).differentiableAt
  . have r:iK O ((1:ℕ)+(k:ℕ): ℕ) f x:=(a x s).of_le tL;have j:iK O 1 (iteratedFDeriv O k f) x:=(by simpa[add_comm] using r.iteratedFDeriv_right (m:=(1:ℕ∞ω)) nc);exact j.differentiableAt gz
 exact ⟨contDiff_of_differentiable_iteratedFDeriv (n:=(⊤:ℕ∞)) (λk _=>i k),h⟩
lemma V2 (k:ℕ): ∃C:O,1<=C/\∀ j ≤ k,∀x:X,‖x‖<=1->‖iteratedFDeriv O j o x‖<=C:=by have a:∀j:ℕ,∃C:O,0<=C/\∀x:X,‖x‖<=1->‖iteratedFDeriv O j o x‖<=C:=(by intro j;have b:Continuous (λx:X=>‖iteratedFDeriv O j o x‖):= (Z3.continuous_iteratedFDeriv (m:=j) (tL)).norm;obtain ⟨M,h⟩:=(gj (0:X) 1).exists_bound_of_continuousOn b.continuousOn;refine ⟨max M 0,dm _ _,λx f=>?_⟩;have c:x∈gh (0:X) 1:=(by simpa[ge,gk] using f);have g:=h x c;rw[Real.norm_of_nonneg (d8 _)]at g;exact g.trans (dl _ _));choose C x5 e using a;refine ⟨max 1 ((em (k+1)).sup' ⟨0,ss⟩ C),dl _ _,λj hj x f=>?_⟩;have d:j∈em (k+1):= el.mpr oo;exact (e j x f).trans ((i1 C d).trans (dm _ _))
lemma UN (k:ℕ): ∃C:O,1<=C/\∀ j ≤ k,∀t:O,‖iteratedFDeriv O j V4 t‖<=C:=by choose C x5 b using VW;refine ⟨max 1 ((em (k+1)).sup' ⟨0,ss⟩ C),dl _ _,λj hj t=>?_⟩;have a:j∈em (k+1):= el.mpr oo;exact (b j t).trans ((i1 C a).trans (dm _ _))
lemma Rd (k:ℕ): ∃C:O,1<=C/\∀m:ℕ,∀ j ≤ k,∀x:X,‖x‖<=1->‖iteratedFDeriv O j (Vh m) x‖<=C*((H m:O)/(D m)^2)^j:=by
 obtain ⟨b,G,P⟩:=UN k;obtain ⟨c,p,R⟩:=V2 k;refine ⟨(fR k)*b*c^k,?_,λm j h x Z=>?_⟩
 . have K:(1:O)<=(Nat.factorial k:O):=(by exact_mod_cast Nat.factorial_pos k);have s:(1:O)<=c^k:=cD p;have t:1<=(Nat.factorial k:O)*b:=nl;nlinarith
 . have d:(1:O)<=c*((H m:O)/(D m)^2):=(by have hd:(1:O)<=(H m:O):=(by linarith[ZE m]);have hr:(D m)^2<=1:=(by have t:=Yd m;have h2:=Zd m;nlinarith);have F:1<=(H m:O)/(D m)^2:=(by rw[dL (cw (Zd m))];linarith);nlinarith);let a:=c*((H m:O)/(D m)^2)
   have q:=norm_iteratedFDeriv_comp_le (g:=V4) (f:=Vg m) (n:=j) (N:=∞) U4 (QN m) (tL) x (C:=b) (D:=a) (λi hi=>P i (hi.trans h) _) (λi h3 B=>by
    have u:Vg m=λy=>(H m:O)+(-((H m:O)/(D m)^2))•o y:=(by ext y;unfold Vg;simp[eL];ring);have e:iteratedFDeriv O i (λ_:X=>(H m:O)) x=0:=by
     cases i with
     | zero=>omega
     | succ i'=>exact i7 (gv i' (H m:O)) x
    have v:iteratedFDeriv O i (λy:X=>(H m:O)+(-((H m:O)/(D m)^2))•o y) x=iteratedFDeriv O i (λ_:X=>(H m:O)) x+iteratedFDeriv O i (λy:X=>(-((H m:O)/(D m)^2))•o y) x:=iteratedFDeriv_add_apply (cL gR) (cL (Z3.const_smul _));rw[u,v,e,e8,hY (cL Z3),da,aG,cn,cg J];have t:((H m:O)/(D m)^2)*‖iteratedFDeriv O i o x‖<=a:=(by dsimp[a];have M:=R i (B.trans h) x Z;have l:0<=(H m:O)/(D m)^2:=J;nlinarith);have w:a<=a^i:=le_self_pow₀ d oo;exact t.trans w)
   have z:(Nat.factorial j:O)<=(Nat.factorial k:O):=(by exact_mod_cast Nat.factorial_le h);have A:c^j<=c^k:=cB p h
   calc
    ‖iteratedFDeriv O j (Vh m) x‖
     ≤ (fR j)*b*a^j:=q
    _=(Nat.factorial j:O)*b*c^j*((H m:O)/(D m)^2)^j:=by dsimp[a];rw[cR];ring
    _<=(fR k)*b*c^k*((H m:O)/(D m)^2)^j:=(by have l:0<=((H m:O)/(D m)^2)^j:=J;have r:(fR j)*b*c^j<=(fR k)*b*c^k:=(by have t:(fR j)*b<=(fR k)*b:=c3 z V;exact c8 t A J J);exact c3 r l)
def Kk:X →L[O] ℂ:=bm.comp (ep (0:T))+(ep (1:T)).smulRight gw
lemma M8 (x:X): Kk x=(x 0:ℂ)+(x 1:ℂ)*gw:=by simp[Kk,Complex.real_smul]
lemma Qf (x:X): ‖Kk x‖<=‖x‖:=by rw[M8];have b:‖(x 0:ℂ)+(x 1:ℂ)*gw‖^2<=‖x‖^2:=(by have a:‖(x 0:ℂ)+(x 1:ℂ)*gw‖^2=(x 0)^2+(x 1)^2:=(by rw[iC,iD];simp[sq]);rw[a,<-o,Zy];nlinarith[cv (x 2)]);exact cx b (d8 x)
lemma NG:‖Kk‖<=1:=b8 _ Y (λx=>by simpa using Qf x)
def VY (m:ℕ): X →L[O] ℂ:=((D m)⁻¹:O)•Kk
lemma Pb (m:ℕ){x:X}(a:‖x‖<=D m): ‖VY m x‖<=1:=by
 rw[VY,b9,da,aG,ch (ds.mpr (Zd m))];have b:=Qf x
 calc
  (D m)⁻¹*‖Kk x‖<=(D m)⁻¹*‖x‖ :=
   c2 b (dt.mpr (Zd m).le)
  _<=(D m)⁻¹*D m:=c2 a (dt.mpr (Zd m).le)
  _=1:=dw (Zd m).ne'
lemma NU (m:ℕ): ‖VY m‖<=(D m)⁻¹:=by rw[VY,da,aG,ch (ds.mpr (Zd m))];have h1:=NG;have a:=dt.mpr (Zd m).le;nlinarith
lemma S6 {F:Type*} [NormedAddCommGroup F] [NormedSpace O F] (a:X →L[O] F)(j:ℕ)(hj:2<=j)(x:X): iteratedFDeriv O j a x=0:=by obtain ⟨k,rfl⟩:∃k,j=k+2:=⟨j-2,oo⟩;rw[iteratedFDeriv_succ_eq_comp_right];have b:fderiv O a=λ_=>a:=(funext λy=>a.fderiv);rw[b];have c:iteratedFDeriv O (k+1) (λ_:X=>a) x=0:=i7 (gv k a) x;change (continuousMultilinearCurryRightEquiv' O (k+1) X F).symm (iteratedFDeriv O (k+1) (λ_:X=>a) x)=0;rw[c];exact LinearIsometryEquiv.map_zero _
lemma QI (l:ℕ)(j:ℕ)(a:1<=j): (l:O)^j+(j:O)*(l:O)^(j-1)<=((l:O)+1)^j:=by
 obtain ⟨m,rfl⟩:∃m,j=m+1:=⟨j-1,oo⟩;clear a;simp only[iv];induction m with
 | zero=>simp
 | succ m ih=>have f:(0:O)<=(l:O):= eM l;have d:(0:O)<=(l:O)^m:=cE f m;have b:((l:O)^(m+1)+((m+1:ℕ): O)*(l:O)^m)*((l:O)+1)<=((l:O)+1)^(m+1)*((l:O)+1):= c3 ih V;rw[<-cK]at b;have c:(l:O)^(m+1+1)+((m+1+1:ℕ): O)*(l:O)^(m+1)<=((l:O)^(m+1)+((m+1:ℕ): O)*(l:O)^m)*((l:O)+1):=(by have e:((l:O)^(m+1)+((m+1:ℕ): O)*(l:O)^m)*((l:O)+1)-((l:O)^(m+1+1)+((m+1+1:ℕ): O)*(l:O)^(m+1))=((m+1:ℕ): O)*(l:O)^m:=(by push_cast;ring);have g:0<=((m+1:ℕ): O)*(l:O)^m:=J;linarith);exact c.trans b
lemma Rc (a:X →L[O] ℂ){x:X}{R:O}(c:‖a x‖<=1)(d:‖a‖<=R)(b:0<=R): ∀(l j:ℕ),‖iteratedFDeriv O j (λy=>(a y)^l) x‖<=(l:O)^j*R^j:=by
 intro l;induction l with
 | zero =>
  intro j;cases j with
  | zero=>simp[hV]
  | succ j=>have w:iteratedFDeriv O (j+1) (λ_:X=>(1:ℂ)) x=0:=i7 (gv j (1:ℂ)) x;simp[w]
 | succ l ih =>
  intro j;cases j with
  | zero=>simp only[hV,cM,ea,iF];exact cC (d8 _) c
  | succ j =>
   have u:(λy=>(a y)^(l+1))=λy=>a y*(a y)^l:=(by ext y;rw[cJ]);rw[u];have e:=norm_iteratedFDeriv_mul_le (f:=λy=>a y) (g:=λy=>(a y)^l) (N:=∞) a.contDiff (a.contDiff.pow l) x (n:=j+1) (tL);have v:∑i∈em (j+2),((j+1).choose i:O)*‖iteratedFDeriv O i a x‖*‖iteratedFDeriv O (j+1-i) (λy=>(a y)^l) x‖=((j+1).choose 0:O)*‖iteratedFDeriv O 0 a x‖*‖iteratedFDeriv O (j+1) (λy=>(a y)^l) x‖+((j+1).choose 1:O)*‖iteratedFDeriv O 1 a x‖*‖iteratedFDeriv O j (λy=>(a y)^l) x‖:=by
    rw[i0,i0];have k:∑i∈em j,((j+1).choose (i+1+1): O)*‖iteratedFDeriv O (i+1+1) a x‖*‖iteratedFDeriv O (j+1-(i+1+1)) (λy=>(a y)^l) x‖=0:=by
     apply ez
     intro i _;rw[S6 a (i+1+1) oo x,db];ring
    rw[k,e8];have m:j+1-0=j+1:=rfl;have p:j+1-(0+1)=j:=oo;have z:(0:ℕ)+1=1:=rfl;rw[m,p,z];ring
   rw[v]at e;have w:‖iteratedFDeriv O 0 a x‖<=1:=(by rw[hV];exact c);have F:‖iteratedFDeriv O 1 a x‖<=R:=(by rw[iE,a.fderiv];exact d);have A:((j+1).choose 0:O)*‖iteratedFDeriv O 0 a x‖*‖iteratedFDeriv O (j+1) (λy=>(a y)^l) x‖<=(l:O)^(j+1)*R^(j+1):=by
    simp only[Nat.choose_zero_right,eP,e9]
    calc
     ‖iteratedFDeriv O 0 a x‖*‖iteratedFDeriv O (j+1) (λy=>(a y)^l) x‖
      ≤ 1*((l:O)^(j+1)*R^(j+1)):= c8 w (ih (j+1)) (d8 _) Y
     _=(l:O)^(j+1)*R^(j+1):= e9 _
   have B:((j+1).choose 1:O)*‖iteratedFDeriv O 1 a x‖*‖iteratedFDeriv O j (λy=>(a y)^l) x‖<=((j+1:ℕ): O)*(l:O)^j*R^(j+1):=by
    rw[Nat.choose_one_right];have q:‖iteratedFDeriv O 1 a x‖*‖iteratedFDeriv O j (λy=>(a y)^l) x‖<=R*((l:O)^j*R^j):= c8 F (ih j) (d8 _) b
    calc
     ((j+1:ℕ): O)*‖iteratedFDeriv O 1 a x‖ *
      ‖iteratedFDeriv O j (λy=>(a y)^l) x‖
      = ((j+1:ℕ): O)*(‖iteratedFDeriv O 1 a x‖*‖iteratedFDeriv O j (λy=>(a y)^l) x‖):=by ring
     _<=((j+1:ℕ): O)*(R*((l:O)^j*R^j)):= c2 q (eM _)
     _=((j+1:ℕ): O)*(l:O)^j*R^(j+1):=by rw[cJ];ring
   have r:(l:O)^(j+1)*R^(j+1)+((j+1:ℕ): O)*(l:O)^j*R^(j+1)<=((l+1:ℕ): O)^(j+1)*R^(j+1):=(by have h:=QI l (j+1) oo;simp only[iv]at h;have s:0<=R^(j+1):= cE b _;rw[<-ec];have t:((l+1:ℕ): O)=(l:O)+1:=(by push_cast;ring);rw[t];exact c3 h s);exact e.trans ((cc A B).trans r)
lemma UY (m j:ℕ){x:X}(a:‖x‖<=D m): ‖iteratedFDeriv O j (λy=>((VY m y)^(H m)).re) x‖<=((H m:O)/D m)^j:=by
 have b:(λy=>((VY m y)^(H m)).re)=bn ∘ (λy=>(VY m y)^(H m)):= rfl;rw[b];have c:iK O j (λy=>(VY m y)^(H m)) x:=(cL ((VY m).contDiff.pow (H m)));have e:=ContinuousLinearMap.norm_compContinuousMultilinearMap_le bn (iteratedFDeriv O j (λy=>(VY m y)^(H m)) x);rw[<-bn.iteratedFDeriv_comp_left c hJ]at e;have d:‖bn‖<=1 :=
  b8 _ Y (λz=>by
   simpa[aG] using bi z)
 have f:=Rc (VY m) (Pb m a) (NU m) (dt.mpr (Zd m).le) (H m) j
 calc
  ‖iteratedFDeriv O j (bn ∘ λy=>(VY m y)^H m) x‖
   ≤ ‖bn‖*‖iteratedFDeriv O j (λy=>(VY m y)^H m) x‖:=e
  _<=1*((H m:O)^j*(D m)⁻¹^j):= c8 d f (d8 _) Y
  _=((H m:O)/D m)^j:=by rw[e9,dE,cR]
lemma QU (p:ℕ)(j:ℕ){t:O}(a:0<t): iteratedDeriv j (λs:O=>s^(-(p:ℤ))) t=(-1:O)^j*(∏r∈em j,((p+r:ℕ): O))*t^(-((p+j:ℕ): ℤ)):=by
 induction j generalizing t with
 | zero=>simp
 | succ j ih=>rw[iteratedDeriv_succ];have d:iteratedDeriv j (λs:O=>s^(-(p:ℤ))) =ᶠ[nh t] λs:O=>(-1:O)^j*(∏r∈em j,((p+r:ℕ): O))*s^(-((p+j:ℕ): ℤ)):=(by filter_upwards[mN g8 a] with s f;exact ih f);rw[d.deriv_eq];have e:=d2 (-((p+j:ℕ): ℤ)) t (gx a.ne');have b:=e.const_mul ((-1:O)^j*∏r∈em j,((p+r:ℕ): O));rw[b.deriv,Finset.prod_range_succ,cK];have c:(-((p+j:ℕ): ℤ)-1)=-((p+(j+1): ℕ): ℤ):= oo;rw[c];push_cast;ring
lemma Vz (p j:ℕ){t:O}(a:0<t): ‖iteratedFDerivWithin O j (λs:O=>s^(-(p:ℤ))) (Set.Ioi 0) t‖<=((p+j:ℕ): O)^j*t^(-((p+j:ℕ): ℤ)):=by
 rw[aj j g8 a,norm_iteratedFDeriv_eq_norm_iteratedDeriv,QU p j a,aG,cl,cl,cp,cn,abs_one,cX,e9];have c:0<=∏r∈em j,((p+r:ℕ): O):= (Finset.prod_nonneg λr _=>eM _);have b:0<t^(-((p+j:ℕ): ℤ)):= zpow_pos a _;rw[cg c,ch b];have d:∏r∈em j,((p+r:ℕ): O)<=((p+j:ℕ): O)^j:=by
  calc
   ∏r∈em j,((p+r:ℕ): O)
    ≤ ∏_r∈em j,((p+j:ℕ): O):=by
     apply eC (λr _=>eM _)
     intro r f;have e:r<j:=el.mp f;exact_mod_cast (oo:p+r<=p+j)
   _=((p+j:ℕ): O)^j:=ss
 exact c3 d b.le
lemma Qq (m:ℕ){t:O}(a:1-((H m:O))⁻¹<=t): (1/2:O)<=t^(ZN m):=by have h:(2:O)<=(H m:O):= dd Y (ZE m);have c:((H m:O))⁻¹<=1/2:=(by rw[one_div];exact dr Y h);have b:0<=1-((H m:O))⁻¹:=V;have e:1+(ZN m:O)*(-((H m:O))⁻¹)<=(1+(-((H m:O))⁻¹))^(ZN m):= one_add_mul_le_pow (V:(-2:O)<=-((H m:O))⁻¹) (ZN m);have f:(ZN m:O)*((H m:O))⁻¹=1/2:=(by have d:(H m:O)=2*(ZN m:O):=(by exact_mod_cast YO m);have g:(0:O)<(ZN m:O):=(by have :0<ZN m:=(by unfold ZN;exact J);exact_mod_cast this);rw[d];field_simp);have i:(1/2:O)<=(1-((H m:O))⁻¹)^(ZN m):=(by have h2:1+(ZN m:O)*(-((H m:O))⁻¹)=1/2:=V;have h3:(1+(-((H m:O))⁻¹))^(ZN m)=(1-((H m:O))⁻¹)^(ZN m):= rr;linarith);exact i.trans (cz b a _)
def Yp (m:ℕ)(x:X): O:=o x/(D m)^2
lemma S9 (p:ℕ){t:O}(a:t≠0): C9 (λs:O=>s^(-(p:ℤ))) t:=by have b:(λs:O=>s^(-(p:ℤ)))=λs:O=>(s^p)⁻¹:=(by ext s;rw[d1,d0]);rw[b];exact (gQ.pow p).inv (ii p a)
lemma Sb (k:ℕ): ∃C:O,1<=C/\∀m:ℕ,∀ j ≤ k,∀x:X,(D m)^2*(1-((H m:O))⁻¹)<=o x->o x<=(D m)^2->‖iteratedFDeriv O j (λy=>(Yp m y)^(-(ZN m:ℤ))) x‖<=C*((H m:O)/(D m)^2)^j:=by
 obtain ⟨z,A,hS⟩:=V2 k;let R:O:=(Nat.factorial k:O)*(2*(2*(1+(k:O)))^k)*z^k;have l:1<=R:=(by have P:(1:O)<=(Nat.factorial k:O):=(by exact_mod_cast Nat.factorial_pos k);have h2:(1:O)<=2*(2*(1+(k:O)))^k:=(by have hp:(1:O)<=(2*(1+(k:O)))^k:=cD (by linarith[eM (α:=O) k]);linarith);have h3:(1:O)<=z^k:=cD A;have hk:1<=(Nat.factorial k:O)*(2*(2*(1+(k:O)))^k):= nl;dsimp[R];nlinarith);refine ⟨R,l,λm j h x hv h4=>?_⟩;have b:0<(D m)^2:=cw (Zd m);have B:1-((H m:O))⁻¹<=Yp m x:=(by unfold Yp;rw[dJ b];linarith);have u:(2:O)<=(H m:O):= dd Y (ZE m);have e:(1/2:O)<=Yp m x:=(by have hi:((H m:O))⁻¹<=1/2:=(by rw[one_div];exact dr Y u);linarith);have a:0<Yp m x:=V;have d:‖x‖<=1:=(by have hb:D m<=1:=(Yd m).trans Y;have Z:‖x‖^2<=1^2:=(by rw[<-o];have:=Zd m;nlinarith);exact cx Z Y);let s:Set X:={y:X | 0<Yp m y};have c:iO s:=gX gq (Z3.div_const _).continuous;have F:x∈s:=a;have hc:Set.MapsTo (Yp m) s (Set.Ioi 0):= (λy hy=>hy);have G:C8 (λt:O=>t^(-(ZN m:ℤ))) (Set.Ioi 0):= (λt ht=>(S9 (ZN m) ht.ne').contDiffWithinAt);have K:C8 (Yp m) s:=(Z3.div_const _).contDiffOn;let Cg:O:=2*(2*(1+(k:O)))^k*(H m:O)^j;have hd:∀ i ≤ j,‖iteratedFDerivWithin O i (λt:O=>t^(-(ZN m:ℤ))) (Set.Ioi 0) (Yp m x)‖<=Cg:=by
  intro i g;have P:=Vz (ZN m) i a;have p:(Yp m x)^(-((ZN m+i:ℕ): ℤ))<=2*(2:O)^i:=(by have v:(Yp m x)^(-((ZN m+i:ℕ): ℤ))=((Yp m x)^(ZN m))⁻¹*((Yp m x)⁻¹)^i:=(by rw[Nat.cast_add,neg_add,cZ a.ne',d1,d1,d0,d0,dz]);rw[v];have he:((Yp m x)^(ZN m))⁻¹<=2:=(by rw[dq (cI a _) p2];simpa[one_div] using Qq m B);have hf:(Yp m x)⁻¹<=2:=(by rw[dq a p2];simpa[one_div] using e);exact c8 he (cz (dt.mpr a.le) hf i) J Y);have f:(1:O)<=(H m:O):= V;have w:((ZN m+i:ℕ): O)^i<=(1+(k:O))^k*(H m:O)^j:=by
   have h4:((ZN m+i:ℕ): O)<=(1+(k:O))*(H m:O):=(by have hj:(ZN m:O)<=(H m:O):=(by have :ZN m<=H m:=(by rw[YO];omega);exact_mod_cast this);have hl:(i:O)<=(k:O):=(by exact_mod_cast (g.trans h));push_cast;nlinarith)
   calc
    ((ZN m+i:ℕ): O)^i
     ≤ ((1+(k:O))*(H m:O))^i:=cz (eM _) h4 i
    _=(1+(k:O))^i*(H m:O)^i:=cR _ _ _
    _<=(1+(k:O))^k*(H m:O)^j:=c8 (cB (V:(1:O)<=1+(k:O)) (g.trans h)) (cB f g) J J
  have hm:(2:O)^i<=(2:O)^k:=cB Y (g.trans h)
  calc
   ‖iteratedFDerivWithin O i (λt:O=>t^(-(ZN m:ℤ))) (Set.Ioi 0) (Yp m x)‖
    ≤ ((ZN m+i:ℕ): O)^i*(Yp m x)^(-((ZN m+i:ℕ): ℤ)):= P
   _<=((1+(k:O))^k*(H m:O)^j)*(2*(2:O)^i):= c8 w p J J
   _<=((1+(k:O))^k*(H m:O)^j)*(2*(2:O)^k):=by have hn:0<=(1+(k:O))^k*(H m:O)^j:=J;nlinarith
   _=Cg:=by dsimp[Cg];rw[cR];ring
 let M:O:=z/(D m)^2;have q:1<=M:=(by dsimp[M];rw[dL b];have hb:=Yd m;have hq:=Zd m;nlinarith);have hg:∀i,1<=i->i<=j->‖iteratedFDerivWithin O i (Yp m) s x‖<=M^i:=(by intro i hu g;rw[aj i c F];have h5:Yp m=λy=>((D m)^2)⁻¹•o y:=(by ext y;unfold Yp;simp[div_eq_inv_mul,eL]);rw[h5,hY (cL Z3),da,aG,ch (ds.mpr b)];have hh:=hS i (g.trans h) x d;have P:((D m)^2)⁻¹*‖iteratedFDeriv O i o x‖<=M:=(by dsimp[M];rw[div_eq_inv_mul];exact c2 hh (dt.mpr b.le));exact P.trans (le_self_pow₀ q oo));have r:=norm_iteratedFDerivWithin_comp_le G K (n:=j) (tL) g8.uniqueDiffOn c.uniqueDiffOn hc F hd hg;rw[aj j c F]at r;have h6:(Nat.factorial j:O)<=(Nat.factorial k:O):=(by exact_mod_cast Nat.factorial_le h);have h7:z^j<=z^k:=cB A h
 calc
  ‖iteratedFDeriv O j (λy=>(Yp m y)^(-(ZN m:ℤ))) x‖
   ≤ (fR j)*Cg*M^j:=r
  _=((Nat.factorial j:O)*(2*(2*(1+(k:O)))^k)*z^j)*((H m:O)/(D m)^2)^j:=by dsimp[Cg,M];rw[cT,cT];ring
  _<=R*((H m:O)/(D m)^2)^j:=(by dsimp[R];have P:(fR j)*(2*(2*(1+(k:O)))^k)*z^j<=(fR k)*(2*(2*(1+(k:O)))^k)*z^k:=(by have ha:(fR j)*(2*(2*(1+(k:O)))^k)<=(fR k)*(2*(2*(1+(k:O)))^k):= c3 h6 J;exact c8 ha h7 J J);exact c3 P J)
lemma Qo (m:ℕ){x:X}(hx:0<o x): Zk m x=YW m*(Vh m x*(((VY m x)^(H m)).re*(Yp m x)^(-(ZN m:ℤ)))):=by
 have b:0<D m:=Zd m;have c:D m≠0:=b.ne';have e:((VY m x)^(H m)).re=(D m)⁻¹^(H m)*Zp (H m) x:=(by unfold VY Zp;rw[b9,smul_pow,Complex.real_smul,iB,iX,Complex.ofReal_im,e6,dV,M8]);have d:(Yp m x)^(-(ZN m:ℤ))=(D m)^(H m)*((o x)^(ZN m))⁻¹:=(by unfold Yp;rw[d1,d0,cT,inv_div,dE,<-cQ,<-YO m]);rw[e,d];have a:(D m)⁻¹^(H m)*(D m)^(H m)=1:=(by rw[<-cR,dw c,cX]);unfold Zk Zj;rw[dE]
 calc
  YW m*Vh m x*(Zp (H m) x*((o x)^ZN m)⁻¹)
   = YW m*(Vh m x*(1*Zp (H m) x*((o x)^ZN m)⁻¹)):=by ring
  _=YW m*(Vh m x*(((D m)⁻¹^H m*(D m)^H m)*Zp (H m) x*((o x)^ZN m)⁻¹)):=by rw[a]
  _=YW m*(Vh m x*((D m)⁻¹^H m*Zp (H m) x*((D m)^H m*((o x)^ZN m)⁻¹))):= rr
lemma Rb (k:ℕ): ∃C:O,1<=C/\∀m:ℕ,∀x:X,‖iteratedFDeriv O k (Zk m) x‖<=C*YW m*((H m:O)/(D m)^2)^k:=by
 obtain ⟨G,hx,hB⟩:=Rd k;obtain ⟨f,hz,hI⟩:=Sb k;let b:O:=(2:O)^(2*k)*G*f;have K:1<=b:=(by have h1:(1:O)<=(2:O)^(2*k):= cD Y;have h2:1<=(2:O)^(2*k)*G:=nl;dsimp[b];nlinarith);refine ⟨b,K,λm x=>?_⟩;by_cases h3:o x<(D m)^2*(1-((H m:O))⁻¹)
 . have q:iO {y:X | o y<(D m)^2*(1-((H m:O))⁻¹)}:=gX cS gq;have A:Zk m =ᶠ[nh x] λ_=>(0:O):=(by filter_upwards[mN q h3] with y hy;simp[Zk,V1 m hy.le]);rw[(A.iteratedFDeriv O k).eq_of_nhds];have h0:iteratedFDeriv O k (λ_:X=>(0:O)) x=0:=by
    cases k with
    | zero=>ext;simp
    | succ k'=>exact i7 (gv k' (0:O)) x
   rw[h0,db];have he:=(Yz m).le;have hj:0<=((H m:O)/(D m)^2)^k:=J;exact J
 . by_cases h4:(D m)^2<o x
   . have q:iO {y:X | (D m)^2<o y}:=gX gq cS;have A:Zk m =ᶠ[nh x] λ_=>(0:O):=(by filter_upwards[mN q h4] with y hy;simp[Zk,UB m hy.le]);rw[(A.iteratedFDeriv O k).eq_of_nhds];have h0:iteratedFDeriv O k (λ_:X=>(0:O)) x=0:=by
      cases k with
      | zero=>ext;simp
      | succ k'=>exact i7 (gv k' (0:O)) x
     rw[h0,db];have he:=(Yz m).le;exact J
   . push_neg at h3 h4
     have h5:0<o x:=dh (by
      have g2:=ST m;have hn:0<(D m)^2*(1/2:O):=by have:=cw (Zd m);linarith
      linarith) h3
     have d:‖x‖<=D m:=(by have hp:‖x‖^2<=(D m)^2:=(by simpa[o] using h4);exact cx hp (Zd m).le);have M:‖x‖<=1:=d.trans ((Yd m).trans Y);let s:Set X:={y:X | 0<o y};have a:iO s:=gX gq cS;have h:x∈s:=h5;let F:Q:=Vh m;let l:Q:=(λy=>((VY m y)^(H m)).re);let p:Q:=(λy=>(Yp m y)^(-(ZN m:ℤ)));have A:Zk m =ᶠ[nh x] λy=>YW m•(F y*(l y*p y)):=(by filter_upwards[mN a h] with y hy;simpa[F,l,p,eL] using Qo m hy);rw[(A.iteratedFDeriv O k).eq_of_nhds];have t:C8 F s:=(S0 m).contDiffOn;have u:C8 l s:=(bn.contDiff.comp ((VY m).contDiff.pow (H m))).contDiffOn;have v:C8 p s:=(λy hy=>(by have h6:0<Yp m y:=dN hy (cw (Zd m));exact ((S9 (ZN m) h6.ne').comp y (Z3.div_const _).contDiffAt).contDiffWithinAt));have c:C8 (λy=>l y*p y) s:=u.mul v;have w:C8 (λy=>F y*(l y*p y)) s:=t.mul c;rw[hY ((w.contDiffAt (mN a h)).of_le tL),da,aG,ch (Yz m)];let R:O:=(H m:O)/(D m)^2;have z:0<(H m:O):=(by exact_mod_cast PJ m);have e:0<D m:=Zd m;have hk:0<R:=(by dsimp[R];exact J);have g:(H m:O)/D m<=R:=(by dsimp[R];have q0:D m<=1:=(Yd m).trans Y;have P:(D m)^2<=D m:=nl;exact dC (eM _) (cw e) P);have hq:∀ j ≤ k,‖iteratedFDerivWithin O j (λy=>l y*p y) s x‖<=(2:O)^j*f*R^j:=by
      intro j q5;have hf:=hX u v a.uniqueDiffOn h (n:=j) (tL);refine hf.trans ?_
      calc
       ∑i∈em (j+1),(cH j i) *
        ‖iteratedFDerivWithin O i l s x‖*‖iteratedFDerivWithin O (j-i) p s x‖
        ≤ ∑i∈em (j+1),(cH j i)*(R^i)*(f*R^(j-i)):=by
         apply eu
         intro i hi;have hg:i<=j:=bN.mp (el.mp hi);rw[aj i a h,aj (j-i) a h];have hr:‖iteratedFDeriv O i l x‖<=R^i:=(UY m i d).trans (cz (dM z.le e.le) g i);have hs:‖iteratedFDeriv O (j-i) p x‖<=f*R^(j-i):= hI m (j-i) oo x h3 h4;have h7:(0:O)<=(j.choose i:O):= eM _;have ht:=c8 hr hs (d8 _) J
         calc
          (cH j i)*‖iteratedFDeriv O i l x‖*‖iteratedFDeriv O (j-i) p x‖
           = (cH j i)*(‖iteratedFDeriv O i l x‖*‖iteratedFDeriv O (j-i) p x‖):=by ring
          _<=(cH j i)*(R^i*(f*R^(j-i))):= c2 ht h7
          _=(cH j i)*R^i*(f*R^(j-i)):= rr
       _=(∑i∈em (j+1),(cH j i))*(f*R^j):=by
        rw[eH];apply sC;intro i hi;have hg:i<=j:=bN.mp (el.mp hi);have B:R^i*R^(j-i)=R^j:=by rw[<-cP,Nat.add_sub_of_le hg]
        calc
         (cH j i)*R^i*(f*R^(j-i))
          = (cH j i)*(f*(R^i*R^(j-i))):=by ring
         _=(j.choose i:O)*(f*R^j):=by rw[B]
       _=(2:O)^j*f*R^j:=(by have r:∑i∈em (j+1),(j.choose i:O)=(2:O)^j:=(by exact_mod_cast Nat.sum_range_choose j);rw[r];ring)
     rw[<-aj k a h];have ha:=hX t c a.uniqueDiffOn h (n:=k) (tL);have Z:‖iteratedFDerivWithin O k (λy=>F y*(l y*p y)) s x‖<=b*R^k:=by
      refine ha.trans ?_
      calc
       ∑i∈em (k+1),(cH k i) *
        ‖iteratedFDerivWithin O i F s x‖*‖iteratedFDerivWithin O (k-i) (λy=>l y*p y) s x‖
        ≤ ∑i∈em (k+1),(cH k i)*(G*R^i)*((2:O)^k*f*R^(k-i)):=by
         apply eu
         intro i hi;have hb:i<=k:=bN.mp (el.mp hi);rw[aj i a h];have hu:‖iteratedFDeriv O i F x‖<=G*R^i:=hB m i hb x M;have hh:‖iteratedFDerivWithin O (k-i) (λy=>l y*p y) s x‖<=(2:O)^k*f*R^(k-i):=(by have hv:=hq (k-i) oo;have hw:(2:O)^(k-i)<=(2:O)^k:=cB Y oo;have h5:0<=f*R^(k-i):= J;nlinarith);have h7:(0:O)<=(k.choose i:O):= eM _;have hm:=c8 hu hh (d8 _) J
         calc
          (cH k i)*‖iteratedFDeriv O i F x‖ *
           ‖iteratedFDerivWithin O (k-i) (λy=>l y*p y) s x‖
           = (cH k i)*(‖iteratedFDeriv O i F x‖*‖iteratedFDerivWithin O (k-i) (λy=>l y*p y) s x‖):=by ring
          _<=(cH k i)*((G*R^i)*((2:O)^k*f*R^(k-i))):= c2 hm h7
          _=(cH k i)*(G*R^i)*((2:O)^k*f*R^(k-i)):= rr
       _=(∑i∈em (k+1),(cH k i))*(G*(2:O)^k*f*R^k):=by
        rw[eH];apply sC;intro i hi;have hb:i<=k:=bN.mp (el.mp hi);have B:R^i*R^(k-i)=R^k:=by rw[<-cP,Nat.add_sub_of_le hb]
        calc
         (cH k i)*(G*R^i)*((2:O)^k*f*R^(k-i))
          = (cH k i)*(G*(2:O)^k*f*(R^i*R^(k-i))):=by ring
         _=(k.choose i:O)*(G*(2:O)^k*f*R^k):=by rw[B]
       _=b*R^k:=(by have r:∑i∈em (k+1),(k.choose i:O)=(2:O)^k:=(by exact_mod_cast Nat.sum_range_choose k);rw[r];dsimp[b];rw[(oo:2*k=k+k),cP];ring)
     calc
      YW m*‖iteratedFDerivWithin O k (λy=>F y*(l y*p y)) s x‖
       ≤ YW m*(b*R^k):= c2 Z (Yz m).le
      _=b*YW m*R^k:=rr
lemma P9 (n:ℕ): n^2<=2^(n+2):=by
 induction n with
 | zero=>norm_num
 | succ n ih =>
  have a:2^(n+1+2)=2*2^(n+2):=by rw[(oo:n+1+2=(n+2)+1),cJ]
  rw[a];rcases n with _ | _ | _ | n
  . norm_num
  . norm_num
  . norm_num
  . have b:2*(n+3)+1<=(n+3)^2:=nl;nlinarith
lemma Qg (k a:ℕ): ∃M:O,0<=M/\∀m:ℕ,YW m*((H m:O)/(D m)^2)^k/(D m)^a<=M:=by
 let A:ℕ:=5*k+2*a;have c:∀m:ℕ,YW m*((H m:O)/(D m)^2)^k/(D m)^a=(2:O)^(((A*(m0 m)^2:ℕ): ℤ)-((2^((m0 m)^2-2): ℕ): ℤ)):=(by intro m;unfold YW H D;have g:(2:O)≠0:=Y;have b:((2^(m0 m)^2:ℕ): O)=(2:O)^(((m0 m)^2:ℕ): ℤ):=(by rw[d0];norm_cast);rw[b,dE,dE,cR,dz,<-d0 ((2:O)^_) k,<-ig,<-d0 ((2:O)^_) 2,<-ig,<-d0 ((2:O)^_) k,<-ig,<-d1,<-d0 ((2:O)^_) a,<-ig,<-d1];rw[<-cZ g,<-cZ g,<-cZ g];congr 1;dsimp[A];push_cast;ring);let i:ℕ:=2*A+10;have d:∀m:ℕ,i<=m->YW m*((H m:O)/(D m)^2)^k/(D m)^a<=1:=(by intro m r;rw[c m];apply zpow_le_one_of_nonpos₀ r2;have l:2*A+10<=(m0 m)^2:=(by unfold m0 at *;have s:m<=(m+5)^2:=nl;omega);have n:((m0 m)^2-4)^2<=2^((m0 m)^2-2):=(by have h:=P9 ((m0 m)^2-4);have p:(m0 m)^2-4+2=(m0 m)^2-2:=oo;rwa[p]at h);have q:A*(m0 m)^2<=((m0 m)^2-4)^2:=(by have hs:=Rq m;have s:2*((m0 m)^2-4)>=(m0 m)^2:=oo;have g:(m0 m)^2-4>=2*A:=oo;nlinarith);have j:A*(m0 m)^2<=2^((m0 m)^2-2):= q.trans n;omega);let f:ℕ->O:=(λm=>YW m*((H m:O)/(D m)^2)^k/(D m)^a);let B:O:=max 1 ((em (i+1)).sup' ⟨0,ss⟩ f);refine ⟨B,J,λm=>?_⟩;by_cases r:i<=m
 . exact (d m r).trans (dl _ _)
 . have e:m∈em (i+1):= el.mpr oo;exact (i1 f e).trans (dm _ _)
lemma Qd (k a:ℕ): ∃C:O,0<=C/\∀x:X,x≠0->‖iteratedFDeriv O k YF x‖<=C*‖x‖^a:=by
 obtain ⟨h,p,l⟩:=Rb k;obtain ⟨M,FO,n⟩:=Qg k a;refine ⟨h*M*(2:O)^a,J,λx t=>?_⟩;rcases Vt t with ⟨m,u⟩ | v
 . rw[(u.iteratedFDeriv O k).eq_of_nhds];by_cases c:o x<(D m)^2/2
   . have g:iO {y:X | o y<(D m)^2/2}:=gX cS gq;have i:Zk m =ᶠ[nh x] λ_=>(0:O):=(by filter_upwards[mN g c] with y w;exact Za m (gx w.le));rw[(i.iteratedFDeriv O k).eq_of_nhds];have b:iteratedFDeriv O k (λ_:X=>(0:O)) x=0:=by
      cases k with
      | zero=>ext;simp
      | succ k'=>exact i7 (gv k' (0:O)) x
     rw[b,db];exact J
   . push_neg at c;have e:D m<=2*‖x‖:=(by have j:(D m)^2<=(2*‖x‖)^2:=(by rw[o]at c;nlinarith[cv ‖x‖]);exact cx j J);have d:(D m)^a<=(2:O)^a*‖x‖^a:=by
      calc
       (D m)^a<=(2*‖x‖)^a:=cz (Zd m).le e a
       _=(2:O)^a*‖x‖^a:=cR _ _ _
     have f:0<(D m)^a:=cI (Zd m) a;have q:=l m x;have r:=n m;have s:YW m*((H m:O)/(D m)^2)^k<=M*(D m)^a:=(dI f).mp r
     calc
      ‖iteratedFDeriv O k (Zk m) x‖
       ≤ h*YW m*((H m:O)/(D m)^2)^k:=q
      _=h*(YW m*((H m:O)/(D m)^2)^k):= rr
      _<=h*(M*(D m)^a):= c2 s V
      _<=h*(M*((2:O)^a*‖x‖^a)):=by
       apply c2 _ V
       exact c2 d FO
      _=h*M*(2:O)^a*‖x‖^a:=rr
 . rw[(v.iteratedFDeriv O k).eq_of_nhds];have b:iteratedFDeriv O k (λ_:X=>(0:O)) x=0:=by
    cases k with
    | zero=>ext;simp
    | succ k'=>exact i7 (gv k' (0:O)) x
   rw[b,db];exact J
lemma Pl:C7 YF/\∀k:ℕ,iteratedFDeriv O k YF 0=0:=Vl (λ_ a=>S4 a) QH Qd
lemma YP:C7 YF:=Pl.1
lemma Sy (k:ℕ): ∃C:O,1<=C/\∀ j ≤ k,∀x:X,x≠0->‖x‖<=1->‖iteratedFDeriv O j (λy=>(o y)⁻¹) x‖<=C*‖x‖^(-((2+2*j:ℕ): ℤ)):=by
 obtain ⟨f,d,hS⟩:=V2 k;let u:O:=(Nat.factorial k:O)*((1+k:ℕ): O)^k*f^k;have h:1<=u:=(by have F:(1:O)<=(Nat.factorial k:O):=(by exact_mod_cast Nat.factorial_pos k);have h2:(1:O)<=((1+k:ℕ): O)^k:=cD (by norm_cast;omega);have h3:(1:O)<=f^k:=cD d;have R:1<=(Nat.factorial k:O)*((1+k:ℕ): O)^k:=nl;dsimp[u];nlinarith);refine ⟨u,h,λj g x hx B=>?_⟩;have c:0<‖x‖:=nP hx;have b:0<o x:=(by rw[o];exact cw c);let s:Set X:={y:X | 0<o y};have a:iO s:=gX gq cS;have l:x∈s:=b;have G:Set.MapsTo o s (Set.Ioi 0):= (λy hy=>hy);have m:C8 (λt:O=>t^(-(1:ℤ))) (Set.Ioi 0):= (λt ht=>(S9 1 ht.ne').contDiffWithinAt);have v:(λy:X=>(o y)⁻¹)=(λt:O=>t^(-(1:ℤ))) ∘ o:=(by ext y;simp[ix]);rw[v,<-aj j a l];let K:O:=((1+k:ℕ): O)^k*‖x‖^(-((2+2*j:ℕ): ℤ));have M:∀ i ≤ j,‖iteratedFDerivWithin O i (λt:O=>t^(-(1:ℤ))) (Set.Ioi 0) (o x)‖<=K:=by
  intro i r;have F:=Vz 1 i b;have e:((1+i:ℕ): O)^i<=((1+k:ℕ): O)^k:=by
   have p:((1+i:ℕ): O)<=((1+k:ℕ): O):=by exact_mod_cast (oo:1+i<=1+k)
   calc
    ((1+i:ℕ): O)^i<=((1+k:ℕ): O)^i :=
     cz (eM _) p i
    _<=((1+k:ℕ): O)^k:=cB (by norm_cast;omega) (r.trans g)
  have w:(o x)^(-((1+i:ℕ): ℤ))<=‖x‖^(-((2+2*j:ℕ): ℤ)):=by
   rw[o,<-d0 ‖x‖ 2,<-ig];refine zpow_le_zpow_right_of_le_one₀ c B ?_
   omega
  exact F.trans (c8 e w J J)
 have P:∀i,1<=i->i<=j->‖iteratedFDerivWithin O i o s x‖<=f^i:=(by intro i h4 r;rw[aj i a l];exact (hS i (r.trans g) x B).trans (le_self_pow₀ d oo));have q:=norm_iteratedFDerivWithin_comp_le m Z3.contDiffOn (n:=j) (tL) g8.uniqueDiffOn a.uniqueDiffOn G l M P;have z:(Nat.factorial j:O)<=(Nat.factorial k:O):=(by exact_mod_cast Nat.factorial_le g);have A:f^j<=f^k:=cB d g
 calc
  ‖iteratedFDerivWithin O j ((λt:O=>t^(-(1:ℤ))) ∘ o) s x‖
   ≤ (fR j)*K*f^j:=q
  _=((fR j)*((1+k:ℕ): O)^k*f^j)*‖x‖^(-((2+2*j:ℕ): ℤ)):=by dsimp[K];ring
  _<=u*‖x‖^(-((2+2*j:ℕ): ℤ)):=(by dsimp[u];have F:(fR j)*((1+k:ℕ): O)^k*f^j<=(fR k)*((1+k:ℕ): O)^k*f^k:=(by have Z:(fR j)*((1+k:ℕ): O)^k<=(fR k)*((1+k:ℕ): O)^k:=c3 z J;exact c8 Z A J J);exact c3 F J)
lemma RM (k a:ℕ): ∃C:O,0<=C/\∀x:X,x≠0->‖iteratedFDeriv O k ZG x‖<=C*‖x‖^a:=by
 obtain ⟨j,h0,hI⟩:=Sy k;have d:∀i:ℕ,∃C:O,0<=C/\∀x:X,x≠0->‖iteratedFDeriv O i YF x‖<=C*‖x‖^(a+2+2*k):= (λi=>Qd i (a+2+2*k));choose R A Z using d;let b:O:=(em (k+1)).sup' ⟨0,ss⟩ R;have F:0<=b:=(A 0).trans (i1 R ss);refine ⟨(2:O)^k*b*j,J,λx K=>?_⟩;by_cases l:(1/2:O)<‖x‖
 . have m:iO {y:X | (1/2:O)<‖y‖}:=gX gq gE;have p:ZG =ᶠ[nh x] λ_=>(0:O):=(by filter_upwards[mN m l] with y B;have q:y≠0:=(by intro h;subst h;simp at B;linarith);have M:(1/4:O)<=‖y‖:=V;simp[ZG,q,R8 M]);rw[(p.iteratedFDeriv O k).eq_of_nhds];have r:iteratedFDeriv O k (λ_:X=>(0:O)) x=0:=by
    cases k with
    | zero=>ext;simp
    | succ k'=>exact i7 (gv k' (0:O)) x
   rw[r,db];exact J
 . push_neg at l;have v:‖x‖<=1:=V;have e:0<‖x‖:=nP K;let s:Set X:={y:X | y≠0};have c:iO s:=gW;have f:x∈s:=K;have p:ZG =ᶠ[nh x] λy=>YF y*(o y)⁻¹:=by filter_upwards[mN c f] with y B;have q:y≠0:=B;simp only[ZG,q,↓reduceIte,dE]
   rw[(p.iteratedFDeriv O k).eq_of_nhds,<-aj k c f];have g:C8 (λy:X=>(o y)⁻¹) s:=(λy B=>(Z3.contDiffAt.inv (cw (nP B)).ne').contDiffWithinAt);have w:=hX YP.contDiffOn g c.uniqueDiffOn f (n:=k) (tL);refine w.trans ?_
   calc
    ∑i∈em (k+1),(cH k i) *
     ‖iteratedFDerivWithin O i YF s x‖*‖iteratedFDerivWithin O (k-i) (λy=>(o y)⁻¹) s x‖
     ≤ ∑i∈em (k+1),(cH k i)*(b*‖x‖^(a+2+2*k))*(j*‖x‖^(-((2+2*(k-i): ℕ): ℤ))):=by
      apply eu
      intro i G;have P:i<=k:=bN.mp (el.mp G);rw[aj i c f,aj (k-i) c f];have h1:‖iteratedFDeriv O i YF x‖<=b*‖x‖^(a+2+2*k):= (Z i x K).trans (c3 (i1 R G) J);have h2:=hI (k-i) oo x K v;have hm:=c8 h1 h2 (d8 _) J;have t:(0:O)<=(k.choose i:O):= eM _
      calc
       (cH k i)*‖iteratedFDeriv O i YF x‖ *
        ‖iteratedFDeriv O (k-i) (λy=>(o y)⁻¹) x‖
        = (cH k i)*(‖iteratedFDeriv O i YF x‖*‖iteratedFDeriv O (k-i) (λy=>(o y)⁻¹) x‖):=by ring
       _<=(cH k i)*((b*‖x‖^(a+2+2*k))*(j*‖x‖^(-((2+2*(k-i): ℕ): ℤ)))):= c2 hm t
       _=(cH k i)*(b*‖x‖^(a+2+2*k))*(j*‖x‖^(-((2+2*(k-i): ℕ): ℤ))):= rr
    _<=∑i∈em (k+1),(cH k i)*(b*j*‖x‖^a):=by
     apply eu
     intro i G;have P:i<=k:=bN.mp (el.mp G);have z:‖x‖^(a+2+2*k)*‖x‖^(-((2+2*(k-i): ℕ): ℤ))<=‖x‖^a:=by
      rw[<-d0 ‖x‖ (a+2+2*k),<-cZ e.ne',<-d0 ‖x‖ a];refine zpow_le_zpow_right_of_le_one₀ e v ?_
      omega
     have t:(0:O)<=(cH k i)*(b*j):= J
     calc
      (cH k i)*(b*‖x‖^(a+2+2*k)) *
       (j*‖x‖^(-((2+2*(k-i): ℕ): ℤ)))
       = ((cH k i)*(b*j))*(‖x‖^(a+2+2*k)*‖x‖^(-((2+2*(k-i): ℕ): ℤ))):=by ring
      _<=((cH k i)*(b*j))*‖x‖^a:=c2 z t
      _=(cH k i)*(b*j*‖x‖^a):= rr
    _=(2:O)^k*b*j*‖x‖^a:=(by rw[<-eH];have u:∑i∈em (k+1),(k.choose i:O)=(2:O)^k:=(by exact_mod_cast Nat.sum_range_choose k);rw[u];ring)
lemma Qh:C7 ZG/\∀k:ℕ,iteratedFDeriv O k ZG 0=0:=Vl (λ_ a=>Rh a) (by simp[ZG]) RM
lemma Ud:C7 ZG:=Qh.1
def Qn (x:X): M3:=λi j=>(if i=j then 1+YF x else 0)-ZG x*x i*x j
def Ki (i j:T): X →L[O] X →L[O] O:=(ep i).smulRight (ep j)
def Ug (x:X): X →L[O] X →L[O] O:=∑i:T,∑j:T,(Qn x i j)•Ki i j
lemma S1 (x v w:X): Ug x v w=∑i:T,∑j:T,Qn x i j*v i*w j:=by simp[Ug,Ki,b7,eL,ee]
lemma Q7 (x v w:X): Ug x v w=(1+YF x)*⟪v,w⟫-ZG x*⟪x,v⟫*⟪x,w⟫:=by rw[S1];have c:⟪v,w⟫=v 0*w 0+v 1*w 1+v 2*w 2:=(by rw[b4];simp[dotProduct,eJ];ring);have a:⟪x,v⟫=x 0*v 0+x 1*v 1+x 2*v 2:=(by rw[b4];simp[dotProduct,eJ];ring);have b:⟪x,w⟫=x 0*w 0+x 1*w 1+x 2*w 2:=(by rw[b4];simp[dotProduct,eJ];ring);rw[c,a,b];simp[Qn,eJ];ring
lemma K8 (x v w:X): Ug x v w=Ug x w v:=by rw[Q7,Q7,bZ v w];ring
lemma N4 (x v:X): (3/4:O)*‖v‖^2<=Ug x v v/\Ug x v v<=(5/4:O)*‖v‖^2:=by
 rw[Q7,cf];by_cases g:x=0
 . subst g;simp only[QH,ZG,↓reduceIte,e7,e9,e6,dV];constructor <;> nlinarith[cv ‖v‖]
 . have a:0<o x:=(by rw[o];exact cw (nP g));have b:ZG x=YF x/o x:=(by simp[ZG,g]);rw[b];have j:⟪x,v⟫^2<=o x*‖v‖^2:=(by have c:|⟪x,v⟫|<=‖x‖*‖v‖:=ce x v;have h:|⟪x,v⟫|^2<=(‖x‖*‖v‖)^2:=cz aN c 2;rw[cu,cR,<-o]at h;exact h);let q:O:=‖v‖^2-⟪x,v⟫^2/o x;have d:0<=q:=(by dsimp[q];have c:⟪x,v⟫^2/o x<=‖v‖^2:=(dI a).mpr V;linarith);have e:q<=‖v‖^2:=(by dsimp[q];have c:0<=⟪x,v⟫^2/o x:=dM sN a.le;linarith);have f:(1+YF x)*‖v‖^2-YF x/o x*⟪x,v⟫*⟪x,v⟫=‖v‖^2+YF x*q:=(by dsimp[q];field_simp[a.ne'];ring);rw[f];have i:=aM (V3 x);constructor <;> nlinarith
lemma Kh (x v:X)(a:v≠0): 0<Ug x v v:=by have h1:=(N4 x v).1;have h2:0<‖v‖^2:=cw (nP a);linarith
lemma PP (i j:T): C7 (λx:X=>Qn x i j):=by
 unfold Qn;have a:C7 (λx:X=>if i=j then 1+YF x else 0):=by
  split_ifs
  . exact gR.add YP
  . exact gR
 have b:C7 (λx:X=>ZG x*x i*x j):= (Ud.mul (ep i).contDiff).mul (ep j).contDiff;exact a.sub b
lemma NZ:C7 Ug:=by
 let _:NormedSpace O (X →L[O] O):= inferInstance;let _:NormedSpace O (X →L[O] X →L[O] O):= inferInstance;unfold Ug
 exact gN λi _=>gN λj _=>(PP i j).smul gR
lemma Po (x:X)(i j:T): Ug x (es i) (es j)=Qn x i j:=by
 rw[S1];rw[ak i]
 . rw[ak j]
   . simp
   . intro k _ a;simp[a]
   . intro c;exact (c (eE j)).elim
 . intro k _ b;apply ez;intro l _;simp[b]
 . intro d;exact (d (eE i)).elim
lemma Mt (x:X): (Qn x).det=(1+YF x)^2:=by
 by_cases d:x=0
 . subst d;rw[Matrix.det_fin_three];simp[Qn,QH,ZG]
 . have b:ZG x=YF x/o x:=(by simp[ZG,d]);have a:0<o x:=(by rw[o];exact cw (nP d));rw[Matrix.det_fin_three];simp only[Qn,b];have c:=Zy x
   simp
   field_simp[a.ne'];rw[c];ring
def Z7:X:=EuclideanSpace.single (0:T) 1
lemma Ux:Z7 0=1:=by simp[Z7]
abbrev Zb:Type u:=ULift.{u} (iS 3)
instance:ChartedSpace (iS 3) Zb.{u} where
 atlas:={Homeomorph.ulift.toOpenPartialHomeomorph}
 chartAt _:=Homeomorph.ulift.toOpenPartialHomeomorph
 mem_chart_source _:=iG _
 chart_mem_atlas _:=Set.mem_singleton _
instance:IsManifold B3 ∞ Zb.{u}:=by
 refine { compatible:=?_ }
 intro e f g b;have c:e=Homeomorph.ulift.toOpenPartialHomeomorph:=Set.mem_singleton_iff.mp g;have d:f=Homeomorph.ulift.toOpenPartialHomeomorph:=Set.mem_singleton_iff.mp b;subst c;subst d;have a:Homeomorph.ulift.toOpenPartialHomeomorph.symm.trans Homeomorph.ulift.toOpenPartialHomeomorph=OpenPartialHomeomorph.refl (iS 3):=(by ext x <;> simp);rw[a];exact (contDiffGroupoid ∞ B3).id_mem
def ZO:Zb.{u}:=ULift.up ⟨Z7,by simp[Z7]⟩
lemma Y3 (x y:Zb.{u}): extChartAt B3 x y=y.down.1:=rfl
lemma PR:ZO.{u}∈B3.interior Zb.{u}:=by change B3.IsInteriorPoint ZO.{u};rw[ModelWithCorners.isInteriorPoint_iff];have a:(extChartAt B3 ZO.{u}).target={y:X | 0<=y 0}:=(by ext y;simp[extChartAt,chartAt,modelWithCornersEuclideanHalfSpace]);rw[a,interior_halfSpace,Y3];change (0:O)<Z7 0;rw[Ux];norm_num
def Q6 (p:Zb.{u}): iT B3 p →L[O] iT B3 p →L[O] O:=Ug (p.down.1-Z7)
lemma PA (p q:Zb.{u}): achart (iS 3) p=achart (iS 3) q:=rfl
lemma Sd (p q:Zb.{u})(v:X): (iU X (iT B3) p).symmL O q v=v:=by rw[TangentBundle.symmL_trivializationAt_eq_core (by simp[chartAt]),PA p q];exact (tangentBundleCore B3 Zb.{u}).coordChange_self (achart _ q) q (mem_achart_source _ q) v
def UD:ah (n:=3) (M:=Zb.{u}) where
 inner:=Q6
 symm p v w:=K8 _ v w
 pos p v hv:=Kh _ v hv
 isVonNBounded p:=(by change Bornology.IsVonNBounded O {v:X | Ug (p.down.1-Z7) v v<1};have c:{v:X | Ug (p.down.1-Z7) v v<1} ⊆ gi (0:X) 2:=(by intro v hv;simp only[Set.mem_ofPred_eq]at hv;rw[gg,gk];have g:=(N4 (p.down.1-Z7) v).1;nlinarith[d8 v]);exact (NormedSpace.isVonNBounded_ball O X 2).subset c)
 contMDiff:=by
  intro p;rw[contMDiffAt_section]
  have d:(λq:Zb.{u}=>((iU (X →L[O] X →L[O] O)
   (λx:Zb.{u}=>iT B3 x →L[O] iT B3 x →L[O] O) p)
   (TotalSpace.mk' (X →L[O] X →L[O] O) q (Q6 q))).2) =
   λq:Zb.{u}=>Ug (q.down.1-Z7):=by
   ext q v w;rw[hom_trivializationAt_apply]
   change (ContinuousLinearMap.inCoordinates X (iT B3) (X →L[O] O)
    (λx:Zb.{u}=>iT B3 x →L[O] O) p q p q (Q6 q) v) w=_
   rw[ContinuousLinearMap.inCoordinates_eq (by simp[chartAt]) (by simp[hom_trivializationAt_baseSet,chartAt])];simp only[bd,ContinuousLinearEquiv.coe_coe];have a:((iU X (iT B3) p).continuousLinearEquivAt O q (by simp[chartAt])).symm v=v:=(by rw[Trivialization.continuousLinearEquivAt_symm_apply];simpa[Trivialization.symmL_apply] using Sd p q v);rw[a,Trivialization.continuousLinearEquivAt_apply]
   have h:∀f:iT B3 q →L[O] O,((iU (X →L[O] O)
    (λx:Zb.{u}=>iT B3 x →L[O] O) p) ⟨q,f⟩).2 w=f w:=by
    intro f;rw[hom_trivializationAt_apply]
    change (ContinuousLinearMap.inCoordinates X (iT B3) O
     (Bundle.Trivial Zb.{u} O) p q p q f) w=_
    rw[ContinuousLinearMap.inCoordinates_eq (by simp[chartAt]) ss];simp only[bd,ContinuousLinearEquiv.coe_coe];have b:((iU X (iT B3) p).continuousLinearEquivAt O q (by simp[chartAt])).symm w=w:=(by rw[Trivialization.continuousLinearEquivAt_symm_apply];simpa[Trivialization.symmL_apply] using Sd p q w);rw[b];rfl
   exact h (Q6 q v)
  rw[d];have e:C7 (λz:X=>Ug (z-Z7)):= NZ.comp (gS.sub gR);rw[ho];refine ⟨?_,?_⟩
  . exact (e.continuous.comp (continuous_subtype_val.comp continuous_uliftDown)).continuousAt
  . refine (e.contDiffWithinAt (s:=Set.range B3) (x:=extChartAt B3 p p)).congr_of_eventuallyEq ?_ ?_
    . filter_upwards[self_mem_nhdsWithin] with z i;rcases i with ⟨y,rfl⟩;simp only[Function.comp_apply,bO,PartialEquiv.refl_coe,id_eq];have a:((extChartAt B3 p).symm (B3 y)).down=y:=(by simp only[extChartAt,ai,Function.comp_apply,i3];rfl);rw[a];rfl
    . simp only[Function.comp_apply,bO,PartialEquiv.refl_coe,id_eq,PartialEquiv.left_inv _ (mem_extChartAt_source p)];rfl
def W (i:T)(f:Q)(x:X): O:=fderiv O f x (es i)
lemma Z1 {i:T}{f g:Q}{x:X}(h:f =ᶠ[nh x] g): W i f x=W i g x:=by simp only[W,h.fderiv_eq]
lemma ZA (i:T)(c:O)(x:X): W i (λ_=>c) x=0:=by simp[W]
lemma ZZ {i:T}{f g:Q}{x:X}(a:DA f x)(b:DA g x): W i (λy=>f y+g y) x=W i f x+W i g x:=by unfold W;rw[fderiv_fun_add a b];rfl
lemma YS {i:T}{f g:Q}{x:X}(a:DA f x)(b:DA g x): W i (λy=>f y-g y) x=W i f x-W i g x:=by unfold W;rw[fderiv_fun_sub a b];rfl
lemma Zl {i:T}(c:O){f:Q}{x:X}(a:DA f x): W i (λy=>c*f y) x=c*W i f x:=by unfold W;have h:(λy=>c*f y)=λy=>c•f y:=rfl;rw[h,fderiv_fun_const_smul a c];rfl
lemma Z8 {i:T}{f g:Q}{x:X}(a:DA f x)(b:DA g x): W i (λy=>f y*g y) x=W i f x*g x+f x*W i g x:=by have h:=(a.hasFDerivAt.mul b.hasFDerivAt).fderiv;change (fderiv O (f*g) x) (es i)=_;rw[h];simp only[ba,b9,eL,W];ring
lemma YT {b:Type*}(s:Finset b){i:T}{f:b->Q}{x:X}(c:∀a∈s,DA (f a) x): W i (λy=>∑a∈s,f a y) x=∑a∈s,W i (f a) x:=by
 have h:HasFDerivAt (λy=>∑a∈s,f a y) (∑a∈s,fderiv O (f a) x) x:=(HasFDerivAt.fun_sum λa d=>(c a d).hasFDerivAt);unfold W;rw[h.fderiv]
 simp
lemma Pv {i:T}{g:Q}{a:X->X}{y:X}(c:DA g (a y))(b:DA a y): W i (λz=>g (a z)) y=∑k:T,W k g (a y)*(fderiv O a y (es i)) k:=by
 have d:fderiv O (g ∘ a) y=(fderiv O g (a y)).comp (fderiv O a y):= bS y c b;change fderiv O (g ∘ a) y (es i)=_;rw[d,bd];set w:X:=fderiv O a y (es i);have e:w=∑k:T,w k•es k:=by ext j;simp[eJ];fin_cases j <;> simp
 conv_lhs=>rw[e]
 rw[gA];apply sC;intro k _;rw[map_smul,eL,ed];rfl
lemma YN {f:Q}{x:X}(a:C9 f x)(i:T): DA (W i f) x:=by have b:iK O 1 (fderiv O f) x:=a.fderiv_right (m:=1) (by exact tL);exact (bf O O (es i)).differentiableAt.comp x (b.differentiableAt gz)
lemma VX {f:Q}{x:X}(b:DA f x)(a:f x≠0): DA (λy=>sqrt (f y)) x:=(aS a).differentiableAt.comp x b
lemma Yq {f:Q}{a:X →L[O] O}{x:X}(c:HasFDerivAt f a x)(b:f x≠0): HasFDerivAt (λy=>(f y)⁻¹) ((-(f x)⁻¹^2)•a) x:=by have h:=(hasDerivAt_inv b).comp_hasFDerivAt x c;have d:(-(f x^2)⁻¹)•a=(-(f x)⁻¹^2)•a:=(by congr 1;rw[dz]);exact d ▸ h
lemma SC (x:X): (3/4:O)<=1+YF x:=by have h:=aM (V3 x);linarith
lemma ZF (x:X): 0<1+YF x:=by linarith[SC x]
def Uo (x:X): M3:=λi j=>(1+YF x)⁻¹*((if i=j then 1 else 0)+ZG x*x i*x j)
lemma SZ (x:X)(k l:T): DA (λu=>Uo u k l) x:=by unfold Uo;have a:DA (λu=>(1+YF u)⁻¹) x:=((gJ _).add ((dF YP) x)).inv (ZF x).ne';have b:DA (λu=>(if k=l then (1:O) else 0)+ZG u*u k*u l) x:=(gJ _).add ((((dF Ud) x).mul (dP k)).mul (dP l));exact a.mul b
lemma MI (x:X): Qn x*Uo x=1:=by
 have b:1+YF x≠0:=(ZF x).ne';ext i j;by_cases e:x=0
 . subst e;simp only[bL,bJ,Qn,Uo,QH,ZG,↓reduceIte,eJ];fin_cases i <;> fin_cases j <;> simp
 . have c:ZG x=YF x/o x:=(by simp[ZG,e]);have a:0<o x:=(by rw[o];exact cw (nP e));have d:=Zy x;simp only[bL,bJ,Qn,Uo,c,eJ];fin_cases i <;> fin_cases j <;> (simp;field_simp[b,a.ne'];rw[d];ring)
lemma K7 (x:X): (Qn x)⁻¹=Uo x:=by have a:IsUnit (Qn x).det:=(by rw[Mt];exact (cI (ZF x) 2).ne'.isUnit);have h:=Matrix.nonsing_inv_mul_cancel_left (A:=Qn x) (B:=Uo x) a;rw[MI,Matrix.mul_one]at h;exact h
lemma Mx {s:O}(x:X): (s•Qn x).det=s^3*(1+YF x)^2:=by rw[Matrix.det_smul,eI,Mt]
lemma PX {s:O}(a:s≠0)(x:X): (s•Qn x)⁻¹=s⁻¹•Uo x:=by
 have b:IsUnit (Qn x).det:=by rw[Mt];exact (cI (ZF x) 2).ne'.isUnit
 haveI:Invertible s:=invertibleOfNonzero a
 have h:=Matrix.inv_smul (A:=Qn x) s b;rw[invOf_eq_inv,K7]at h;exact h
def Z6 (v y:X): O:=1+2*⟪v,y⟫+o v*o y
def L (v y:X): X:=(Z6 v y)⁻¹•(y+o y•v)
def Ye (v y:X): O:=(Z6 v y)⁻¹^2
def Ya (v y:X): X:=(1+2*⟪v,y⟫)•y-o y•v
def ZP (v y:X): X →L[O] X:=(Z6 v y)⁻¹•(bg O X+(2:O)•(innerSL O y).smulRight v)-((Z6 v y)⁻¹^2*2)•((innerSL O (v+o v•y)).smulRight (y+o y•v))
def Zz (v y:X): M3:=λk a=>ZP v y (es a) k
def ZK (v:X): O:=min (1/8:O) (1/(8*(‖v‖+1)))
lemma VP (v:X): 0<ZK v:=dk Y J
lemma VL (v:X): ZK v<=1/8:=dn _ _
lemma Sc (v y:X)(a:‖y‖<=ZK v): (1/2:O)<=Z6 v y/\Z6 v y<=2:=by have b:‖y‖<=1/(8*(‖v‖+1)):= a.trans (dp _ _);have e:‖v‖*‖y‖<=1/8:=(by have g:=c2 b (d8 v);have c:0<8*(‖v‖+1):= J;have h:‖v‖*(1/(8*(‖v‖+1)))<=1/8:=(by rw[dH,dB c (Y:(0:O)<8)];nlinarith[d8 v]);exact g.trans h);have f:=aM ((ce v y).trans e);have i:o v*o y<=1/64:=(by rw[o,o,<-cR];nlinarith[c9 (d8 v) (d8 y)]);have d:0<=o v*o y:=c9 sN sN;unfold Z6;constructor <;> linarith
lemma Yi (v y:X)(a:‖y‖<=ZK v): 0<Z6 v y:=dh Y (Sc v y a).1
lemma Sa (v y:X)(a:Z6 v y≠0): o (L v y)=o y/Z6 v y:=by unfold L o;rw[da,aG,cR,cu,dz];have b:‖y+‖y‖^2•v‖^2=‖y‖^2*Z6 v y:=(by rw[d7,da,aG,cg (cv ‖y‖),bY,bZ];unfold Z6 o;ring);rw[b];field_simp[a]
lemma Yt (v y:X)(a:‖y‖<=ZK v): (1/2:O)*‖y‖<=‖L v y‖/\‖L v y‖<=2*‖y‖:=by
 have d:=Sc v y a;have b:0<Z6 v y:=dh Y d.1;have c:‖L v y‖^2=‖y‖^2/Z6 v y:=Sa v y b.ne';constructor
 . have e:((1/2:O)*‖y‖)^2<=‖L v y‖^2:=(by rw[c,dJ b];nlinarith[cv ‖y‖]);nlinarith[d8 y,d8 (L v y)]
 . have f:‖L v y‖^2<=(2*‖y‖)^2:=(by rw[c,dI b];nlinarith[cv ‖y‖]);nlinarith[d8 y,d8 (L v y)]
lemma Vb (v:X): L v 0=0:=by simp[L,Z6,o]
lemma VS (v y:X)(a:‖y‖<=ZK v): L v y=0↔y=0:=by
 have b:=Yt v y a;constructor
 . intro h;rw[h,db]at b;exact norm_eq_zero.mp (by linarith[d8 y])
 . intro h;subst h;exact Vb v
lemma UJ (v y:X)(a:Z6 v y≠0): L (-v) (L v y)=y:=by set b:=Z6 v y;have d:b=1+2*⟪v,y⟫+o v*o y:=rfl;have f:o (L v y)=o y/b:=Sa v y a;have c:⟪-v,L v y⟫=-(⟪v,y⟫+o y*o v)/b:=(by unfold L;rw[bY,inner_neg_left,bV,bY,cf,<-o,dy]);have e:Z6 (-v) (L v y)=b⁻¹:=(by have g:o (-v)=o v:=(by simp[o]);change 1+2*⟪-v,L v y⟫+o (-v)*o (L v y)=b⁻¹;rw[g,f,c];field_simp[a];rw[d];ring);change (Z6 (-v) (L v y))⁻¹•(L v y+o (L v y)•(-v))=y;rw[e,inv_inv,f];change b•(b⁻¹•(y+o y•v)+(o y/b)•(-v))=y;have h:b⁻¹•(y+o y•v)+(o y/b)•(-v)=b⁻¹•y:=(by rw[smul_add,ia,div_eq_inv_mul,smul_neg,ed b⁻¹ (o y),<-ia,add_neg_cancel_right]);rw[h,<-mul_smul,dx a,one_smul]
lemma ZJ (v:X): C8 (L v) (gi 0 (ZK v)):=by have c:C7 (Z6 v):= (gR.add (gR.mul (innerSL O v).contDiff)).add (gR.mul Z3);have a:C7 (λy:X=>y+o y•v):= gS.add (Z3.smul gR);intro y d;have b:‖y‖<=ZK v:=(by have h:=mB' d;rw[gk]at h;exact h.le);exact ((c.contDiffAt.inv (Yi v y b).ne').smul a.contDiffAt).contDiffWithinAt
lemma Zi (y:X): HasFDerivAt o ((2:O)•(innerSL O y:X →L[O] O)) y:=by have h:o=λz:X=>(z 0)^2+(z 1)^2+(z 2)^2:=funext Zy;rw[h];have b:∀i:T,HasFDerivAt (λz:X=>(z i)^2) ((2*y i)•(ep i)) y:=(λi=>(by have d:=((ep i).hasFDerivAt (x:=y)).pow 2;have c:(2•((ep i) y^(2-1)))•(ep i)=(2*y i)•(ep i):=(by ext h';simp);exact c ▸ d));have a:=((b 0).add (b 1)).add (b 2);have c:(2*y 0)•(ep 0)+(2*y 1)•(ep 1)+(2*y 2)•(ep 2)=(2:O)•(innerSL O y:X →L[O] O):=(by ext h';simp only[ba,b9,bh,eL];rw[b4];simp only[dotProduct,ic,eJ];change 2*y 0*h' 0+2*y 1*h' 1+2*y 2*h' 2=_;ring);exact c ▸ a
lemma VV (v y:X): HasFDerivAt (Z6 v) ((2:O)•(innerSL O (v+o v•y): X →L[O] O)) y:=by have b:HasFDerivAt (λz:X=>1+2*⟪v,z⟫) ((2:O)•(innerSL O v:X →L[O] O)) y:=(by have c:=(gV (1:O) y).add (((innerSL O v).hasFDerivAt (x:=y)).const_mul 2);have a:(0:X →L[O] O)+(2:O)•(innerSL O v:X →L[O] O)=(2:O)•(innerSL O v:X →L[O] O):= e8 _;exact a ▸ c);have d:HasFDerivAt (λz:X=>o v*o z) ((o v*2)•(innerSL O y:X →L[O] O)) y:=(by have e:=(Zi y).const_mul (o v);have a:o v•((2:O)•(innerSL O y:X →L[O] O))=(o v*2)•(innerSL O y:X →L[O] O):=(by rw[ia]);exact a ▸ e);have f:=b.add d;have a:(2:O)•(innerSL O v:X →L[O] O)+(o v*2)•(innerSL O y:X →L[O] O)=(2:O)•(innerSL O (v+o v•y): X →L[O] O):=(by ext h';simp[bU,bX,eL];ring);exact a ▸ f
lemma Y6 (v y:X)(a:Z6 v y≠0): HasFDerivAt (L v) (ZP v y) y:=by have c:=Yq (VV v y) a;have d:HasFDerivAt (λz:X=>z+o z•v) (bg O X+(2:O)•(innerSL O y).smulRight v) y:=(by have f:=(hasFDerivAt_id y).add ((Zi y).smul_const v);have e:bg O X+((2:O)•(innerSL O y:X →L[O] O)).smulRight v=bg O X+(2:O)•(innerSL O y).smulRight v:=(by ext h';simp[b7,ia]);exact e ▸ f);have b:=c.smul d;have e:(Z6 v y)⁻¹•(bg O X+(2:O)•(innerSL O y).smulRight v)+((-(Z6 v y)⁻¹^2)•((2:O)•(innerSL O (v+o v•y): X →L[O] O))).smulRight (y+o y•v)=ZP v y:=(by ext h' i;simp only[ZP,bb,ba,b9,be,b7,bh,gp,go,gn,eL];ring);exact e ▸ b
lemma SD (v y h:X): ZP v y h=(Z6 v y)⁻¹•(h+(2*⟪y,h⟫)•v)-((Z6 v y)⁻¹^2*(2*⟪v+o v•y,h⟫))•(y+o y•v):=by simp only[ZP,bb,ba,b9,be,b7,bh,ia];congr 1 <;> congr 1 <;> ring
lemma MZ (v:X): ZP v 0=bg O X:=by ext h;simp[SD,Z6,o]
lemma Q3 (v y a b:X)(d:Z6 v y≠0): ⟪ZP v y a,ZP v y b⟫=Ye v y*⟪a,b⟫:=by rw[SD,SD];set r:=Z6 v y;set f:=⟪y,a⟫;set i:=⟪v,a⟫;set g:=⟪y,b⟫;set j:=⟪v,b⟫;set c:=⟪a,b⟫;set s:=⟪v,y⟫;set h:=o v;set e:=o y;have k:r=1+2*s+h*e:=rfl;have F:⟪v+h•y,a⟫=i+h*f:=(by rw[bU,bX];simp[f,i]);have G:⟪v+h•y,b⟫=j+h*g:=(by rw[bU,bX];simp[g,j]);have K:⟪y+e•v,a⟫=f+e*i:=(by rw[bU,bX];simp[f,i]);have M:⟪y+e•v,b⟫=g+e*j:=(by rw[bU,bX];simp[g,j]);have w:⟪y+e•v,v⟫=s+e*h:=(by rw[bU,bX,bT,bZ v y,cf];rfl);have P:⟪y+e•v,y+e•v⟫=e*r:=(by have t:0<=e:=cv ‖y‖;rw[cf,d7,da,aG,cg t,bY,bZ v y,k];change e+2*(e*s)+(e*‖v‖)^2=e*(1+2*s+h*e);have u:‖v‖^2=h:=rfl;rw[cR,u];ring);have l:⟪a,v⟫=i:=bZ v a;have x:⟪b,v⟫=j:=bZ v b;have z:⟪a,y⟫=f:=bZ y a;have A:⟪b,y⟫=g:=bZ y b;have p:⟪v,y+e•v⟫=s+e*h:=(by rw[bZ,w]);have m:⟪a,y+e•v⟫=f+e*i:=(by rw[bZ,K]);have n:⟪y+e•v,b+(2*g)•v⟫=g+e*j+2*g*(s+e*h):=(by rw[bV,bY,M,w]);have q:⟪a+(2*f)•v,y+e•v⟫=f+e*i+2*f*(s+e*h):=(by rw[bU,bX,bT,m,p]);rw[F,G,bW,inner_sub_right,inner_sub_right];simp only[bX,bY,bT];rw[q,n,P,bU,bV,bV,bX,bY,bX,bY,bT,l,cf];change _=r⁻¹^2*c;have u:‖v‖^2=h:=rfl;have R:⟪a,b⟫=c:=rfl;have B:⟪v,b⟫=j:=rfl;rw[u,R,B];field_simp[d];rw[k];ring
lemma RE (v y:X)(c:Z6 v y≠0): (Zz v y)ᵀ * Zz v y=Ye v y•(1:M3):=by ext a b;rw[bL,bK,bJ,eL];have d:∑k:T,(Zz v y)ᵀ a k*Zz v y k b=⟪ZP v y (es a),ZP v y (es b)⟫:=(by rw[b4];simp only[dotProduct,ic,bI,Zz];apply sC;intro k _;ring);rw[d,Q3 v y _ _ c,b5];simp[eq_comm]
lemma Ul (v y:X)(a:Z6 v y≠0): Zz v y*(Zz v y)ᵀ = Ye v y•(1:M3):=by have b:Ye v y≠0:=ii 2 (dv a);have d:((Ye v y)⁻¹•(Zz v y)ᵀ)*Zz v y=1:=(by rw[Matrix.smul_mul,RE v y a,ia,dw b,one_smul]);have c:Zz v y*((Ye v y)⁻¹•(Zz v y)ᵀ)=1:=mul_eq_one_comm.mp d;rw[Matrix.mul_smul]at c;have e:=gB (λM=>Ye v y•M) c;simpa[ia,dx b] using e
lemma Uh (v y h:X)(c:Z6 v y≠0): ⟪ZP v y h,L v y⟫=(Z6 v y)⁻¹^2*⟪Ya v y,h⟫:=by rw[SD,L];set i:=Z6 v y;set a:=⟪y,h⟫;set b:=⟪v,h⟫;set s:=⟪v,y⟫;set e:=o v;set d:=o y;have f:i=1+2*s+e*d:=rfl;have n:⟪v+e•y,h⟫=b+e*a:=(by rw[bU,bX];simp[a,b]);have j:⟪h,y+d•v⟫=a+d*b:=(by rw[bV,bY,bZ y h,bZ v h]);have k:⟪v,y+d•v⟫=s+d*e:=(by rw[bV,bY,cf];rfl);have l:⟪y+d•v,y+d•v⟫=d*i:=(by have g:0<=d:=cv ‖y‖;rw[cf,d7,da,aG,cg g,bY,bZ v y,f];have m:‖v‖^2=e:=rfl;change d+2*(d*s)+(d*‖v‖)^2=d*(1+2*s+e*d);rw[cR,m];ring);have p:⟪Ya v y,h⟫=(1+2*s)*a-d*b:=(by unfold Ya;rw[bW,bX,bX];simp[a,b,s,d]);rw[n,p,bW,bX,bY,bX,bY,bU,bX,j,k,l];simp only[bT];field_simp[c];ring
lemma NM (v y:X): o (Ya v y)=o y*Z6 v y:=by unfold Ya Z6;simp only[o];rw[norm_sub_sq_real,da,da,aG,aG,cg (cv ‖y‖),bX,bY,bT,bZ v y,cR,cu];ring
lemma Pc (v y:X)(b:‖y‖<ZK v)(k:T): ∑a:T,W a (λz=>(Z6 v z)⁻¹*Zz v z k a) y=0:=by
 have hD:Z6 v y≠0:=(Yi v y b.le).ne';set g:=Z6 v y;set s:=⟪v,y⟫;set d:=o v;set B:=o y;have G:g=1+2*s+d*B:=rfl;have K:∀a:T,(λz=>(Z6 v z)⁻¹*Zz v z k a)=λz=>(Z6 v z)⁻¹^2*((if k=a then 1 else 0)+2*z a*v k)-2*((Z6 v z)⁻¹^3*((v a+d*z a)*(z k+o z*v k))):=(by intro a;ext z;unfold Zz;rw[SD];have h4:(es a) k=if k=a then 1 else 0:=(by simp[bp]);have h5:⟪z,es a⟫=z a:=(by rw[b5];simp);have h6:⟪v+o v•z,es a⟫=v a+d*z a:=(by rw[b5];simp[go,gn,eL,d]);simp only[gp,gn,go,eL,h4,h5,h6];ring);have m:HasFDerivAt (λz=>(Z6 v z)⁻¹) ((-(g⁻¹^2))•((2:O)•(innerSL O (v+d•y): X →L[O] O))) y:=Yq (VV v y) hD;have u:∀a:T,W a (λz=>(Z6 v z)⁻¹^2) y=-4*g⁻¹^3*(v a+d*y a):= (λa=>(by have hp:=m.pow 2;change (fderiv O (λz=>(Z6 v z)⁻¹^2) y) (es a)=_;rw[hp.fderiv];simp only[b9,bh,eL,b5,go,gn,eK,eO,bT,e9,show (2:ℕ)-1=1 by rfl,cN];change 2*g⁻¹*(-(g⁻¹^2)*(2*(v a+d*y a)))=_;ring));have w:∀a:T,W a (λz=>(Z6 v z)⁻¹^3) y=-6*g⁻¹^4*(v a+d*y a):= (λa=>(by have hp:=m.pow 3;change (fderiv O (λz=>(Z6 v z)⁻¹^3) y) (es a)=_;rw[hp.fderiv];simp only[b9,bh,eL,b5,go,gn,eK,eO,bT,e9,show (3:ℕ)-1=2 by rfl];change 3*g⁻¹^2*(-(g⁻¹^2)*(2*(v a+d*y a)))=_;ring));have e:∀a i:T,W a (λz:X=>z i) y=if i=a then 1 else 0 :=
  λa i=>by change fderiv O (ep i) y (es a)=_;rw[(ep i).fderiv];simp[bp]
 have M:∀a:T,W a o y=2*y a:=(λa=>(by rw[W,(Zi y).fderiv];simp[b5]));have h:DA (λz=>(Z6 v z)⁻¹) y:=m.differentiableAt;have c:∀i:T,DA (λz:X=>z i) y:=(λi=>(dP i));have f:DA o y:=(Zi y).differentiableAt;have P:∀a:T,W a (λz=>(Z6 v z)⁻¹*Zz v z k a) y=-4*g⁻¹^3*(v a+d*y a)*((if k=a then 1 else 0)+2*y a*v k)+g⁻¹^2*(2*v k)-2*(-6*g⁻¹^4*(v a+d*y a)*((v a+d*y a)*(y k+B*v k))+g⁻¹^3*(d*(y k+B*v k)+(v a+d*y a)*((if k=a then 1 else 0)+2*y a*v k))):=(by intro a;rw[K a];have n:DA (λz=>(Z6 v z)⁻¹^2) y:=h.pow 2;have p:DA (λz=>(Z6 v z)⁻¹^3) y:=h.pow 3;have x:DA (λz=>(if k=a then 1 else 0)+2*z a*v k) y:=(gJ _).add (((gJ _).mul (c a)).mul (gJ _));have q:DA (λz=>v a+d*z a) y:=(gJ _).add ((gJ _).mul (c a));have r:DA (λz=>z k+o z*v k) y:=(c k).add (f.mul (gJ _));have A:DA (λz=>(Z6 v z)⁻¹^2*((if k=a then 1 else 0)+2*z a*v k)) y:=n.mul x;have j:DA (λz=>(v a+d*z a)*(z k+o z*v k)) y:=q.mul r;have l:DA (λz=>(Z6 v z)⁻¹^3*((v a+d*z a)*(z k+o z*v k))) y:=p.mul j;have t:DA (λz=>2*((Z6 v z)⁻¹^3*((v a+d*z a)*(z k+o z*v k)))) y:=(gJ _).mul l;rw[YS A t,Z8 n x,Zl 2 l,Z8 p j,Z8 q r,u a,w a];have h0:W a (λz=>(if k=a then 1 else 0)+2*z a*v k) y=2*v k:=(by have F:DA (λz:X=>2*z a) y:=(c a).const_mul 2;have h2:DA (λz:X=>2*z a*v k) y:=F.mul_const (v k);rw[ZZ (gJ _) h2,Z8 F (gJ _),Zl 2 (c a),e a a,ZA,ZA];simp);have R:W a (λz=>v a+d*z a) y=d:=(by have F:DA (λz:X=>d*z a) y:=(c a).const_mul d;rw[ZZ (gJ _) F,Zl d (c a),e a a,ZA];simp);have Z:W a (λz=>z k+o z*v k) y=(if k=a then 1 else 0)+2*y a*v k:=(by have F:DA (λz:X=>o z*v k) y:=f.mul_const (v k);rw[ZZ (c k) F,Z8 f (gJ _),e a k,M a,ZA];simp);rw[h0,R,Z]);simp_rw[P];have F:s=v 0*y 0+v 1*y 1+v 2*y 2:=(by simp only[s,b4,dotProduct,ic,eJ];ring);have h2:B=(y 0)^2+(y 1)^2+(y 2)^2:=Zy y;have h3:d=(v 0)^2+(v 1)^2+(v 2)^2:=Zy v;simp only[eJ];field_simp[hD];fin_cases k <;> (dsimp;rw[G,F,h2,h3];ring)
def ZQ (v y:X): M3:=λi j=>(if i=j then 1 else 0)+ZG (L v y)*(Z6 v y)⁻¹^2*Ya v y i*Ya v y j
def YE (v y:X): M3:=(1+YF (L v y))⁻¹•ZQ v y
def U3 (v y:X): M3:=λi j=>(if i=j then 1+YF (L v y) else 0)-ZG (L v y)*(Z6 v y)⁻¹^2*Ya v y i*Ya v y j
lemma SJ (v:X)(i j:T): C8 (λy=>ZQ v y i j) (gi 0 (ZK v)):=by have l:C7 (Z6 v):= (gR.add (gR.mul (innerSL O v).contDiff)).add (gR.mul Z3);have g:C7 (Ya v):= ((gR.add (gR.mul (innerSL O v).contDiff)).smul gS).sub (Z3.smul gR);intro y k;have d:‖y‖<=ZK v:=(by have h:=mB' k;rw[gk]at h;exact h.le);have b:C9 (L v) y:=(ZJ v).contDiffAt (mN gf k);have c:C9 (λz=>ZG (L v z)) y:=Ud.contDiffAt.comp y b;have a:C9 (λz=>(Z6 v z)⁻¹^2) y:=(l.contDiffAt.inv (Yi v y d).ne').pow 2;have e:C9 (λz=>Ya v z i) y:=(ep i).contDiff.contDiffAt.comp y g.contDiffAt;have f:C9 (λz=>Ya v z j) y:=(ep j).contDiff.contDiffAt.comp y g.contDiffAt;exact (gO.add (((c.mul a).mul e).mul f)).contDiffWithinAt
lemma Ph (v y:X)(c:‖y‖<=ZK v): U3 v y=(Ye v y)⁻¹•((Zz v y)ᵀ * Qn (L v y)*Zz v y):=by have e:Z6 v y≠0:=(Yi v y c).ne';ext a b;rw[bK,eL];have d:((Zz v y)ᵀ * Qn (L v y)*Zz v y) a b=Ug (L v y) (ZP v y (es a)) (ZP v y (es b)):=(by rw[S1];simp only[bL,bI,Zz,eJ];ring);rw[d,Q7,Q3 v y _ _ e,bZ _ (L v y),bZ _ (L v y),Uh v y _ e,Uh v y _ e];have f:⟪es a,es b⟫=if a=b then 1 else 0:=(by rw[b5];simp[eq_comm]);have g:⟪Ya v y,es a⟫=Ya v y a:=(by rw[b5];simp);have h:⟪Ya v y,es b⟫=Ya v y b:=(by rw[b5];simp);rw[f,g,h];unfold U3 Ye;split_ifs <;> (field_simp[e];try ring)
lemma SY (v y:X)(c:‖y‖<=ZK v): YE v y=(Ye v y)⁻¹•((Zz v y)ᵀ * Uo (L v y)*Zz v y):=by
 have e:Z6 v y≠0:=(Yi v y c).ne';ext a b;rw[bK,eL];have d:((Zz v y)ᵀ * Uo (L v y)*Zz v y) a b=(1+YF (L v y))⁻¹*(⟪ZP v y (es a),ZP v y (es b)⟫+ZG (L v y)*⟪ZP v y (es a),L v y⟫*⟪ZP v y (es b),L v y⟫):=by
  have j:⟪ZP v y (es a),ZP v y (es b)⟫=∑k:T,ZP v y (es a) k*ZP v y (es b) k:=(by rw[b4];simp[dotProduct,eJ];ring);have m:⟪ZP v y (es a),L v y⟫=∑k:T,ZP v y (es a) k*L v y k:=(by rw[b4];simp[dotProduct,eJ];ring);have n:⟪ZP v y (es b),L v y⟫=∑l:T,ZP v y (es b) l*L v y l:=(by rw[b4];simp[dotProduct,eJ];ring);rw[j,m,n];simp only[bL,bI,Zz,Uo,eJ]
  dsimp;ring
 rw[d,Q3 v y _ _ e,Uh v y _ e,Uh v y _ e];have f:⟪es a,es b⟫=if a=b then 1 else 0:=(by rw[b5];simp[eq_comm]);have g:⟪Ya v y,es a⟫=Ya v y a:=(by rw[b5];simp);have h:⟪Ya v y,es b⟫=Ya v y b:=(by rw[b5];simp);rw[f,g,h];have i:1+YF (L v y)≠0:=(ZF _).ne';rw[YE,bK,eL,ZQ,Ye];split_ifs <;> (field_simp[e,i];try ring)
lemma Pg (v y u:X)(a:‖y‖<=ZK v): (1 - |YF (L v y)|)*‖u‖^2<=∑i:T,∑j:T,U3 v y i j*u i*u j/\∑i:T,∑j:T,U3 v y i j*u i*u j<=(1+|YF (L v y)|)*‖u‖^2:=by
 have b:0<Z6 v y:=Yi v y a;have r:Z6 v y≠0:=b.ne';have d:∑i:T,∑j:T,U3 v y i j*u i*u j=(1+YF (L v y))*‖u‖^2-ZG (L v y)*(Z6 v y)⁻¹^2*⟪Ya v y,u⟫^2:=(by have k:‖u‖^2=(u 0)^2+(u 1)^2+(u 2)^2:=Zy u;have l:⟪Ya v y,u⟫=Ya v y 0*u 0+Ya v y 1*u 1+Ya v y 2*u 2:=(by rw[b4];simp[dotProduct,eJ];ring);rw[k,l];simp[U3,eJ];ring);rw[d];by_cases f:y=0
 . subst f;simp only[Vb,QH,ZG,↓reduceIte,cq,dV,e7,e6];exact ⟨hJ,hJ⟩
 . have c:L v y≠0:=mt (VS v y a).mp f;have g:ZG (L v y)=YF (L v y)/o (L v y):=(by simp[ZG,c]);rw[g,Sa v y r];have m:⟪Ya v y,u⟫^2<=o (Ya v y)*‖u‖^2:=(by have s:=cz aN (ce (Ya v y) u) 2;rw[cu,cR,<-o]at s;exact s);rw[NM v y]at m;have f7:0<o y:=(by rw[o];exact cw (nP f));have e:YF (L v y)/(o y/Z6 v y)*(Z6 v y)⁻¹^2*⟪Ya v y,u⟫^2=YF (L v y)*(⟪Ya v y,u⟫^2/(o y*Z6 v y)):=(by field_simp[r,f7.ne']);rw[e];let q:O:=‖u‖^2-⟪Ya v y,u⟫^2/(o y*Z6 v y);have n:0<=q:=(by have h1:⟪Ya v y,u⟫^2/(o y*Z6 v y)<=‖u‖^2:=(dI (ca f7 b)).mpr V;dsimp[q];linarith);have p:q<=‖u‖^2:=(by dsimp[q];linarith[dM (cv ⟪Ya v y,u⟫) (ca f7 b).le]);have h:(1+YF (L v y))*‖u‖^2-YF (L v y)*(⟪Ya v y,u⟫^2/(o y*Z6 v y))=‖u‖^2+YF (L v y)*q:=(by dsimp[q];ring);rw[h];constructor <;> nlinarith[neg_abs_le (YF (L v y)),dc (YF (L v y)),ci (YF (L v y))]
def Yv (x:X): Zb.{u} :=
 (extChartAt B3 ZO.{u}).symm (x+Z7)
lemma Us {x:X}(hx:‖x‖<1/2): (Yv.{u} x).down.1=x+Z7:=by have a:0<=(x+Z7) 0:=(by have h2:=(aM (gm x 0)).1;simp only[go,Ux];linarith);let y:iS 3:=⟨x+Z7,a⟩;have b:B3 y=x+Z7:=rfl;unfold Yv;rw[<-b];simp only[extChartAt,ai,Function.comp_apply,i3];rfl
lemma NE:Yv.{u} 0=ZO.{u}:=by have h:(0:X)+Z7=extChartAt B3 ZO.{u} ZO.{u}:=(by rw[Y3,e8];rfl);unfold Yv;rw[h];exact (extChartAt B3 ZO.{u}).left_inv (mem_extChartAt_source ZO.{u})
lemma Ve {z:X}(a:0<z 0): Set.range B3∈nh z:=by rw[<-mem_interior_iff_mem_nhds,interior_range_modelWithCornersEuclideanHalfSpace 3];exact a
lemma UE (q:Zb.{u}){z:X}(a:0<z 0): mfderivWithin (R3) B3 (extChartAt B3 q).symm (Set.range B3) z=bg O X:=by
 have b:Set.range B3∈nh z:=Ve a;have c:iO {y:X | 0<y 0}:=gX gq (ep (0:T)).continuous;have f:(extChartAt B3 ((extChartAt B3 q).symm z) ∘ (extChartAt B3 q).symm ∘ (extChartAt (R3) z).symm) =ᶠ[nh z] id:=(by filter_upwards[mN c a] with w l;let y:iS 3:=⟨w,l.le⟩;have k:B3 y=w:=rfl;simp only[Function.comp_apply,bO,PartialEquiv.refl_symm,PartialEquiv.refl_coe,id_eq,Y3];rw[<-k];simp only[extChartAt,ai,Function.comp_apply,i3];rfl);have h:MDifferentiableWithinAt (R3) B3 (extChartAt B3 q).symm (Set.range B3) z:=by
  rw[mdifferentiableWithinAt_iff];refine ⟨?_,?_⟩
  . have d:Continuous (extChartAt B3 q).symm:=(by simp only[extChartAt,ai];exact Homeomorph.ulift.symm.continuous.comp B3.continuous_symm);exact d.continuousWithinAt
  . exact (gK.congr_of_eventuallyEq f).differentiableWithinAt
 have i:mfderivWithin (R3) B3 (extChartAt B3 q).symm (Set.range B3) z=fderivWithin O (extChartAt B3 ((extChartAt B3 q).symm z) ∘ (extChartAt B3 q).symm ∘ (extChartAt (R3) z).symm) ((extChartAt (R3) z).symm ⁻¹' Set.range B3 ∩ Set.range (R3)) (extChartAt (R3) z z):=(by simp only[mfderivWithin,h,↓reduceIte];rfl);rw[i];have j:Set.range (R3)=Set.univ:=ss;have g:(extChartAt (R3) z).symm ⁻¹' Set.range B3 ∩ Set.range (R3)=Set.range B3:=(by rw[bO];simp[j]);have e:extChartAt (R3) z z=z:=rfl;rw[g,e,bQ b,f.fderiv_eq,fderiv_id]
lemma US {i:T}{f:Q}{z:X}(a:0<z 0): OMA.S_mo_440115.coordDeriv i f z=W i f z:=by unfold OMA.S_mo_440115.coordDeriv W;rw[bQ (Ve a)]
lemma VI (d:ah (n:=3) (M:=Zb.{u}))(c:Zb.{u}->O)(e:∀x:Zb.{u},∀a b:iT B3 x,d.inner x a b=c x*UD.inner x a b)(q:Zb.{u}){z:X}(f:0<z 0): OMA.S_mo_440115.chartCoefficients d q z=c ((extChartAt B3 q).symm z)•Qn (z-Z7):=by ext i j;unfold OMA.S_mo_440115.chartCoefficients;dsimp only;rw[UE q f];have h:=e ((extChartAt B3 q).symm z) (es i) (es j);change d.inner ((extChartAt B3 q).symm z) (es i) (es j)=_;rw[h];have g:((extChartAt B3 q).symm z).down.1=z:=(by let y:iS 3:=⟨z,f.le⟩;have k:B3 y=z:=rfl;rw[<-k];simp only[extChartAt,ai,Function.comp_apply,i3];rfl);change c _*Ug ((((extChartAt B3 q).symm z).down.1)-Z7) _ _=_;rw[g,Po];simp[bK,eL]
lemma SU (q:ah (n:=3) (M:=Zb.{u}))(c:Zb.{u}->O)(l:O)(m:0<l)(r:∀x:Zb.{u},∀a b:iT B3 x,q.inner x a b=c x*UD.inner x a b)(v:X){R d:O}(p:R<ZK v)(h:0<=d)(e:d<=1/16)(g:∀z:X,‖z‖<=R->|c (Yv.{u} (L v z))/l*Ye v z-1|<=d)(f:∀z:X,‖z‖<=R->|YF (L v z)|<=d){z:X}(s:‖z‖<=R)(u:X): (1-3*d)*l*‖u‖^2<=q.inner (Yv.{u} (L v z)) (ZP v z u) (ZP v z u)/\q.inner (Yv.{u} (L v z)) (ZP v z u) (ZP v z u)<=(1+3*d)*l*‖u‖^2:=by
 have t:‖z‖<=ZK v:=s.trans p.le;have F:‖L v z‖<1/2:=(by have h1:=(Yt v z t).2;have h2:=VL v;linarith);have B:0<Ye v z:=cw (ds.mpr (Yi v z t));have y:q.inner (Yv.{u} (L v z)) (ZP v z u) (ZP v z u) =
  c (Yv.{u} (L v z)) *
   Ug ((Yv.{u} (L v z)).down.1-Z7) (ZP v z u) (ZP v z u):=
  r (Yv.{u} (L v z)) (ZP v z u) (ZP v z u)
 rw[y,Us F,gC];have hc:Ug (L v z) (ZP v z u) (ZP v z u)=Ye v z*∑i:T,∑j:T,U3 v z i j*u i*u j:=by
  have K:u=∑a:T,u a•es a:=(by ext k;simp[eJ];fin_cases k <;> simp);have hd:ZP v z u=∑a:T,u a•ZP v z (es a):=by
   conv_lhs=>rw[K]
   rw[gA];apply sC;intro a _;rw[map_smul]
  rw[hd];simp only[gA,map_smul,ContinuousLinearMap.sum_apply,b9,eL];simp_rw[eG];rw[eB];apply sC;intro a _;apply sC;intro b _;have h0:U3 v z a b=(Ye v z)⁻¹*Ug (L v z) (ZP v z (es a)) (ZP v z (es b)):=(by have hg:=i8 (i8 (Ph v z t) a) b;rw[bK,eL]at hg;rw[hg];congr 1;rw[S1];simp only[bL,bI,Zz,eJ];ring);rw[h0];field_simp[B.ne']
 rw[hc];have hQ:=Pg v z u t;have G:=aM (g z s);have A:=f z s;set P:=c (Yv.{u} (L v z))/l*Ye v z;have Z:c (Yv.{u} (L v z))*Ye v z=l*P:=(by dsimp[P];field_simp[m.ne']);have h4:c (Yv.{u} (L v z))*(Ye v z*∑i:T,∑j:T,U3 v z i j*u i*u j)=l*P*∑i:T,∑j:T,U3 v z i j*u i*u j:=(by rw[<-ee,Z]);rw[h4];have h6:(1-d)*‖u‖^2<=∑i:T,∑j:T,U3 v z i j*u i*u j:=(by nlinarith[hQ.1,A,cv ‖u‖]);have h7:∑i:T,∑j:T,U3 v z i j*u i*u j<=(1+d)*‖u‖^2:=(by nlinarith[hQ.2,A,cv ‖u‖]);have w:0<=P:=(by linarith[G.1,e]);have xp:0<=‖u‖^2:=cv ‖u‖;constructor
 . have h1:(1-d)*(1-d)*‖u‖^2<=P*((1-d)*‖u‖^2):=(by have:=c3 (by linarith[G.1]:1-d<=P) (c9 (by linarith[e]:0<=1-d) xp);linarith);have h2:=c2 h6 w;have h3:(1-3*d)*‖u‖^2<=(1-d)*(1-d)*‖u‖^2:=(by nlinarith[h,e,xp]);have h5:=c2 (h3.trans (h1.trans h2)) m.le;simpa[ee,ef,ed] using h5
 . have h1:=c2 h7 w;have h2:P*((1+d)*‖u‖^2)<=(1+d)*(1+d)*‖u‖^2:=(by have:=c3 (by linarith[G.2]:P<=1+d) (c9 (by linarith[h]:0<=1+d) xp);linarith);have h3:(1+d)*(1+d)*‖u‖^2<=(1+3*d)*‖u‖^2:=(by nlinarith[h,e,xp]);have h5:=c2 (h1.trans (h2.trans h3)) m.le;simpa[ee,ef,ed] using h5
lemma Vq (a:O->Zb.{u})(s:Set O)(t:O)(b:MDifferentiableWithinAt 𝓘(O,O) B3 a s t): (mfderivWithin 𝓘(O,O) B3 a s t (1:O): X)=derivWithin (λτ=>(a τ).down.1) s t:=by have f:mfderivWithin 𝓘(O,O) B3 a s t=fderivWithin O (extChartAt B3 (a t) ∘ a ∘ (extChartAt 𝓘(O,O) t).symm) ((extChartAt 𝓘(O,O) t).symm ⁻¹' s ∩ Set.range 𝓘(O,O)) (extChartAt 𝓘(O,O) t t):=(by simp only[mfderivWithin,b,↓reduceIte];rfl);rw[f];have c:(extChartAt 𝓘(O,O) t).symm ⁻¹' s ∩ Set.range 𝓘(O,O)=s:=(by rw[bO];simp);have d:extChartAt 𝓘(O,O) t t=t:=rfl;have e:extChartAt B3 (a t) ∘ a ∘ (extChartAt 𝓘(O,O) t).symm=λτ=>(a τ).down.1:=rfl;rw[c,d,e];rfl
lemma Na (e:ah (n:=3) (M:=Zb.{u}))(v y:X)(R:O)(c:R<ZK v)(g:‖y‖<=R)(M:O)(f:0<M)(d:∀z:X,‖z‖<=R->∀u:X,e.inner (Yv.{u} (L v z)) (ZP v z u) (ZP v z u)<=M^2*‖u‖^2): rD e ZO.{u} (Yv.{u} (L v y))<=bu (M*‖y‖):=by
 letI:RiemannianBundle (iT B3 (M:=Zb.{u})):= ⟨e.toRiemannianMetric⟩
 letI:iV X (iT B3 (M:=Zb.{u})):= ⟨e.inner,e.contMDiff.continuous,λ_ _ _=>rfl⟩
 let j:O->Zb.{u}:=(λt=>Yv.{u} (L v (t•y)));have i:∀t∈Icc (0:O) 1,‖t•y‖<=R:=(λt p=>(by rw[da,aG,cg p.1];have h1:=c3 p.2 (d8 y);linarith));have l:C8 (λt:O=>L v (t•y)) (Icc 0 1):= (λt p=>(by have h0:‖t•y‖<ZK v:=dg (i t p) c;exact (((ZJ v).contDiffAt (mN gf (by simpa[gg,gk] using h0))).comp t (gQ.smul gO)).contDiffWithinAt));have h:∀q∈Icc (0:O) 1,(j q).down.1=L v (q•y)+Z7:=(λq x=>(by have h1:=(Yt v (q•y) ((i q x).trans c.le)).2;have h2:=VL v;have h3:=i q x;exact Us V))
 have m:ContMDiffOn 𝓘(O,O) B3 1 j (Icc 0 1):= λt p=>by
  rw[contMDiffWithinAt_iff];refine ⟨?_,?_⟩
  . have k:Continuous (extChartAt B3 ZO.{u}).symm:=(by simp only[extChartAt,ai];exact Homeomorph.ulift.symm.continuous.comp B3.continuous_symm);exact (k.continuousOn.comp ((l.continuousOn).add gr) (λ_ _=>mem_univ _)).continuousWithinAt p
  . have B:(extChartAt 𝓘(O,O) t).symm ⁻¹' Icc (0:O) 1 ∩ Set.range 𝓘(O,O)=Icc 0 1:=(by rw[bO];simp);have F:extChartAt 𝓘(O,O) t t=t:=rfl;rw[B,F];have G:ContDiffWithinAt O 1 (λq:O=>L v (q•y)+Z7) (Icc 0 1) t:=((l t p).of_le tL).add contDiffWithinAt_const;refine G.congr_of_eventuallyEq ?_ ?_
    . filter_upwards[self_mem_nhdsWithin] with q x;exact h q x
    . exact h t p
 have K:j 0=ZO.{u}:=(by simp[j,Vb,NE]);have P:j 1=Yv.{u} (L v y):=(by simp[j]);have Z:=riemannianEDist_le_pathELength (I:=B3) m K P dY;rw[pathELength_eq_lintegral_mfderivWithin_Icc]at Z;refine Z.trans ?_
 have s:∀t∈Icc (0:O) 1,‖mfderivWithin 𝓘(O,O) B3 j (Icc 0 1) t (1:O)‖ₑ<=bu (M*‖y‖):=by
  intro t p;have h4:=(m t p).mdifferentiableWithinAt gz;have A:(mfderivWithin 𝓘(O,O) B3 j (Icc 0 1) t (1:O): X)=ZP v (t•y) y:=(by rw[Vq j (Icc 0 1) t h4,derivWithin_congr h (h t p)];have r:iM (λq:O=>q•y) y t:=(by simpa using (d4 t).smul_const y);have w:iM (λq:O=>L v (q•y)+Z7) (ZP v (t•y) y) t:=(by have hc:=(Y6 v (t•y) (Yi v (t•y) ((i t p).trans c.le)).ne').comp_hasDerivAt t r;simpa using hc.add_const Z7);exact w.hasDerivWithinAt.derivWithin (g6 e0 t p));rw[<-bv];apply bq;change ‖mfderivWithin 𝓘(O,O) B3 j (Icc 0 1) t (1:O)‖<=M*‖y‖;rw[norm_eq_sqrt_real_inner];change sqrt (e.inner (j t) (mfderivWithin 𝓘(O,O) B3 j (Icc 0 1) t 1) (mfderivWithin 𝓘(O,O) B3 j (Icc 0 1) t 1))<=M*‖y‖;have h5:e.inner (j t) (mfderivWithin 𝓘(O,O) B3 j (Icc 0 1) t 1) (mfderivWithin 𝓘(O,O) B3 j (Icc 0 1) t 1) =
   e.inner (Yv.{u} (L v (t•y))) (ZP v (t•y) y) (ZP v (t•y) y):=
   congrArg₂ (λa b:X=>e.inner (j t) a b) A A
  rw[h5];have hq:=d (t•y) (i t p) y;rw[<-cR]at hq;exact Real.sqrt_le_iff.mpr ⟨ J,hq⟩
 calc
  ∫⁻ t in Icc (0:O) 1,‖mfderivWithin 𝓘(O,O) B3 j (Icc 0 1) t (1:O)‖ₑ
   ≤ ∫⁻ _t in Icc (0:O) 1,bu (M*‖y‖):= setLIntegral_mono' measurableSet_Icc s
  _=bu (M*‖y‖):=by simp[Real.volume_Icc]
lemma Nb (h:ah (n:=3) (M:=Zb.{u}))(v y:X)(f7:0<‖y‖)(d:2*‖y‖<ZK v)(m:O)(c:0 < m)(e:∀z:X,‖z‖<=2*‖y‖->∀u:X,m^2*‖u‖^2<=h.inner (Yv.{u} (L v z)) (ZP v z u) (ZP v z u)): bu (m*‖y‖)<=rD h ZO.{u} (Yv.{u} (L v y)):=by
 letI:RiemannianBundle (iT B3 (M:=Zb.{u})):= ⟨h.toRiemannianMetric⟩
 letI:iV X (iT B3 (M:=Zb.{u})):= ⟨h.inner,h.contMDiff.continuous,λ_ _ _=>rfl⟩
 set R:=2*‖y‖;have qb:0<R:=J;have hz:R<ZK v:=d;apply le_of_forall_lt
 intro r hr;by_contra qt;push Not at qt;have hm:riemannianEDist B3 ZO.{u} (Yv.{u} (L v y))<bu (m*‖y‖):= dg qt hr;rcases exists_lt_locally_constant_of_riemannianEDist_lt hm e0 with
  ⟨γ,q9,qu,l,qa,-⟩
 let F:Zb.{u}->X:=(λq=>L (-v) (q.down.1-Z7));have j:∀x:X,‖x‖<=2*R->0<Z6 (-v) x:=(λx hx=>(by have w3:ZK v<=1/(8*(‖v‖+1)):= dp _ _;have qp:0<8*(‖v‖+1):= J;have qx:2*R<=2*(1/(8*(‖v‖+1))):= V;have qy:‖-v‖*‖x‖<=1/4:=(by rw[norm_neg];have h1:=c2 (hx.trans qx) (d8 v);have h2:‖v‖*(2*(1/(8*(‖v‖+1))))<=1/4:=(by rw[dH,<-mul_div_assoc,dB qp (Y:(0:O)<4)];nlinarith[d8 v]);exact h1.trans h2);have w4:=aM ((ce (-v) x).trans qy);unfold Z6 o;linarith[c9 (cv ‖-v‖) (cv ‖x‖)]));let q0:Set Zb.{u}:={q | ‖q.down.1-Z7‖<=2*R/\‖F q‖<=R};let A:Set O:=γ ⁻¹' q0;have k:Continuous (λq:Zb.{u}=>q.down.1-Z7):= (continuous_subtype_val.comp continuous_uliftDown).sub gq;have hf:iQ q0:=by
  have qq:iQ {q:Zb.{u} | ‖q.down.1-Z7‖<=2*R}:=isClosed_le k.norm gq;have h4:CO F {q:Zb.{u} | ‖q.down.1-Z7‖<=2*R}:=(by intro q hq;have qi:Continuous (Z6 (-v)):= (gq.add (gq.mul (innerSL O (-v)).continuous)).add (gq.mul cS);have ha:Continuous (λx:X=>x+o x•(-v)):= gF.add (cS.smul gq);have h5:iL (L (-v)) (q.down.1-Z7):= (qi.continuousAt.inv₀ (j _ hq).ne').smul ha.continuousAt;exact (ContinuousAt.comp (g:=L (-v)) (f:=λp:Zb.{u}=>p.down.1-Z7) h5 (k.continuousAt (x:=q))).continuousWithinAt);have h2:iQ ({q | ‖q.down.1-Z7‖<=2*R} ∩ (λq=>‖F q‖) ⁻¹' Iic R):= h4.norm.preimage_isClosed_of_isClosed qq isClosed_Iic;have w0:q0={q | ‖q.down.1-Z7‖<=2*R} ∩
   ({q | ‖q.down.1-Z7‖<=2*R} ∩ (λq=>‖F q‖) ⁻¹' Iic R):=by
   ext q;simp[q0]
  rw[w0];exact qq.inter h2
 have hg:iQ (A ∩ Icc 0 1):= (hf.preimage l.continuous).inter isClosed_Icc;have qc:0∈A:=(by simp only[A,mem_preimage,q0,q9,F];change ‖Z7-Z7‖<=2*R/\‖L (-v) (Z7-Z7)‖<=R;simp only[dU,db,Vb];exact ⟨ V,qb.le⟩);have G:∀i∈Icc (0:O) 1,Icc 0 i ⊆ A->‖F (γ i)‖ₑ < bu ‖y‖:=by
  intro i B hd;rcases B.1.eq_or_lt with rfl | P
  . simp only[F,q9];change ‖L (-v) (Z7-Z7)‖ₑ < bu ‖y‖;rw[dU,Vb,enorm_zero];exact ENNReal.ofReal_pos.mpr f7
  have hn:iN O 1 (F ∘ γ) (Icc 0 i):= (λt ht=>(by have hh:=hd ht;have hD:C7 (Z6 (-v)):= (gR.add (gR.mul (innerSL O (-v)).contDiff)).add (gR.mul Z3);have ha:C7 (λx:X=>x+o x•(-v)):= gS.add (Z3.smul gR);have q1:iK O 1 (L (-v)) ((γ t).down.1-Z7):= ((hD.contDiffAt.inv (j _ hh.1).ne').smul ha.contDiffAt).of_le (tL);have hj:iK O 1 (λτ=>(γ τ).down.1) t:=(by have h1:=(ho.mp (l.contMDiffAt (x:=t))).2;have h6:Set.range 𝓘(O,O)=univ:=ss;rw[h6,contDiffWithinAt_univ,bO]at h1;exact h1);exact (q1.comp t (hj.sub gO)).contDiffWithinAt));have qr:(F ∘ γ) 0=0:=(by simp[F,q9,ZO,Vb]);have qg:=enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hn P.le;rw[qr,dV]at qg;have q3:∀t∈Icc (0:O) i,‖derivWithin (F ∘ γ) (Icc 0 i) t‖ₑ<=bu m⁻¹*‖mfderiv 𝓘(O,O) B3 γ t (1:O)‖ₑ:=by
   intro t ht;have hh:=hd ht;set x:=(γ t).down.1-Z7;set z:=F (γ t);have qh:‖z‖<=R:=hh.2;have hk:‖z‖<=ZK v:=qh.trans hz.le;have s:Z6 (-v) x≠0:=(j x hh.1).ne';have hi:x=L v z:=(by simpa[dX,z,F,x] using (UJ (-v) x s).symm);have K:‖L v z‖<1/2:=(by linarith[(Yt v z hk).2,VL v]);have q4:γ t=Yv.{u} (L v z):=by
    apply ULift.ext;apply Subtype.ext
    rw[Us K,<-hi];dsimp[x];abel
   have hj:DA (λτ=>(γ τ).down.1) t:=(by have h1:=(ho.mp (l.contMDiffAt (x:=t))).2;have h6:Set.range 𝓘(O,O)=univ:=ss;rw[h6,contDiffWithinAt_univ,bO]at h1;exact h1.differentiableAt gz);have h7:DA (λτ=>(γ τ).down.1-Z7) t:=hj.sub (gJ _);have hp:=(Y6 (-v) x s).comp_hasDerivAt t h7.hasDerivAt;have qj:derivWithin (F ∘ γ) (Icc 0 i) t=ZP (-v) x (deriv (λτ=>(γ τ).down.1-Z7) t):= hp.hasDerivWithinAt.derivWithin (g6 P t ht);set w:=derivWithin (F ∘ γ) (Icc 0 i) t;have qd:deriv (λτ=>(γ τ).down.1-Z7) t=ZP v z w:=(by have qk:iO {u:X | 0<Z6 (-v) u}:=gX gq ((gq.add (gq.mul (innerSL O (-v)).continuous)).add (gq.mul cS));have qe:(λu:X=>L v (L (-v) u)) =ᶠ[nh x] id:=(by filter_upwards[mN qk (j x hh.1)] with u hu;simpa[dX] using UJ (-v) u hu.ne');have hs:(ZP v z).comp (ZP (-v) x)=bg O X:=(((Y6 v z (Yi v z hk).ne').comp x (Y6 (-v) x s)).congr_of_eventuallyEq qe.symm).unique (hasFDerivAt_id x);have h3:=gB (λev0:X →L[O] X=>ev0 (deriv (λτ=>(γ τ).down.1-Z7) t)) hs;simpa[w,qj] using h3.symm);have hb:(mfderiv 𝓘(O,O) B3 γ t (1:O): X)=ZP v z w:=by
    have ql:=(l.contMDiffAt (x:=t)).mdifferentiableAt gz;have h1:(mfderiv 𝓘(O,O) B3 γ t (1:O): X)=deriv (λτ=>(γ τ).down.1) t:=(by rw[<-mfderivWithin_univ,Vq γ univ t ql.mdifferentiableWithinAt,derivWithin_univ]);rw[h1,<-qd]
    exact (by
     simpa using hj.hasDerivAt.sub_const Z7 :
     iM (λτ=>(γ τ).down.1-Z7) (deriv (λτ=>(γ τ).down.1) t) t).deriv.symm
   rw[<-bv,<-bv,<-ENNReal.ofReal_mul J];apply bq;change ‖w‖<=m⁻¹*‖mfderiv 𝓘(O,O) B3 γ t (1:O)‖
   conv_rhs=>rw[norm_eq_sqrt_real_inner]
   change ‖w‖<=m⁻¹*sqrt (h.inner (γ t) (mfderiv 𝓘(O,O) B3 γ t 1) (mfderiv 𝓘(O,O) B3 γ t 1));have w1:h.inner (γ t) (mfderiv 𝓘(O,O) B3 γ t 1) (mfderiv 𝓘(O,O) B3 γ t 1) =
    h.inner (Yv.{u} (L v z)) (ZP v z w) (ZP v z w):=
    (congrArg₂ (λa b:X=>h.inner (γ t) a b) hb hb).trans (by rw[q4])
   rw[w1];have hq:=e z qh w;rw[<-cR]at hq;have qo:=aH hq;rw[dy,dJ c];linarith
  have q5:∫⁻ t in Icc 0 i,‖derivWithin (F ∘ γ) (Icc 0 i) t‖ₑ<=bu m⁻¹*pathELength B3 γ 0 1:=by
   calc
    ∫⁻ t in Icc 0 i,‖derivWithin (F ∘ γ) (Icc 0 i) t‖ₑ
     ≤ ∫⁻ t in Icc 0 i,bu m⁻¹*‖mfderiv 𝓘(O,O) B3 γ t (1:O)‖ₑ := setLIntegral_mono' measurableSet_Icc q3
    _=bu m⁻¹*∫⁻ t in Icc 0 i,‖mfderiv 𝓘(O,O) B3 γ t (1:O)‖ₑ := lintegral_const_mul' _ _ br
    _<=bu m⁻¹*∫⁻ t in Icc 0 1,‖mfderiv 𝓘(O,O) B3 γ t (1:O)‖ₑ:=by gcongr;exact B.2
    _=bu m⁻¹*pathELength B3 γ 0 1:=by congr 1;exact (pathELength_eq_lintegral_mfderiv_Icc (I:=B3) (γ:=γ) (a:=0) (b:=1)).symm
  have q6:bu m⁻¹*pathELength B3 γ 0 1<bu ‖y‖:=by
   have hv:(0:ℝ≥0∞)<bu m⁻¹:=ENNReal.ofReal_pos.mpr J;have q7:=ENNReal.mul_lt_mul_right hv.ne' br qa;refine q7.trans_eq ?_
   rw[<-ENNReal.ofReal_mul J];congr 1;field_simp[c.ne']
  exact dg (qg.trans q5) q6
 have hw:Icc (0:O) 1 ⊆ A:=by
  apply hg.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset qc
  intro i B hd;have q8:=G i ⟨B.1,B.2.le⟩ hd;have qv:‖F (γ i)‖<‖y‖:=(by rw[<-bv]at q8;exact (ENNReal.ofReal_lt_ofReal_iff f7).mp q8);have Z:‖F (γ i)‖<R:=V;have h0:‖(γ i).down.1-Z7‖<2*R:=(by have hh:=hd ⟨B.1,hJ⟩;have qn:(γ i).down.1-Z7=L v (F (γ i)):=(by simpa[dX,F] using (UJ (-v) _ (j _ hh.1).ne').symm);rw[qn];linarith[(Yt v (F (γ i)) (Z.le.trans hz.le)).2]);let w2:Set Zb.{u}:={q | ‖q.down.1-Z7‖<2*R/\‖F q‖<R};have qf:w2∈nh (γ i):=by
   have h1:=(mN (gX k.norm gq)) h0;have qi:Continuous (Z6 (-v)):= (gq.add (gq.mul (innerSL O (-v)).continuous)).add (gq.mul cS);have ha:Continuous (λx:X=>x+o x•(-v)):= gF.add (cS.smul gq);have h5:iL (L (-v)) ((γ i).down.1-Z7):= (qi.continuousAt.inv₀ (j _ h0.le).ne').smul ha.continuousAt;have hy:iL F (γ i):=
    ContinuousAt.comp (g:=L (-v)) (f:=λp:Zb.{u}=>p.down.1-Z7) h5 (k.continuousAt (x:=γ i))
   exact eV h1 (hy.norm.preimage_mem_nhds (ga Z))
  exact l.continuous.continuousWithinAt (mem_of_superset qf λq hq=>⟨hq.1.le,hq.2.le⟩)
 have hc:=G 1 ⟨dY,hJ⟩ hw;have hl:‖y‖<=ZK v:=V;have qs:F (Yv.{u} (L v y))=y:=(by have K:‖L v y‖<1/2:=(by linarith[(Yt v y hl).2,VL v]);dsimp[F];rw[Us K,gC];exact UJ v y (Yi v y hl).ne');rw[qu,qs,<-bv]at hc;exact lt_irrefl _ hc
lemma R7 (k:ah (n:=3) (M:=Zb.{u}))(c:Zb.{u}->O)(g:O)(i:0<g)(m:∀x:Zb.{u},∀a b:iT B3 x,k.inner x a b=c x*UD.inner x a b)(v:X)(y:X)(f7:0<‖y‖)(d:2*‖y‖<ZK v)(h:O)(l:0<=h)(j:h<=1/16)(f:∀z:X,‖z‖<=2*‖y‖->|c (Yv.{u} (L v z))/g*Ye v z-1|<=h)(e:∀z:X,‖z‖<=2*‖y‖->|YF (L v z)|<=h): |(rD k ZO.{u} (Yv.{u} (L v y))).toReal/sqrt g-‖y‖|<=4*h*‖y‖:=by
 set F:O:=sqrt (1-3*h);set G:O:=sqrt (1+3*h);have t:0<1-3*h:=V;have q:0<F:=aJ.mpr t;have r:0<G:=aJ.mpr V;have h2:1-3*h<=F:=(by have A:(1-3*h)^2<=F^2:=(by rw[aK t.le];nlinarith);nlinarith[q]);have h3:G<=1+3*h:=(by have A:G^2<=(1+3*h)^2:=(by rw[aK (V:0<=1+3*h)];nlinarith);nlinarith[r])
 have s:=Na k v y (2*‖y‖) d V (G*sqrt g) (ca r (aJ.mpr i)) (λz hz w=>by
  have hq:=(SU k c g i m v d l j f e hz w).2;have A:(G*sqrt g)^2=(1+3*h)*g:=(by rw[cR,aK (V:0<=1+3*h),aK i.le]);rw[A];exact hq)
 have B:=Nb k v y f7 d (F*sqrt g) (ca q (aJ.mpr i)) (λz hz w=>by
  have hq:=(SU k c g i m v d l j f e hz w).1;have A:(F*sqrt g)^2=(1-3*h)*g:=(by rw[cR,aK t.le,aK i.le]);rw[A];exact hq)
 have R:rD k ZO.{u} (Yv.{u} (L v y))≠⊤:=ne_top_of_le_ne_top br s;have K:F*sqrt g*‖y‖ <=
  (rD k ZO.{u} (Yv.{u} (L v y))).toReal:=by
  have h1:=bt R B;rwa[bs J]at h1
 have P:(rD k ZO.{u} (Yv.{u} (L v y))).toReal<=G*sqrt g*‖y‖:=(by have h1:=bt br s;rwa[bs J]at h1);have p:0<sqrt g:=aJ.mpr i;have Z:F*‖y‖ <=
  (rD k ZO.{u} (Yv.{u} (L v y))).toReal/sqrt g:=by
  rw[dJ p];linarith
 have h0 :
  (rD k ZO.{u} (Yv.{u} (L v y))).toReal/sqrt g<=G*‖y‖:=by
  rw[dI p];linarith
 rw[cs];constructor <;> nlinarith
structure Z2 where
 v:X
 f8:O
 f9:0<f8
 fi:f8<=ZK v
 f0:Q
 fm:Q
 fa:Q
 ff:C8 f0 (gi 0 f8)
 Fi:∀y∈gi (0:X) f8,0<f0 y
 fH:f0 0=1
 fY:fderiv O f0 0=0
 F5:∀y∈gi (0:X) f8,y≠0->C9 fm y
 FK:∀y∈gi (0:X) f8,y≠0->0<fm y
 fE:∀y:X,fa y=(1/2:O)*(fm y)^2
 xU:∀y∈gi (0:X) f8,y≠0->∑i:T,∑j:T,YE v y i j*W i fa y*W j fa y=2*fa y*f0 y
 xy:∀y∈gi (0:X) f8,y≠0->(1+YF (L v y))⁻¹*(∑i:T,W i (λz=>∑j:T,ZQ v z i j*W j fa z) y)+(1/2:O)*(f0 y)⁻¹*(∑i:T,∑j:T,YE v y i j*W i f0 y*W j fa y)=3*f0 y
 Fk:∀y:X,0<‖y‖->2*‖y‖<f8->∀ ε:O,0<=ε->ε<=1/16->(∀z:X,‖z‖<=2*‖y‖->|f0 z-1|<=ε)->(∀z:X,‖z‖<=2*‖y‖->|YF (L v z)|<=ε)->|fm y-‖y‖|<=4*ε*‖y‖
lemma MR (p:ah (n:=3) (M:=Zb.{u}))(c:Zb.{u}->O)(f:O)(e:0<f)(fp:∀q:Zb.{u},0<c q)(m:∀q:Zb.{u},∀a b:iT B3 q,p.inner q a b=c q*UD.inner q a b)(s:C8 (λx=>c (Yv.{u} x)/f) (gi 0 (1/2:O))){x:X}(r:‖x‖<1/2)(v:0<rD p ZO.{u} (Yv.{u} x))(A:rD p ZO.{u} (Yv.{u} x)≠⊤)(B:ContMDiffAt B3 𝓘(O,O) ∞ (λq=>(rD p ZO.{u} q).toReal) (Yv.{u} x))(j:OMA.S_mo_440115.normSqGradient p (λq=>(rD p ZO.{u} q).toReal) (Yv.{u} x)=1)(i:OMA.S_mo_440115.laplacian p (λq=>(rD p ZO.{u} q).toReal) (Yv.{u} x)=((3:ℕ)-1:O)/(rD p ZO.{u} (Yv.{u} x)).toReal):
 let cFlat:=λu:X=>c (Yv.{u} u)/f
 let d:=λu:X =>
  (rD p ZO.{u} (Yv.{u} u)).toReal/sqrt f
 let g:=λu:X=>(1/2:O)*(d u)^2
 C9 d x/\0<d x /\
 (∑k:T,∑l:T,Uo x k l*W k g x*W l g x=2*g x*cFlat x) /\
 (∑k:T,W k (λu=>sqrt (cFlat u)*(1+YF u)*∑l:T,Uo u k l*W l g u) x=3*sqrt (cFlat x)*(1+YF x)*cFlat x):=by
 intro cFlat d g;have F:0<(x+Z7) 0:=(by have h2:=(aM (gm x 0)).1;simp only[go,Ux];linarith);have h6:Set.range B3∈nh (x+Z7):= Ve F
 have hs:C9 (λz:X =>
  (rD p ZO.{u}
   ((extChartAt B3 ZO.{u}).symm z)).toReal) (x+Z7):=by
  have h1:=(ho.mp B).2;have h4:extChartAt B3 (Yv.{u} x) (Yv.{u} x)=x+Z7:=(by rw[Y3,Us r]);rw[h4]at h1;exact h1.contDiffAt h6
 have K:C9 d x:=(hs.comp x (gQ.add gO)).div_const (sqrt f);have R:0<d x:=dN (ENNReal.toReal_pos v.ne' A) (aJ.mpr e)
 let hk:Q:=λz=>(rD p ZO.{u}
  ((extChartAt B3 ZO.{u}).symm z)).toReal
 have h0:∀(k:T) (u:X),W k hk (u+Z7)=sqrt f*W k d u:=λk u=>by
  have h7:(λw=>hk (w+Z7))=λw=>sqrt f*d w:=(funext λw=>(by dsimp[hk,d,Yv];field_simp[(aJ.mpr e).ne']));have qd:fderiv O (λw=>hk (w+Z7)) u=fderiv O hk (u+Z7):= bR Z7;rw[W,<-qd,h7];by_cases hd:DA d u
  . exact Zl (sqrt f) hd
  . have qe:¬DA (λw=>sqrt f*d w) u:=(λh=>(by have h1:d=λw=>(sqrt f)⁻¹*(sqrt f*d w):=(by ext w;field_simp[(aJ.mpr e).ne']);rw[h1]at hd;exact hd (h.const_mul _)));simp[W,fderiv_zero_of_not_differentiableAt hd,fderiv_zero_of_not_differentiableAt qe]
 have G:∀u:X,0<cFlat u:=(λu=>dN (fp _) e);have ha:∀z:X,c ((extChartAt B3 ZO.{u}).symm z)=f*cFlat (z-Z7):=
  λz=>by dsimp[cFlat,Yv];rw[sub_add_cancel];field_simp[e.ne']
 have h3:∑k:T,∑l:T,Uo x k l*W k d x*W l d x=cFlat x:=by
  unfold OMA.S_mo_440115.normSqGradient at j;have h4:extChartAt B3 (Yv.{u} x) (Yv.{u} x)=x+Z7:=(by rw[Y3,Us r]);have hi:OMA.S_mo_440115.chartCoefficients p (Yv.{u} x) (x+Z7)=(f*cFlat x)•Qn x:=(by rw[VI p c m (Yv.{u} x) F,gC];have :c ((extChartAt B3 (Yv.{u} x)).symm (x+Z7))=f*cFlat x:=(by simpa[gC] using ha (x+Z7));rw[this]);have ht:(OMA.S_mo_440115.chartCoefficients p (Yv.{u} x) (x+Z7))⁻¹=(f*cFlat x)⁻¹•Uo x:=(by rw[hi,PX (ca e (G x)).ne']);have hb:∀k:T,OMA.S_mo_440115.coordDeriv k
   (λy=>(rD p ZO.{u}
    ((extChartAt B3 (Yv.{u} x)).symm y)).toReal) (x+Z7) =
   sqrt f*W k d x:=λk=>by
   rw[US F];exact h0 k x
  simp only[h4,ht,hb,bK,eL]at j;have hc:sqrt f*sqrt f=f:=aR e.le;have hv:∑k:T,∑l:T,(f*cFlat x)⁻¹*Uo x k l*(sqrt f*W k d x)*(sqrt f*W l d x)=(cFlat x)⁻¹*∑k:T,∑l:T,Uo x k l*W k d x*W l d x:=by
   rw[eG];apply sC;intro k _;rw[eG];apply sC;intro l _;have q9:=e.ne';have qa:=(G x).ne'
   calc
    (f*cFlat x)⁻¹*Uo x k l*(sqrt f*W k d x) *
     (sqrt f*W l d x)
     = (f*cFlat x)⁻¹*(sqrt f*sqrt f)*(Uo x k l*W k d x*W l d x):=by ring
    _=(f*cFlat x)⁻¹*f*(Uo x k l*W k d x*W l d x):=by rw[hc]
    _=(cFlat x)⁻¹*(Uo x k l*W k d x*W l d x):=by field_simp[q9,qa]
  rw[hv]at j;have q4:=gB (λt=>cFlat x*t) j;rw[<-ee,dx (G x).ne',e9,ea]at q4;exact q4
 have P:∀u:X,DA d u->∀k:T,W k g u=d u*W k d u:=(λu hu k=>(by have hw:=(hu.hasFDerivAt.pow 2).const_mul (1/2:O);change (fderiv O g u) (es k)=_;rw[hw.fderiv];simp only[b9,eL,W];ring));have hf:∑k:T,∑l:T,Uo x k l*W k g x*W l g x=2*g x*cFlat x:=(by simp_rw[P x (dA K)];have hx:∑k:T,∑l:T,Uo x k l*(d x*W k d x)*(d x*W l d x)=(d x)^2*∑k:T,∑l:T,Uo x k l*W k d x*W l d x:=(by rw[eG];apply sC;intro k _;rw[eG];apply sC;intro l _;ring);rw[hx,h3];dsimp[g];ring);let Vk:T->Q:=(λk u=>sqrt (cFlat u)*(1+YF u)*∑l:T,Uo u k l*W l d u);have h5:∀k:T,DA (Vk k) x:=(λk=>(by have q5:C9 cFlat x:=s.contDiffAt (mN gf (by simpa[gg,gk] using r));have hl:=VX (dA q5) (G x).ne';have g2:DA (λu=>1+YF u) x:=(gJ _).add ((dF YP) x);exact (hl.mul g2).mul (gL λl _=>(SZ x k l).mul (YN K l))));have hj:∑k:T,W k (Vk k) x=2*sqrt (cFlat x)*(1+YF x)*cFlat x/d x:=by
  unfold OMA.S_mo_440115.laplacian at i;have h4:extChartAt B3 (Yv.{u} x) (Yv.{u} x)=x+Z7:=(by rw[Y3,Us r]);have hg:∀z:X,0<z 0 ->
   sqrt (OMA.S_mo_440115.chartCoefficients p (Yv.{u} x) z).det=(f*cFlat (z-Z7))*sqrt (f*cFlat (z-Z7))*(1+YF (z-Z7)):= λz hz=>by
   rw[VI p c m (Yv.{u} x) hz,Mx];have :c ((extChartAt B3 (Yv.{u} x)).symm z)=f*cFlat (z-Z7):= ha z;rw[this];have Z:0<f*cFlat (z-Z7):= ca e (G _);rw[aQ (cE Z.le 3),aO (ZF _).le,(rr:(f*cFlat (z-Z7))^3=(f*cFlat (z-Z7))^2*(f*cFlat (z-Z7))),aQ sN,aO Z.le]
  have hm:∀k:T,
   (λz=>sqrt (OMA.S_mo_440115.chartCoefficients p (Yv.{u} x) z).det *
    ∑l:T,((OMA.S_mo_440115.chartCoefficients p (Yv.{u} x) z)⁻¹) k l*OMA.S_mo_440115.coordDeriv l
     (λw=>(rD p ZO.{u}
      ((extChartAt B3 (Yv.{u} x)).symm w)).toReal) z) =ᶠ[nh (x+Z7)]
   (λz=>f*Vk k (z-Z7)):= λk=>by
   have q6:iO {z:X | 0<z 0}:=gX gq (ep (0:T)).continuous;filter_upwards[mN q6 F] with z hz;rw[hg z hz,VI p c m (Yv.{u} x) hz];have qb:c ((extChartAt B3 (Yv.{u} x)).symm z)=f*cFlat (z-Z7):= ha z;have Z:0<f*cFlat (z-Z7):= ca e (G _);rw[qb,PX Z.ne'];simp only[bK,eL];have hb:∀l:T,OMA.S_mo_440115.coordDeriv l
    (λw=>(rD p ZO.{u}
     ((extChartAt B3 (Yv.{u} x)).symm w)).toReal) z =
    sqrt f*W l d (z-Z7):= λl=>by
    rw[US hz];change W l hk z=sqrt f*W l d (z-Z7);simpa[sub_add_cancel] using h0 l (z-Z7)
   simp_rw[hb,aQ e.le];have hc:sqrt f*sqrt f=f:=aR e.le;dsimp[Vk];rw[eG,eG,eG];apply sC;intro l _;have qf:=Z.ne'
   calc
    f*cFlat (z-Z7)*(sqrt f*sqrt (cFlat (z-Z7))) *
     (1+YF (z-Z7)) *
     ((f*cFlat (z-Z7))⁻¹*Uo (z-Z7) k l*(sqrt f*W l d (z-Z7)))
     = (f*cFlat (z-Z7)*(f*cFlat (z-Z7))⁻¹)*(sqrt f*sqrt f)*(sqrt (cFlat (z-Z7))*(1+YF (z-Z7))*(Uo (z-Z7) k l*W l d (z-Z7))):=by ring
    _=f*(sqrt (cFlat (z-Z7))*(1+YF (z-Z7))*(Uo (z-Z7) k l*W l d (z-Z7))):=by rw[dx qf,e9,hc]
  have hn:∑k:T,OMA.S_mo_440115.coordDeriv k (λz =>
   sqrt (OMA.S_mo_440115.chartCoefficients p (Yv.{u} x) z).det *
    ∑l:T,((OMA.S_mo_440115.chartCoefficients p (Yv.{u} x) z)⁻¹) k l*OMA.S_mo_440115.coordDeriv l
     (λw=>(rD p ZO.{u}
      ((extChartAt B3 (Yv.{u} x)).symm w)).toReal) z) (x+Z7) =
   f*∑k:T,W k (Vk k) x:=by
   rw[eG];apply sC;intro k _;rw[US F,Z1 (hm k)];have q0:DA (λz:X=>Vk k (z-Z7)) (x+Z7):=(by have h1:DA (λz:X=>z-Z7) (x+Z7):= gK.sub (gJ Z7);have h2:DA (Vk k) ((λz:X=>z-Z7) (x+Z7)):=(by simpa[gC] using h5 k);exact h2.comp (x+Z7) h1);rw[Zl f q0];congr 1;have h7:fderiv O (λz=>Vk k (z-Z7)) (x+Z7)=fderiv O (Vk k) x:=(by have h1:fderiv O (λz=>Vk k (z+(-Z7))) (x+Z7)=fderiv O (Vk k) (x+Z7+(-Z7)):= bR (-Z7);simpa[dS,add_assoc] using h1);unfold W;rw[h7]
  simp only[h4]at i;rw[hn,hg (x+Z7) F,gC]at i;have hp:0<f*cFlat x*sqrt (f*cFlat x)*(1+YF x):= ca (ca (ca e (G x)) (aJ.mpr (ca e (G x)))) (ZF x);have q7:(rD p ZO.{u} (Yv.{u} x)).toReal=sqrt f*d x:=(by dsimp[d];field_simp[(aJ.mpr e).ne']);rw[q7,(Y:((3:ℕ)-1:O)=2),div_eq_iff hp.ne',aQ e.le]at i;have hq:=(aJ.mpr e).ne';have hc:sqrt f*sqrt f=f:=aR e.le;have hy:f*∑k:T,W k (Vk k) x=f*(2*sqrt (cFlat x)*(1+YF x)*cFlat x/d x):=(by rw[i];field_simp[hq,R.ne']);exact iw e.ne' hy
 have hh:∑k:T,W k (λu=>sqrt (cFlat u)*(1+YF u)*∑l:T,Uo u k l*W l g u) x=3*sqrt (cFlat x)*(1+YF x)*cFlat x:=by
  have q8:∀k:T,(λu=>sqrt (cFlat u)*(1+YF u)*∑l:T,Uo u k l*W l g u) =ᶠ[nh x] λu=>d u*Vk k u:=λk=>by
   have qg:iK O 1 d x:=K.of_le tL;filter_upwards[qg.eventually ss] with u hu;simp_rw[P u (hu.differentiableAt gz)];dsimp[Vk];rw[eG,eG,eG];apply sC;intro l _;ring
  have hr:∀k:T,W k (λu=>sqrt (cFlat u)*(1+YF u)*∑l:T,Uo u k l*W l g u) x=W k d x*Vk k x+d x*W k (Vk k) x:=(λk=>(by rw[Z1 (q8 k),Z8 (dA K) (h5 k)]));simp_rw[hr,eo,<-eG];rw[hj];have q1:∑k:T,W k d x*Vk k x=sqrt (cFlat x)*(1+YF x)*cFlat x:=(by dsimp[Vk];have hx:∑k:T,W k d x*(sqrt (cFlat x)*(1+YF x)*∑l:T,Uo x k l*W l d x)=sqrt (cFlat x)*(1+YF x)*∑k:T,∑l:T,Uo x k l*W k d x*W l d x:=(by rw[eG];apply sC;intro k _;rw[eG,eG,eG];apply sC;intro l _;ring);rw[hx,h3]);rw[q1];field_simp[R.ne'];ring
 exact ⟨K,R,hf,hh⟩
lemma Mz {v:X}{cFlat wFlat:Q}{y:X}(c:‖y‖<=ZK v)(b:C9 wFlat (L v y))(a:∑k:T,∑l:T,Uo (L v y) k l*W k wFlat (L v y)*W l wFlat (L v y)=2*wFlat (L v y)*cFlat (L v y)): ∑i:T,∑j:T,YE v y i j*W i (λz=>wFlat (L v z)) y*W j (λz=>wFlat (L v z)) y=2*wFlat (L v y)*(cFlat (L v y)*Ye v y):=by
 have t:Z6 v y≠0:=(Yi v y c).ne';have r:Ye v y≠0:=ii 2 (dv t);have f:=Y6 v y t;have u:∀i:T,W i (λz=>wFlat (L v z)) y=∑k:T,W k wFlat (L v y)*Zz v y k i:=(λi=>(by rw[Pv (dA b) f.differentiableAt,f.fderiv];rfl));simp_rw[u];rw[SY v y c];set e:=Zz v y;set A:=Uo (L v y);set d:=(λk=>W k wFlat (L v y));have s:∀k p:T,∑i:T,e k i*e p i=if k=p then Ye v y else 0:=(by intro k p;have h:=i8 (i8 (Ul v y t) k) p;simpa[bL,bK,bJ,eL] using h);have m:∑i:T,∑j:T,((Ye v y)⁻¹•(eᵀ * A*e)) i j*(∑k:T,d k*e k i)*(∑l:T,d l*e l j)=(Ye v y)⁻¹*∑p:T,∑q:T,A p q*(∑k:T,d k*(∑i:T,e k i*e p i))*(∑l:T,d l*(∑j:T,e l j*e q j)):=(by simp only[bK,bL,bI,eL,eJ];ring);rw[m];simp_rw[s]
 have g:∀p:T,∑k:T,d k*(if k=p then Ye v y else 0)=d p*Ye v y:=λp=>by
  rw[ak p];· simp
  . intro k _ w;simp[w]
  . intro x;exact (x (eE p)).elim
 simp_rw[g];have n:(Ye v y)⁻¹*∑p:T,∑q:T,A p q*(d p*Ye v y)*(d q*Ye v y)=Ye v y*∑p:T,∑q:T,A p q*d p*d q:=(by rw[eG,eG];apply sC;intro p _;rw[eG,eG];apply sC;intro q _;field_simp[r]);rw[n,a];ring
lemma PU {v:X}{z:X}(f:‖z‖<=ZK v){e c:Q}(fp:0<e (L v z))(g:C9 c (L v z))(a:T): sqrt (e (L v z)*Ye v z)*∑b:T,ZQ v z a b*W b (λu=>c (L v u)) z=∑k:T,((Z6 v z)⁻¹*Zz v z k a)*(sqrt (e (L v z))*(1+YF (L v z))*∑l:T,Uo (L v z) k l*W l c (L v z)):=by
 have j:0<Z6 v z:=Yi v z f;have t:Z6 v z≠0:=j.ne';have w:Ye v z≠0:=ii 2 (dv t);have m:=Y6 v z t;have x:∀b:T,W b (λu=>c (L v u)) z=∑l:T,W l c (L v z)*Zz v z l b:=(λb=>(by rw[Pv (dA g) m.differentiableAt,m.fderiv];rfl));have r:sqrt (e (L v z)*Ye v z)=sqrt (e (L v z))*(Z6 v z)⁻¹:=(by dsimp[Ye];rw[aQ fp.le,aO (ds.mpr j).le]);have y:∀b:T,ZQ v z a b=(1+YF (L v z))*YE v z a b:=(λb=>(by dsimp[YE];rw[mul_inv_cancel_left₀ (ZF _).ne']));rw[r];simp_rw[y,x];rw[SY v z f];set i:=Zz v z;set F:=Uo (L v z);set d:=(λl=>W l c (L v z));set P:=1+YF (L v z);set n:=Ye v z;have A:∀l q:T,∑b:T,i l b*i q b=if l=q then n else 0:=(by intro l q;have h:=i8 (i8 (Ul v z t) l) q;simpa[bL,bK,bJ,eL,i,n] using h);have B:∑b:T,P*(n⁻¹•(iᵀ * F*i)) a b*(∑l:T,d l*i l b)=P*n⁻¹*∑k:T,i k a*∑q:T,F k q*(∑l:T,d l*∑b:T,i l b*i q b):=(by simp only[bK,bL,bI,eL,eJ];ring);rw[B];simp_rw[A]
 have s:∀q:T,∑l:T,d l*(if l=q then n else 0)=d q*n:=λq=>by
  rw[ak q];· simp
  . intro l _ G;simp[G]
  . intro K;exact (K (eE q)).elim
 simp_rw[s];have p:P*n⁻¹*∑k:T,i k a*∑q:T,F k q*(d q*n)=P*∑k:T,i k a*∑q:T,F k q*d q:=(by rw[eG,eG];apply sC;intro k _;rw[eG,eG,eG,eG];apply sC;intro q _;field_simp[w]);rw[p,eG,eG];apply sC;intro k _;ring
lemma My {v:X}{f8:O}(fi:f8<=ZK v){cFlat wFlat:Q}(e:∀y∈gi (0:X) f8,C9 cFlat (L v y))(c:∀y∈gi (0:X) f8,0<cFlat (L v y))(d:∀y∈gi (0:X) f8,y≠0->C9 wFlat (L v y)){y:X}(g:y∈gi (0:X) f8)(n:y≠0)(f:∑k:T,W k (λu=>sqrt (cFlat u)*(1+YF u)*∑l:T,Uo u k l*W l wFlat u) (L v y)=3*sqrt (cFlat (L v y))*(1+YF (L v y))*cFlat (L v y)):
 let f0:=(λz=>cFlat (L v z)*Ye v z);let fa:=(λz=>wFlat (L v z))
 (1+YF (L v y))⁻¹*(∑i:T,W i (λz=>∑j:T,ZQ v z i j*W j fa z) y)+(1/2:O)*(f0 y)⁻¹*(∑i:T,∑j:T,YE v y i j*W i f0 y*W j fa y)=3*f0 y:=by
 intro f0 fa;have hh:‖y‖<f8:=(by simpa[gg,gk] using g);have G:‖y‖<ZK v:=dh hh fi;have Z:0<Z6 v y:=Yi v y G.le;have hD:Z6 v y≠0:=Z.ne';let p:T->Q:=(λk u=>sqrt (cFlat u)*(1+YF u)*∑l:T,Uo u k l*W l wFlat u);let t:T->Q:=(λa z=>sqrt (f0 z)*∑b:T,ZQ v z a b*W b fa z)
 have K:∀a:T,t a =ᶠ[nh y] λz=>∑k:T,((Z6 v z)⁻¹*Zz v z k a)*p k (L v z):= λa=>by
  have hi:iO (gi (0:X) f8 \ {0}):= gf.sdiff isClosed_singleton;filter_upwards[mN hi ⟨g,n⟩] with z hz;have hj:‖z‖<f8:=(by simpa[gg,gk] using hz.1);exact PU (hj.le.trans fi) (c z hz.1) (d z hz.1 hz.2) a
 have q:∀k:T,DA (p k) (L v y):= (λk=>(by have h2:=VX (dA (e y g)) (c y g).ne';have hc:DA (λu=>1+YF u) (L v y):= (gJ _).add ((dF YP) _);exact (h2.mul hc).mul (gL λl _=>(SZ (L v y) k l).mul (YN (d y g n) l))));have r:y∈gi (0:X) (ZK v):=(by simpa[gg,gk] using G);have M:C9 (L v) y:=(ZJ v).contDiffAt (mN gf r);have P:∀k a:T,DA (λz=>(Z6 v z)⁻¹*Zz v z k a) y:=(λk a=>(by have h5:=(VV v y).differentiableAt.inv hD;have hl:(λz=>Zz v z k a) =ᶠ[nh y] λz=>(fderiv O (L v) z (es a)) k:=(by filter_upwards[mN gf r] with z hz;have he:‖z‖<=ZK v:=(by have h:=mB' hz;rw[gk]at h;exact h.le);rw[(Y6 v z (Yi v z he).ne').fderiv];rfl);have hs:iK O 1 (fderiv O (L v)) y:=M.fderiv_right (m:=1) (tL);have h6:DA (λz=>Zz v z k a) y:=(by have h0:DA (λz=>fderiv O (L v) z (es a)) y:=(hs.differentiableAt gz).clm_apply (gJ _);have h1:DA (λz=>(fderiv O (L v) z (es a)) k) y:=(dP k).comp y h0;exact h1.congr_of_eventuallyEq hl);exact h5.mul h6));have w:∑a:T,W a (t a) y=3*sqrt (f0 y)*(1+YF (L v y))*f0 y:=by
  have x:=Y6 v y hD
  have hf:∀a:T,W a (t a) y=∑k:T,(W a (λz=>(Z6 v z)⁻¹*Zz v z k a) y*p k (L v y)+((Z6 v y)⁻¹*Zz v y k a)*∑m:T,W m (p k) (L v y)*Zz v y m a):= λa=>by
   rw[Z1 (K a),YT]
   . apply sC;intro k _
     have h3:DA (λz=>p k (L v z)) y:=(q k).comp y x.differentiableAt;rw[Z8 (P k a) h3,Pv (q k) x.differentiableAt,x.fderiv];rfl
   . intro k _;exact (P k a).mul ((q k).comp y x.differentiableAt)
  simp_rw[hf,eo];have R:∑a:T,∑k:T,W a (λz=>(Z6 v z)⁻¹*Zz v z k a) y*p k (L v y)=0:=(by rw[eB];apply ez;intro k _;rw[<-eH,Pc v y G k,e6]);rw[R,e8];have ht:∀k m:T,∑a:T,Zz v y k a*Zz v y m a=if k=m then Ye v y else 0:=(by intro k m;have h:=i8 (i8 (Ul v y hD) k) m;simpa[bL,bK,bJ,eL] using h);have h7:∑a:T,∑k:T,((Z6 v y)⁻¹*Zz v y k a)*(∑m:T,W m (p k) (L v y)*Zz v y m a)=(Z6 v y)⁻¹*Ye v y*∑k:T,W k (p k) (L v y):=by
   have hv:∑a:T,∑k:T,((Z6 v y)⁻¹*Zz v y k a)*(∑m:T,W m (p k) (L v y)*Zz v y m a)=(Z6 v y)⁻¹*∑k:T,∑m:T,W m (p k) (L v y)*(∑a:T,Zz v y k a*Zz v y m a):=(by simp only[eJ];ring);rw[hv];simp_rw[ht];rw[ee];congr 1;rw[eG];apply sC;intro k _
   rw[ak k];· simp[ed]
   . intro m _ hm;simp[hm.symm]
   . intro hk;exact (hk (eE k)).elim
  rw[h7,f];have h4:sqrt (f0 y)=sqrt (cFlat (L v y))*(Z6 v y)⁻¹:=(by dsimp[f0,Ye];rw[aQ (c y g).le,aO (ds.mpr Z).le]);rw[h4];dsimp[f0,Ye];ring
 have s:0<f0 y:=ca (c y g) (cw (ds.mpr Z));have A:0<sqrt (f0 y):= aJ.mpr s;have F:DA f0 y:=(by have h5:=((VV v y).differentiableAt.inv hD).pow 2;exact ((dA (e y g)) |>.comp y (Y6 v y hD).differentiableAt).mul h5);have ha:=VX F s.ne';have hn:∀i:T,DA (λz=>∑j:T,ZQ v z i j*W j fa z) y:=(λi=>gL λj _=>(dA ((SJ v i j).contDiffAt (mN gf r))).mul (YN ((d y g n).comp y M) j));have B:∀i:T,W i (λz=>sqrt (f0 z)) y=(1/2:O)*(f0 y)⁻¹*sqrt (f0 y)*W i f0 y:=(λi=>(by have hd:=(aS s.ne').comp_hasFDerivAt y F.hasFDerivAt;change (fderiv O (sqrt ∘ f0) y) (es i)=_;rw[hd.fderiv];simp only[b9,eL];change 1/(2*sqrt (f0 y))*W i f0 y=_;field_simp[A.ne',s.ne'];rw[aK s.le];dsimp[f0];ring));have hb:∑i:T,W i (t i) y=sqrt (f0 y)*(1+YF (L v y))*((1+YF (L v y))⁻¹*(∑i:T,W i (λz=>∑j:T,ZQ v z i j*W j fa z) y)+(1/2:O)*(f0 y)⁻¹*(∑i:T,∑j:T,YE v y i j*W i f0 y*W j fa y)):=by
  have hp:∀i:T,W i (t i) y=(1/2:O)*(f0 y)⁻¹*sqrt (f0 y)*W i f0 y*(∑j:T,ZQ v y i j*W j fa y)+sqrt (f0 y)*W i (λz=>∑j:T,ZQ v z i j*W j fa z) y:=(λi=>(by dsimp[t];rw[Z8 ha (hn i),B i]));simp_rw[hp,eo];have hu:∀i j:T,ZQ v y i j=(1+YF (L v y))*YE v y i j :=
   λi j=>by dsimp[YE];rw[mul_inv_cancel_left₀ (ZF _).ne']
  simp_rw[hu];have hg:=(ZF (L v y)).ne';simp only[eJ];field_simp[hg];ring
 rw[hb]at w;apply iw (ca A (ZF _)).ne';rw[w];ring
lemma Nh {cFlat:Q}{v:X}(b:C8 cFlat (gi 0 (1/2:O)))(a:cFlat 0=1)(c:∀h:X,4*⟪v,h⟫=fderiv O cFlat 0 h): fderiv O (λy=>cFlat (L v y)*Ye v y) 0=0:=by have d:DA cFlat 0:=(dA (b.contDiffAt (mN gf (gd ph))));have e:HasFDerivAt (L v) (bg O X) 0:=(by have h:=Y6 v 0 (by simp[Z6,o]);rwa[MZ]at h);have i:HasFDerivAt cFlat (fderiv O cFlat 0) (L v 0):=(by rw[Vb];exact d.hasFDerivAt);have j:HasFDerivAt (λy=>cFlat (L v y)) ((fderiv O cFlat 0).comp (bg O X)) 0:=i.comp 0 e;have l:Z6 v 0=1:=(by simp[Z6,o]);have f:=Yq (VV v 0) (by rw[l];norm_num);have g:=f.pow 2;have k:=j.mul g;change fderiv O ((λy=>cFlat (L v y))*λy=>(Z6 v y)⁻¹^2) 0=0;rw[k.fderiv];ext h';simp only[ba,b9,bd,be,bc,bh,Vb,a,eL,l,inv_one,cX,e9,smul_zero,e7,eK,eO];linarith[c h']
lemma Pf (c:ah (n:=3) (M:=Zb.{u}))(v:X)(d:O)(b:0<d): (∃a:O,0<a/\∀y:X,‖y‖<a->rD c ZO.{u} (Yv.{u} (L v y))<bu d)/\(∀q:Zb.{u},q≠ZO.{u}->0<rD c ZO.{u} q):=by
 have :T2Space (iS 3):=(by change T2Space { x:X // 0<=x 0 };infer_instance);have :T3Space (iS 3):=(by change T3Space { x:X // 0<=x 0 };infer_instance);have :iY (iS 3):=(by change iY { x:X // 0<=x 0 };infer_instance);let l:Zb.{u} ≃ₜ iS 3:=Homeomorph.ulift;have :T2Space Zb.{u}:=l.symm.t2Space;have :T3Space Zb.{u}:=l.symm.t3Space;have :iY Zb.{u}:=l.isInducing.secondCountableTopology;let :RiemannianBundle (iT B3 (M:=Zb.{u})):= ⟨c.toRiemannianMetric⟩;let :iV X (iT B3 (M:=Zb.{u})):= ⟨c.inner,c.contMDiff.continuous,λ_ _ _=>rfl⟩;constructor
 . have j:∀ᶠ q in nh ZO.{u},
    rD c ZO.{u} q<bu d :=
    eventually_riemannianEDist_lt B3 ZO.{u} (ENNReal.ofReal_pos.mpr b)
   have h:iL (λy:X=>Yv.{u} (L v y)) 0:=(by have i:=(ZJ v).continuousOn.continuousAt (mN gf (gd (VP v)));have e:Continuous (extChartAt B3 ZO.{u}).symm:=(by simp only[extChartAt,ai];exact Homeomorph.ulift.symm.continuous.comp B3.continuous_symm);exact e.continuousAt.comp (i.add gD));have m:(λy:X=>Yv.{u} (L v y)) 0=ZO.{u}:=(by simp only[Vb,NE]);have k:iR (λy:X=>Yv.{u} (L v y)) (nh 0) (nh ZO.{u}):=(by rw[<-m];exact h.tendsto);obtain ⟨a,f,g⟩:=Metric.eventually_nhds_iff.mp (k.eventually j);exact ⟨a,f,λy r=>g (by simpa[gk] using r)⟩
 . intro q p;let :EMetricSpace Zb.{u}:=EMetricSpace.ofRiemannianMetric B3 Zb.{u};exact pos_iff_ne_zero.mpr (λm=>p (edist_eq_zero.mp m).symm)
lemma NK (c:Zb.{u}->O)(b:O)(a:ContMDiff B3 𝓘(O,O) ∞ c): C8 (λx:X=>c (Yv.{u} x)/b) (gi 0 (1/2:O)):= λx hx=>by have hx_lt:‖x‖<1/2:=(by simpa[gg,gk] using hx);have d:0<(x+Z7) 0:=(by have h2:=(aM (gm x 0)).1;simp only[go,Ux];linarith);have e:=(ho.mp (a (Yv.{u} x))).2;have g:extChartAt B3 (Yv.{u} x) (Yv.{u} x)=x+Z7:=(by rw[Y3,Us hx_lt]);rw[g]at e;have f:C9 (λz:X=>c ((extChartAt B3 ZO.{u}).symm z)) (x+Z7):= e.contDiffAt (Ve d);exact ((f.comp x (gQ.add gO)).div_const b).contDiffWithinAt
lemma Q2 (c:Zb.{u}->O)(e:ah (n:=3) (M:=Zb.{u}))(j:O)(f:0<j)(g:ContMDiff B3 𝓘(O,O) ∞ c)(fp:∀q:Zb.{u},0<c q)(d:∀q:Zb.{u},∀a b:iT B3 q,e.inner q a b=c q*UD.inner q a b)(i:∀q:Zb.{u},0<rD e ZO.{u} q->rD e ZO.{u} q<bu j->q∈B3.interior Zb.{u}/\ContMDiffAt B3 𝓘(O,O) ∞ (λx=>(rD e ZO.{u} x).toReal) q/\OMA.S_mo_440115.normSqGradient e (λx=>(rD e ZO.{u} x).toReal) q=1/\OMA.S_mo_440115.laplacian e (λx=>(rD e ZO.{u} x).toReal) q=((3:ℕ)-1:O)/(rD e ZO.{u} q).toReal): Nonempty Z2:=by
 let c0:O:=c ZO.{u};have t:0<c0:=fp ZO.{u};let cFlat:Q:=(λx=>c (Yv.{u} x)/c0)
 let P:Q:=λx =>
  (rD e ZO.{u} (Yv.{u} x)).toReal/sqrt c0
 let wFlat:Q:=(λx=>(1/2:O)*(P x)^2);have s:C8 cFlat (gi 0 (1/2:O)):= NK c c0 g;have A:cFlat 0=1:=(by dsimp[cFlat];rw[NE];exact div_self t.ne');let v:X:=(1/4:O)•((InnerProductSpace.toDual O X).symm (fderiv O cFlat 0));have h0:∀h:X,4*⟪v,h⟫=fderiv O cFlat 0 h:=(λh=>(by dsimp[v];rw[bX];simp only[bT];have hd:⟪(InnerProductSpace.toDual O X).symm (fderiv O cFlat 0),h⟫=fderiv O cFlat 0 h:=ss;rw[hd];ring));obtain ⟨⟨δ₁,hδ₁_pos,hδ₁_sub⟩,hdist_pos⟩:=Pf e v j f;let f8:O:=min (ZK v) (min δ₁ (1/8:O));have f9:0<f8:=dk (VP v) (dk hδ₁_pos Y);have m:f8<=ZK v:=dn _ _;have B:f8<=δ₁:=(dp _ _).trans (dn _ _);let f0:Q:=(λy=>cFlat (L v y)*Ye v y);let fm:Q:=(λy=>P (L v y));let fa:Q:=(λy=>wFlat (L v y));have r:∀y∈gi (0:X) f8,‖L v y‖<1/2:=(λy K=>(by have p:‖y‖<f8:=(by simpa[gg,gk] using K);linarith[(Yt v y (p.le.trans m)).2,VL v]));have ff:C8 f0 (gi 0 f8):= (λy K=>(by have p:‖y‖<f8:=(by simpa[gg,gk] using K);have R:‖y‖<ZK v:=dh p m;have w:y∈gi (0:X) (ZK v):=(by simpa[gg,gk] using R);have h3:L v y∈gi (0:X) (1/2:O):=(by simpa[gg,gk] using r y K);have h6:=(ZJ v).contDiffAt (mN gf w);have hj:=s.contDiffAt (mN gf h3);have hD:C7 (Z6 v):= (gR.add (gR.mul (innerSL O v).contDiff)).add (gR.mul Z3);have h7:=(hD.contDiffAt.inv (Yi v y R.le).ne').pow 2;exact ((hj.comp y h6).mul h7).contDiffWithinAt));have Fi:∀y∈gi (0:X) f8,0<f0 y:=(λy K=>(by have p:‖y‖<f8:=(by simpa[gg,gk] using K);exact ca (dN (fp _) t) (cw (ds.mpr (Yi v y (p.le.trans m))))));have fH:f0 0=1:=(by dsimp[f0];rw[Vb,A];simp[Ye,Z6,o]);have F:∀y∈gi (0:X) f8,y≠0->C9 P (L v y)/\0<P (L v y)/\(∑k:T,∑l:T,Uo (L v y) k l*W k wFlat (L v y)*W l wFlat (L v y)=2*wFlat (L v y)*cFlat (L v y))/\(∑k:T,W k (λu=>sqrt (cFlat u)*(1+YF u)*∑l:T,Uo u k l*W l wFlat u) (L v y)=3*sqrt (cFlat (L v y))*(1+YF (L v y))*cFlat (L v y)):=(by intro y K G;have p:‖y‖<f8:=(by simpa[gg,gk] using K);have ha:=r y K;have hk:L v y≠0:=mt (VS v y (p.le.trans m)).mp G;have he:Yv.{u} (L v y)≠ZO.{u}:=(λhq=>(by have h1:=gB (λq:Zb.{u}=>q.down.1) hq;rw[Us ha]at h1;have h2:L v y+Z7=Z7:=h1;exact hk (by simpa using gB (· - Z7) h2)));have Z:=hdist_pos _ he;have hb:=hδ₁_sub y (dh p B);obtain ⟨_,hm,h4,hc⟩:=i _ Z hb;exact MR e c c0 t fp d s ha Z (ne_top_of_lt (hb.trans_le le_top)) hm h4 hc);refine ⟨⟨v,f8,f9,m,f0,fm,fa,ff,Fi,fH,Nh s A h0,?_,λy K G=>(F y K G).2.1,λ_=>rfl,?_,?_,?_⟩⟩
 . intro y K G;have p:‖y‖<f8:=(by simpa[gg,gk] using K);have w:y∈gi (0:X) (ZK v):=(by simpa[gg,gk] using dh p m);exact (F y K G).1.comp y ((ZJ v).contDiffAt (mN gf w))
 . intro y K G;have p:‖y‖<f8:=(by simpa[gg,gk] using K);have hl:C9 wFlat (L v y):= gO.mul ((F y K G).1.pow 2);dsimp only [fa,f0];exact Mz (cFlat:=cFlat) (wFlat:=wFlat) (p.le.trans m) hl (F y K G).2.2.1
 . intro y K G;dsimp only [fa,f0]
   exact My (cFlat:=cFlat) (wFlat:=wFlat) m (λz hz =>
    have hf:L v z∈gi (0:X) (1/2:O):=by simpa[gg,gk] using r z hz
    s.contDiffAt (mN gf hf))
    (λz _=>dN (fp _) t)
    (λz hz hs=>gO.mul ((F z hz hs).1.pow 2))
    K G (F y K G).2.2.2
 . intro y f7 hg ε hp hh hi h5;exact R7 e c c0 t d v y f7 (dh hg m) ε hp hh hi h5
lemma Pj (a:type_of% @OMA.S_mo_440115.main.{u}): Nonempty Z2:=by
 have :T2Space (iS 3):=(by change T2Space { x:X // 0<=x 0 };infer_instance);have :T3Space (iS 3):=(by change T3Space { x:X // 0<=x 0 };infer_instance);have :iY (iS 3):=(by change iY { x:X // 0<=x 0 };infer_instance);let g:Zb.{u} ≃ₜ iS 3:=Homeomorph.ulift;have :T2Space Zb.{u}:=g.symm.t2Space;have :T3Space Zb.{u}:=g.symm.t3Space;have :iY Zb.{u}:=g.isInducing.secondCountableTopology;obtain ⟨c,h,i,d,e,fp,b,f⟩ :=
  a 3 Y Zb.{u} UD.{u} ZO.{u} PR.{u}
 exact Q2 c h i d e fp b f
def Zr (a b c:O): X:=WithLp.toLp 2 ![a,b,c]
@[simp] lemma RY (a b c:O): Zr a b c 0=a:=rfl
@[simp] lemma RX (b a c:O): Zr b a c 1=a:=rfl
@[simp] lemma QR (b c a:O): Zr b c a 2=a:=rfl
lemma MT (x:X): Zr (x 0) (x 1) (x 2)=x:=by ext i;fin_cases i <;> rfl
lemma SI (a b:O): Continuous (λc:O=>Zr c a b):=
 (bo 2 (λ_:T=>O)).comp (gI λi=>by
  fin_cases i <;> [exact gF;exact gq;exact gq])
lemma UL (a b:O): Continuous (λc:O=>Zr a c b):=
 (bo 2 (λ_:T=>O)).comp (gI λi=>by
  fin_cases i <;> [exact gq;exact gF;exact gq])
lemma V8 (a b:O): Continuous (λc:O=>Zr a b c):=
 (bo 2 (λ_:T=>O)).comp (gI λi=>by
  fin_cases i <;> [exact gq;exact gq;exact gF])
lemma Vi (a:O): Continuous (λp:O × O=>Zr a p.1 p.2):=
 (bo 2 (λ_:T=>O)).comp (gI λi=>by
  fin_cases i <;> [exact gq;exact gG;exact gH])
lemma R1 (a:O): Continuous (λp:O × O=>Zr p.1 p.2 a):=
 (bo 2 (λ_:T=>O)).comp (gI λi=>by
  fin_cases i <;> [exact gG;exact gH;exact gq])
lemma QW:Continuous (λp:O × O × O=>Zr p.1 p.2.1 p.2.2):=
 (bo 2 (λ_:T=>O)).comp (gI λi=>by
  fin_cases i <;> [exact gG;exact gG.comp gH;exact gH.comp gH])
def U (R:O): Set X:={x:X | ∀i:T,|x i|<=R}
lemma Uc {R:O}{x:X}:x∈U R↔(-R<=x 0/\x 0<=R)/\(-R<=x 1/\x 1<=R)/\(-R<=x 2/\x 2<=R):=by
 constructor
 . intro h;exact ⟨aM (h 0),aM (h 1),aM (h 2)⟩
 . rintro ⟨a,b,c⟩ i;fin_cases i
   . exact cs.mpr a
   . exact cs.mpr b
   . exact cs.mpr c
lemma Zh {R a b c:O}(d:a∈Icc (-R) R)(e:b∈Icc (-R) R)(f:c∈Icc (-R) R): Zr a b c∈U R:=by rw[Uc];exact ⟨d,e,f⟩
lemma UR (R:O): iP (U R):=by
 have h:U R=(λp:O × O × O=>Zr p.1 p.2.1 p.2.2) '' (Icc (-R) R ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)):=by
  ext x;constructor
  . intro a;rw[Uc]at a;exact ⟨(x 0,x 1,x 2),⟨a.1,a.2.1,a.2.2⟩,MT x⟩
  . rintro ⟨⟨x0,x1,x2⟩,⟨b,c,d⟩,rfl⟩;exact Zh b c d
 rw[h];exact ((g7.prod (g7.prod g7)).image QW)
def Z4 (R:O)(f:Q): O:=∫ x0 in (-R)..R,∫ x1 in (-R)..R,∫ x2 in (-R)..R,f (Zr x0 x1 x2)
lemma Yy {R:O}{f:O × O->O}(c:CO f (Icc (-R) R ×ˢ Icc (-R) R)): CO (λa:O=>∫ b in (-R)..R,f (a,b)) (Icc (-R) R):=by
 by_cases hR:0<=R
 . have h : -R<=R:=V;have i:iP (Icc (-R) R ×ˢ Icc (-R) R):= g7.prod g7;have j:=i.uniformContinuousOn_of_continuous c;intro a n;rw[i6];intro r fc;have g:0<2*R+1:=V;obtain ⟨w,d,u⟩:=Metric.uniformContinuousOn_iff.mp j (r/(2*R+1)) (dN fc g);refine ⟨w,d,λv p k=>?_⟩;rw[Real.dist_eq,<-ae]
   . have s:∀b∈uIoc (-R) R,‖f (v,b)-f (a,b)‖<=r/(2*R+1):= (λb q=>(by have l:b∈Icc (-R) R:=(by rw[<-g3 h];exact Set.uIoc_subset_uIcc q);have x:dist (v,b) (a,b)<w:=(by rw[Prod.dist_eq,dist_self];exact max_lt k d);exact (u (v,b) ⟨p,l⟩ (a,b) ⟨n,l⟩ x).le));have e:=intervalIntegral.norm_integral_le_of_norm_le_const s;rw[aG]at e;have m:|R-(-R)|=2*R:=(by rw[dT,<-two_mul,cg V]);rw[m]at e;have t:r/(2*R+1)*(2*R)<r:=(by rw[dG,div_lt_iff₀ g];nlinarith);exact dg e t
   . exact (c.comp (gr.prodMk iz) (λb q=>⟨p,by rwa[g3 h]at q⟩)).intervalIntegrable
   . exact (c.comp (gr.prodMk iz) (λb q=>⟨n,by rwa[g3 h]at q⟩)).intervalIntegrable
 . intro a n;exfalso;linarith[n.1,n.2]
lemma Uw {R:O}{f:Q}(a:CO f (U R)): CO (λp:O × O=>∫ x2 in (-R)..R,f (Zr p.1 p.2 x2)) (Icc (-R) R ×ˢ Icc (-R) R):=by
 by_cases hR:0<=R
 . have h : -R<=R:=V;have j:iP ((Icc (-R) R ×ˢ Icc (-R) R) ×ˢ Icc (-R) R):= (g7.prod g7).prod g7;have u:CO (λq:(O × O) × O=>f (Zr q.1.1 q.1.2 q.2)) ((Icc (-R) R ×ˢ Icc (-R) R) ×ˢ Icc (-R) R):=by
    have A:Continuous (λq:(O × O) × O=>Zr q.1.1 q.1.2 q.2):=
     (bo 2 (λ_:T=>O)).comp (gI λi=>by
      fin_cases i
      . exact gG.comp gG
      . exact gH.comp gG
      . exact gH)
    exact a.comp A.continuousOn (λq y=>Zh y.1.1 y.1.2 y.2)
   have k:=j.uniformContinuousOn_of_continuous u;intro p n;rw[i6];intro t fc;have e:0<2*R+1:=V;obtain ⟨z,b,x⟩:=Metric.uniformContinuousOn_iff.mp k (t/(2*R+1)) (dN fc e);refine ⟨z,b,λr l m=>?_⟩;rw[Real.dist_eq,<-ae]
   . have v:∀x2∈uIoc (-R) R,‖f (Zr r.1 r.2 x2)-f (Zr p.1 p.2 x2)‖<=t/(2*R+1):= (λx2 d=>(by have g:x2∈Icc (-R) R:=(by rw[<-g3 h];exact Set.uIoc_subset_uIcc d);have B:dist (r,x2) (p,x2)<z:=(by rw[Prod.dist_eq,dist_self];exact max_lt m b);exact (x (r,x2) ⟨l,g⟩ (p,x2) ⟨n,g⟩ B).le));have c:=intervalIntegral.norm_integral_le_of_norm_le_const v;rw[aG]at c;have s:|R-(-R)|=2*R:=(by rw[dT,<-two_mul,cg V]);rw[s]at c;have w:t/(2*R+1)*(2*R)<t:=(by rw[dG,div_lt_iff₀ e];nlinarith);exact dg c w
   . exact (a.comp (V8 r.1 r.2).continuousOn (λx2 d=>Zh l.1 l.2 (by rwa[g3 h]at d))).intervalIntegrable
   . exact (a.comp (V8 p.1 p.2).continuousOn (λx2 d=>Zh n.1 n.2 (by rwa[g3 h]at d))).intervalIntegrable
 . intro p n;exfalso;linarith[n.1.1,n.1.2]
lemma Qm {R:O}{f:Q}(a:CO f (U R)): CO (λb:O=>∫ x1 in (-R)..R,∫ x2 in (-R)..R,f (Zr b x1 x2)) (Icc (-R) R):= Yy (Uw a)
lemma Yk {R:O}(hR:0<=R){f:Q}(c:CO f (U R)){a b:O}(d:a∈Icc (-R) R)(e:b∈Icc (-R) R): af (λx2=>f (Zr a b x2)) volume (-R) R:=by have g : -R<=R:=V;exact (c.comp (V8 a b).continuousOn (λx2 h=>Zh d e (by rwa[g3 g]at h))).intervalIntegrable
lemma Yl {R:O}(hR:0<=R){f:Q}(b:CO f (U R)){a:O}(c:a∈Icc (-R) R): af (λx1=>∫ x2 in (-R)..R,f (Zr a x1 x2)) volume (-R) R:=by have d : -R<=R:=V;exact ((Uw b).comp (gr.prodMk iz) (λx1 e=>⟨c,by rwa[g3 d]at e⟩)).intervalIntegrable
lemma Y8 {R:O}(hR:0<=R){f:Q}(a:CO f (U R)): af (λx0=>∫ x1 in (-R)..R,∫ x2 in (-R)..R,f (Zr x0 x1 x2)) volume (-R) R:=by have b : -R<=R:=V;exact ((Qm a).mono (by rw[g3 b])).intervalIntegrable
lemma ZR {R:O}(hR:0<=R){f g:Q}(h:∀x∈U R,f x=g x): Z4 R f=Z4 R g:=by have a : -R<=R:=V;unfold Z4;apply a9;intro x0 b;rw[g3 a]at b;apply a9;intro x1 c;rw[g3 a]at c;apply a9;intro x2 d;rw[g3 a]at d;exact h _ (Zh b c d)
lemma QA (R:O): Z4 R (λ_=>0)=0:=by simp[Z4]
lemma VJ {R:O}(c:O): Z4 R (λ_=>c)=(2*R)^3*c:=by unfold Z4;simp only[aa,eL];ring
lemma Zc (R c:O)(f:Q): Z4 R (λx=>c*f x)=c*Z4 R f:=by unfold Z4;simp_rw[a6]
lemma ZD {R:O}(a:0<=R){f g:Q}(b:CO f (U R))(c:CO g (U R)): Z4 R (λx=>f x+g x)=Z4 R f+Z4 R g:=by have j : -R<=R:=V;unfold Z4;have k:∀h∈uIcc (-R) R,(∫ d in (-R)..R,∫ x2 in (-R)..R,f (Zr h d x2)+g (Zr h d x2))=(∫ d in (-R)..R,∫ x2 in (-R)..R,f (Zr h d x2))+(∫ d in (-R)..R,∫ x2 in (-R)..R,g (Zr h d x2)):= (λh e=>(by rw[g3 j]at e;have l:∀d∈uIcc (-R) R,(∫ x2 in (-R)..R,f (Zr h d x2)+g (Zr h d x2))=(∫ x2 in (-R)..R,f (Zr h d x2))+(∫ x2 in (-R)..R,g (Zr h d x2)):= (λd i=>(by rw[g3 j]at i;exact ad (Yk a b e i) (Yk a c e i)));rw[a9 l,ad (Yl a b e) (Yl a c e)]));rw[a9 k,ad (Y8 a b) (Y8 a c)]
lemma UT {R:O}(a:0<=R){f g:Q}(b:CO f (U R))(c:CO g (U R)): Z4 R (λx=>f x-g x)=Z4 R f-Z4 R g:=by have h:(λx=>f x-g x)=λx=>f x+(-1:O)*g x:=(by ext x;ring);have d:CO (λx=>(-1:O)*g x) (U R):= gr.mul c;rw[h,ZD a b d,Zc];ring
lemma ZB {d:Type*}(s:Finset d){R:O}(e:0<=R){f:d->Q}(c:∀a∈s,CO (f a) (U R)): Z4 R (λx=>∑a∈s,f a x)=∑a∈s,Z4 R (f a):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp[QA]
 | insert a s ha ih=>have h:CO (f a) (U R):= c a (ei a s);have i:CO (λx=>∑b∈s,f b x) (U R):= (gt s λb j=>c b (ej j));have g:(λx=>∑b∈insert a s,f b x)=λx=>f a x+∑b∈s,f b x:=(by ext x;rw[ek ha]);rw[g,ZD e h i,ih (λb j=>c b (ej j)),ek ha]
lemma Yg {R:O}(b:0<=R){f g:Q}(c:CO f (U R))(d:CO g (U R))(a:∀x∈U R,f x<=g x): Z4 R f<=Z4 R g:=by have h : -R<=R:=V;unfold Z4;apply a7 h (Y8 b c) (Y8 b d);intro x0 e;apply a7 h (Yl b c e) (Yl b d e);intro x1 i;apply a7 h (Yk b c e i) (Yk b d e i);intro x2 j;exact a _ (Zh e i j)
lemma V0 {R:O}(b:0<=R){f:Q}(c:CO f (U R))(a:∀x∈U R,0<=f x): 0<=Z4 R f:=by rw[<-QA R];exact Yg b gr c a
lemma N1 {R:O}(b:0<=R){f:Q}(a:CO f (U R)): |Z4 R f|<=Z4 R (λx=>|f x|):=by
 rw[cs];constructor
 . have c:CO (λx=>(-1:O)*|f x|) (U R):= gr.mul a.abs;have d:=Yg b c a (λx _=>by linarith[neg_abs_le (f x)]);rw[Zc]at d;linarith
 . exact Yg b a a.abs (λx _=>dc (f x))
lemma Pn {R:O}(a:0<=R){f g:Q}(b:CO f (U R))(c:CO g (U R)): (Z4 R (λx=>f x*g x))^2<=Z4 R (λx=>f x^2)*Z4 R (λx=>g x^2):=by
 have y:0<=Z4 R (λx=>f x^2):= V0 a (b.pow 2) (λ_ _=>sN);have hB:0<=Z4 R (λx=>g x^2):= V0 a (c.pow 2) (λ_ _=>sN);have d:∀t:O,0<=t^2*Z4 R (λx=>f x^2)+2*t*Z4 R (λx=>f x*g x)+Z4 R (λx=>g x^2):= (λt=>(by have e:CO (λx=>(t*f x+g x)^2) (U R):= ((gr.mul b).add c).pow 2;have j:0<=Z4 R (λx=>(t*f x+g x)^2):= V0 a e (λ_ _=>sN);have k:CO (λx=>t^2*f x^2) (U R):= gr.mul (b.pow 2);have l:CO (λx=>(2*t)*(f x*g x)) (U R):= gr.mul (b.mul c);have m:CO (λx=>t^2*f x^2+(2*t)*(f x*g x)) (U R):= k.add l;have s:CO (λx=>g x^2) (U R):= c.pow 2;have n:(λx=>(t*f x+g x)^2)=λx=>(t^2*f x^2+(2*t)*(f x*g x))+g x^2:=(by ext x;ring);rw[n,ZD a m s,ZD a k l,Zc,Zc]at j;exact j));by_cases i:Z4 R (λx=>f x^2)=0
 . rw[i,e6];have p:∀t:O,0<=2*t*Z4 R (λx=>f x*g x)+Z4 R (λx=>g x^2):= (λt=>by simpa[i] using d t);have q:Z4 R (λx=>f x*g x)=0:=(by by_contra v;have h1:=p (-(Z4 R (λx=>g x^2)+1)/(2*Z4 R (λx=>f x*g x)));have h2:2*(-(Z4 R (λx=>g x^2)+1)/(2*Z4 R (λx=>f x*g x)))*Z4 R (λx=>f x*g x)=-(Z4 R (λx=>g x^2)+1):=(by field_simp[v]);linarith);rw[q];norm_num
 . have h:0<Z4 R (λx=>f x^2):= lt_of_le_of_ne y (Ne.symm i);have r:=d (-(Z4 R (λx=>f x*g x))/Z4 R (λx=>f x^2));have w:=c9 r h.le;have u:((-(Z4 R (λx=>f x*g x))/Z4 R (λx=>f x^2))^2*Z4 R (λx=>f x^2)+2*(-(Z4 R (λx=>f x*g x))/Z4 R (λx=>f x^2))*Z4 R (λx=>f x*g x)+Z4 R (λx=>g x^2))*Z4 R (λx=>f x^2)=Z4 R (λx=>f x^2)*Z4 R (λx=>g x^2)-(Z4 R (λx=>f x*g x))^2:=(by field_simp[i];ring);linarith
lemma Qr {R:O}(h:0<R){f:Q}(g:CO f (U R))(d:∀x∈U R,0<=f x)(h0:Z4 R f=0){x:X}(e:x∈U R): f x=0:=by
 by_contra hu;have h7:0<f x:=lt_of_le_of_ne (d x e) (Ne.symm hu);have j : -R<=R:=V;obtain ⟨δ,M,hv⟩:=Metric.continuousWithinAt_iff.mp (g x e) (f x/2) (half_pos h7);let ε:O:=min (R/2) (δ/4);have hl:0<ε:=dk V V
 have A:∀t∈Icc (-R) R,∃a b:O,a<b/\Icc a b ⊆ Icc (-R) R/\∀s∈Icc a b,|s-t| < δ/2:=λt ht=>by
  by_cases hq:t+ε<=R
  . refine ⟨t,t+ε,V,λs hs=>⟨by linarith[ht.1,hs.1],by linarith[hs.2]⟩,λs hs=>by rw[i9];constructor <;> linarith[hs.1,hs.2,dp (R/2) (δ/4)]⟩
  . refine ⟨t-ε,t,V,λs hs=>⟨by linarith[ht.2,hs.1,dn (R/2) (δ/4)],
     by linarith[ht.2,hs.2]⟩,
     λs hs=>by rw[i9];constructor <;> linarith[hs.1,hs.2,dp (R/2) (δ/4)]⟩
 rw[Uc]at e;obtain ⟨a0,b0,p,k,hw⟩:=A (x 0) e.1;obtain ⟨a1,b1,q,l,hy⟩:=A (x 1) e.2.1;obtain ⟨P,Z,r,m,hz⟩:=A (x 2) e.2.2;have hm:∀y∈Icc a0 b0,∀u∈Icc a1 b1,∀w∈Icc P Z,f x/2<=f (Zr y u w):= (λy n u v w z=>(by have hd:Zr y u w∈U R:=Zh (k n) (l v) (m z);have he:dist (Zr y u w) x<δ:=(by rw[EuclideanSpace.dist_eq];have hr:∑i:T,dist (Zr y u w i) (x i)^2<δ^2:=(by simp only[eJ,Real.dist_eq,cu,RY,RX,QR];have s0:=hw y n;have s1:=hy u v;have s2:=hz w z;have q4:(y-x 0)^2<=(δ/2)^2:=(by nlinarith[(i9.mp s0).1,(i9.mp s0).2]);have q5:(u-x 1)^2<=(δ/2)^2:=(by nlinarith[(i9.mp s1).1,(i9.mp s1).2]);have q6:(w-x 2)^2<=(δ/2)^2:=(by nlinarith[(i9.mp s2).1,(i9.mp s2).2]);nlinarith[cw M]);exact (Real.sqrt_lt' M).mpr hr);have ha:=hv hd he;rw[Real.dist_eq]at ha;linarith[(i9.mp ha).1]));have hk:0<Z4 R f:=by
  have h2:∀y∈Icc a0 b0,∀u∈Icc a1 b1,(Z-P)*(f x/2)<=∫ w in (-R)..R,f (Zr y u w):= (λy n u v=>(by have B:=Yk h.le g (k n) (l v);have F:=a5 (B.mono_set (g1 (by rw[g3 j];exact g4.mpr j) (by rw[g3 j];exact m (g4.mpr r.le)))) (B.mono_set (g1 (by rw[g3 j];exact m (g4.mpr r.le)) (by rw[g3 j];exact g5.mpr j)));have G:=a5 (B.mono_set (g1 (by rw[g3 j];exact m (g4.mpr r.le)) (by rw[g3 j];exact m (g5.mpr r.le)))) (B.mono_set (g1 (by rw[g3 j];exact m (g5.mpr r.le)) (by rw[g3 j];exact g5.mpr j)));have hL:0<=∫ w in (-R)..P,f (Zr y u w):= (a8 (m (g4.mpr r.le)).1 λw z=>d _ (Zh (k n) (l v) ⟨z.1,z.2.trans (m (g4.mpr r.le)).2⟩));have hn:0<=∫ w in Z..R,f (Zr y u w):= (a8 (m (g5.mpr r.le)).2 λw z=>d _ (Zh (k n) (l v) ⟨(m (g5.mpr r.le)).1.trans z.1,z.2⟩));have hM:(Z-P)*(f x/2)<=∫ w in P..Z,f (Zr y u w):=(by have K:=a7 r.le (ag (c:=f x/2)) (B.mono_set (g1 (by rw[g3 j];exact m (g4.mpr r.le)) (by rw[g3 j];exact m (g5.mpr r.le)))) (λw z=>hm y n u v w z);rw[aa,eL]at K;exact K);linarith));have h1:∀y∈Icc a0 b0,(b1-a1)*((Z-P)*(f x/2))<=∫ u in (-R)..R,∫ w in (-R)..R,f (Zr y u w):=
   λy n=>by have B:=Yl h.le g (k n);have hb:∀u∈Icc (-R) R,0<=∫ w in (-R)..R,f (Zr y u w):= (λu v=>a8 j λw z=>d _ (Zh (k n) v z));have F:=a5 (B.mono_set (g1 (by rw[g3 j];exact g4.mpr j) (by rw[g3 j];exact l (g4.mpr q.le)))) (B.mono_set (g1 (by rw[g3 j];exact l (g4.mpr q.le)) (by rw[g3 j];exact g5.mpr j)));have G:=a5 (B.mono_set (g1 (by rw[g3 j];exact l (g4.mpr q.le)) (by rw[g3 j];exact l (g5.mpr q.le)))) (B.mono_set (g1 (by rw[g3 j];exact l (g5.mpr q.le)) (by rw[g3 j];exact g5.mpr j)));have hL:0<=∫ u in (-R)..a1,∫ w in (-R)..R,f (Zr y u w):= (a8 (l (g4.mpr q.le)).1 λu v=>hb u ⟨v.1,v.2.trans (l (g4.mpr q.le)).2⟩);have hn:0<=∫ u in b1..R,∫ w in (-R)..R,f (Zr y u w):= (a8 (l (g5.mpr q.le)).2 λu v=>hb u ⟨(l (g5.mpr q.le)).1.trans v.1,v.2⟩);have hM:(b1-a1)*((Z-P)*(f x/2))<=∫ u in a1..b1,∫ w in (-R)..R,f (Zr y u w):=(by have K:=a7 q.le (ag (c:=(Z-P)*(f x/2))) (B.mono_set (g1 (by rw[g3 j];exact l (g4.mpr q.le)) (by rw[g3 j];exact l (g5.mpr q.le)))) (λu v=>h2 y n u v);rw[aa,eL]at K;exact K);linarith
  have B:=Y8 h.le g;have hc:∀y∈Icc (-R) R,0<=∫ u in (-R)..R,∫ w in (-R)..R,f (Zr y u w):= (λy n=>a8 j λu v=>a8 j λw z=>d _ (Zh n v z));have F:=a5 (B.mono_set (g1 (by rw[g3 j];exact g4.mpr j) (by rw[g3 j];exact k (g4.mpr p.le)))) (B.mono_set (g1 (by rw[g3 j];exact k (g4.mpr p.le)) (by rw[g3 j];exact g5.mpr j)));have G:=a5 (B.mono_set (g1 (by rw[g3 j];exact k (g4.mpr p.le)) (by rw[g3 j];exact k (g5.mpr p.le)))) (B.mono_set (g1 (by rw[g3 j];exact k (g5.mpr p.le)) (by rw[g3 j];exact g5.mpr j)));have hL:0<=∫ y in (-R)..a0,∫ u in (-R)..R,∫ w in (-R)..R,f (Zr y u w):= (a8 (k (g4.mpr p.le)).1 λy n=>hc y ⟨n.1,n.2.trans (k (g4.mpr p.le)).2⟩);have hn:0<=∫ y in b0..R,∫ u in (-R)..R,∫ w in (-R)..R,f (Zr y u w):= (a8 (k (g5.mpr p.le)).2 λy n=>hc y ⟨(k (g5.mpr p.le)).1.trans n.1,n.2⟩);have hM:(b0-a0)*((b1-a1)*((Z-P)*(f x/2)))<=∫ y in a0..b0,∫ u in (-R)..R,∫ w in (-R)..R,f (Zr y u w):=(by have K:=a7 p.le (ag (c:=(b1-a1)*((Z-P)*(f x/2)))) (B.mono_set (g1 (by rw[g3 j];exact k (g4.mpr p.le)) (by rw[g3 j];exact k (g5.mpr p.le)))) (λy n=>h1 y n);rw[aa,eL]at K;exact K);have hg:0<(b0-a0)*((b1-a1)*((Z-P)*(f x/2))):= ca (dQ.mpr p) (ca (dQ.mpr q) (ca (dQ.mpr r) (half_pos h7)));unfold Z4;linarith
 linarith
lemma YB {R:O}(hR:0<=R){f:O->O->O}(a:CO (λp:O × O=>f p.1 p.2) (Icc (-R) R ×ˢ Icc (-R) R)): (∫ x in (-R)..R,∫ y in (-R)..R,f x y)=∫ y in (-R)..R,∫ x in (-R)..R,f x y:=by have d : -R<=R:=V;simp_rw[ab d];have c:Integrable (Function.uncurry f) ((volume.restrict (Ioc (-R) R)).prod (volume.restrict (Ioc (-R) R))):=(by have b:iP (Icc (-R) R ×ˢ Icc (-R) R):= g7.prod g7;have g:IntegrableOn (Function.uncurry f) (Icc (-R) R ×ˢ Icc (-R) R) (volume.prod volume):= a.integrableOn_compact b;have e:=g.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self);rw[Measure.prod_restrict];exact e);exact integral_integral_swap c
lemma RT {f:Q}{c a b:O}(d:DA f (Zr c a b)): iM (λt:O=>f (Zr t a b)) (W 0 f (Zr c a b)) c:=by have e:iM (λt:O=>Zr t a b) (EuclideanSpace.single (0:T) 1) c:=(by have g:(λt:O=>Zr t a b)=λt:O=>Zr 0 a b+t•EuclideanSpace.single (0:T) (1:O):=(by ext t i;fin_cases i <;> simp[Zr,bp]);rw[g];have h:=((d4 c).smul_const (EuclideanSpace.single (0:T) (1:O))).const_add (Zr 0 a b);rwa[one_smul]at h);exact d.hasFDerivAt.comp_hasDerivAt c e
lemma RS {f:Q}{a c b:O}(d:DA f (Zr a c b)): iM (λt:O=>f (Zr a t b)) (W 1 f (Zr a c b)) c:=by have e:iM (λt:O=>Zr a t b) (EuclideanSpace.single (1:T) 1) c:=(by have g:(λt:O=>Zr a t b)=λt:O=>Zr a 0 b+t•EuclideanSpace.single (1:T) (1:O):=(by ext t i;fin_cases i <;> simp[Zr,bp]);rw[g];have h:=((d4 c).smul_const (EuclideanSpace.single (1:T) (1:O))).const_add (Zr a 0 b);rwa[one_smul]at h);exact d.hasFDerivAt.comp_hasDerivAt c e
lemma RR {f:Q}{a b c:O}(d:DA f (Zr a b c)): iM (λt:O=>f (Zr a b t)) (W 2 f (Zr a b c)) c:=by have e:iM (λt:O=>Zr a b t) (EuclideanSpace.single (2:T) 1) c:=(by have g:(λt:O=>Zr a b t)=λt:O=>Zr a b 0+t•EuclideanSpace.single (2:T) (1:O):=(by ext t i;fin_cases i <;> simp[Zr,bp]);rw[g];have h:=((d4 c).smul_const (EuclideanSpace.single (2:T) (1:O))).const_add (Zr a b 0);rwa[one_smul]at h);exact d.hasFDerivAt.comp_hasDerivAt c e
lemma UH {R:O}(d:0<=R)(i:T){f:Q}(b:∀x∈U R,DA f x)(a:CO (W i f) (U R))(c:∀x∈U R,|x i|=R->f x=0): Z4 R (W i f)=0:=by
 have e : -R<=R:=V;fin_cases i
 . change Z4 R (W 0 f)=0;unfold Z4;have s:(∫ n in (-R)..R,∫ l in (-R)..R,∫ q in (-R)..R,W 0 f (Zr n l q))=∫ l in (-R)..R,∫ n in (-R)..R,∫ q in (-R)..R,W 0 f (Zr n l q):= YB d (Uw a);rw[s]
   have k:∀l∈uIcc (-R) R,(∫ n in (-R)..R,∫ q in (-R)..R,W 0 f (Zr n l q))=0:=λl g=>by
    rw[g3 e]at g;have t:CO (λp:O × O=>W 0 f (Zr p.1 l p.2)) (Icc (-R) R ×ˢ Icc (-R) R):=by
     have y:Continuous (λp:O × O=>Zr p.1 l p.2):=
      (bo 2 (λ_:T=>O)).comp (gI λj=>by
       fin_cases j <;> [exact gG;exact gq;exact gH])
     exact a.comp y.continuousOn (λp v=>Zh v.1 g v.2)
    rw[YB d t];have w:∀q∈uIcc (-R) R,(∫ n in (-R)..R,W 0 f (Zr n l q))=0:=(λq m=>(by rw[g3 e]at m;have r:af (λn=>W 0 f (Zr n l q)) volume (-R) R:=(a.comp (SI l q).continuousOn (λn h=>Zh (by rwa[g3 e]at h) g m)).intervalIntegrable;rw[a4 (λn h=>RT (b _ (Zh (by rwa[g3 e]at h) g m))) r];rw[c (Zr R l q) (Zh (g5.mpr e) g m) (by simp[cg d]),c (Zr (-R) l q) (Zh (g4.mpr e) g m) (by simp[cn,cg d]),dU]));rw[a9 w,ac]
   rw[a9 k,ac]
 . change Z4 R (W 1 f)=0;unfold Z4;have k:∀n∈uIcc (-R) R,(∫ l in (-R)..R,∫ q in (-R)..R,W 1 f (Zr n l q))=0:=(λn h=>(by rw[g3 e]at h;have u:CO (λp:O × O=>W 1 f (Zr n p.1 p.2)) (Icc (-R) R ×ˢ Icc (-R) R):= a.comp (Vi n).continuousOn (λp v=>Zh h v.1 v.2);rw[YB d u];have w:∀q∈uIcc (-R) R,(∫ l in (-R)..R,W 1 f (Zr n l q))=0:=(λq m=>(by rw[g3 e]at m;have r:af (λl=>W 1 f (Zr n l q)) volume (-R) R:=(a.comp (UL n q).continuousOn (λl g=>Zh h (by rwa[g3 e]at g) m)).intervalIntegrable;rw[a4 (λl g=>RS (b _ (Zh h (by rwa[g3 e]at g) m))) r];rw[c (Zr n R q) (Zh h (g5.mpr e) m) (by simp[cg d]),c (Zr n (-R) q) (Zh h (g4.mpr e) m) (by simp[cn,cg d]),dU]));rw[a9 w,ac]));rw[a9 k,ac]
 . change Z4 R (W 2 f)=0;unfold Z4;have k:∀n∈uIcc (-R) R,(∫ l in (-R)..R,∫ q in (-R)..R,W 2 f (Zr n l q))=0:=(λn h=>(by rw[g3 e]at h;have z:∀l∈uIcc (-R) R,(∫ q in (-R)..R,W 2 f (Zr n l q))=0:=(λl g=>(by rw[g3 e]at g;have r:=Yk d a h g;rw[a4 (λq m=>RR (b _ (Zh h g (by rwa[g3 e]at m)))) r];rw[c (Zr n l R) (Zh h g (g5.mpr e)) (by simp[cg d]),c (Zr n l (-R)) (Zh h g (g4.mpr e)) (by simp[cn,cg d]),dU]));rw[a9 z,ac]));rw[a9 k,ac]
lemma Nk {R:O}(k:0<=R)(i:T){f g:Q}(a:∀x∈U R,DA f x)(b:∀x∈U R,DA g x)(e:CO f (U R))(h:CO g (U R))(c:CO (W i f) (U R))(d:CO (W i g) (U R))(j:∀x∈U R,|x i|=R->f x*g x=0): Z4 R (λx=>f x*W i g x)=-Z4 R (λx=>W i f x*g x):=by have m:∀x∈U R,DA (λy=>f y*g y) x:=(λx p=>(a x p).mul (b x p));have l:∀x∈U R,W i (λy=>f y*g y) x=W i f x*g x+f x*W i g x:=(λx p=>Z8 (a x p) (b x p));have n:CO (W i (λy=>f y*g y)) (U R):= ((c.mul h).add (e.mul d)).congr l;have s:=UH k i m n j;have q:CO (λx=>W i f x*g x) (U R):= c.mul h;have r:CO (λx=>f x*W i g x) (U R):= e.mul d;rw[ZR k l,ZD k q r]at s;linarith
lemma Sn {R:O}(d:0<=R){F:T->Q}(b:∀i:T,∀x∈U R,DA (F i) x)(a:∀i:T,CO (W i (F i)) (U R))(c:∀i:T,∀x∈U R,|x i|=R->F i x=0): Z4 R (λx=>∑i:T,W i (F i) x)=0:=by
 rw[ZB eF d (λi _=>a i)]
 exact ez λi _=>UH d i (b i) (a i) (c i)
def E (f:Q)(x:X): O:=∑i:T,x i*W i f x
def YA (f:Q)(x:X): O:=∑i:T,W i (W i f) x
def Yx (f:Q)(x:X): O:=o x*YA f x+∑i:T,∑j:T,x i*x j*W i (W j f) x
def S (a:T)(f:Q)(x:X): O :=
 match a with
 | ⟨0,_⟩=>x 1*W 2 f x-x 2*W 1 f x
 | ⟨1,_⟩=>x 2*W 0 f x-x 0*W 2 f x
 | ⟨2,_⟩=>x 0*W 1 f x-x 1*W 0 f x
def Z9 (f:Q)(x:X): O:=∑a:T,S a (S a f) x
lemma Ua (i j:T)(x:X): W i (λy:X=>y j) x=if j=i then 1 else 0:=by change fderiv O (ep j) x (es i)=_;rw[(ep j).fderiv];simp[bp]
lemma Q8 (a:T){f g:Q}{x:X}(b:DA f x)(c:DA g x): S a (λy=>f y*g y) x=S a f x*g x+f x*S a g x:=by fin_cases a <;> (simp only[S,Z8 b c];ring)
lemma UI (a:T){φ:O->O}{x:X}(b:DA φ (o x)): S a (λy=>φ (o y)) x=0:=by
 have c:∀i:T,W i (λy=>φ (o y)) x=deriv φ (o x)*(2*x i):=
  λi=>by have d:=b.hasDerivAt.comp_hasFDerivAt x (Zi x);change fderiv O (φ ∘ o) x (es i)=_;rw[d.fderiv];simp[b5]
 fin_cases a <;> (simp only[S,c];ring)
lemma PG {R:O}(d:0<=R)(a:T){f:Q}(c:∀x∈U R,DA f x)(g:CO f (U R))(b:∀i:T,CO (W i f) (U R))(e:∀x∈U R,(∃i:T,|x i|=R)->f x=0): Z4 R (S a f)=0:=by
 have m:∀j:T,CO (λx:X=>x j) (U R):= (λj=>(cO (ep j).continuous));have l:∀(j:T) (x:X),DA (λy:X=>y j) x:=(λj _=>(dP j));have k:∀i j:T,i≠j->Z4 R (λx=>x i*W j f x)=0:=(λi j q=>(by have n:∀x∈U R,W j (λy=>y i*f y) x=x i*W j f x:=(λx p=>(by rw[Z8 (l i x) (c x p),Ua j i x,hO q,e6,e8]));rw[<-ZR d n];exact UH d j (λx p=>(l i x).mul (c x p)) (((m i).mul (b j)).congr n) (λx p r=>by rw[e x p ⟨j,r⟩,e5])));have h:∀i j:T,CO (λx:X=>x i*W j f x) (U R):= (λi j=>(m i).mul (b j));fin_cases a
 . change Z4 R (λx=>x 1*W 2 f x-x 2*W 1 f x)=0;rw[UT d (h 1 2) (h 2 1),k 1 2 (by decide),k 2 1 (by decide),dU]
 . change Z4 R (λx=>x 2*W 0 f x-x 0*W 2 f x)=0;rw[UT d (h 2 0) (h 0 2),k 2 0 (by decide),k 0 2 (by decide),dU]
 . change Z4 R (λx=>x 0*W 1 f x-x 1*W 0 f x)=0;rw[UT d (h 0 1) (h 1 0),k 0 1 (by decide),k 1 0 (by decide),dU]
lemma Rj {R:O}(s:0<=R)(a:T){w f g:Q}(d:∀x∈U R,DA w x)(e:∀x∈U R,DA f x)(k:∀x∈U R,DA g x)(b:CO w (U R))(c:CO f (U R))(l:CO g (U R))(q:∀i:T,CO (W i w) (U R))(m:∀i:T,CO (W i f) (U R))(n:∀i:T,CO (W i g) (U R))(p:∀x∈U R,S a w x=0)(r:∀x∈U R,(∃i:T,|x i|=R)->w x*f x*g x=0): Z4 R (λx=>w x*S a f x*g x)=-Z4 R (λx=>w x*f x*S a g x):=by
 have u:∀x∈U R,DA (λy=>w y*f y) x:=(λx t=>(d x t).mul (e x t));have B:∀x∈U R,DA (λy=>w y*f y*g y) x:=(λx t=>(u x t).mul (k x t));have z:∀(i:T),CO (W i (λy=>w y*f y*g y)) (U R):=
  λi=>by
   have K:∀x∈U R,W i (λy=>w y*f y*g y) x=(W i w x*f x+w x*W i f x)*g x+w x*f x*W i g x :=
    λx t=>by rw[Z8 (u x t) (k x t),Z8 (d x t) (e x t)]
   exact ((((q i).mul c).add (b.mul (m i))).mul l |>.add ((b.mul c).mul (n i))).congr K
 have Z:=PG s a B ((b.mul c).mul l) z r;have G:∀x∈U R,S a (λy=>w y*f y*g y) x=w x*S a f x*g x+w x*f x*S a g x:=(λx t=>(by rw[Q8 a (u x t) (k x t),Q8 a (d x t) (e x t),p x t];ring))
 have v:∀(h:Q),(∀i:T,CO (W i h) (U R))->CO (S a h) (U R):= λh A=>by
  have F:∀j:T,CO (λx:X=>x j) (U R):= (λj=>(cO (ep j).continuous));fin_cases a
  . exact ((F 1).mul (A 2)).sub ((F 2).mul (A 1))
  . exact ((F 2).mul (A 0)).sub ((F 0).mul (A 2))
  . exact ((F 0).mul (A 1)).sub ((F 1).mul (A 0))
 have M:CO (λx=>w x*S a f x*g x) (U R):= (b.mul (v f m)).mul l;have P:CO (λx=>w x*f x*S a g x) (U R):= (b.mul c).mul (v g n);rw[ZR s G,ZD s M P]at Z;linarith
lemma RV {R:O}(n:0<=R){w f g:Q}(b:∀x∈U R,iK O 2 w x)(c:∀x∈U R,iK O 3 f x)(d:∀x∈U R,iK O 3 g x)(e:∀a:T,∀x∈U R,S a w x=0)(l:∀x∈U R,(∃i:T,|x i|=R)->w x=0): Z4 R (λx=>w x*Z9 f x*g x)=Z4 R (λx=>w x*f x*Z9 g x):=by
 have q:∀{h:Q} {k:ℕ},(∀x∈U R,iK O (k+1) h x) ->
  ∀i:T,∀x∈U R,iK O k (W i h) x:=λ{h k} v i x u =>
  ((v x u).fderiv_right (m:=(k:ℕ∞ω)) nc).clm_apply gO
 have s:∀{h:Q} {k:ℕ},(∀x∈U R,iK O (k+1) h x) ->
  ∀a:T,∀x∈U R,iK O k (S a h) x:=λ{h k} v a x u=>by
  have t:∀j:T,iK O k (λy:X=>y j) x:=(λj=>(ep j).contDiff.contDiffAt.of_le (tL));fin_cases a
  . exact ((t 1).mul (q v 2 x u)).sub ((t 2).mul (q v 1 x u))
  . exact ((t 2).mul (q v 0 x u)).sub ((t 0).mul (q v 2 x u))
  . exact ((t 0).mul (q v 1 x u)).sub ((t 1).mul (q v 0 x u))
 have p:∀{h:Q} {k:ℕ},(∀x∈U R,iK O k h x)->CO h (U R):= (λv x u=>(cW (v x u).continuousAt));have r:∀{h:Q} {k:ℕ},1<=k->(∀x∈U R,iK O k h x) ->
  ∀x∈U R,DA h x:=λ{_ k} hk v x u =>
  (v x u).differentiableAt (by exact_mod_cast (oo:k≠0))
 have z:∀a:T,Z4 R (λx=>w x*S a (S a f) x*g x)=Z4 R (λx=>w x*f x*S a (S a g) x):= (λa=>(by have A:=s c a;have B:=s d a;have h1:=Rj n a (r Y b) (r Y A) (r Y d) (p b) (p A) (p d) (λi=>p (q b i)) (λi=>p (q A i)) (λi=>p (q d i)) (e a) (λx u Z=>by rw[l x u Z,e6,e6]);have h2:=Rj n a (r Y b) (r Y c) (r Y B) (p b) (p c) (p B) (λi=>p (q b i)) (λi=>p (q c i)) (λi=>p (q B i)) (e a) (λx u Z=>by rw[l x u Z,e6,e6]);have K:(λx=>w x*S a f x*S a g x)=λx=>w x*S a g x*S a f x:=(by ext x;ring);linarith));have F:(λx=>w x*Z9 f x*g x)=λx=>∑a:T,w x*S a (S a f) x*g x:=(by ext x;unfold Z9;rw[eG,eH]);have G:(λx=>w x*f x*Z9 g x)=λx=>∑a:T,w x*f x*S a (S a g) x:=(by ext x;unfold Z9;rw[eG]);have M:∀a:T,CO (λx=>w x*S a (S a f) x*g x) (U R):= (λa=>((p b).mul (p (s (s c a) a))).mul (p d));have P:∀a:T,CO (λx=>w x*f x*S a (S a g) x) (U R):= (λa=>((p b).mul (p c)).mul (p (s (s d a) a)));rw[F,G,ZB eF n (λa _=>M a),ZB eF n (λa _=>P a)]
 exact sC λa _=>z a
lemma R2 {kP bP zP dZ u ζ fP:O}{aP:M3}{du dζ gP b:T->O}(hK:1<=kP)(c:|ζ|<=zP)(a:∀i,|dζ i|<=dZ)(Fx:(1/2:O)*(∑i:T,(du i)^2)<=∑i:T,∑j:T,aP i j*du i*du j)(d:∀i j,|aP i j|<=kP)(e:∀i,|b i|<=bP): (1/4:O)*(ζ^2*∑i:T,(du i)^2)<=(1/4:O)*((1308*kP^2*dZ^2+48*bP^2*zP^2+4*zP^2)*u^2+(20*zP^2)*(∑i:T,(gP i)^2)+(4*zP^2)*fP^2)+(ζ^2*(∑i:T,∑j:T,aP i j*du i*du j)+(2*ζ*u)*(∑i:T,∑j:T,aP i j*dζ i*du j)+(2*ζ*u)*(∑i:T,dζ i*gP i)+ζ^2*(∑i:T,du i*gP i)+ζ^2*u*(fP-∑i:T,b i*du i)):=by
 set l:O:=∑i:T,(du i)^2;set r:O:=∑i:T,(gP i)^2;have m:0<=l:=(ev λi _=>sN);have f:ζ^2<=zP^2:=(by have h:=aM c;nlinarith);have h1:(1/2:O)*(ζ^2*l)<=ζ^2*(∑i:T,∑j:T,aP i j*du i*du j):=(by have hm:=c2 Fx (cv ζ);linarith);have h2 : -(2*ζ*u*∑i:T,∑j:T,aP i j*dζ i*du j)<=(1/12:O)*(ζ^2*l)+324*kP^2*dZ^2*u^2:=(by have n:∀i j:T,-(2*ζ*u*(aP i j*dζ i*du j))<=(1/36:O)*(ζ^2*(du j)^2)+36*kP^2*dZ^2*u^2:=(λi j=>(by have v:(aP i j)^2<=kP^2:=(by have h:=aM (d i j);nlinarith);have p:(dζ i)^2<=dZ^2:=(by have h:=aM (a i);nlinarith);have w:(aP i j*dζ i*u)^2<=kP^2*dZ^2*u^2:=(by rw[cR,cR];exact c3 (c8 v p sN sN) sN);nlinarith[cv ((1/6:O)*(ζ*du j)+6*(aP i j*dζ i*u))]));have g:=(eu λi (_:i∈eF)=>eu λj (_:j∈eF)=>n i j);simp only[eJ]at g ⊢;dsimp[l];simp only[eJ];linarith);have h3 : -(2*ζ*u*∑i:T,dζ i*gP i)<=3*dZ^2*u^2+zP^2*r:=by
  have k:∀i:T,-(2*ζ*u*(dζ i*gP i))<=dZ^2*u^2+zP^2*(gP i)^2 :=
   λi=>by have p:(dζ i)^2<=dZ^2:=(by have h:=aM (a i);nlinarith);have x:(dζ i*u)^2<=dZ^2*u^2:=(by rw[cR];exact c3 p sN);have s:(ζ*gP i)^2<=zP^2*(gP i)^2:=(by rw[cR];exact c3 f sN);nlinarith[cv (dζ i*u+ζ*gP i)]
  have g:=(eu λi (_:i∈eF)=>k i);simp only[eJ]at g ⊢;dsimp[r];simp only[eJ];linarith
 have h4 : -(ζ^2*∑i:T,du i*gP i)<=(1/16:O)*(ζ^2*l)+4*zP^2*r:=(by have k:∀i:T,-(ζ^2*(du i*gP i))<=(1/16:O)*(ζ^2*(du i)^2)+4*zP^2*(gP i)^2:=(λi=>(by have s:(ζ*gP i)^2<=zP^2*(gP i)^2:=(by rw[cR];exact c3 f sN);nlinarith[cv ((1/4:O)*(ζ*du i)+2*(ζ*gP i))]));have g:=(eu λi (_:i∈eF)=>k i);simp only[eJ]at g ⊢;dsimp[l,r];simp only[eJ];linarith);have h5:ζ^2*u*(∑i:T,b i*du i)<=(1/16:O)*(ζ^2*l)+12*bP^2*zP^2*u^2:=(by have k:∀i:T,ζ^2*u*(b i*du i)<=(1/16:O)*(ζ^2*(du i)^2)+4*bP^2*zP^2*u^2:=(λi=>(by have y:(b i)^2<=bP^2:=(by have h:=aM (e i);nlinarith);have w:(ζ*b i*u)^2<=bP^2*zP^2*u^2:=(by rw[cR,cR];have B:ζ^2*(b i)^2<=zP^2*bP^2:=c8 f y sN sN;exact c3 V sN);nlinarith[cv ((1/4:O)*(ζ*du i)-2*(ζ*b i*u))]));have g:=(eu λi (_:i∈eF)=>k i);simp only[eJ]at g ⊢;dsimp[l];simp only[eJ];linarith);have h6 : -(ζ^2*u*fP)<=zP^2*u^2+zP^2*fP^2:=(by have x:(ζ*u)^2<=zP^2*u^2:=(by rw[cR];exact c3 f sN);have s:(ζ*fP)^2<=zP^2*fP^2:=(by rw[cR];exact c3 f sN);nlinarith[cv (ζ*u+ζ*fP)]);have F:1<=kP^2:=nl;have z:3*dZ^2*u^2<=3*kP^2*dZ^2*u^2:=(by have G:0<=dZ^2*u^2:=J;nlinarith);have t:0<=ζ^2*l:=c9 sN m;have A:ζ^2*u*(fP-∑i:T,b i*du i)=ζ^2*u*fP-ζ^2*u*∑i:T,b i*du i:=rr;have q:(1/4:O)*((1308*kP^2*dZ^2+48*bP^2*zP^2+4*zP^2)*u^2+20*zP^2*r+4*zP^2*fP^2)=327*kP^2*dZ^2*u^2+12*bP^2*zP^2*u^2+zP^2*u^2+5*zP^2*r+zP^2*fP^2:=rr;linarith
lemma M4 {rP:O}(p:0<=rP){u a k:Q}{l:X->M3}{e b:T->Q}{kP bP zP dZ:O}(t:1<=kP)(hB:0<=bP)(hZ:0<=zP)(X3:0<=dZ)(fT:∀x∈U rP,iK O 2 u x)(c:∀x∈U rP,iK O 1 a x)(fB:∀i j:T,∀x∈U rP,iK O 1 (λy=>l y i j) x)(d:∀i:T,∀x∈U rP,iK O 1 (e i) x)(s:∀i:T,CO (b i) (U rP))(n:CO k (U rP))(f:∀x∈U rP,(∃i:T,|x i|=rP)->a x=0)(h:∀x∈U rP,|a x|<=zP)(g:∀i:T,∀x∈U rP,|W i a x|<=dZ)(Fx:∀x∈U rP,∀r:T->O,(1/2:O)*(∑i:T,(r i)^2)<=∑i:T,∑j:T,l x i j*r i*r j)(FL:∀i j:T,∀x∈U rP,|l x i j|<=kP)(Fr:∀i:T,∀x∈U rP,|b i x|<=bP)(q:∀x∈U rP,(∑i:T,W i (λy=>(∑j:T,l y i j*W j u y)+e i y) x)+(∑i:T,b i x*W i u x)=k x): Z4 rP (λx=>(a x)^2*∑i:T,(W i u x)^2)<=(1308*kP^2*dZ^2+48*bP^2*zP^2+4*zP^2)*Z4 rP (λx=>(u x)^2)+(20*zP^2)*Z4 rP (λx=>∑i:T,(e i x)^2)+(4*zP^2)*Z4 rP (λx=>(k x)^2):=by
 have G:∀i:T,∀x∈U rP,iK O 1 (W i u) x:=(λi x v=>((fT x v).fderiv_right (m:=(1:ℕ∞ω)) nc).clm_apply gO);have R:∀i:T,CO (W i u) (U rP):= (λi x v=>(cW (G i x v).continuousAt));have h0:CO u (U rP):= (λx v=>(cW (fT x v).continuousAt));have K:CO a (U rP):= (λx v=>(cW (c x v).continuousAt));have hb:∀i:T,CO (W i a) (U rP):= (λi x v=>(cW (((c x v).fderiv_right (m:=(0:ℕ∞ω)) nc).clm_apply gO).continuousAt));have hk:∀i j:T,CO (λy=>l y i j) (U rP):= (λi j x v=>(cW (fB i j x v).continuousAt));have h6:∀i:T,CO (e i) (U rP):= (λi x v=>(cW (d i x v).continuousAt));let w:T->Q:=(λi y=>(∑j:T,l y i j*W j u y)+e i y);let F:T->Q:=(λi y=>(a y)^2*u y*w i y);have A:∀i:T,∀x∈U rP,DA (w i) x:=(λi x v=>(gL λj _=>((fB i j x v).differentiableAt gz).mul ((G j x v).differentiableAt gz)).add ((d i x v).differentiableAt gz));have h1:∀x∈U rP,DA (λy=>(a y)^2) x:=(λx v=>((c x v).differentiableAt gz).pow 2);have B:∀x∈U rP,DA (λy=>(a y)^2*u y) x:=(λx v=>(h1 x v).mul ((fT x v).differentiableAt Y));have M:∀i:T,∀x∈U rP,W i (λy=>(a y)^2*u y) x=2*a x*W i a x*u x+(a x)^2*W i u x:=(λi x v=>(by rw[Z8 (h1 x v) ((fT x v).differentiableAt Y)];have hr:W i (λy=>(a y)^2) x=2*a x*W i a x:=(by have hd:=((c x v).differentiableAt gz).hasFDerivAt.pow 2;change (fderiv O (λy=>(a y)^2) x) (es i)=_;rw[hd.fderiv];simp[W]);rw[hr]));have P:∀i:T,CO (W i (F i)) (U rP):= (λi=>(by have h7:CO (w i) (U rP):= (gt eF λj _=>(hk i j).mul (R j)).add (h6 i);have h4:CO (W i (w i)) (U rP):=(by have hs:∀x∈U rP,iK O 1 (w i) x:=(λx v=>(ContDiffAt.sum λj _=>(fB i j x v).mul (G j x v)).add (d i x v));intro x v;exact (cW (((hs x v).fderiv_right (m:=(0:ℕ∞ω)) nc).clm_apply gO).continuousAt));have ht:∀x∈U rP,W i (F i) x=(2*a x*W i a x*u x+(a x)^2*W i u x)*w i x+(a x)^2*u x*W i (w i) x:=(λx v=>(by rw[Z8 (B x v) (A i x v),M i x v]));exact (((((gr.mul K).mul (hb i)).mul h0).add ((K.pow 2).mul (R i))).mul h7 |>.add (((K.pow 2).mul h0).mul h4)).congr ht));have Z:Z4 rP (λx=>∑i:T,W i (F i) x)=0:=Sn p (λi x v=>(B x v).mul (A i x v)) P (λi x v hw=>by dsimp[F];rw[f x v ⟨i,hw⟩];ring);let h2:Q:=(λx=>(a x)^2*∑i:T,(W i u x)^2);let z:Q:=(λx=>(1308*kP^2*dZ^2+48*bP^2*zP^2+4*zP^2)*(u x)^2+(20*zP^2)*(∑i:T,(e i x)^2)+(4*zP^2)*(k x)^2);have hu:∀x∈U rP,(1/4:O)*h2 x<=(1/4:O)*z x+∑i:T,W i (F i) x:=(λx v=>(by have hg:∑i:T,W i (F i) x=(a x)^2*(∑i:T,∑j:T,l x i j*W i u x*W j u x)+(2*a x*u x)*(∑i:T,∑j:T,l x i j*W i a x*W j u x)+(2*a x*u x)*(∑i:T,W i a x*e i x)+(a x)^2*(∑i:T,W i u x*e i x)+(a x)^2*u x*(k x-∑i:T,b i x*W i u x):=(by have hh:∀i:T,W i (F i) x=(2*a x*W i a x*u x+(a x)^2*W i u x)*w i x+(a x)^2*u x*W i (w i) x:=(λi=>(by rw[Z8 (B x v) (A i x v),M i x v]));simp_rw[hh,eo,<-eG];have hi:∑i:T,W i (w i) x=k x-∑i:T,b i x*W i u x:=(by linarith[q x v]);rw[hi];dsimp[w];simp only[eJ];ring);rw[hg];exact R2 t (h x v) (λi=>g i x v) (Fx x v (λi=>W i u x)) (λi j=>FL i j x v) (λi=>Fr i x v)));have hc:CO h2 (U rP):= (K.pow 2).mul (gt eF λi _=>(R i).pow 2);have he:CO z (U rP):= ((gr.mul (h0.pow 2)).add (gr.mul (gt eF λi _=>(h6 i).pow 2))).add (gr.mul (n.pow 2));have h3:CO (λx=>∑i:T,W i (F i) x) (U rP):= (gt eF λi _=>P i);have hl:CO (λx=>(1/4:O)*h2 x) (U rP):= gr.mul hc;have hf:CO (λx=>(1/4:O)*z x) (U rP):= gr.mul he;have hm:=Yg p hl (hf.add h3) hu;have h5:((λx=>(1/4:O)*z x)+λx=>∑i:T,W i (F i) x)=λx=>(1/4:O)*z x+∑i:T,W i (F i) x:=rfl;rw[Zc,h5,ZD p hf h3,Zc,Z,e7]at hm;have hj:Z4 rP h2<=Z4 rP z:=V;have ha:Z4 rP z=(1308*kP^2*dZ^2+48*bP^2*zP^2+4*zP^2)*Z4 rP (λx=>(u x)^2)+(20*zP^2)*Z4 rP (λx=>∑i:T,(e i x)^2)+(4*zP^2)*Z4 rP (λx=>(k x)^2):=(by have hn:CO (λx=>(1308*kP^2*dZ^2+48*bP^2*zP^2+4*zP^2)*(u x)^2) (U rP):= gr.mul (h0.pow 2);have hp:CO (λx=>(20*zP^2)*∑i:T,(e i x)^2) (U rP):= gr.mul (gt eF λi _=>(h6 i).pow 2);have hv:CO (λx=>(4*zP^2)*(k x)^2) (U rP):= gr.mul (n.pow 2);have hq:CO (λx=>(1308*kP^2*dZ^2+48*bP^2*zP^2+4*zP^2)*(u x)^2+(20*zP^2)*∑i:T,(e i x)^2) (U rP):= hn.add hp;dsimp[z];rw[ZD p hq hv,ZD p hn hp,Zc,Zc,Zc]);exact hj.trans_eq ha
lemma N7 {a:O}(i:0<a){g d:O->O}(j:∀t∈Icc (-a) a,iM g (d t) t)(f:CO g (Icc (-a) a))(e:CO d (Icc (-a) a)){t:O}(h:t∈Icc (-a) a): (g t)^2<=(1/a)*(∫ s in (-a)..a,(g s)^2)+(4*a)*(∫ s in (-a)..a,(d s)^2):=by
 have m : -a<=a:=V;have hj:af g volume (-a) a:=(f.mono (by rw[g3 m])).intervalIntegrable;have z:af (λs=>(g s)^2) volume (-a) a:=((f.pow 2).mono (by rw[g3 m])).intervalIntegrable;have P:af d volume (-a) a:=(e.mono (by rw[g3 m])).intervalIntegrable;have l:af (λs=>|d s|) volume (-a) a:=(e.abs.mono (by rw[g3 m])).intervalIntegrable;have w:af (λs=>(d s)^2) volume (-a) a:=((e.pow 2).mono (by rw[g3 m])).intervalIntegrable
 have h4:∀s∈Icc (-a) a,|g t|<=|g s|+∫ k in (-a)..a,|d k|:=λs hs=>by
  have hk:=a4 (λk y=>j k (by
   rcases le_total s t with K | M
   . rw[g3 K]at y;exact ⟨hs.1.trans y.1,y.2.trans h.2⟩
   . rw[Set.uIcc_of_ge M]at y;exact ⟨h.1.trans y.1,y.2.trans hs.2⟩))
   (P.mono_set (g1 (by rwa[g3 m]) (by rwa[g3 m])))
  have hc:g t=g s+∫ k in s..t,d k:=V;have A:|∫ k in s..t,d k|<=∫ k in (-a)..a,|d k|:=by
   have n:∀u v:O,-a<=u->u<=v->v<=a->(∫ k in u..v,|d k|)<=∫ k in (-a)..a,|d k|:=(λu v hu hb hv=>(by have p:u∈uIcc (-a) a:=(by rw[g3 m];exact ⟨hu,hb.trans hv⟩);have x:v∈uIcc (-a) a:=(by rw[g3 m];exact ⟨hu.trans hb,hv⟩);have B:(-a)∈uIcc (-a) a:=(by rw[g3 m];exact g4.mpr m);have r:a∈uIcc (-a) a:=(by rw[g3 m];exact g5.mpr m);have h1:=a5 (a:=-a) (b:=u) (c:=a) (l.mono_set (g1 B p)) (l.mono_set (g1 p r));have h2:=a5 (a:=u) (b:=v) (c:=a) (l.mono_set (g1 p x)) (l.mono_set (g1 x r));have hn:0<=∫ k in (-a)..u,|d k|:=a8 hu (λ_ _=>aN);have hp:0<=∫ k in v..a,|d k|:=a8 hv (λ_ _=>aN);linarith));rcases le_total s t with K | M
   . exact (intervalIntegral.abs_integral_le_integral_abs K).trans (n s t hs.1 K h.2)
   . rw[intervalIntegral.integral_symm,cn];exact (intervalIntegral.abs_integral_le_integral_abs M).trans (n t s h.1 M hs.2)
  calc
   |g t|=|g s+∫ k in s..t,d k|:=by rw[hc]
   _<=|g s|+|∫ k in s..t,d k|:=aL
   _<=|g s|+∫ k in (-a)..a,|d k|:=add_le_add_right A |g s|
 have R:∀s∈Icc (-a) a,(g t)^2<=2*(g s)^2+2*(∫ k in (-a)..a,|d k|)^2:=(λs hs=>(by have h1:=h4 s hs;have h2:|g t|^2<=(|g s|+∫ k in (-a)..a,|d k|)^2:=cz aN h1 2;rw[cu]at h2;have h3:(|g s|+∫ k in (-a)..a,|d k|)^2<=2*|g s|^2+2*(∫ k in (-a)..a,|d k|)^2:=(by nlinarith[cv (|g s| - ∫ k in (-a)..a,|d k|)]);rw[cu]at h3;linarith));have q:=a7 m ag ((z.const_mul 2).add ag) R;rw[ad (z.const_mul 2) ag,a6,aa,aa]at q;simp only[eL]at q;have hx:(∫ k in (-a)..a,|d k|)^2<=(2*a)*∫ k in (-a)..a,(d k)^2:=(by let G:=∫ k in (-a)..a,|d k|;let I2:=∫ k in (-a)..a,(d k)^2;have F:0<=∫ k in (-a)..a,((2*a)*|d k| - G)^2:=a8 m (λ_ _=>sN);have h5:(λk=>((2*a)*|d k| - G)^2)=λk=>((2*a)^2*(d k)^2-(4*a*G)*|d k|)+G^2:=(by ext k;rw[<-cu (d k)];ring);rw[h5,ad ((w.const_mul _).sub (l.const_mul _)) ag,ae (w.const_mul _) (l.const_mul _),a6,a6,aa]at F;simp only[eL]at F;have Z:0<2*a:=V;have hq:(2*a)^2*I2-4*a*G*G+(a - -a)*G^2=(2*a)*((2*a)*I2-G^2):= rr;have he:0<=(2*a)*((2*a)*I2-G^2):= V;have hr:=nonneg_of_mul_nonneg_right he Z;linarith)
 have h6:a - -a=2*a:=rr;rw[h6]at q;have hf:(2*a)*(g t)^2<=2*(∫ s in (-a)..a,(g s)^2)+(8*a^2)*(∫ k in (-a)..a,(d k)^2):= nl;have Z:0<2*a:=V;have h7:(g t)^2<=(2*(∫ s in (-a)..a,(g s)^2)+(8*a^2)*(∫ k in (-a)..a,(d k)^2))/(2*a):= (dJ Z).mpr V;refine h7.trans_eq ?_;field_simp[i.ne'];ring
lemma Sm {a:O}(b:0<=a){g:Q}(c:CO g (U a)): (∫ t2 in (-a)..a,∫ t0 in (-a)..a,∫ t1 in (-a)..a,g (Zr t0 t1 t2))=Z4 a g:=by
 have l : -a<=a:=V;have d:CO (λp:O × O=>∫ t1 in (-a)..a,g (Zr p.2 t1 p.1)) (Icc (-a) a ×ˢ Icc (-a) a):=by
  have m:CO (λp:O × O=>∫ t1 in (-a)..a,g (Zr p.1 t1 p.2)) (Icc (-a) a ×ˢ Icc (-a) a):=by
   have n:CO (λq:X=>g (Zr (q 0) (q 2) (q 1))) (U a):=by
    have e:Continuous (λq:X=>Zr (q 0) (q 2) (q 1)):=
     (bo 2 (λ_:T=>O)).comp (gI λi=>by
      fin_cases i
      . exact (ep (0:T)).continuous
      . exact (ep (2:T)).continuous
      . exact (ep (1:T)).continuous)
    exact c.comp e.continuousOn (λq k=>by
     rw[Uc]at k;exact Zh k.1 k.2.2 k.2.1)
   simpa using Uw n
  exact m.comp continuous_swap.continuousOn (λ(p:O × O) j=>⟨j.2,j.1⟩)
 rw[YB b d];unfold Z4;apply a9;intro t0 h;rw[g3 l]at h;have f:CO (λp:O × O=>g (Zr t0 p.2 p.1)) (Icc (-a) a ×ˢ Icc (-a) a):= c.comp ((Vi t0).comp continuous_swap).continuousOn (λ(p:O × O) j=>Zh h j.2 j.1);exact YB b f
lemma NY {a:O}(e:0<a){f:Q}(l:∀x∈U a,iK O 2 f x){c j b:O}(h:c∈Icc (-a) a)(n:j∈Icc (-a) a)(d:b∈Icc (-a) a): (f (Zr c j b))^2<=(1/a)^2*(∫ t0 in (-a)..a,∫ t1 in (-a)..a,(f (Zr t0 t1 b))^2)+4*(∫ t0 in (-a)..a,∫ t1 in (-a)..a,(W 0 f (Zr t0 t1 b))^2)+4*(∫ t0 in (-a)..a,∫ t1 in (-a)..a,(W 1 f (Zr t0 t1 b))^2)+(4*a)^2*(∫ t0 in (-a)..a,∫ t1 in (-a)..a,(W 0 (W 1 f) (Zr t0 t1 b))^2):=by
 have K : -a<=a:=V;have s:∀{g:Q} {k:ℕ},(∀x∈U a,iK O (k+1) g x) ->
  ∀i:T,∀x∈U a,iK O k (W i g) x:=λ{g k} B i x hx =>
  ((B x hx).fderiv_right (m:=(k:ℕ∞ω)) nc).clm_apply gO
 have q:∀{g:Q} {k:ℕ},(∀x∈U a,iK O k g x)->CO g (U a):= (λB x hx=>(cW (B x hx).continuousAt));have M:∀{g:Q},(∀x∈U a,iK O 1 g x)->∀t1∈Icc (-a) a,(g (Zr c t1 b))^2<=(1/a)*(∫ t0 in (-a)..a,(g (Zr t0 t1 b))^2)+(4*a)*(∫ t0 in (-a)..a,(W 0 g (Zr t0 t1 b))^2):= (λB t1 u=>N7 e (λt F=>RT ((B _ (Zh F u d)).differentiableAt gz)) ((q B).comp (SI t1 b).continuousOn (λt F=>Zh F u d)) ((q (s B 0)).comp (SI t1 b).continuousOn (λt F=>Zh F u d)) h);have P:∀x∈U a,iK O 1 f x:=(λx hx=>(l x hx).of_le nc);have y:∀x∈U a,iK O 1 (W 1 f) x:=s l 1;have hb:(f (Zr c j b))^2<=(1/a)*(∫ t1 in (-a)..a,(f (Zr c t1 b))^2)+(4*a)*(∫ t1 in (-a)..a,(W 1 f (Zr c t1 b))^2):= N7 e (λt F=>RS ((P _ (Zh h F d)).differentiableAt gz)) ((q P).comp (UL c b).continuousOn (λt F=>Zh h F d)) ((q y).comp (UL c b).continuousOn (λt F=>Zh h F d)) n;have r:∀{g:Q},(∀x∈U a,iK O 1 g x)->(∫ t1 in (-a)..a,(g (Zr c t1 b))^2)<=(1/a)*(∫ t0 in (-a)..a,∫ t1 in (-a)..a,(g (Zr t0 t1 b))^2)+(4*a)*(∫ t0 in (-a)..a,∫ t1 in (-a)..a,(W 0 g (Zr t0 t1 b))^2):=
  λ{g} B=>by have R:=(q B).pow 2;have Z:=(q (s B 0)).pow 2;have z:CO (λp:O × O=>(g (Zr p.1 p.2 b))^2) (Icc (-a) a ×ˢ Icc (-a) a):= R.comp (R1 b).continuousOn (λp G=>Zh G.1 G.2 d);have w:CO (λp:O × O=>(W 0 g (Zr p.1 p.2 b))^2) (Icc (-a) a ×ˢ Icc (-a) a):= Z.comp (R1 b).continuousOn (λp G=>Zh G.1 G.2 d);have A:CO (λp:O × O=>(g (Zr p.2 p.1 b))^2) (Icc (-a) a ×ˢ Icc (-a) a):= z.comp continuous_swap.continuousOn (λ(p:O × O) G=>⟨G.2,G.1⟩);have v:CO (λp:O × O=>(W 0 g (Zr p.2 p.1 b))^2) (Icc (-a) a ×ˢ Icc (-a) a):= w.comp continuous_swap.continuousOn (λ(p:O × O) G=>⟨G.2,G.1⟩);have h6:af (λt1=>(g (Zr c t1 b))^2) volume (-a) a:=(R.comp (UL c b).continuousOn (λt1 u=>Zh h (by rwa[g3 K]at u) d)).intervalIntegrable;have h3:af (λt1=>∫ t0 in (-a)..a,(g (Zr t0 t1 b))^2) volume (-a) a:=((Yy A).mono (by rw[g3 K])).intervalIntegrable;have h4:af (λt1=>∫ t0 in (-a)..a,(W 0 g (Zr t0 t1 b))^2) volume (-a) a:=((Yy v).mono (by rw[g3 K])).intervalIntegrable;have hm:=a7 K h6 ((h3.const_mul (1/a)).add (h4.const_mul (4*a))) (λt1 u=>M B t1 u);rw[ad (h3.const_mul _) (h4.const_mul _),a6,a6,YB (f:=λt1 t0=>(g (Zr t0 t1 b))^2) e.le A,YB (f:=λt1 t0=>(W 0 g (Zr t0 t1 b))^2) e.le v]at hm;exact hm
 have hc:(1/a)*(∫ t1 in (-a)..a,(f (Zr c t1 b))^2)<=(1/a)^2*(∫ t0 in (-a)..a,∫ t1 in (-a)..a,(f (Zr t0 t1 b))^2)+4*(∫ t0 in (-a)..a,∫ t1 in (-a)..a,(W 0 f (Zr t0 t1 b))^2):=by
  calc
   (1/a)*(∫ t1 in (-a)..a,(f (Zr c t1 b))^2)
    ≤ (1/a)*((1/a)*(∫ t0 in (-a)..a,∫ t1 in (-a)..a,(f (Zr t0 t1 b))^2)+(4*a)*(∫ t0 in (-a)..a,∫ t1 in (-a)..a,(W 0 f (Zr t0 t1 b))^2)):= c2 (r P) J
   _=_:=by field_simp[e.ne']
 have hd:(4*a)*(∫ t1 in (-a)..a,(W 1 f (Zr c t1 b))^2)<=4*(∫ t0 in (-a)..a,∫ t1 in (-a)..a,(W 1 f (Zr t0 t1 b))^2)+(4*a)^2*(∫ t0 in (-a)..a,∫ t1 in (-a)..a,(W 0 (W 1 f) (Zr t0 t1 b))^2):=by
  calc
   (4*a)*(∫ t1 in (-a)..a,(W 1 f (Zr c t1 b))^2)
    ≤ (4*a)*((1/a)*(∫ t0 in (-a)..a,∫ t1 in (-a)..a,(W 1 f (Zr t0 t1 b))^2)+(4*a)*(∫ t0 in (-a)..a,∫ t1 in (-a)..a,(W 0 (W 1 f) (Zr t0 t1 b))^2)):= c2 (r y) J
   _=_:=by field_simp[e.ne']
 linarith
lemma NA {a:O}(c:0<a){h:Q}(d:∀x∈U a,iK O 3 h x){y:X}(b:y∈U a): (h y)^2<=(1/a)^3*Z4 a (λx=>(h x)^2)+(4/a)*(Z4 a (λx=>(W 0 h x)^2)+Z4 a (λx=>(W 1 h x)^2)+Z4 a (λx=>(W 2 h x)^2))+(16*a)*(Z4 a (λx=>(W 0 (W 1 h) x)^2)+Z4 a (λx=>(W 0 (W 2 h) x)^2)+Z4 a (λx=>(W 1 (W 2 h) x)^2))+(64*a^3)*Z4 a (λx=>(W 0 (W 1 (W 2 h)) x)^2):=by
 have R : -a<=a:=V;have l:∀{f:Q} {k:ℕ},(∀x∈U a,iK O (k+1) f x) ->
  ∀i:T,∀x∈U a,iK O k (W i f) x:=λ{f k} w i x K =>
  ((w x K).fderiv_right (m:=(k:ℕ∞ω)) nc).clm_apply gO
 have B:∀i,∀x∈U a,iK O 2 (W i h) x:=(λi=>l d i);have j:∀{f:Q} {k:ℕ},(∀x∈U a,iK O k f x)->CO f (U a):= (λw x K=>(cW (w x K).continuousAt));rw[Uc]at b;have z:h y=h (Zr (y 0) (y 1) (y 2)):=(by rw[MT]);rw[z];have h4:(h (Zr (y 0) (y 1) (y 2)))^2<=(1/a)*(∫ v in (-a)..a,(h (Zr (y 0) (y 1) v))^2)+(4*a)*(∫ v in (-a)..a,(W 2 h (Zr (y 0) (y 1) v))^2):= N7 c (λt M=>RR ((d _ (Zh b.1 b.2.1 M)).differentiableAt Y)) ((j d).comp (V8 (y 0) (y 1)).continuousOn (λt M=>Zh b.1 b.2.1 M)) ((j (B 2)).comp (V8 (y 0) (y 1)).continuousOn (λt M=>Zh b.1 b.2.1 M)) b.2.2;have n:∀{f:Q},(∀x∈U a,iK O 2 f x)->(∫ v in (-a)..a,(f (Zr (y 0) (y 1) v))^2)<=(1/a)^2*Z4 a (λx=>(f x)^2)+4*Z4 a (λx=>(W 0 f x)^2)+4*Z4 a (λx=>(W 1 f x)^2) +
  (4*a)^2*Z4 a (λx=>(W 0 (W 1 f) x)^2):= λ{f} w=>by
  have r:=(j w).pow 2;have p:=(j (l w 0)).pow 2;have s:=(j (l w 1)).pow 2;have u:=(j (l (l w 1) 0)).pow 2;have e:∀{g:Q},CO g (U a)->af (λv=>∫ t0 in (-a)..a,∫ t1 in (-a)..a,g (Zr t0 t1 v))
   volume (-a) a:=λ{g} hg=>by
   have Z:CO (λq:X=>g (Zr (q 1) (q 2) (q 0))) (U a):=by
    have F:Continuous (λq:X=>Zr (q 1) (q 2) (q 0)):=
     (bo 2 (λ_:T=>O)).comp (gI λi=>by
      fin_cases i
      . exact (ep (1:T)).continuous
      . exact (ep (2:T)).continuous
      . exact (ep (0:T)).continuous)
    exact hg.comp F.continuousOn (λq P=>by
     rw[Uc]at P;exact Zh P.2.1 P.2.2 P.1)
   simpa using Y8 c.le Z
  have hm:=a7 R (Yk c.le r b.1 b.2.1) ((((e r).const_mul _).add ((e p).const_mul _)).add ((e s).const_mul _) |>.add ((e u).const_mul _)) (λv h0=>NY c w b.1 b.2.1 h0);rw[ad ((((e r).const_mul _).add ((e p).const_mul _)).add ((e s).const_mul _)) ((e u).const_mul _),ad (((e r).const_mul _).add ((e p).const_mul _)) ((e s).const_mul _),ad ((e r).const_mul _) ((e p).const_mul _),a6,a6,a6,a6,Sm c.le r,Sm c.le p,Sm c.le s,Sm c.le u]at hm;exact hm
 have G:=n (λx K=>(d x K).of_le nc);have A:=n (B 2);have h2:(1/a)*(∫ v in (-a)..a,(h (Zr (y 0) (y 1) v))^2)<=(1/a)^3*Z4 a (λx=>(h x)^2)+(4/a)*Z4 a (λx=>(W 0 h x)^2)+(4/a)*Z4 a (λx=>(W 1 h x)^2)+(16*a)*Z4 a (λx=>(W 0 (W 1 h) x)^2):=by
  calc
   (1/a)*(∫ v in (-a)..a,(h (Zr (y 0) (y 1) v))^2)
    ≤ (1/a)*((1/a)^2*Z4 a (λx=>(h x)^2)+4*Z4 a (λx=>(W 0 h x)^2)+4*Z4 a (λx=>(W 1 h x)^2)+(4*a)^2*Z4 a (λx=>(W 0 (W 1 h) x)^2)):= c2 G J
   _=_:=by field_simp[c.ne'];ring
 have h3:(4*a)*(∫ v in (-a)..a,(W 2 h (Zr (y 0) (y 1) v))^2)<=(4/a)*Z4 a (λx=>(W 2 h x)^2)+(16*a)*Z4 a (λx=>(W 0 (W 2 h) x)^2)+(16*a)*Z4 a (λx=>(W 1 (W 2 h) x)^2)+(64*a^3)*Z4 a (λx=>(W 0 (W 1 (W 2 h)) x)^2):=by
  calc
   (4*a)*(∫ v in (-a)..a,(W 2 h (Zr (y 0) (y 1) v))^2)
    ≤ (4*a)*((1/a)^2*Z4 a (λx=>(W 2 h x)^2)+4*Z4 a (λx=>(W 0 (W 2 h) x)^2)+4*Z4 a (λx=>(W 1 (W 2 h) x)^2)+(4*a)^2*Z4 a (λx=>(W 0 (W 1 (W 2 h)) x)^2)):= c2 A J
   _=_:=by field_simp[c.ne'];ring
 linarith
abbrev ZS:=MvPolynomial (T) O
def Y7:ZS:=MvPolynomial.X 0^2+MvPolynomial.X 1^2+MvPolynomial.X 2^2
def Y5 (p:ZS): ZS:=∑i:T,bA i (bA i p)
def N (p:ZS)(x:X): O:=MvPolynomial.eval (λi=>x i) p
lemma UG:Y7.IsHomogeneous 2:=by unfold Y7;exact ((bF O (0:T)).pow 2).add ((bF O (1:T)).pow 2) |>.add ((bF O (2:T)).pow 2)
lemma PN (s:T →₀ ℕ): s.degree=s 0+s 1+s 2:=by have a:s.degree=∑i∈s.support,s i:=rfl;rw[a,Finset.sum_subset (Finset.subset_univ _) (λi _ b=>Finsupp.notMem_support_iff.mp b),eJ]
lemma Uz {p:ZS}{d:ℕ}(a:p.IsHomogeneous d){s:T →₀ ℕ}(b:s∈p.support): s 0+s 1+s 2=d:=by have h:=a.degree_eq_sum_deg_support b;have c:∑i∈s.support,s i=∑i:T,s i:=Finset.sum_subset (Finset.subset_univ _) (λi _ e=>Finsupp.notMem_support_iff.mp e);rw[c,eJ]at h;exact h.symm
lemma U9 {p:ZS}{d:ℕ}(a:p.IsHomogeneous d)(i:T): (bA i p).IsHomogeneous (d-1):=by
 rw[p.as_sum,gA];apply h8;intro s e;have c:s 0+s 1+s 2=d:=Uz a e;rw[gZ];by_cases b:s i=0
 . simp[b,bG]
 . apply MvPolynomial.isHomogeneous_monomial
   rw[PN];simp only[Finsupp.tsub_apply,Finsupp.single_apply];fin_cases i
   . change s 0≠0 at b;change (s 0-1)+(s 1-0)+(s 2-0)=d-1;omega
   . change s 1≠0 at b;change (s 0-0)+(s 1-1)+(s 2-0)=d-1;omega
   . change s 2≠0 at b;change (s 0-0)+(s 1-0)+(s 2-1)=d-1;omega
lemma Pd {p:ZS}{d:ℕ}(a:p.IsHomogeneous d): (Y5 p).IsHomogeneous (d-2):=by unfold Y5;apply h8;intro i _;have b:=U9 (U9 a i) i;rwa[Nat.sub_sub]at b
lemma K3 (p q:ZS): Y5 (p-q)=Y5 p-Y5 q:=by unfold Y5;simp[er]
lemma PZ (c:O)(p:ZS): Y5 (bH c*p)=bH c*Y5 p:=by unfold Y5;simp[bw,eG]
lemma K2 {b:Type*}(s:Finset b)(f:b->ZS): Y5 (∑a∈s,f a)=∑a∈s,Y5 (f a):=by unfold Y5;simp_rw[gA];rw[eB]
lemma Nz {p:ZS}{d:ℕ}(a:p.IsHomogeneous d): ∑i:T,MvPolynomial.X i*bA i p=bH (d:O)*p:=by
 conv_lhs=>rw[p.as_sum]
 conv_rhs=>rw[p.as_sum]
 simp_rw[gA,eG];rw[eB];apply sC;intro s k;have e:s 0+s 1+s 2=d:=Uz a k
 have c:∀i:T,MvPolynomial.X i*bA i (MvPolynomial.monomial s (MvPolynomial.coeff s p))=MvPolynomial.monomial s ((s i:O)*MvPolynomial.coeff s p):= λi=>by
  rw[gZ,MvPolynomial.X,bE];by_cases g:s i=0
  . simp[g]
  . have f:Finsupp.single i 1+(s-Finsupp.single i 1)=s:=by
     ext j;simp only[Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_apply];split_ifs with h
     . subst h;omega
     . omega
    rw[f,e9,ed]
 simp_rw[c,<-gA];have b:∑i:T,(s i:O)*MvPolynomial.coeff s p=(d:O)*MvPolynomial.coeff s p:=(by rw[<-eH];congr 1;rw[eJ];exact_mod_cast e);rw[b,bD]
lemma Pt (i:T): bA i Y7=bH 2*MvPolynomial.X i:=by unfold Y7;have a:bH (2:O)=(2:ZS):= map_ofNat bH 2;simp only[map_add,MvPolynomial.pderiv_pow,bz,a];fin_cases i <;> (simp[Pi.single_apply,Fin.ext_iff];try ring)
lemma RN {q:ZS}{d:ℕ}(a:q.IsHomogeneous d): Y5 (Y7*q)=Y7*Y5 q+bH ((4*d+6:ℕ): O)*q:=by have c:bH (2:O)=(2:ZS):= map_ofNat bH 2;have e:(3:ZS)=bH 3:=(map_ofNat bH 3).symm;have f:bH (4:O)=(4:ZS):= map_ofNat bH 4;have b:∀i:T,bA i (bA i (Y7*q))=Y7*bA i (bA i q)+bH 4*(MvPolynomial.X i*bA i q)+bH 2*q:=(λi=>(by rw[bx,Pt,map_add,bx,bw,MvPolynomial.pderiv_X_self,bx,Pt,c,f];ring));unfold Y5;simp_rw[b,eo,<-eG];rw[Nz a];simp only[ey,eD,eI,eK,eO];have g:bH 4*(bH (d:O)*q)+bH 2*((3:ZS)*q)=bH ((4*d+6:ℕ): O)*q:=(by rw[e,<-ee,<-ee,<-ec,<-ib,<-ib,<-map_add];congr 1;push_cast;ring);rw[add_assoc,g]
lemma SE {h:ZS}{d:ℕ}(a:h.IsHomogeneous d)(b:Y5 h=0)(j:ℕ): Y5 (Y7^(j+1)*h)=bH (((2*(j+1))*(2*d+2*j+3): ℕ): O)*(Y7^j*h):=by
 induction j with
 | zero=>simp only[e8,cN,cM,e9,Nat.add_zero,e5];rw[RN a,b,e5,e8];congr 2;push_cast;ring
 | succ j ih=>have c:(Y7^(j+1)*h).IsHomogeneous (2*(j+1)+d):= (UG.pow (j+1)).mul a;rw[cJ,ee,RN c,ih];have e:Y7*(bH (((2*(j+1))*(2*d+2*j+3): ℕ): O)*(Y7^j*h))=bH (((2*(j+1))*(2*d+2*j+3): ℕ): O)*(Y7^(j+1)*h):=(by rw[cJ];ring);rw[e,<-ec,<-map_add];congr 2;push_cast;ring
lemma SF:∀(k:ℕ) (p:ZS),p.IsHomogeneous k->∃h:ℕ->ZS,(∀ j ≤ k/2,(h j).IsHomogeneous (k-2*j)/\Y5 (h j)=0)/\p=∑j∈em (k/2+1),Y7^j*h j:=by
 intro k;induction k using iW with
 | h k ih =>
  intro p G;by_cases R:k<2
  . have K:k/2=0:=oo;have r:Y5 p=0:=by
     unfold Y5;apply ez;intro i _;rw[p.as_sum,gA,gA];apply ez;intro s Z;have n:s 0+s 1+s 2=k:=Uz G Z;have F:s i<=1:=by
      fin_cases i
      . change s 0<=1;omega
      . change s 1<=1;omega
      . change s 2<=1;omega
     rw[gZ];by_cases A:s i=0
     . simp[A]
     . have w:s i=1:=oo;rw[gZ];have t:(s-Finsupp.single i (1:ℕ)) i=0:=(by simp[w]);simp[t]
    refine ⟨λ_=>p,λj B=>⟨?_,r⟩,?_⟩
    . have M:j=0:=oo;subst M;simpa using G
    . rw[K];simp
  . push Not at R;have d:(Y5 p).IsHomogeneous (k-2):= Pd G;obtain ⟨g,a,v⟩:=ih (k-2) oo (Y5 p) d;let c:ℕ->O:=(λj=>(((2*(j+1))*(2*(k-2-2*j)+2*j+3): ℕ): O)⁻¹);let q:ZS:=∑j∈em ((k-2)/2+1),Y7^j*(bH (c j)*g j);let P:ZS:=p-Y7*q;have l:(Y7*q).IsHomogeneous k:=(by rw[eG];apply h8;intro j B;have b:j<=(k-2)/2:=bN.mp (el.mp B);have n:2+(2*j+(k-2-2*j))=k:=oo;rw[<-n];exact UG.mul ((UG.pow j).mul ((a j b).1.C_mul (c j))));have e:Y5 (Y7*q)=Y5 p:=(by rw[eG,K2,v];apply sC;intro j B;have b:j<=(k-2)/2:=bN.mp (el.mp B);have x:Y7*(Y7^j*(bH (c j)*g j))=bH (c j)*(Y7^(j+1)*g j):=(by rw[cJ];ring);rw[x,PZ,SE (a j b).1 (a j b).2 j,<-ee,<-ib];have y:(0:O)<((2*(j+1))*(2*(k-2-2*j)+2*j+3): ℕ):=(by exact_mod_cast Nat.mul_pos oo oo);dsimp[c];rw[dw y.ne',map_one,e9])
    let h:ℕ->ZS:=λj=>match j with | 0=>P | j'+1=>bH (c j')*g j'
    refine ⟨h,?_,?_⟩
    . intro j B;cases j with
      | zero=>exact ⟨by simpa using G.sub l,by simp[h,P,K3,e]⟩
      | succ j' =>
       have z:j'<=(k-2)/2:=oo;have f:k-2-2*j'=k-2*(j'+1):= oo
       exact ⟨f ▸ (a j' z).1.C_mul (c j'),
        by simp[h,PZ,(a j' z).2]⟩
    . have m:k/2+1=((k-2)/2+1)+1:=oo;rw[m,i0];simp only[cM,e9,h,P,q,eG];have u:∑j∈em ((k-2)/2+1),Y7^(j+1)*(bH (c j)*g j)=∑j∈em ((k-2)/2+1),Y7*(Y7^j*(bH (c j)*g j)):=
       sC λj _=>by rw[cJ];ring
      rw[u];ring
lemma Zf (p:ZS): C7 (N p):=by
 induction p using MvPolynomial.induction_on with
 | C a=>have h:N (bH a)=λ_:X=>a:=(funext λ_=>by simp[N]);rw[h];exact gR
 | add p q hp hq=>have h:N (p+q)=λx=>N p x+N q x:=(funext λx=>(by simp[N]));rw[h];exact hp.add hq
 | mul_X p i hp=>have h:N (p*MvPolynomial.X i)=λx=>N p x*x i:=(funext λx=>(by simp[N]));rw[h];exact hp.mul (ep i).contDiff
lemma U1 (i:T)(p:ZS)(x:X): W i (N p) x=N (bA i p) x:=by
 induction p using MvPolynomial.induction_on with
 | C a=>have h:N (bH a)=λ_=>a:=(funext λ_=>by simp[N]);rw[h,ZA,MvPolynomial.pderiv_C];simp[N]
 | add p q hp hq=>have h:N (p+q)=λy=>N p y+N q y:=(funext λ_=>by simp[N]);rw[h,ZZ ((dF (Zf p)) x) ((dF (Zf q)) x),hp,hq,map_add];simp[N]
 | mul_X p j hp =>
  have h:N (p*MvPolynomial.X j)=λy=>N p y*y j :=
   funext λ_=>by simp[N]
  have b:DA (λy:X=>y j) x:=(dP j);rw[h,Z8 ((dF (Zf p)) x) b,hp,Ua i j x,bx,bz];simp only[N,map_add,ib,bC,bB];split_ifs with hji <;> simp[hji,ed]
lemma QM (x:X): N Y7 x=o x:=by simp[N,Y7,Zy]
lemma Yr {p:ZS}{d:ℕ}(a:p.IsHomogeneous d)(t:O)(x:X): N p (t•x)=t^d*N p x:=by
 unfold N
 conv_lhs=>rw[p.as_sum]
 conv_rhs=>rw[p.as_sum]
 simp only[gA,eG,MvPolynomial.eval_monomial];apply sC;intro s f;have c:s 0+s 1+s 2=d:=Uz a f;have b:(s.prod λi e=>(t•x) i^e)=t^d*(s.prod λi e=>x i^e):=(by rw[Finsupp.prod_fintype _ _ (λ_=>cM _),Finsupp.prod_fintype _ _ (λ_=>cM _)];simp only[Fin.prod_univ_three,gn,eL,cR];rw[<-c,cP,cP];ring);rw[b];ring
lemma Yn {p:ZS}{d:ℕ}(a:p.IsHomogeneous d)(x:X): E (N p) x=(d:O)*N p x:=by unfold E;simp_rw[U1];have h:=gB (λq=>N q x) (Nz a);simpa[N,gA] using h
lemma Py (p:ZS)(x:X): YA (N p) x=N (Y5 p) x:=by unfold YA Y5;have b:∀i:T,W i (W i (N p)) x=N (bA i (bA i p)) x:=(λi=>(by have a:W i (N p)=N (bA i p):= (funext λy=>U1 i p y);rw[a,U1]));simp_rw[b];simp[N,gA]
lemma Vu {f:Q}{x:X}(c:iK O 2 f x): Z9 f x=o x*YA f x-(∑i:T,∑j:T,x i*x j*W i (W j f) x)-2*E f x:=by
 have h:∀i j:T,W i (W j f) x=W j (W i f) x:=λi j=>by
  have w:=c.isSymmSndFDerivAt (ss:minSmoothness O 2<=(2:ℕ∞ω))
  have l:∀a b:T,W a (W b f) x=fderiv O (fderiv O f) x (es a) (es b):= λa b=>by
   have q:iK O 1 (fderiv O f) x:=c.fderiv_right (m:=(1:ℕ∞ω)) nc;have r:DA (fderiv O f) x:=q.differentiableAt gz;have s:W b f=bf O O (es b) ∘ fderiv O f:=rfl;rw[W,s,bS x (bf O O (es b)).differentiableAt r]
   simp
  rw[l i j,l j i];exact w (es i) (es j)
 have n:∀i:T,DA (W i f) x:=(λi=>((c.fderiv_right (m:=(1:ℕ∞ω)) nc).differentiableAt gz).clm_apply (gJ _));have g:∀i:T,DA (λy:X=>y i) x:=(λi=>(dP i));have d:∀i j k:T,W k (λy=>y i*W j f y) x=(if i=k then 1 else 0)*W j f x+x i*W k (W j f) x:=(λi j k=>(by rw[Z8 (g i) (n j),Ua k i x]));have e:∀i j:T,DA (λy=>y i*W j f y) x:=(λi j=>(g i).mul (n j))
 have p:∀k a:T,W k (S a f) x=match a with
  | ⟨0,_⟩=>((if (1:T)=k then 1 else 0)*W 2 f x+x 1*W k (W 2 f) x) -
   ((if (2:T)=k then 1 else 0)*W 1 f x+x 2*W k (W 1 f) x)
  | ⟨1,_⟩=>((if (2:T)=k then 1 else 0)*W 0 f x+x 2*W k (W 0 f) x) -
   ((if (0:T)=k then 1 else 0)*W 2 f x+x 0*W k (W 2 f) x)
  | ⟨2,_⟩=>((if (0:T)=k then 1 else 0)*W 1 f x+x 0*W k (W 1 f) x) -
   ((if (1:T)=k then 1 else 0)*W 0 f x+x 1*W k (W 0 f) x):=
  λk a=>by
   fin_cases a
   . change W k (λy=>y 1*W 2 f y-y 2*W 1 f y) x=_;rw[YS (e 1 2) (e 2 1),d,d]
   . change W k (λy=>y 2*W 0 f y-y 0*W 2 f y) x=_;rw[YS (e 2 0) (e 0 2),d,d]
   . change W k (λy=>y 0*W 1 f y-y 1*W 0 f y) x=_;rw[YS (e 0 1) (e 1 0),d,d]
 unfold Z9 YA E;simp only[eJ,S,p,Zy,Fin.reduceEq,↓reduceIte,e6,e9,e8,e7];have t:=h 0 1;have u:=h 0 2;have v:=h 1 2;rw[t,u,v];ring
lemma VZ {h:ZS}{d:ℕ}(a:h.IsHomogeneous d)(b:Y5 h=0)(x:X): Z9 (N h) x=-((d:O)*((d:O)+1))*N h x:=by
 rw[Vu (cL (Zf h)),Py,b];simp only[N,map_zero,e5,dW];have f:=Yn a x;have g:∑i:T,∑j:T,x i*x j*W i (W j (N h)) x=(d:O)*((d:O)-1)*N h x:=by
  have c:∀j:T,∑i:T,x i*W i (W j (N h)) x=((d:O)-1)*W j (N h) x:=λj=>by
   have k:W j (N h)=N (bA j h):= (funext λy=>U1 j h y);rw[k];have e:=Yn (U9 a j) x;cases d with
   | zero =>
    have l:bA j h=0:=by
     rw[h.as_sum,gA];apply ez;intro s q;have p:s 0+s 1+s 2=0:=Uz a q;have m:s j=0:=by
      fin_cases j
      . change s 0=0;omega
      . change s 1=0;omega
      . change s 2=0;omega
     simp[gZ,m]
    rw[l];have n:N 0=λ_:X=>(0:O):= (funext λ_=>by simp[N]);rw[n];simp[ZA]
   | succ d'=>simpa[E,Nat.cast_succ] using e
  calc
   ∑i:T,∑j:T,x i*x j*W i (W j (N h)) x
    = ∑j:T,x j*∑i:T,x i*W i (W j (N h)) x:=by simp only[eJ];ring
   _=∑j:T,x j*(((d:O)-1)*W j (N h) x):=by apply sC;intro j _;rw[c j]
   _=((d:O)-1)*E (N h) x:=by unfold E;simp only[eJ];ring
   _=(d:O)*((d:O)-1)*N h x:=by rw[f];ring
 rw[g,f];unfold N;ring
lemma SL {R:O}(l:0<=R){w:Q}(h:∀x∈U R,iK O 2 w x)(e:∀a:T,∀x∈U R,S a w x=0)(j:∀x∈U R,(∃i:T,|x i|=R)->w x=0){p q:ZS}{a b:ℕ}(k:a≠b)(f:p.IsHomogeneous a)(c:Y5 p=0)(g:q.IsHomogeneous b)(d:Y5 q=0): Z4 R (λx=>w x*N p x*N q x)=0:=by
 have m:=RV l h (λx _=>(cL (Zf p))) (λx _=>(cL (Zf q))) e j;have t:(λx=>w x*Z9 (N p) x*N q x)=λx=>-((a:O)*((a:O)+1))*(w x*N p x*N q x):= (funext λx=>(by rw[VZ f c x];ring));have n:(λx=>w x*N p x*Z9 (N q) x)=λx=>-((b:O)*((b:O)+1))*(w x*N p x*N q x):= (funext λx=>(by rw[VZ g d x];ring));rw[t,n,Zc,Zc]at m;have r : -((a:O)*((a:O)+1)) ≠ -((b:O)*((b:O)+1)):=by
  intro v;have s:a*(a+1)=b*(b+1):=(by exact_mod_cast (V:(a:O)*((a:O)+1)=(b:O)*((b:O)+1)));rcases lt_or_gt_of_ne k with y | z
  . have :a*(a+1)<b*(b+1):= nl;omega
  . have :b*(b+1)<a*(a+1):= nl;omega
 have u:(-((a:O)*((a:O)+1)) - -((b:O)*((b:O)+1)))*Z4 R (λx=>w x*N p x*N q x)=0:=V;exact (hE.mp u).resolve_left (sub_ne_zero.mpr r)
def Z0:LF->(Q)->(Q)
 | [],f=>f
 | i::l,f=>W i (Z0 l f)
lemma Zm (f:Q): Z0 [] f=f:=rfl
lemma Zu (i:T)(l:LF)(f:Q): Z0 (i::l) f=W i (Z0 l f):= rfl
lemma ZU (a b:LF)(f:Q): Z0 (a++b) f=Z0 a (Z0 b f):=by
 induction a with
 | nil=>rfl
 | cons i a ih=>simp only[List.cons_append,Zu,ih]
lemma Zs {f:Q}(a:C7 f)(i:T): C7 (W i f):= (a.fderiv_right (m:=∞) ss).clm_apply gR
lemma Zo {f:Q}{x:X}(a:C9 f x)(i:T): C9 (W i f) x:=(a.fderiv_right (m:=∞) ss).clm_apply gO
lemma Zg {f:Q}{s:Set X}(a:iO s)(b:C8 f s)(i:T): C8 (W i f) s:=λ_ c=>(Zo (b.contDiffAt (mN a c)) i).contDiffWithinAt
lemma YC {f:Q}{x:X}(a:C9 f x)(l:LF): C9 (Z0 l f) x:=by
 induction l with
 | nil=>exact a
 | cons i l ih=>exact Zo ih i
lemma Zq {f:Q}{s:Set X}(a:iO s)(b:C8 f s)(l:LF): C8 (Z0 l f) s:=λ_ c=>(YC (b.contDiffAt (mN a c)) l).contDiffWithinAt
lemma Vf {f:Q}{x:X}(c:iK O 2 f x)(i j:T): W i (W j f) x=W j (W i f) x:=by
 have h:=c.isSymmSndFDerivAt (ss:minSmoothness O 2<=(2:ℕ∞ω))
 have d:∀a b:T,W a (W b f) x=fderiv O (fderiv O f) x (es a) (es b):= λa b=>by
  have e:DA (fderiv O f) x:=(c.fderiv_right (m:=(1:ℕ∞ω)) nc).differentiableAt gz;have g:W b f=bf O O (es b) ∘ fderiv O f:=rfl;rw[W,g,bS x (bf O O (es b)).differentiableAt e]
  simp
 rw[d i j,d j i];exact h (es i) (es j)
lemma Uq {f g:Q}{x:X}(h:f =ᶠ[nh x] g)(l:LF): Z0 l f =ᶠ[nh x] Z0 l g:=by
 induction l with
 | nil=>exact h
 | cons i l ih=>filter_upwards[ih.eventually_nhds] with y a;exact Z1 a
lemma Sj {f:Q}{s:Set X}(c:iO s)(d:C8 f s){a b:LF}(e:a.Perm b): ∀x∈s,Z0 a f x=Z0 b f x:=by
 induction e with
 | nil=>intro _ _;rfl
 | @cons i l₁' l₂' _ ih=>intro x g;have h:Z0 l₁' f =ᶠ[nh x] Z0 l₂' f:=(by filter_upwards[mN c g] with y m;exact ih y m);exact Z1 h
 | swap i j l=>intro x g;have k:iK O 2 (Z0 l f) x:=(YC (d.contDiffAt (mN c g)) l).of_le (tL);exact Vf k j i
 | trans _ _ ih₁ ih₂=>intro x g;exact (ih₁ x g).trans (ih₂ x g)
lemma VR {f g:Q}{s:Set X}(a:iO s)(b:C8 f s)(c:C8 g s)(l:LF): ∀x∈s,Z0 l (λy=>f y+g y) x=Z0 l f x+Z0 l g x:=by
 induction l with
 | nil=>intro _ _;rfl
 | cons i l ih=>intro x e;have d:Z0 l (λy=>f y+g y) =ᶠ[nh x] λy=>Z0 l f y+Z0 l g y:=(by filter_upwards[mN a e] with y h;exact ih y h);rw[Zu,Z1 d,ZZ (dA (YC (b.contDiffAt (mN a e)) l)) (dA (YC (c.contDiffAt (mN a e)) l))];rfl
lemma SB {f g:Q}{s:Set X}(a:iO s)(b:C8 f s)(c:C8 g s)(l:LF): ∀x∈s,Z0 l (λy=>f y-g y) x=Z0 l f x-Z0 l g x:=by
 induction l with
 | nil=>intro _ _;rfl
 | cons i l ih=>intro x e;have d:Z0 l (λy=>f y-g y) =ᶠ[nh x] λy=>Z0 l f y-Z0 l g y:=(by filter_upwards[mN a e] with y h;exact ih y h);rw[Zu,Z1 d,YS (dA (YC (b.contDiffAt (mN a e)) l)) (dA (YC (c.contDiffAt (mN a e)) l))];rfl
lemma VH {f g:Q}{s:Set X}(b:iO s)(c:C8 f s)(d:C8 g s){x:X}(e:x∈s)(a:∀l:LF,Z0 l f x=0): ∀l:LF,Z0 l (λy=>f y*g y) x=0:=by
 suffices h:∀(n:ℕ) (l:LF),l.length=n->∀(f g:Q),C8 f s->C8 g s->(∀q:LF,Z0 q f x=0)->Z0 l (λy=>f y*g y) x=0 by
  intro l;exact h l.length l rfl f g c d a
 intro n;induction n with
 | zero =>
  intro l p f g _ _ a;cases l with
  | nil=>have m:f x=0:=a [];rw[Zm,m,e6]
  | cons _ _=>simp at p
 | succ n ih =>
  intro l p f g c d a;cases l with
  | nil=>simp at p
  | cons i l =>
   have j:l.length=n:=(by simpa using p);have k:(i::l).Perm (l++[i]):= List.perm_append_singleton i l |>.symm;rw[Sj b (c.mul d) k x e,ZU];have r:W i (λy=>f y*g y) =ᶠ[nh x] λy=>W i f y*g y+f y*W i g y:=(by filter_upwards[mN b e] with y t;exact Z8 (dA (c.contDiffAt (mN b t))) (dA (d.contDiffAt (mN b t))));have u:=(Uq r l).eq_of_nhds;change Z0 l (W i (λy=>f y*g y)) x=0;rw[u,VR b ((Zg b c i).mul d) (c.mul (Zg b d i)) l x e]
   rw[ih l j (W i f) g (Zg b c i) d (λq=>by
    have :Z0 q (W i f) x=Z0 (q++[i]) f x:=by rw[ZU];rfl
    rw[this];exact a _),
    ih l j f (W i g) c (Zg b d i) a,e7]
def Ss {b:Type*}{k:ℕ}(a:Fin (k+1)): (Fin (k+1)->b) ≃ b × (Fin k->b) where
 toFun f:=(f a,λr=>f (a.succAbove r))
 invFun p:=a.insertNth p.1 p.2
 left_inv f:=funext λj=>by
  refine Fin.succAboveCases a ?_ ?_ j
  . simp
  . intro r;simp
 right_inv p:=Prod.ext ss (funext λr=>by simp)
lemma Qw {f:Q}{R:O}(b:C8 f (gi 0 R))(y:X)(j:ℕ): ∀t:O,t•y∈gi (0:X) R->iteratedDeriv j (λs:O=>f (s•y)) t=∑a:Fin j->T,(∏r:Fin j,y (a r))*Z0 (List.ofFn a) f (t•y):=by
 induction j with
 | zero=>intro t _;simp[Zm]
 | succ j ih =>
  intro t v;rw[iteratedDeriv_succ];have h:iO {s:O | s•y∈gi (0:X) R}:=gf.preimage (gF.smul gq);have q:iteratedDeriv j (λs:O=>f (s•y)) =ᶠ[nh t] λs:O=>∑a:Fin j->T,(∏r:Fin j,y (a r))*Z0 (List.ofFn a) f (s•y):=(by filter_upwards[mN h v] with s w;exact ih s w);rw[q.deriv_eq];have c:∀a:Fin j->T,iM (λs:O=>(∏r:Fin j,y (a r))*Z0 (List.ofFn a) f (s•y)) ((∏r:Fin j,y (a r))*∑i:T,y i*W i (Z0 (List.ofFn a) f) (t•y)) t :=
   λa=>by
    have u:=YC (b.contDiffAt (mN gf v)) (List.ofFn a);have l:iM (λs:O=>s•y) y t:=(by simpa using (d4 t).smul_const y);have d:=(dA u).hasFDerivAt.comp_hasDerivAt t l;have g:y=∑i:T,y i•es i:=(by ext k;fin_cases k <;> simp[eJ]);have n:fderiv O (Z0 (List.ofFn a) f) (t•y) y=∑i:T,y i*W i (Z0 (List.ofFn a) f) (t•y):=by
     conv_lhs=>arg 2;rw[g]
     rw[gA];apply sC;intro i _;rw[map_smul,eL];rfl
    rw[n]at d;exact d.const_mul _
  rw[(HasDerivAt.fun_sum λa _=>c a).deriv];have e:∑a:Fin j->T,(∏r:Fin j,y (a r))*∑i:T,y i*W i (Z0 (List.ofFn a) f) (t•y)=∑p:T × (Fin j->T),(y p.1*∏r:Fin j,y (p.2 r))*Z0 (p.1::List.ofFn p.2) f (t•y):=by rw[Fintype.sum_prod_type_right];apply sC;intro a _;rw[eG];apply sC;intro i _;rw[Zu];ring
  rw[e];refine Fintype.sum_equiv (Ss 0).symm _ _ λp=>?_
  have m:(Ss (k:=j) 0).symm p=Fin.cons p.1 p.2:=funext λi=>by
   refine Fin.cases ?_ ?_ i <;> simp[Ss,Fin.insertNth_zero]
  rw[m,Fin.prod_univ_succ,ip]
  simp
lemma Rm {n:ℕ}(a:Fin n->T)(j:T): (List.ofFn a).count j=∑r:Fin n,if a r=j then 1 else 0:=by
 induction n with
 | zero=>simp
 | succ n ih=>rw[ip,List.count_cons,ih,Fin.sum_univ_succ];by_cases h:a 0=j <;> simp[h,Nat.add_comm]
def Zv (k:ℕ)(f:Q): ZS:=∑a:Fin k->T,bH (Z0 (List.ofFn a) f 0)*∏r:Fin k,MvPolynomial.X (a r)
lemma Ue (k:ℕ)(f:Q): (Zv k f).IsHomogeneous k:=by unfold Zv;apply h8;intro b _;have a:(∏r:Fin k,(MvPolynomial.X (b r): ZS)).IsHomogeneous k:=(by have h:=MvPolynomial.IsHomogeneous.prod (eF:Finset (Fin k)) (λr=>(MvPolynomial.X (b r): ZS)) (λ_=>1) (λr _=>bF O (b r));simpa using h);exact a.C_mul _
lemma S8 (k:ℕ)(f:Q)(y:X): N (Zv k f) y=∑a:Fin k->T,(∏r:Fin k,y (a r))*Z0 (List.ofFn a) f 0:=by unfold N Zv;simp only[gA,ib,bB,map_prod,bC];apply sC;intro a _;ring
lemma Nq {f:Q}{R:O}(c:0<R)(d:C8 f (gi 0 R))(k:ℕ)(i:T): bA i (Zv (k+1) f)=bH ((k+1:ℕ): O)*Zv k (W i f):=by
 unfold Zv;rw[gA]
 have l:∀g:Fin (k+1)->T,bA i (∏r:Fin (k+1),(MvPolynomial.X (g r): ZS))=∑e:Fin (k+1),(if g e=i then (1:ZS) else 0)*∏r:Fin k,(MvPolynomial.X (g (e.succAbove r)): ZS):= λg=>by
  have n:∀(s:Finset (Fin (k+1))),bA i (∏r∈s,(MvPolynomial.X (g r): ZS))=∑e∈s,(if g e=i then (1:ZS) else 0)*∏r∈s.erase e,(MvPolynomial.X (g r): ZS):= λs=>by
   classical
   induction s using Finset.induction_on with
   | empty=>simp
   | insert a s ha ih =>
    rw[Finset.prod_insert ha,bx,bz,ih,ek ha,Finset.erase_insert ha,eG];congr 1
    . split_ifs with h <;> simp[Pi.single_apply,h,eq_comm,ed]
    . apply sC;intro b B
      have z:a≠b:=(λh=>ha (h ▸ B));rw[Finset.erase_insert_of_ne z,Finset.prod_insert (by simp[ha])];ring
  rw[n eF];apply sC;intro e _;congr 1;have w:Finset.univ.erase e=Finset.univ.image e.succAbove:=(by ext x;simp only[Finset.mem_erase,eE,and_true,Finset.mem_image,true_and];exact (Fin.exists_succAbove_eq_iff).symm);rw[w,Finset.prod_image (λa _ b _ h=>Fin.succAbove_right_injective h)]
 have q:∑g:Fin (k+1)->T,bA i (bH (Z0 (List.ofFn g) f 0)*∏r:Fin (k+1),MvPolynomial.X (g r))=∑e:Fin (k+1),∑g:Fin (k+1)->T,bH (Z0 (List.ofFn g) f 0)*((if g e=i then (1:ZS) else 0)*∏r:Fin k,MvPolynomial.X (g (e.succAbove r))):=(by simp_rw[bw,l,eG];rw[eB]);rw[q]
 have m:∀e:Fin (k+1),∑g:Fin (k+1)->T,bH (Z0 (List.ofFn g) f 0)*((if g e=i then (1:ZS) else 0)*∏r:Fin k,MvPolynomial.X (g (e.succAbove r)))=∑y:Fin k->T,bH (Z0 (List.ofFn y) (W i f) 0)*∏r:Fin k,MvPolynomial.X (y r):= λe=>by
  refine (Fintype.sum_equiv (Ss e) _ (λp:T × (Fin k->T)=>bH (Z0 (List.ofFn (e.insertNth p.1 p.2)) f 0)*((if p.1=i then (1:ZS) else 0)*∏r:Fin k,MvPolynomial.X (p.2 r))) (λg=>by
   have t:e.insertNth (g e) (λr=>g (e.succAbove r))=g:=(Ss e).left_inv g
   simp only[Ss,Equiv.coe_fn_mk,t];rfl)).trans ?_
  rw[Fintype.sum_prod_type,ak i]
  . apply sC;intro y _
    simp only[↓reduceIte,e9];congr 2;have u:(List.ofFn (e.insertNth i y)).Perm (List.ofFn y++[i]):=by
     rw[List.perm_iff_count];intro j;rw[Rm,List.count_append,Rm,List.count_singleton,Fin.sum_univ_succAbove _ e];simp only[Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove];by_cases h:i=j
     . subst h;simp only[↓reduceIte,beq_self_eq_true];omega
     . simp only[h,↓reduceIte,beq_false_of_ne h,beq_false_of_ne (Ne.symm h),Bool.false_eq_true,e8,e7]
    have v:(0:X)∈gi (0:X) R:=gd c;rw[Sj gf d u 0 v,ZU];rfl
  . intro j _ A;simp[A]
  . intro F;exact (F (eE i)).elim
 simp_rw[m];simp only[ey,eD,eI,eK];rw[map_natCast]
lemma Vp {f:Q}{R:O}(c:0<R)(e:C8 f (gi 0 R))(k:ℕ)(g:∀y:X,N (Zv k f) y=0): ∀b:Fin k->T,Z0 (List.ofFn b) f 0=0:=by
 have p:Zv k f=0:=by
  apply (Ue k f).eq_zero_of_forall_eval_eq_zero
  intro v;have A:=g (WithLp.toLp 2 v);simpa[N] using A
 intro q;let h:(Fin k->T)->(T →₀ ℕ):= (λb=>∑r:Fin k,Finsupp.single (b r) 1)
 have l:∀b:Fin k->T,(∏r:Fin k,(MvPolynomial.X (b r): ZS))=MvPolynomial.monomial (h b) 1:=λb=>by
  dsimp[h];simp_rw[MvPolynomial.X]
  have t:∀(s:Finset (Fin k)),(∏r∈s,(MvPolynomial.monomial (Finsupp.single (b r) 1) (1:O): ZS))=MvPolynomial.monomial (∑r∈s,Finsupp.single (b r) 1) 1:=λs=>by
   classical
   induction s using Finset.induction_on with
   | empty=>simp[MvPolynomial.monomial_zero']
   | insert a s ha ih=>rw[Finset.prod_insert ha,ek ha,ih,bE,e9]
  exact t eF
 have j:=gB (MvPolynomial.coeff (h q)) p;rw[MvPolynomial.coeff_zero,Zv,MvPolynomial.coeff_sum]at j
 have u:∀b:Fin k->T,MvPolynomial.coeff (h q) (bH (Z0 (List.ofFn b) f 0)*∏r:Fin k,MvPolynomial.X (b r))=if h b=h q then Z0 (List.ofFn q) f 0 else 0:=λb=>by
  rw[l b,bD,ea,MvPolynomial.coeff_monomial];split_ifs with z
  . have w:(List.ofFn b).Perm (List.ofFn q):=(by rw[List.perm_iff_count];intro i;have x:=gB (λd:T →₀ ℕ=>d i) z;dsimp[h]at x;simp only[Finsupp.finset_sum_apply,Finsupp.single_apply]at x;rw[Rm,Rm];simpa[eq_comm] using x);exact Sj gf e w 0 (gd c)
  . rfl
 simp_rw[u]at j;rw[Finset.sum_ite,ex,e7,ey,eK]at j;have m:0<(Finset.univ.filter λb:Fin k->T=>h b=h q).card:=Finset.card_pos.mpr ⟨q,Finset.mem_filter.mpr ⟨eE _,rfl⟩⟩;have n:((Finset.univ.filter λb:Fin k->T=>h b=h q).card:O)≠0:=eN.mpr m.ne';exact (hE.mp j).resolve_left n
lemma Vd {f:Q}{R:O}(hR:0<R)(b:C8 f (gi 0 R))(k:ℕ)(hk:1<=k)(c:∀j:ℕ,1<=j->j<k->∀a:Fin j->T,Z0 (List.ofFn a) f 0=0): ∃C:O,0<=C/\∀y:X,‖y‖<=R/2->|f y-f 0-(fR k)⁻¹*N (Zv k f) y|<=C*‖y‖^(k+1):=by
 have A:gh (0:X) (R/2) ⊆ gi (0:X) R:=(λx hx=>(by rw[ge,gk]at hx;rw[gg,gk];linarith));have n:∀a:Fin (k+1)->T,∃M:O,0<=M/\∀x∈gh (0:X) (R/2),|Z0 (List.ofFn a) f x|<=M:=(λa=>(by have hc:CO (λx=>|Z0 (List.ofFn a) f x|) (gh (0:X) (R/2)):= ((Zq gf b (List.ofFn a)).continuousOn.mono A).abs;obtain ⟨M,hM⟩:=(gj (0:X) (R/2)).exists_bound_of_continuousOn hc;refine ⟨max M 0,dm _ _,λx hx=>?_⟩;have Z:=hM x hx;rw[aG,cr]at Z;exact Z.trans (dl _ _)));choose M FO h2 using n;let B:O:=∑a:Fin (k+1)->T,M a;have h6:0<=B:=(ev λa _=>FO a);refine ⟨B/(Nat.factorial k:O),J,λy hy=>?_⟩;let g:O->O:=(λt=>f (t•y));have d:∀t∈Icc (0:O) 1,t•y∈gi (0:X) R:=(λt h=>(by rw[gg,gk,da,aG,cg h.1];have Z:=c3 h.2 (d8 y);linarith));have p:∀t∈Icc (0:O) 1,t•y∈gh (0:X) (R/2):= (λt h=>(by rw[ge,gk,da,aG,cg h.1];have Z:=c3 h.2 (d8 y);linarith));have u:iN O (k+1:ℕ) g (Icc 0 1):= (λt h=>(by have v:iK O (k+1:ℕ) f (t•y):= (b.contDiffAt (mN gf (d t h))).of_le (tL);exact (v.comp t (gQ.smul gO)).contDiffWithinAt));have e:∀j:ℕ,∀t∈Icc (0:O) 1,iteratedDerivWithin j g (Icc 0 1) t=iteratedDeriv j g t:=(λj t h=>(by have v:iK O j g t:=((b.contDiffAt (mN gf (d t h))).comp t (gQ.smul gO)).of_le tL;exact iteratedDerivWithin_eq_iteratedDeriv (g6 e0) v h));have hC:∀t∈Icc (0:O) 1,‖iteratedDerivWithin (k+1) g (Icc 0 1) t‖<=B*‖y‖^(k+1):=by
  intro t h;rw[e (k+1) t h,Qw b y (k+1) t (d t h),aG]
  calc
   |∑a:Fin (k+1)->T,(∏r:Fin (k+1),y (a r))*Z0 (List.ofFn a) f (t•y)|
    ≤ ∑a:Fin (k+1)->T,|(∏r:Fin (k+1),y (a r))*Z0 (List.ofFn a) f (t•y)|:=en _ _
   _<=∑a:Fin (k+1)->T,M a*‖y‖^(k+1):=by
    apply eu;intro a _
    rw[cl,Finset.abs_prod];have i:(∏r:Fin (k+1),|y (a r)|)<=‖y‖^(k+1):=by
     calc
      ∏r:Fin (k+1),|y (a r)|
       ≤ ∏_r:Fin (k+1),‖y‖:=eC (λ_ _=>aN) (λr _=>gm y (a r))
      _=‖y‖^(k+1):= ss
    have hm:=c8 i (h2 a (t•y) (p t h)) aN J;linarith
   _=B*‖y‖^(k+1):=by rw[<-eH]
 have m:=taylor_mean_remainder_bound dY u (g5.mpr dY) hC;have F:taylorWithinEval g k (Icc 0 1) 0 1=f 0+(fR k)⁻¹*N (Zv k f) y:=by
  rw[taylor_within_apply];have w:∀j∈em (k+1),((Nat.factorial j:O)⁻¹*(1-0)^j)•iteratedDerivWithin j g (Icc 0 1) 0=if j=0 then f 0 else if j=k then (Nat.factorial k:O)⁻¹*N (Zv k f) y else 0:=by
   intro j hj;have h4:j<=k:=bN.mp (el.mp hj);rw[e j 0 (g4.mpr dY),Qw b y j 0 (d 0 (g4.mpr dY)),zero_smul];simp only[dV,cX,ea,eL];by_cases l:j=0
   . subst l;simp[Zm]
   . by_cases s:j=k
     . subst s;rw[hO l,hT rfl,S8]
     . rw[hO l,hO s];have z:∑a:Fin j->T,(∏r:Fin j,y (a r))*Z0 (List.ofFn a) f 0=0 :=
        ez λa _=>by rw[c j oo oo a,e5]
       rw[z,e5]
  rw[sC w];have G:k≠0:=oo;have K:0∈em (k+1):= el.mpr (Nat.succ_pos k);have P:k∈em (k+1):= el.mpr (Nat.lt_succ_self k);have q:∑j∈em (k+1),(if j=0 then f 0 else if j=k then (Nat.factorial k:O)⁻¹*N (Zv k f) y else 0)=(∑j∈em (k+1),if j=0 then f 0 else 0)+(∑j∈em (k+1),if j=k then (Nat.factorial k:O)⁻¹*N (Zv k f) y else 0):=by
   rw[<-eo];apply sC;intro j _;by_cases l:j=0
   . subst l;simp[Ne.symm G]
   . by_cases s:j=k <;> simp[l,s,G]
  rw[q,eA _ 0,eA _ k,hT K,hT P]
 rw[F,aG]at m;have h0:g 1=f y:=(by simp[g]);rw[h0,sub_add_eq_sub_sub,dV,cX,ea]at m;simpa[dE,ee,ed,ef] using m
lemma VB {f:Q}{R:O}(d:0<R)(e:C8 f (gi 0 R))(a:ℕ)(g:1<=a)(c:∀j:ℕ,1<=j->j<a->∀b:Fin j->T,Z0 (List.ofFn b) f 0=0): ∃C:O,0<=C/\∀y:X,‖y‖<=R/2->|f y-f 0|<=C*‖y‖^a:=by
 obtain ⟨m,p,i⟩:=Vd d e a g c;let h:O:=(fR a)⁻¹*∑b:Fin a->T,|Z0 (List.ofFn b) f 0|;have n:0<=h:=c9 J (ev λ_ _=>aN);refine ⟨m*(R/2)+h,J,λy t=>?_⟩;have k:|(fR a)⁻¹*N (Zv a f) y|<=h*‖y‖^a:=by
  rw[cl,cg (J:(0:O)<=(Nat.factorial a:O)⁻¹),S8];have l:|∑b:Fin a->T,(∏r:Fin a,y (b r))*Z0 (List.ofFn b) f 0|<=(∑b:Fin a->T,|Z0 (List.ofFn b) f 0|)*‖y‖^a:=by
   rw[eH];refine (en _ _).trans (eu λb _=>?_)
   rw[cl,Finset.abs_prod,ed];refine c2 ?_ aN
   calc
    ∏r:Fin a,|y (b r)|
     ≤ ∏_r:Fin a,‖y‖:=eC (λ_ _=>aN) (λr _=>gm y (b r))
    _=‖y‖^a:=ss
  dsimp[h];rw[ee];exact c2 l J
 have h1:=i y t;have h2:|f y-f 0|<=|f y-f 0-(fR a)⁻¹*N (Zv a f) y|+|(fR a)⁻¹*N (Zv a f) y|:=by
  have q:f y-f 0=(f y-f 0-(fR a)⁻¹*N (Zv a f) y)+(fR a)⁻¹*N (Zv a f) y:=rr
  conv_lhs=>rw[q]
  exact aL
 have s:‖y‖^(a+1)<=(R/2)*‖y‖^a:=(by rw[cJ];exact c3 t (cE (d8 y) a));nlinarith
lemma Q0 {f:Q}{R:O}(b:0<R)(d:C8 f (gi 0 R))(a:∀c:ℕ,∃C:O,0<=C/\∀y:X,‖y‖<=R/2->|f y|<=C*‖y‖^c): ∀l:LF,Z0 l f 0=0:=by
 have G:f 0=0:=(by obtain ⟨C,_,hC⟩:=a 1;have x:=hC 0 (by rw[db];linarith);simp only[db,cN,e5]at x;exact abs_nonpos_iff.mp x);have K:∀k:ℕ,1<=k->∀ α:Fin k->T,Z0 (List.ofFn α) f 0=0:=by
  intro k;induction k using iW with
  | h k ih =>
   intro hk;apply Vp b d k;intro y;by_cases P:y=0
   . subst P;rw[S8]
     exact ez λα _=>by have ⟨r0⟩:Nonempty (Fin k):= ⟨⟨0,oo⟩⟩;have h6:(∏r:Fin k,(0:X) (α r))=0:=Finset.prod_eq_zero (eE r0) ss;rw[h6,e6]
   . have p:0<‖y‖:=nP P;obtain ⟨e,h0,v⟩:=Vd b d k hk (λj x Z=>ih j Z x);obtain ⟨g,h5,w⟩:=a (k+1);have h7:∀t:O,0<t->t<=R/(2*‖y‖)->|(fR k)⁻¹*N (Zv k f) y|<=(e+g)*‖y‖^(k+1)*t:=by
      intro t B F;have q:‖t•y‖<=R/2:=(by rw[da,aG,ch B];exact (c3 F p.le).trans_eq (by field_simp[p.ne']));have x:=v (t•y) q;have Z:=w (t•y) q;rw[G,dV,Yr (Ue k f) t y]at x;have M:|(Nat.factorial k:O)⁻¹*(t^k*N (Zv k f) y)|<=(e+g)*‖t•y‖^(k+1):=by
       have hc:|(fR k)⁻¹*(t^k*N (Zv k f) y)|<=|f (t•y)|+|f (t•y)-(fR k)⁻¹*(t^k*N (Zv k f) y)|:=by
        have s:(fR k)⁻¹*(t^k*N (Zv k f) y)=f (t•y)-(f (t•y)-(fR k)⁻¹*(t^k*N (Zv k f) y)):= rr
        conv_lhs=>rw[s]
        exact ck _ _
       linarith
      rw[da,aG,ch B,cR]at M;have m:0<t^k:=cI B k;have hL:|(Nat.factorial k:O)⁻¹*(t^k*N (Zv k f) y)|=t^k*|(Nat.factorial k:O)⁻¹*N (Zv k f) y|:=(by rw[(rr:(Nat.factorial k:O)⁻¹*(t^k*N (Zv k f) y)=t^k*((Nat.factorial k:O)⁻¹*N (Zv k f) y)),cl,ch m]);rw[hL,cK]at M;have b:(e+g)*(t^k*t*‖y‖^(k+1))=t^k*((e+g)*‖y‖^(k+1)*t):= rr;rw[b]at M;exact c6 M m
     have z:(fR k)⁻¹*N (Zv k f) y=0:=(by by_contra ha;have hd:0 < |(fR k)⁻¹*N (Zv k f) y|:=abs_pos.mpr ha;let A:O:=(e+g)*‖y‖^(k+1)+1;have n:0<A:=J;let t:O:=min (R/(2*‖y‖)) (|(fR k)⁻¹*N (Zv k f) y|/(2*A));have u:0<t:=dk J J;have x:=h7 t u (dn _ _);have Z:t<=|(fR k)⁻¹*N (Zv k f) y|/(2*A):= dp _ _;have M:(e+g)*‖y‖^(k+1)*t<=A*t:=nl;have h4:A*t<=|(fR k)⁻¹*N (Zv k f) y|/2:=(by have:=c2 Z n.le;have s:A*(|(fR k)⁻¹*N (Zv k f) y|/(2*A))=|(fR k)⁻¹*N (Zv k f) y|/2:=(by field_simp[n.ne']);linarith);linarith);exact (hE.mp z).resolve_left (dv (eN.mpr (bM k)))
 intro l;cases l with
 | nil=>exact G
 | cons i l'=>have s:i::l'=List.ofFn (λr:Fin (i::l').length=>(i::l').get r):= ss;rw[s];exact K (i::l').length ss _
lemma VA {f:Q}{R:O}(d:0<R)(b:C8 f (gi 0 R))(c:∀l:LF,Z0 l f 0=0)(l:LF)(a:ℕ): ∃C:O,0<=C/\∀y:X,‖y‖<=R/2->|Z0 l f y|<=C*‖y‖^a:=by
 by_cases m:a=0
 . subst m;have e:gh (0:X) (R/2) ⊆ gi (0:X) R:=(λx p=>(by rw[ge,gk]at p;rw[gg,gk];linarith));have k:CO (λx=>|Z0 l f x|) (gh 0 (R/2)):= ((Zq gf b l).continuousOn.mono e).abs;obtain ⟨M,n⟩:=(gj (0:X) (R/2)).exists_bound_of_continuousOn k;refine ⟨max M 0,dm _ _,λy i=>?_⟩;have g:=n y (by simpa[ge,gk] using i);rw[aG,cr]at g;simpa only[cM,ea] using g.trans (dl _ _)
 . obtain ⟨C,x5,h⟩:=VB d (Zq gf b l) a oo (λj _ _ α=>by rw[<-ZU];exact c _);refine ⟨C,x5,λy i=>?_⟩;have g:=h y i;rwa[c l,dV]at g
lemma UK (v:X){g:Q}(b:C7 g)(d:g 0=0)(c:∀a:ℕ,∃C:O,0<=C/\∀x:X,x≠0->‖iteratedFDeriv O 0 g x‖<=C*‖x‖^a): ∀l:LF,Z0 l (λy=>g (L v y)) 0=0:=by
 apply Q0 (VP v) (b.comp_contDiffOn (ZJ v))
 intro a;obtain ⟨C,x5,h⟩:=c a;refine ⟨C*(2:O)^a,J,λy hy=>?_⟩;have e:‖y‖<=ZK v:=(by linarith[VP v]);by_cases f:y=0
 . subst f;dsimp only [Function.comp_apply];rw[Vb,d,cq];exact J
 . have i:=h (L v y) (mt (VS v y e).mp f);rw[hV,aG]at i;exact (i.trans (c2 (cz (d8 _) (Yt v y e).2 a) x5)).trans_eq (by rw[cR];ring)
lemma YH (v:X): ∀l:LF,Z0 l (λy=>YF (L v y)) 0=0:=UK v YP QH (Qd 0)
lemma SQ (v:X): ∀l:LF,Z0 l (λy=>ZG (L v y)) 0=0:=UK v Ud (by simp[ZG]) (RM 0)
def Zx (r:O): O:=V4 (2*r-2)
lemma Yo:C7 Zx:=U4.comp ((gR.mul gS).sub gR)
lemma Mp (r:O): 0<=Zx r:=Sg _
lemma Ys {r:O}(hr:r<=1): Zx r=0:=Uf V
lemma Yu {r:O}(hr:3/2<=r): Zx r=0:=Vr V
lemma Qt {r:O}(hr:2<=r): Zx r=0:=Yu V
lemma Qs:0<Zx (5/4:O):=by have a:=QO (t:=2*(5/4:O)-2) Y Y;exact dh (aU _) a
lemma Vw {r:O}(a:r<=1\/3/2<=r): deriv Zx r=0/\deriv (deriv Zx) r=0:=by
 have b:∀{s:O},(Zx =ᶠ[nh s] λ_=>(0:O))->deriv Zx s=0/\deriv (deriv Zx) s=0:=(λ{s} q=>(by have d:deriv Zx =ᶠ[nh s] λ_=>(0:O):= (q.eventually_nhds.mono λ_ g=>by rw[Filter.EventuallyEq.deriv_eq g,d5]);exact ⟨d.eq_of_nhds,by rw[d.deriv_eq,d5]⟩));have e:∀s:O,s<1->deriv Zx s=0/\deriv (deriv Zx) s=0:=(λs t=>b (eS (mN g9 t) λ_ g=>Ys g.le));have f:∀s:O,3/2<s->deriv Zx s=0/\deriv (deriv Zx) s=0:=(λs t=>b (eS (mN g8 t) λ_ g=>Yu g.le));have k:Continuous (deriv Zx):= Yo.continuous_deriv ss;have l:Continuous (deriv (deriv Zx)):= continuousOn_univ.mp ((Yo.contDiffOn.deriv_of_isOpen (m:=∞) isOpen_univ ss).deriv_of_isOpen (m:=∞) isOpen_univ ss).continuousOn;have y:iR (λn:ℕ=>(1:O)/((n:O)+2)) atTop (nh 0):=
  (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr λn=>by dsimp;push_cast;ring_nf
 have c:∀{x:O} {u:ℕ->O},iR u atTop (nh x)->(∀n,deriv Zx (u n)=0/\deriv (deriv Zx) (u n)=0)->deriv Zx x=0/\deriv (deriv Zx) x=0:=(λz h=>⟨eY (k.continuousAt.tendsto.comp z) (eX.congr λn=>(h n).1.symm),eY (l.continuousAt.tendsto.comp z) (eX.congr λn=>(h n).2.symm)⟩);rcases a with v | w
 . rcases v.eq_or_lt with rfl | i
   . exact c (by simpa using eX.sub y:iR (λn:ℕ=>(1:O)-1/((n:O)+2)) atTop (nh 1)) λn=>e _ (by have p:(0:O)<(n:O)+2:=J;linarith[one_div_pos.mpr p])
   . exact e r i
 . rcases w.eq_or_lt with rfl | j
   . exact c (by simpa using eX.add y:iR (λn:ℕ=>(3/2:O)+1/((n:O)+2)) atTop (nh (3/2))) λn=>f _ (by have p:(0:O)<(n:O)+2:=J;linarith[one_div_pos.mpr p])
   . exact f r j
lemma Va (n:ℤ): C8 (λr:O=>r^n) (Ioi 0):=by
 have a:∀m:ℕ,C8 (λr:O=>r^m) (Ioi 0):= λm=>by
  induction m with
  | zero=>simpa using (gT:C8 (λ_:O=>(1:O)) (Ioi 0))
  | succ m ih=>exact (ih.smul gU).congr λr _=>by simp[cK]
 rcases n with m | m
 . simpa only[Int.ofNat_eq_natCast,d0] using a m
 . have b:(λt:O=>t^Int.negSucc m)=λt=>((t^(m+1))⁻¹):= (funext λt=>(by rw[zpow_negSucc]));rw[b]
   exact (a (m+1)).inv λr c=>ii (m+1) (ne_of_gt c)
def V6 (F:O->O)(a:ZS)(z:X): O:=if z=0 then 0 else F ‖z‖*N a z
lemma Yj {z:X}(a:z≠0): C9 (λy:X=>‖y‖) z:=by
 have b:o z≠0:=(cw (nP a)).ne';have c:C9 (λy:X=>sqrt (o y)) z:=(Real.contDiffAt_sqrt b).comp z Z3.contDiffAt
 exact c.congr_of_eventuallyEq (eT λy=>by
  simp[o,aO (d8 y)])
lemma QS {z:X}(a:z≠0)(i:T): W i (λy:X=>‖y‖) z=z i/‖z‖:=by have b:0<‖z‖:=nP a;have c:o z≠0:=(cw b).ne';have d:(λy:X=>‖y‖)=λy=>sqrt (o y):= (funext λy=>(by simp[o,aO (d8 y)]));rw[d];have e:=(aS c).comp_hasFDerivAt z (Zi z);change fderiv O (sqrt ∘ o) z (es i)=_;rw[e.fderiv];simp only[o,b9,eL,bh,b5,aO b.le,e9,ea,conj_trivial];field_simp[b.ne']
lemma UX {F:O->O}{z:X}(a:z≠0)(b:DA F ‖z‖)(i:T): W i (λy=>F ‖y‖) z=deriv F ‖z‖*(z i/‖z‖):=by have c:=b.hasDerivAt.comp_hasFDerivAt z (dA (Yj a)).hasFDerivAt;change fderiv O (F ∘ λy:X=>‖y‖) z (es i)=_;rw[c.fderiv];simp only[b9,eL];rw[show fderiv O (λy:X=>‖y‖) z (es i)=W i (λy:X=>‖y‖) z from rfl,QS a i]
lemma QJ (i:T)(z:X): W i (λy:X=>y i) z=1:=by change fderiv O (ep i) z (es i)=1;rw[(ep i).fderiv];simp
lemma MU (z:X): ∑i:T,z i*z i=‖z‖^2:=by rw[eJ,show z 0*z 0+z 1*z 1+z 2*z 2=o z by rw[Zy];ring];rfl
lemma YK {F:O->O}(a:∀r:O,r<=1->F r=0)(b:ZS){z:X}(c:‖z‖<1): V6 F b =ᶠ[nh z] λ_=>(0:O):=
 eS (mN (gX gE gq) c) λ_ d=>by unfold V6;split_ifs <;> [rfl;rw[a _ d.le,e6]]
lemma Sf {F:O->O}(fv:C8 F (Ioi 0))(b:∀r:O,r<=1->F r=0)(a:ZS): ContDiff O ∞ (V6 F a):=by
 rw[h9];intro z;by_cases d:‖z‖<1
 . exact gO.congr_of_eventuallyEq (YK b a d)
 . push Not at d;have c:z≠0:=nQ V;exact (((fv.contDiffAt (mN g8 (V:(0:O)<‖z‖))).comp z (Yj c)).mul (Zf a).contDiffAt).congr_of_eventuallyEq (eS (mN gW c) λ_ (e:_≠0)=>by simp[V6,e])
lemma QG {F:O->O}(a:∀r:O,r<=1\/2<=r->F r=0)(b:ZS){z:X}(c:‖z‖<=1\/2<=‖z‖): V6 F b z=0:=by unfold V6;split_ifs <;> [rfl;rw[a ‖z‖ c,e6]]
lemma NN {F:O->O}(fv:C8 F (Ioi 0))(a:ZS){z:X}(b:z≠0)(i:T): W i (V6 F a) z=(deriv F ‖z‖/‖z‖)*z i*N a z+F ‖z‖*W i (N a) z:=by
 have c:DA F ‖z‖:=(dA (fv.contDiffAt (mN g8 (nP b))));have d:DA (λy:X=>F ‖y‖) z:=c.comp z (dA (Yj b));have e:V6 F a =ᶠ[nh z] λy=>F ‖y‖*N a y :=
  eS (mN gW b) λ_ (f:_≠0)=>by simp[V6,f]
 rw[Z1 e,Z8 d ((dF (Zf a)) z),UX b c i];ring
lemma Mn {F:O->O}(fv:C8 F (Ioi 0)){a:ZS}{c:ℕ}(b:a.IsHomogeneous c){z:X}(d:z≠0): ∑i:T,W i (λy=>y i*V6 F a y) z=(‖z‖*deriv F ‖z‖+((c:O)+3)*F ‖z‖)*N a z:=by have g:0<‖z‖:=nP d;have f:DA (V6 F a) z:=(((dA (fv.contDiffAt (mN g8 g))).comp z (dA (Yj d))).mul ((dF (Zf a)) z)).congr_of_eventuallyEq (eS (mN gW d) λ_ (k:_≠0)=>by simp[V6,k]);have h:∀i:T,W i (λy=>y i*V6 F a y) z=V6 F a z+z i*W i (V6 F a) z:=(λi=>(by have e:DA (λy:X=>y i) z:=(dP i);rw[Z8 e f,QJ i z,e9]));simp_rw[h,NN fv a d,eo];have j:∑i:T,z i*((deriv F ‖z‖/‖z‖)*z i*N a z+F ‖z‖*W i (N a) z)=(deriv F ‖z‖/‖z‖)*N a z*(∑i:T,z i*z i)+F ‖z‖*E (N a) z:=(by unfold E;simp only[eJ];ring);rw[j,MU z,Yn b z];simp only[V6,d,↓reduceIte,ey,eD,eI,eK,eO];field_simp[g.ne'];ring
lemma Kd {F:O->O}(fv:C8 F (Ioi 0)){a:ZS}{d:ℕ}(c:a.IsHomogeneous d)(b:Y5 a=0){z:X}(e:z≠0): YA (V6 F a) z=(deriv (deriv F) ‖z‖+((2*(d:O)+2)/‖z‖)*deriv F ‖z‖)*N a z:=by have g:0<‖z‖:=nP e;have k:C8 (deriv F) (Ioi 0):= fv.deriv_of_isOpen g8 ss;have t:C8 (λr:O=>deriv F r/r) (Ioi 0):= k.div gU (λ_ B=>ne_of_gt B);have p:DA (λr:O=>deriv F r/r) ‖z‖:=(dA (t.contDiffAt (mN g8 g)));have q:DA F ‖z‖:=(dA (fv.contDiffAt (mN g8 g)));have h:DA (λy:X=>‖y‖) z:=(dA (Yj e));have s:DA (N a) z:=(dF (Zf a)) z;have l:∀i:T,DA (W i (N a)) z:=(λi=>(dA (Zo (Zf a).contDiffAt i)));have m:deriv (λr:O=>deriv F r/r) ‖z‖=(deriv (deriv F) ‖z‖*‖z‖-deriv F ‖z‖)/‖z‖^2:=(by have x:=((dA (k.contDiffAt (mN g8 g))).hasDerivAt.div (d4 ‖z‖) g.ne').deriv;dsimp only [id_eq]at x;rw[show (λr:O=>deriv F r/r)=deriv F/id from rfl,x];ring);have u:∀i:T,W i (W i (V6 F a)) z=(deriv (λr=>deriv F r/r) ‖z‖*(z i/‖z‖))*z i*N a z+(deriv F ‖z‖/‖z‖)*N a z+2*(deriv F ‖z‖/‖z‖)*z i*W i (N a) z+F ‖z‖*W i (W i (N a)) z:=(λi=>(by rw[Z1 (eS (mN gW e) λ_ G=>NN fv a G i)];have j:DA (λy:X=>deriv F ‖y‖/‖y‖) z:=p.comp z h;have n:DA (λy:X=>F ‖y‖) z:=q.comp z h;have f:DA (λy:X=>y i) z:=(dP i);rw[ZZ ((j.fun_mul f).fun_mul s) (n.fun_mul (l i)),Z8 (j.fun_mul f) s,Z8 j f,Z8 n (l i),QJ i z,UX e p i,UX e q i];ring));unfold YA;simp_rw[u];have v:∑i:T,W i (W i (N a)) z=0:=(by have A:=Py a z;rw[b]at A;simpa[YA,N] using A);have w:∑i:T,((deriv (λr=>deriv F r/r) ‖z‖*(z i/‖z‖))*z i*N a z+(deriv F ‖z‖/‖z‖)*N a z+2*(deriv F ‖z‖/‖z‖)*z i*W i (N a) z+F ‖z‖*W i (W i (N a)) z)=(deriv (λr=>deriv F r/r) ‖z‖/‖z‖)*N a z*(∑i:T,z i*z i)+3*(deriv F ‖z‖/‖z‖)*N a z+2*(deriv F ‖z‖/‖z‖)*E (N a) z+F ‖z‖*(∑i:T,W i (W i (N a)) z):=(by unfold E;simp only[eJ];ring);rw[w,MU z,Yn c z,v,m];field_simp[g.ne'];ring
def VG (a:ℕ)(r:O): O:=r^(-(a:ℤ)-1)*deriv Zx r
def Vx (a:ℕ)(r:O): O:=(1/2:O)*r^(-(a:ℤ)-4)*(r^2*deriv (deriv Zx) r-2*r*deriv Zx r+(2-(a:O)*((a:O)+1))*Zx r)
def Rv (k a:ℕ)(r:O): O:=-(1/2:O)*r^(-(a:ℤ)-1)*deriv Zx r+((k:O)-1)*r^(-(a:ℤ)-2)*Zx r
lemma Qi (a:ℕ): C8 (VG a) (Ioi 0):= (Va (-(a:ℤ)-1)).mul (Yo.contDiffOn.deriv_of_isOpen g8 ss)
lemma Qj (a:ℕ): C8 (Vx a) (Ioi 0):=by have b:C8 (deriv Zx) (Ioi 0):= Yo.contDiffOn.deriv_of_isOpen g8 ss;have c:C8 (deriv (deriv Zx)) (Ioi 0):= b.deriv_of_isOpen (m:=∞) g8 ss;exact (gT.mul (Va (-(a:ℤ)-4))).mul (((gU.pow 2).mul c |>.sub ((gT.mul gU).mul b)).add (gT.mul Yo.contDiffOn))
lemma Rg (k a:ℕ): C8 (Rv k a) (Ioi 0):=by have b:C8 (deriv Zx) (Ioi 0):= Yo.contDiffOn.deriv_of_isOpen g8 ss;exact ((gT.mul (Va (-(a:ℤ)-1))).mul b).add ((gT.mul (Va (-(a:ℤ)-2))).mul Yo.contDiffOn)
lemma UV (a:ℕ){r:O}(b:r<=1\/3/2<=r): VG a r=0:=by unfold VG;rw[(Vw b).1,e5]
lemma UW (a:ℕ){r:O}(b:r<=1\/3/2<=r): Vx a r=0:=by unfold Vx;have d:=b.elim Ys Yu;have c:=Vw b;rw[d,c.1,c.2];ring
lemma SO (k a:ℕ){r:O}(b:r<=1\/3/2<=r): Rv k a r=0:=by unfold Rv;have c:=b.elim Ys Yu;rw[c,(Vw b).1];ring
lemma PW {r:O}(b:r≠0)(a:ℕ): r^(-(a:ℤ)-1)=r^(-(a:ℤ)-4)*r^(3:ℕ)/\r^(-(a:ℤ)-2)=r^(-(a:ℤ)-4)*r^(2:ℕ)/\r^(-(a:ℤ)-3)=r^(-(a:ℤ)-4)*r/\r^(-(a:ℤ)-5)=r^(-(a:ℤ)-4)/r:=⟨by rw[<-d0,<-cZ b];congr 1;omega,
 by rw[<-d0,<-cZ b];congr 1;omega,
 by rw[show r^(-(a:ℤ)-4)*r=r^(-(a:ℤ)-4)*r^(1:ℤ) by rw[zpow_one],<-cZ b];congr 1;omega,
 by rw[dE,<-ix,<-cZ b];congr 1;omega⟩
lemma Ri {r:O}(a:0<r): iM Zx (deriv Zx r) r/\iM (deriv Zx) (deriv (deriv Zx) r) r/\iM (deriv (deriv Zx)) (deriv (deriv (deriv Zx)) r) r:=by have b:C8 (deriv Zx) (Ioi (0:O)):= Yo.contDiffOn.deriv_of_isOpen (m:=∞) g8 ss;exact ⟨((dF Yo) r).hasDerivAt,(dA (b.contDiffAt (mN g8 a))).hasDerivAt,(dA ((b.deriv_of_isOpen (m:=∞) g8 ss).contDiffAt (mN g8 a))).hasDerivAt⟩
lemma P8 {b:ZS}{a:ℕ}(c:b.IsHomogeneous a)(d:Y5 b=0)(z:X): -2*(∑i:T,W i (λy=>y i*V6 (Vx a) b y) z)-2*V6 (Vx a) b z+YA (V6 (VG a) b) z=0:=by
 by_cases F:‖z‖<1
 . have f:=YK (λ_ h=>UW a (gx h)) b F;have p:=YK (λ_ h=>UV a (gx h)) b F;have q:∀i:T,W i (λy=>y i*V6 (Vx a) b y) z=0:=(λi=>(by rw[Z1 (f.mono λ_ P=>by rw[P,e5]),ZA]));have s:YA (V6 (VG a) b) z=0 :=
    ez λi _=>by rw[Z1 (p.eventually_nhds.mono λ_ P=>by rw[Z1 P,ZA]),ZA]
   simp[q,f.eq_of_nhds,s]
 . push Not at F;have v:z≠0:=nQ V;have A:0<‖z‖:=V;rw[Mn (Qj a) c v,Kd (Qi a) c d v];simp only[V6,v,↓reduceIte];set r:O:=‖z‖;obtain ⟨m,j,k⟩:=Ri A;have w:∀n:ℤ,iM (λt:O=>t^n) ((n:O)*r^(n-1)) r:=(λn=>d2 n r (gx A.ne'));have e:∀t∈Ioi (0:O),deriv (VG a) t=(-(a:O)-1)*t^(-(a:ℤ)-2)*deriv Zx t+t^(-(a:ℤ)-1)*deriv (deriv Zx) t:=(λt R=>(by have Z:=(d2 (-(a:ℤ)-1) t (gx (Set.mem_Ioi.mp R).ne')).mul (Ri R).2.1;rw[show VG a=(λu:O=>u^(-(a:ℤ)-1))*deriv Zx from rfl,Z.deriv];push_cast;rw[(oo : -(a:ℤ)-1-1=-(a:ℤ)-2)]));have g:deriv (deriv (VG a)) r=(-(a:O)-1)*(-(a:O)-2)*r^(-(a:ℤ)-3)*deriv Zx r+2*(-(a:O)-1)*r^(-(a:ℤ)-2)*deriv (deriv Zx) r+r^(-(a:ℤ)-1)*deriv (deriv (deriv Zx)) r:=(by rw[Filter.EventuallyEq.deriv_eq (eS (mN g8 A) e)];have B:=(((w (-(a:ℤ)-2)).const_mul (-(a:O)-1)).mul j).add ((w (-(a:ℤ)-1)).mul k);rw[show (λt:O=>(-(a:O)-1)*t^(-(a:ℤ)-2)*deriv Zx t+t^(-(a:ℤ)-1)*deriv (deriv Zx) t)=(λy:O=>(-(a:O)-1)*y^(-(a:ℤ)-2))*deriv Zx+(λt:O=>t^(-(a:ℤ)-1))*deriv (deriv Zx) from rfl,B.deriv];push_cast;rw[(oo : -(a:ℤ)-2-1=-(a:ℤ)-3),(oo : -(a:ℤ)-1-1=-(a:ℤ)-2)];ring);have l:deriv (Vx a) r=(1/2:O)*(-(a:O)-4)*r^(-(a:ℤ)-5)*(r^2*deriv (deriv Zx) r-2*r*deriv Zx r+(2-(a:O)*((a:O)+1))*Zx r)+(1/2:O)*r^(-(a:ℤ)-4)*(2*r*deriv (deriv Zx) r+r^2*deriv (deriv (deriv Zx)) r-2*deriv Zx r-2*r*deriv (deriv Zx) r+(2-(a:O)*((a:O)+1))*deriv Zx r):=(by have x:=(((by simpa using d3 2 r:iM (λt:O=>t^2) (2*r) r).mul k).sub (((d4 r).const_mul (2:O)).mul j)).add (m.const_mul (2-(a:O)*((a:O)+1)));rw[show Vx a=(λy:O=>(1/2:O)*y^(-(a:ℤ)-4))*((λt:O=>t^2)*deriv (deriv Zx)-(λy:O=>2*id y)*deriv Zx+λy:O=>(2-(a:O)*((a:O)+1))*Zx y) from rfl,(((w (-(a:ℤ)-4)).const_mul (1/2:O)).mul x).deriv];simp only[Pi.add_apply,Pi.sub_apply,Pi.mul_apply,id_eq];push_cast;rw[(oo : -(a:ℤ)-4-1=-(a:ℤ)-5)];ring);obtain ⟨G,x,K,M⟩:=PW A.ne' a;rw[e r A,g,l];unfold Vx;rw[G,x,K,M];field_simp[A.ne'];ring
lemma ND {b P:ZS}{k a:ℕ}(c:b.IsHomogeneous a)(F4:P.IsHomogeneous k)(z:X): (-V6 (Vx a) b z*o z+V6 (VG a) b z*((k:O)/2-3))*N P z=(∑i:T,W i (λy=>y i*V6 (Rv k a) b y*N P y) z)-((2*(k:O)^2-(a:O)*((a:O)+1))/2)*(if z=0 then 0 else ‖z‖^(-(a:ℤ)-2)*Zx ‖z‖)*N b z*N P z:=by
 by_cases s:‖z‖<1
 . have u:∀i:T,W i (λy=>y i*V6 (Rv k a) b y*N P y) z=0:=(λi=>(by rw[Z1 ((YK (λ_ h=>SO k a (gx h)) b s).mono λ_ G=>by rw[G,e5,e6]),ZA]));have g:(if z=0 then (0:O) else ‖z‖^(-(a:ℤ)-2)*Zx ‖z‖)=0:=(by split_ifs <;> [rfl;rw[Ys s.le,e5]]);simp[(YK (λ_ h=>UW a (gx h)) b s).eq_of_nhds,(YK (λ_ h=>UV a (gx h)) b s).eq_of_nhds,u,g]
 . push Not at s;have m:z≠0:=nQ V;have v:0<‖z‖:=V;have j:=Sf (Rg k a) (λ_ h=>SO k a (gx h)) b;have d:∑i:T,W i (λy=>y i*V6 (Rv k a) b y*N P y) z=(∑i:T,W i (λy=>y i*V6 (Rv k a) b y) z)*N P z+V6 (Rv k a) b z*E (N P) z:=(by have e:∀i:T,DA (λy:X=>y i) z:=(λi=>(dP i));have w:∀i:T,W i (λy=>y i*V6 (Rv k a) b y*N P y) z=W i (λy=>y i*V6 (Rv k a) b y) z*N P z+(z i*V6 (Rv k a) b z)*W i (N P) z:=(λi=>Z8 ((e i).fun_mul ((dF j) z)) ((dF (Zf P)) z));simp_rw[w,eo,<-eH];congr 1;unfold E;simp only[eJ];ring);rw[d,Mn (Rg k a) c m,Yn F4 z];simp only[V6,m,↓reduceIte,o];set r:O:=‖z‖;obtain ⟨f,l,_⟩:=Ri v;have p:∀n:ℤ,iM (λt:O=>t^n) ((n:O)*r^(n-1)) r:=(λn=>d2 n r (gx v.ne'));have q:deriv (Rv k a) r=-(1/2:O)*(-(a:O)-1)*r^(-(a:ℤ)-2)*deriv Zx r-(1/2:O)*r^(-(a:ℤ)-1)*deriv (deriv Zx) r+((k:O)-1)*(-(a:O)-2)*r^(-(a:ℤ)-3)*Zx r+((k:O)-1)*r^(-(a:ℤ)-2)*deriv Zx r:=(by have x:=(((p (-(a:ℤ)-1)).const_mul (-(1/2:O))).mul l).add (((p (-(a:ℤ)-2)).const_mul ((k:O)-1)).mul f);rw[show Rv k a=((λt:O=>-(1/2:O)*t^(-(a:ℤ)-1))*deriv Zx)+((λt:O=>((k:O)-1)*t^(-(a:ℤ)-2))*Zx) from funext λ_=>rfl,x.deriv];push_cast;rw[(oo : -(a:ℤ)-1-1=-(a:ℤ)-2),(oo : -(a:ℤ)-2-1=-(a:ℤ)-3)];ring);obtain ⟨A,B,F,_⟩:=PW v.ne' a;rw[q];unfold Vx VG Rv;rw[A,B,F];ring
lemma QT {z:X}(a:‖z‖<=2): z∈U 2:=λi=>(aG _ ▸ gm z i).trans a
lemma SH {P:ZS}{k:ℕ}(e:2<=k)(F4:P.IsHomogeneous k)(d:∀(c:ZS) (b:ℕ),b<=k->c.IsHomogeneous b->Y5 c=0->Z4 2 (λz=>(-V6 (Vx b) c z*o z+V6 (VG b) c z*((k:O)/2-3))*N P z)=0): ∀y:X,N P y=0:=by
 obtain ⟨h,n,xl⟩:=SF k P F4;have h4:∀ j ≤ k/2,∀y:X,N (h j) y=0:=by
  intro j hj;set c:=h j;set b:=k-2*j;have l:c.IsHomogeneous b:=(n j hj).1;have v:Y5 c=0:=(n j hj).2;have h0:=d c b oo l v;have hc:=Sf (Rg k b) (λ_ h=>SO k b (gx h)) c;have s:∀i:T,C7 (λy:X=>y i*V6 (Rv k b) c y*N P y):= (λi=>((ep i).contDiff.mul hc).mul (Zf P));let g:Q:=(λz=>if z=0 then 0 else ‖z‖^(-(b:ℤ)-2)*Zx ‖z‖);have m:C7 g:=by rw[show g=V6 (λr=>r^(-(b:ℤ)-2)*Zx r) (bH 1) by ext z;unfold g V6 N;simp];exact Sf ((Va (-(b:ℤ)-2)).mul Yo.contDiffOn) (λ_ h=>by rw[Ys h,e5]) _
  have B:Z4 2 (λz=>∑i:T,W i (λy=>y i*V6 (Rv k b) c y*N P y) z)=0:=Sn Y (λi z _=>(dF (s i)) z) (λi=>(cO (Zs (s i) i).continuous)) (λi z _ hf=>by
   have G:2<=‖z‖:=(by have:=gm z i;rw[aG,hf]at this;exact this);rw[QG (λ_ hr=>SO k b (hr.imp_right λh=>by linarith)) c (gy G),e5,e6])
  have h7:((2*(k:O)^2-(b:O)*((b:O)+1))/2)*Z4 2 (λz=>g z*N c z*N P z)=0:=by
   have hg:(λz=>(-V6 (Vx b) c z*o z+V6 (VG b) c z*((k:O)/2-3))*N P z)=λz=>(∑i:T,W i (λy=>y i*V6 (Rv k b) c y*N P y) z)-((2*(k:O)^2-(b:O)*((b:O)+1))/2)*(g z*N c z*N P z):=
    funext λz=>by rw[ND l F4 z];dsimp[g];ring
   rw[hg,UT Y (gs eF λi _=>(cO (Zs (s i) i).continuous)) (gr.fun_mul (((cO m.continuous).fun_mul (cO (Zf c).continuous)).fun_mul (cO (Zf P).continuous))),B,dW,Zc]at h0;linarith
  have x:0<(2*(k:O)^2-(b:O)*((b:O)+1))/2:=(by have :(b:O)<=(k:O):=(by exact_mod_cast (oo:b<=k));have :(2:O)<=(k:O):=(by exact_mod_cast e);nlinarith[eM (α:=O) b]);have K:Z4 2 (λz=>g z*N c z*N P z)=0:=(hE.mp h7).resolve_left x.ne'
  have u:(λz=>g z*N c z*N P z)=λz=>∑p∈em (k/2+1),(g z*(o z)^p)*N c z*N (h p) z:=funext λz=>by
   rw[xl];unfold N;simp only[gA,ib,map_pow,eG]
   exact sC λp _=>by rw[show MvPolynomial.eval (λi=>z i) Y7=o z by unfold Y7;simp[Zy]];ring
  rw[u,ZB (f:=λp z=>(g z*(o z)^p)*N c z*N (h p) z) (em (k/2+1)) Y (λp _=>(((cO m.continuous).mul (cO (Z3.pow p).continuous)).mul (cO (Zf c).continuous)).mul (cO (Zf (h p)).continuous))]at K;have hd:∀p∈em (k/2+1),p≠j->Z4 2 (λz=>(g z*(o z)^p)*N c z*N (h p) z)=0:=by
   intro p hw hx;have M:p<=k/2:=bN.mp (el.mp hw)
   apply SL Y (λ_ _=>(cL (m.mul (Z3.pow p)))) (λa z _=>by
    by_cases hz:‖z‖<1
    . have hs:(λy=>g y*(o y)^p) =ᶠ[nh z] λ_=>(0:O):=
       eS (mN (gX gE gq) hz) λy hy=>by dsimp[g];split_ifs <;> [simp;rw[Ys hy.le,e5,e6]]
      have ht:∀i:T,W i (λy=>g y*(o y)^p) z=0:=(λi=>by rw[Z1 hs,ZA]);fin_cases a <;> simp[S,ht]
    . push Not at hz;have hh:z≠0:=nQ V;let F:O->O:=(λr=>r^(-(b:ℤ)-2)*Zx r*r^(2*p));have hi:DA F ‖z‖:=(dA ((((Va (-(b:ℤ)-2)).mul Yo.contDiffOn).mul (gU.pow (2*p))).contDiffAt (mN g8 (V:(0:O)<‖z‖))))
      have hu:∀i:T,W i (λy=>g y*(o y)^p) z=deriv F ‖z‖*(z i/‖z‖):= λi=>by
       have hl:(λy=>g y*(o y)^p) =ᶠ[nh z] λy=>F ‖y‖ :=
        eS (mN gW hh) λy (hy:y≠0)=>by dsimp[g,F];rw[hO hy,o,<-cQ]
       rw[Z1 hl,UX hh hi i]
      fin_cases a <;> (simp only[S,hu];ring))
    (λz _ ⟨i,hf⟩=>by
     have G:2<=‖z‖:=(by have:=gm z i;rw[aG,hf]at this;exact this);dsimp[g];split_ifs <;> [simp;rw[Qt G,e5,e6]])
    oo l v (n p M).1 (n p M).2
  rw[ak j hd (λhn=>(hn (el.mpr oo)).elim)]at K
  have h3:∀z∈U 2,g z*(o z)^j*N c z*N c z=0:=λz hz=>Qr p2 ((((cO m.continuous).fun_mul (cO (Z3.pow j).continuous)).fun_mul (cO (Zf c).continuous)).fun_mul (cO (Zf c).continuous)) (λw _=>by
   have hv:0<=g w:=by dsimp[g];split_ifs <;> [exact hJ;exact c9 (zpow_nonneg (d8 w) _) (Mp _)]
   rw[ee];exact c9 (c9 hv (cE sN j)) (mul_self_nonneg _)) K hz
  have q:∀z:X,‖z‖=5/4->N c z=0:=(λz A=>(by have q3:=h3 z (QT V);have he:z≠0:=nQ V;have ha:0<g z*(o z)^j:=(by dsimp[g];rw[hO he,A,o,A];exact ca (ca (zpow_pos Y _) Qs) J);exact sq_eq_zero_iff.mp ((hE.mp (V:(g z*(o z)^j)*(N c z)^2=0)).resolve_left ha.ne')));intro y;by_cases hm:y=0
  . subst hm;by_cases h6:b=0
    . let R:X:=Zr (5/4:O) 0 0;have h5:‖R‖=5/4:=(by rw[<-sq_eq_sq₀ (d8 _) Y,<-o,Zy];simp[R,RY,RX,QR]);have Z:=Yr l (0:O) R;rw[zero_smul,h6,cM,e9,q R h5]at Z;exact Z
    . simpa[zero_smul,cV h6] using Yr l (0:O) (Zr 1 0 0)
  . have f7:0<‖y‖:=nP hm;let t:O:=(5/4:O)/‖y‖;have h2:0<t:=J;have hb:=q (t•y) (by rw[da,aG,ch h2];dsimp[t];field_simp[f7.ne']);rw[Yr l t y]at hb;exact (hE.mp hb).resolve_left (cI h2 b).ne'
 intro y;rw[xl];unfold N;simp only[gA,ib]
 exact ez λj hj=>by have h1:=h4 j (bN.mp (el.mp hj)) y;unfold N at h1;rw[h1,e5]
lemma Nx (v:X)(m:ℕ){z:X}(b:1/4<=‖z‖)(c:‖z‖<=5)(a:5*(D m/16)<=ZK v): YF (L v ((D m/16)•z))=0/\ZG (L v ((D m/16)•z))=0:=by
 set e:=D m/16;have f:0<e:=dN (Zd m) Y;have d:‖e•z‖=e*‖z‖:=(by rw[da,aG,ch f]);have h:‖e•z‖<=ZK v:=(by rw[d];nlinarith);have k:=Yt v (e•z) h;rw[d]at k;have i:o (L v (e•z))<=(D m)^2/2:=(by rw[o];have s:‖L v (e•z)‖<=5/8*D m:=(by have n:=k.2;dsimp[e]at n ⊢;nlinarith[Zd m]);have n:‖L v (e•z)‖^2<=(5/8*D m)^2:=cz (d8 _) s 2;nlinarith[cv (D m)]);have j:(D (m+1))^2<=o (L v (e•z)):=by
  rw[o];have p:D (m+1)<=D m/2048:=by
   unfold D m0;have n:(2:O)^(-(2*((m+1+5:ℕ): ℤ)^2))=(2:O)^(-(2*((m+5:ℕ): ℤ)^2))*(2:O)^(-(2*(2*((m:ℤ)+5)+1))):=by rw[<-cZ n2];congr 1;push_cast;ring
   rw[n,dE];refine c2 ?_ J
   have q:(2:O)^(-(2*(2*((m:ℤ)+5)+1)))<=(2:O)^(-(11:ℤ)):=by
    refine cY r2 ?_;omega
   have l:(2:O)^(-(11:ℤ))=(2048:O)⁻¹:=Y;exact q.trans_eq l
  have s:D m/128<=‖L v (e•z)‖:=(by have n:=k.1;dsimp[e]at n ⊢;nlinarith[Zd m]);have r:D (m+1)<=‖L v (e•z)‖:=(by linarith[Zd m]);exact cz (Zd (m+1)).le r 2
 have g:=Sr m j i;refine ⟨g,?_⟩
 unfold ZG;split_ifs;· rfl
 . rw[g,zero_div]
def ZC (z:X): O:=sT (2*‖z‖-1)*sT (4-2*‖z‖)
lemma Vn:ContDiff O ∞ ZC:=by
 rw[h9];intro z;by_cases b:‖z‖<1/2
 . have c:ZC =ᶠ[nh z] λ_=>(0:O):=(by filter_upwards[mN (gX gE gq) b] with y hy;unfold ZC;rw[s0 V,e6]);exact gO.congr_of_eventuallyEq c
 . push Not at b;have d:z≠0:=(by intro h;subst h;rw[db]at b;norm_num at b);have a:=Yj d;exact (ao.comp z ((gO.mul a).sub gO)).mul (ao.comp z (gO.sub (gO.mul a)))
lemma NC {z:X}(a:1<=‖z‖)(b:‖z‖<=3/2): ZC z=1:=by unfold ZC;rw[s1 V,s1 V,ea]
lemma Qu {z:X}(h:‖z‖<=1/2\/2<=‖z‖): ZC z=0:=by
 unfold ZC;rcases h with h1 | h2
 . rw[s0 (x:=2*‖z‖-1) V,e6]
 . rw[s0 (x:=4-2*‖z‖) V,e5]
lemma PI (z:X): |ZC z|<=1:=by unfold ZC;rw[cg (c9 (am _) (am _))];nlinarith[am (2*‖z‖-1),an (2*‖z‖-1),am (4-2*‖z‖),an (4-2*‖z‖)]
lemma NX:∃a:O,0<=a/\∀i:T,∀z∈U 2,|W i ZC z|<=a:=by
 have c:∀i:T,∃M:O,0<=M/\∀z∈U 2,|W i ZC z|<=M:=(λi=>(by have f:CO (λz=>|W i ZC z|) (U 2):= (((Vn.fderiv_right (m:=(0:ℕ∞ω)) ss).clm_apply gR).continuous.abs).continuousOn;obtain ⟨M,g⟩:=(UR 2).exists_bound_of_continuousOn f;refine ⟨max M 0,dm _ _,λz d=>?_⟩;have e:=g z d;rw[aG,cr]at e;exact e.trans (dl _ _)));choose M FO b using c;refine ⟨max (M 0) (max (M 1) (M 2)),dd (FO 0) (dl _ _),λi z d=>?_⟩;fin_cases i
 . exact (b 0 z d).trans (dl _ _)
 . exact (b 1 z d).trans ((dl _ _).trans (dm _ _))
 . exact (b 2 z d).trans ((dm _ _).trans (dm _ _))
lemma QF {a F:Q}{b:T->Q}{dZ B Mη MF:O}(X3:∀i:T,∀z∈U 2,|W i ZC z|<=dZ)(hB:0<=B)(f:0<=Mη)(g:0<=MF)(c:∀z∈U 2,iK O 2 a z)(Fr:∀i:T,∀z∈U 2,1/2<=‖z‖->‖z‖<=2->|b i z|<=B)(d:∀z∈U 2,1/2<=‖z‖->‖z‖<=2->|a z|<=Mη)(xb:∀z∈U 2,1/2<=‖z‖->‖z‖<=2->|F z|<=MF)(e:∀z∈U 2,1/2<=‖z‖->‖z‖<=2->YA a z+(∑i:T,b i z*W i a z)=F z): Z4 2 (λz=>(ZC z)^2*∑i:T,(W i a z)^2)<=64*((1308*dZ^2+48*B^2+4)*Mη^2+4*MF^2):=by
 let k:T->Q:=(λi z=>(ZC z)^2*a z*W i a z);have l:∀i:T,∀z∈U 2,iK O 1 (W i a) z:=(λi z n=>((c z n).fderiv_right (m:=(1:ℕ∞ω)) nc).clm_apply gO);have v:∀i:T,∀z∈U 2,iK O 1 (k i) z:=(λi z n=>(((cL Vn).pow 2).mul ((c z n).of_le nc)).mul (l i z n));have p:∀i:T,CO (W i (k i)) (U 2):= (λi z n=>(cW (((v i z n).fderiv_right (m:=(0:ℕ∞ω)) nc).clm_apply gO).continuousAt))
 have R:Z4 2 (λz=>∑i:T,W i (k i) z)=0:=Sn Y (λi z n=>(v i z n).differentiableAt gz) p (λi z _ hh=>by
  have Z:2<=‖z‖:=(by have:=gm z i;rw[aG,hh]at this;exact this);dsimp[k];rw[Qu (gy Z)];ring)
 let lhs:Q:=(λz=>(ZC z)^2*∑i:T,(W i a z)^2);let q:O:=(1308*dZ^2+48*B^2+4)*Mη^2+4*MF^2;have ha:∀z∈U 2,(1/4:O)*lhs z<=(1/4:O)*q+∑i:T,W i (k i) z:=by
  intro z n;have hb:∀i:T,W i (λy=>(ZC y)^2) z=2*ZC z*W i ZC z:=(λi=>(by have hd:=(((dF Vn) z).hasFDerivAt).pow 2;change fderiv O (λy=>(ZC y)^2) z (es i)=_;rw[hd.fderiv];simp[W]));have w:∀i:T,W i (k i) z=(2*ZC z*W i ZC z*a z+(ZC z)^2*W i a z)*W i a z+(ZC z)^2*a z*W i (W i a) z:=(λi=>(by have h2:DA (λy=>(ZC y)^2) z:=((dF Vn) z).pow 2;have h3:DA a z:=(c z n).differentiableAt Y;have h4:DA (λy=>(ZC y)^2*a y) z:=h2.mul h3;have he:DA (W i a) z:=(l i z n).differentiableAt gz;dsimp[k];rw[Z8 h4 he,Z8 h2 h3,hb i]));by_cases M:‖z‖<=1/2\/2<=‖z‖
  . have h5:ZC z=0:=Qu M;have hf:lhs z=0:=(by dsimp[lhs];rw[h5];ring);have hg:∑i:T,W i (k i) z=0 :=
     ez λi _=>by rw[w i,h5];ring
    rw[hf,hg,e5,e7];dsimp[q];exact J
  . push Not at M;have A:=M.1.le;have G:=M.2.le;have h0:∑i:T,W i (k i) z=(ZC z)^2*(∑i:T,∑j:T,(1:M3) i j*W i a z*W j a z)+(2*ZC z*a z)*(∑i:T,∑j:T,(1:M3) i j*W i ZC z*W j a z)+(2*ZC z*a z)*(∑i:T,W i ZC z*(0:O))+(ZC z)^2*(∑i:T,W i a z*(0:O))+(ZC z)^2*a z*(F z-∑i:T,b i z*W i a z):=(by simp_rw[w,eo,<-eG];have h6:∑i:T,W i (W i a) z=F z-∑i:T,b i z*W i a z:=(by have hp:=e z n A G;unfold YA at hp;linarith);rw[h6];simp only[bJ,eJ,Fin.reduceEq,↓reduceIte,e6,e9,e5,e7,e8];ring)
    have x:=R2 (kP:=1) (bP:=B) (zP:=1) (dZ:=dZ) (u:=a z) (ζ:=ZC z) (fP:=F z) (aP:=1) (du:=λi=>W i a z) (dζ:=λi=>W i ZC z) (gP:=λ_=>0) (b:=λi=>b i z) hJ (PI z) (λi=>X3 i z n) (by
     simp only[bJ,eJ,Fin.reduceEq,↓reduceIte,e6,e9,e7,e8];nlinarith[cv (W 0 a z),cv (W 1 a z),cv (W 2 a z)])
     (λi j=>by simp only[bJ];split_ifs <;> norm_num)
     (λi=>Fr i z n A G)
    rw[<-h0]at x;have hi:(a z)^2<=Mη^2:=(by have h:=aM (d z n A G);nlinarith);have hl:(F z)^2<=MF^2:=(by have h:=aM (xb z n A G);nlinarith);have h1:0<=1308*dZ^2+48*B^2+4:=J;simp only[cV (Y:2≠0),ex,e5,e7,cX,ea]at x;dsimp[lhs,q];nlinarith
 have K:CO lhs (U 2):= ((cO Vn.continuous).pow 2).mul (gs eF λi _ =>
  let hc:CO (W i a) (U 2):= λz n=>(cW (l i z n).continuousAt)
  hc.pow 2)
 have r:CO (λz=>∑i:T,W i (k i) z) (U 2):= (gs eF λi _=>p i);have P:=Yg q2 (gr.mul K) (gr.add r) ha;have s:((λ_:X=>(1/4:O))*lhs)=λz=>(1/4:O)*lhs z:=rfl;have t:((λ_:X=>(1/4:O)*q)+λz=>∑i:T,W i (k i) z)=λz=>(1/4:O)*q+∑i:T,W i (k i) z:=rfl;rw[s,Zc,t,ZD Y gr r,R,e7,VJ]at P;have h7:(2*(2:O))^3=64:=Y;rw[h7]at P;linarith
lemma MN (a:ℕ)(b:ZS): C7 (V6 (Vx a) b):= Sf (Qj a) (λ_ h=>UW a (gx h)) b
lemma MM (a:ℕ)(b:ZS): C7 (V6 (VG a) b):= Sf (Qi a) (λ_ h=>UV a (gx h)) b
lemma MY (a:ℕ)(b:ZS){z:X}(c:‖z‖<=1\/3/2<=‖z‖): V6 (Vx a) b z=0:=by unfold V6;split_ifs <;> [rfl;rw[UW a c,e6]]
lemma Mf (a:ℕ)(b:ZS){z:X}(c:‖z‖<=1\/3/2<=‖z‖): V6 (VG a) b z=0:=by unfold V6;split_ifs <;> [rfl;rw[UV a c,e6]]
lemma Ra {f:Q}{a:O}{z:X}(b:DA f (a•z))(i:T): W i (λw=>f (a•w)) z=a*W i f (a•z):=by have c:=b.hasFDerivAt.comp z (a•bg O X).hasFDerivAt;change fderiv O (f ∘ λw=>a•w) z (es i)=_;rw[c.fderiv];simp[W,map_smul,eL]
lemma Ro {g:Q}{z:X}{M:O}(a:‖z‖<=2)(b:∑i:T,|W i g z|<=M): |E g z|<=2*M:=by
 unfold E
 calc
  |∑i:T,z i*W i g z|<=∑i:T,|z i*W i g z| :=
   en _ _
  _<=∑i:T,2*|W i g z|:=eu λi _=>by rw[cl];exact c3 ((aG _ ▸ gm z i).trans a) aN
  _=2*∑i:T,|W i g z|:=by rw[<-eG]
  _<=2*M:=c2 b Y
abbrev YZ (a:Z2)(k:ℕ)(b:O)(w:X): O:=(a.f0 (b•w)-1)/b^k
abbrev YU (a:Z2)(k:ℕ)(b:O)(w:X): O:=if ‖w‖<=1/4 then 0 else sT (8*‖w‖-2)*((a.fa (b•w)-(1/2:O)*o (b•w))/b^(k+2))
lemma NO (a:Z2){k:ℕ}{c:O}(b:0<c){z:X}(d:c•z∈gi (0:X) a.f8)(i:T): W i (YZ a k c) z=c^(1-(k:ℤ))*W i a.f0 (c•z):=by have g:=(dA (a.ff.contDiffAt (mN gf d)));have f:DA (λw=>a.f0 (c•w)) z:=g.comp z (c•bg O X).differentiableAt;have e:DA (λw=>a.f0 (c•w)-1) z:=f.sub (gJ _);have h:YZ a k c=λw=>(c^k)⁻¹*(a.f0 (c•w)-1):=(by ext w;dsimp[YZ];ring);rw[h,Zl _ e,YS f (gJ _),ZA,dV,Ra g i,zpow_sub₀ b.ne',zpow_one,d0];field_simp[(cI b k).ne']
lemma QV (a:Z2)(k:ℕ)(b:O){w:X}(c:3/8<‖w‖): YU a k b =ᶠ[nh w] λu=>(a.fa (b•u)-(1/2:O)*o (b•u))/b^(k+2):=by filter_upwards[mN (gX gq gE) c] with u hu;dsimp[YU];rw[hO V,s1 V,e9]
lemma Me {c:ZS}{d:ℕ}(g:c.IsHomogeneous d)(e:Y5 c=0){a:Q}(b:∀z∈U 2,C9 a z): Z4 2 (λz=>V6 (Vx d) c z*(2*(E a z-a z))+V6 (VG d) c z*YA a z)=0:=by
 let h:=V6 (Vx d) c;let k:=V6 (VG d) c;have l:=MN d c;have j:=MM d c;have m:CO a (U 2):= (λz t=>(cW (b z t).continuousAt));have n:∀i:T,CO (W i a) (U 2):= (λi z t=>(cW (Zo (b z t) i).continuousAt));have p:∀i:T,CO (W i (W i a)) (U 2):= (λi z t=>(cW (Zo (Zo (b z t) i) i).continuousAt));have h1:Z4 2 (λz=>h z*(2*E a z))=Z4 2 (λz=>a z*(-2*∑i:T,W i (λy=>y i*h y) z)):=by
  have P:(λz=>h z*(2*E a z))=λz=>∑i:T,(2*z i*h z)*W i a z:=(funext λz=>(by unfold E;simp only[eJ];ring));have R:(λz=>a z*(-2*∑i:T,W i (λy=>y i*h y) z))=λz=>∑i:T,-(W i (λy=>2*y i*h y) z*a z):= (funext λz=>(by have ht:∀i:T,W i (λy=>2*y i*h y) z=2*W i (λy=>y i*h y) z:=(λi=>(by have Z:DA (λy:X=>y i*h y) z:=(dP i).mul ((dF l) z);rw[show (λy:X=>2*y i*h y)=λy=>2*(y i*h y) by ext y;ring,Zl 2 Z]));simp_rw[ht];simp only[eJ];ring));have q:∀i:T,C7 (λy:X=>2*y i*h y):= (λi=>(gR.mul (ep i).contDiff).mul l);rw[P,R,ZB (f:=λi z=>(2*z i*h z)*W i a z) eF Y (λi _=>(cO (q i).continuous).mul (n i)),ZB (f:=λi z=>-(W i (λy=>2*y i*h y) z*a z)) eF Y (λi _=>((cO (Zs (q i) i).continuous).mul m).neg)];apply sC;intro i _
  have h4:=Nk q2 i (λz _=>(dF (q i)) z) (λz t=>(dA (b z t))) (cO (q i).continuous) m (cO (Zs (q i) i).continuous) (n i) (λz _ u=>by
   have s:2<=‖z‖:=(by have:=gm z i;rw[aG,u]at this;exact this);dsimp only [h];rw[MY d c (gy V)];ring)
  have A:Z4 2 (λz=>-(W i (λy=>2*y i*h y) z*a z))=-Z4 2 (λz=>W i (λy=>2*y i*h y) z*a z):=(by simpa using Zc 2 (-1) (λz=>W i (λy=>2*y i*h y) z*a z));rw[A];linarith
 have h2:Z4 2 (λz=>k z*YA a z)=Z4 2 (λz=>a z*YA k z):=by
  have P:(λz=>k z*YA a z)=λz=>∑i:T,k z*W i (W i a) z :=
   funext λz=>by unfold YA;simp only[eJ];ring
  have R:(λz=>a z*YA k z)=λz=>∑i:T,W i (W i k) z*a z :=
   funext λz=>by unfold YA;simp only[eJ];ring
  rw[P,R,ZB (f:=λi z=>k z*W i (W i a) z) eF Y (λi _=>(cO j.continuous).mul (p i)),ZB (f:=λi z=>W i (W i k) z*a z) eF Y (λi _=>(cO (Zs (Zs j i) i).continuous).mul m)];apply sC;intro i _
  have ha:=Nk q2 i (λz _=>(dF j) z) (λz t=>(dA (Zo (b z t) i))) (cO j.continuous) (n i) (cO (Zs j i).continuous) (p i) (λz _ u=>by
   have s:2<=‖z‖:=(by have:=gm z i;rw[aG,u]at this;exact this);rw[Mf d c (gy V),e6])
  have hb:=Nk q2 i (λz _=>(dF (Zs j i)) z) (λz t=>(dA (b z t))) (cO (Zs j i).continuous) m (cO (Zs (Zs j i) i).continuous) (n i) (λz _ u=>by
   have s:2<=‖z‖:=(by have:=gm z i;rw[aG,u]at this;exact this);have h0:k =ᶠ[nh z] λ_=>(0:O):=(by filter_upwards[mN (gX gq gE) (V:(3/2:O)<‖z‖)] with y hy;exact Mf d c (gy hy.le));rw[Z1 h0,ZA,e6])
  linarith
 have x:(λz=>h z*(2*(E a z-a z))+k z*YA a z)=λz=>(h z*(2*E a z)-h z*(2*a z))+k z*YA a z :=
  funext λz=>by ring
 have B:CO (λz=>h z*(2*E a z)) (U 2):= (cO l.continuous).mul (gr.mul (gs eF λi _=>(cO (ep i).continuous).mul (n i)));have v:CO (λz=>h z*(2*a z)) (U 2):= (cO l.continuous).mul (gr.mul m);have h3:CO (λz=>k z*YA a z) (U 2):= (cO j.continuous).mul (gs eF λi _=>p i);have w:CO (λz=>a z*(-2*∑i:T,W i (λy=>y i*h y) z)) (U 2):= m.mul (gr.mul (gs eF λi _=>(cO (Zs ((ep i).contDiff.mul l) i).continuous)));have F:CO (λz=>a z*YA k z) (U 2):= m.mul (gs eF λi _=>(cO (Zs (Zs j i) i).continuous));have G:CO (λz=>h z*(2*E a z)-h z*(2*a z)) (U 2):= B.sub v;have K:CO (λz=>a z*(-2*∑i:T,W i (λy=>y i*h y) z)-h z*(2*a z)) (U 2):= w.sub v;change Z4 2 (λz=>h z*(2*(E a z-a z))+k z*YA a z)=0;rw[x,ZD Y G h3,UT Y B v,h1,h2,<-UT Y w v,<-ZD Y K F]
 have r:(λz=>(a z*(-2*∑i:T,W i (λy=>y i*h y) z)-h z*(2*a z))+a z*YA k z)=λ_=>(0:O):= funext λz=>by
  have M:=P8 g e z
  calc
   _=a z*(-2*(∑i:T,W i (λy=>y i*h y) z) -
    2*h z+YA k z):=by ring
   _=0:=by rw[M,e5]
 rw[r,QA]
lemma RL (a:Z2)(k m:ℕ)(hk:2<=k){b:O}(c:b=D m/16)(d:20*b<a.f8){z:X}(e:1/2<=‖z‖)(f:‖z‖<=2): (2*(E (YU a k b) z-YU a k b z)-o z*YZ a k b z=b^k*(2*YU a k b z*YZ a k b z-∑i:T,(W i (YU a k b) z)^2))/\(YA (YU a k b) z+(1/2:O)*(a.f0 (b•z))⁻¹*b^k*(∑i:T,W i (YZ a k b) z*W i (YU a k b) z)=3*YZ a k b z-(1/2:O)*(a.f0 (b•z))⁻¹*E (YZ a k b) z):=by
 have g:0<b:=(by rw[c];exact dN (Zd m) Y);have A:5*b<=ZK a.v:=(by linarith[a.fi]);have hr:z≠0:=nQ V;have h:‖b•z‖=b*‖z‖:=(by rw[da,aG,ch g]);have fk:b•z∈gi (0:X) a.f8:=(by rw[gg,gk,h];nlinarith);have F1:b•z≠0:=smul_ne_zero g.ne' hr;have G:∀w:X,1/4<=‖w‖->‖w‖<=5->YF (L a.v (b•w))=0/\ZG (L a.v (b•w))=0:=(λw s F=>(by rw[c];exact Nx a.v m s F (by rw[<-c];exact A)));have he:∀w:X,1/4<=‖w‖->‖w‖<=5->ZQ a.v (b•w)=1:=(λw s F=>(by ext i j;simp[ZQ,(G w s F).2,bJ]));have hf:YE a.v (b•z)=1:=(by simp[YE,(G z V V).1,he z V V]);have K:∀w:X,3/8<‖w‖->‖w‖<3->C9 a.fa (b•w):= (λw s F=>(by have h6:w≠0:=nQ V;have h1:b•w∈gi (0:X) a.f8:=(by rw[gg,gk,da,aG,ch g];nlinarith);rw[show a.fa=λu=>(1/2:O)*(a.fm u)^2 from funext a.fE];exact gO.mul ((a.F5 _ h1 (smul_ne_zero g.ne' h6)).pow 2)));have t:∀w:X,3/8<‖w‖->‖w‖<3->∀i:T,W i (YU a k b) w=(b*W i a.fa (b•w)-b^2*w i)/b^(k+2):= (λw s F i=>(by rw[Z1 (QV a k b s)];have M:=(dA (K w s F));have h5:DA (λu=>a.fa (b•u)) w:=M.comp w (b•bg O X).differentiableAt;have x:(λu:X=>(1/2:O)*o (b•u))=λu=>((1/2:O)*b^2)*o u:=(by ext u;simp[o,da,aG,cR];ring);have P:DA (λu=>(1/2:O)*o (b•u)) w:=(by rw[x];exact (Zi w).differentiableAt.const_mul _);have h3:DA (λu=>a.fa (b•u)-(1/2:O)*o (b•u)) w:=h5.sub P;have h2:W i (λu=>(1/2:O)*o (b•u)) w=b^2*w i:=(by rw[x,Zl _ (Zi w).differentiableAt,show W i o w=2*w i by rw[W,(Zi w).fderiv];simp[b5]];ring);rw[show (λu=>(a.fa (b•u)-(1/2:O)*o (b•u))/b^(k+2))=λu=>(b^(k+2))⁻¹*(a.fa (b•u)-(1/2:O)*o (b•u)) by ext u;ring,Zl _ h3,YS h5 P,Ra M i,h2];ring));have l:∀i:T,W i a.fa (b•z)=b*z i+b^(k+1)*W i (YU a k b) z:=(λi=>(by rw[t z V V i,cJ b (k+1)];field_simp[g.ne',(cI g (k+1)).ne'];ring))
 have h7:∀i:T,W i (W i a.fa) (b•z)=1+b^k*W i (W i (YU a k b)) z:=λi=>by
  have r:iO {w:X | 3/8<‖w‖/\‖w‖<3}:=(gX gq gE).inter (gX gE gq)
  have ha:W i (YU a k b) =ᶠ[nh z] λw =>
   (b^(k+2))⁻¹*(b*W i a.fa (b•w)-b^2*w i):=by
   filter_upwards[mN r ⟨ V,V⟩] with w hw;rw[t w hw.1 hw.2 i];ring
  rw[Z1 ha];have y:DA (W i a.fa) (b•z):= (dA (Zo (K z V V) i));have p:DA (λw=>W i a.fa (b•w)) z:=y.comp z (b•bg O X).differentiableAt;have hg:=p.const_mul b;have hh:DA (λw:X=>w i) z:=(dP i);have hj:DA (λw:X=>b^2*w i) z:=hh.const_mul (b^2);have hm:DA (λw=>b*W i a.fa (b•w)-b^2*w i) z:=hg.sub hj;rw[Zl _ hm,YS hg hj,Zl b p,Ra y i,Zl (b^2) hh,Ua i i z,hT rfl,ea,show b^(k+2)=b^2*b^k by rw[cP];ring];field_simp[g.ne',(cI g k).ne'];ring
 have h4:a.fa (b•z)=(1/2:O)*b^2*o z+b^(k+2)*YU a k b z:=(by have hs:=(QV a k b (V:3/8<‖z‖)).eq_of_nhds;have ht:o (b•z)=b^2*o z:=(by simp[o,da,aG,cR]);rw[hs,ht];field_simp[(cI g (k+2)).ne'];ring);have n:a.f0 (b•z)=1+b^k*YZ a k b z:=(by dsimp[YZ];field_simp[(cI g k).ne'];ring);constructor
 . have B:=a.xU (b•z) fk F1;rw[hf]at B;simp only[bJ,eJ,Fin.reduceEq,↓reduceIte,e6,e9,e7,e8]at B;rw[l 0,l 1,l 2,h4,n]at B;have hn:(z 0)^2+(z 1)^2+(z 2)^2=o z:=(Zy z).symm;have hb:b^(k+2)*(2*(E (YU a k b) z-YU a k b z)-o z*YZ a k b z-b^k*(2*YU a k b z*YZ a k b z-∑i:T,(W i (YU a k b) z)^2))=0:=(by unfold E;simp only[eJ];rw[cJ b k]at B;rw[show b^(k+2)=b^2*b^k by rw[cP];ring]at B ⊢;nlinarith[B,hn]);linarith[(hE.mp hb).resolve_left (cI g (k+2)).ne']
 . have R:=a.xy (b•z) fk F1;rw[(G z V V).1,e7,inv_one,e9,hf]at R
   have hc:∀i:T,W i (λu=>∑j:T,ZQ a.v u i j*W j a.fa u) (b•z)=W i (W i a.fa) (b•z):= λi=>by
    have r:iO {u:X | (1/4:O)*b<‖u‖/\‖u‖<5*b}:=(gX gq gE).inter (gX gE gq);refine Z1 ?_
    filter_upwards[mN r ⟨by rw[h];nlinarith,by rw[h];nlinarith⟩] with u hu;have hd:u=b•(b⁻¹•u):=(by rw[ia,dx g.ne',one_smul]);have q:1/4<=‖b⁻¹•u‖/\‖b⁻¹•u‖<=5:=by
     rw[da,aG,ch (ds.mpr g)]
     exact ⟨by rw[dy,dJ g];linarith[hu.1],
      by rw[dy,dI g];linarith[hu.2]⟩
    have hA:=he (b⁻¹•u) q.1 q.2;rw[<-hd]at hA;rw[hA,ak i]
    . simp
    . intro j _ hv;simp[bJ,Ne.symm hv]
    . intro hi;exact (hi (eE i)).elim
   simp_rw[hc,h7]at R
   have Z:∀i:T,W i a.f0 (b•z)=b^(k-1)*W i (YZ a k b) z:=λi=>by
    rw[NO a g fk i,show b^(1-(k:ℤ))=(b^(k-1))⁻¹ by
     rw[<-d0,<-d1];congr 1;omega]
    field_simp[(cI g (k-1)).ne']
   simp only[bJ,eJ,Fin.reduceEq,↓reduceIte,e6,e9,e7,e8]at R;rw[Z 0,Z 1,Z 2,l 0,l 1,l 2,n]at R;have hp:b^(k-1)*b=b^k:=(by rw[<-cK,Nat.sub_add_cancel oo]);have hq:b^(k-1)*b^(k+1)=b^k*b^k:=(by rw[<-cP,<-cP];congr 1;omega);have h0:b^k*(YA (YU a k b) z+(1/2:O)*(1+b^k*YZ a k b z)⁻¹*b^k*(∑i:T,W i (YZ a k b) z*W i (YU a k b) z)-(3*YZ a k b z-(1/2:O)*(1+b^k*YZ a k b z)⁻¹*E (YZ a k b) z))=0:=by
    unfold YA E;simp only[eJ];have hl:b^(k-1)*W 0 (YZ a k b) z*(b*z 0+b^(k+1)*W 0 (YU a k b) z)+b^(k-1)*W 1 (YZ a k b) z*(b*z 1+b^(k+1)*W 1 (YU a k b) z)+b^(k-1)*W 2 (YZ a k b) z*(b*z 2+b^(k+1)*W 2 (YU a k b) z)=b^k*(z 0*W 0 (YZ a k b) z+z 1*W 1 (YZ a k b) z+z 2*W 2 (YZ a k b) z)+b^k*b^k*(W 0 (YZ a k b) z*W 0 (YU a k b) z+W 1 (YZ a k b) z*W 1 (YU a k b) z+W 2 (YZ a k b) z*W 2 (YU a k b) z):=by
     calc
      _=(b^(k-1)*b)*(z 0*W 0 (YZ a k b) z+z 1*W 1 (YZ a k b) z+z 2*W 2 (YZ a k b) z) +
       (b^(k-1)*b^(k+1))*(W 0 (YZ a k b) z*W 0 (YU a k b) z+W 1 (YZ a k b) z*W 1 (YU a k b) z+W 2 (YZ a k b) z*W 2 (YU a k b) z):=by ring
      _=_:=by rw[hp,hq]
    rw[hl]at R;linarith
   rw[n];linarith[(hE.mp h0).resolve_left (cI g k).ne']
structure Y0 (ev0 : Z2) (k : ℕ) where
 xP:2<=k
 P:ZS
 xl:P=bH ((fR k)⁻¹)*Zv k ev0.f0
 F4:P.IsHomogeneous k
 Cc:O
 Cd:O
 Fq:O
 fF:O
 MP:O
 X5:O
 dZ:O
 xL:T->O
 FZ:0<=Cc
 xx:0<=Cd
 Ff:0<=Fq
 fO:0<=fF
 xR:0<=MP
 xt:0<=X5
 FX:∀i:T,0<=xL i
 xQ:Cd=xL 0+xL 1+xL 2
 X7:∀y:X,‖y‖<=ev0.f8/2->|ev0.f0 y-ev0.f0 0-(fR k)⁻¹*N (Zv k ev0.f0) y|<=Cc*‖y‖^(k+1)
 xY:∀i:T,∀y:X,‖y‖<=ev0.f8/2->|W i ev0.f0 y-N (bA i P) y|<=xL i*‖y‖^k
 xC:∀y:X,‖y‖<=ZK ev0.v/2->|Z0 [] (λx=>YF (L ev0.v x)) y|<=Fq*‖y‖^k
 FP:∀y:X,‖y‖<=ev0.f8/2->|ev0.f0 y-ev0.f0 0|<=fF*‖y‖^k
 X6:∀z∈U 2,|N P z|<=MP
 X0:∀z∈U 2,|(∑i:T,|W i (N P) z|)|<=X5
 X3:∀i:T,∀z∈U 2,|W i ZC z|<=dZ
abbrev Y0.Mη {b:Z2}{k:ℕ}(a:Y0 b k): O:=40*(a.fF+a.Fq)*(4:O)^k
abbrev Y0.Mc {b:Z2}{k:ℕ}(a:Y0 b k): O:=a.MP+a.Cc*2^(k+1)
abbrev Y0.FH {b:Z2}{k:ℕ}(a:Y0 b k): O:=a.X5+a.Cd*2^k
abbrev Y0.MF {b:Z2}{k:ℕ}(a:Y0 b k): O:=3*a.Mc+2*a.FH
abbrev Y0.x9 {b:Z2}{k:ℕ}(a:Y0 b k): O:=64*((1308*a.dZ^2+48*a.FH^2+4)*a.Mη^2+4*a.MF^2)
lemma Md {c:Z2}{k:ℕ}(a:Y0 c k){d:O}(b:0<d)(f:20*d<c.f8)(e:(a.fF+a.Fq)*(4*d)^k<=1/16)(g:d<=1): (∀z:X,‖z‖<=2->|YZ c k d z-N a.P z|<=a.Cc*2^(k+1)*d /\ |YZ c k d z|<=a.Mc /\ |c.f0 (d•z)-1|<=a.Mc*d^k/\1/2<=c.f0 (d•z))/\(∀z:X,‖z‖<=2->(∑i:T,|W i (YZ c k d) z-W i (N a.P) z|)<=a.Cd*2^k*d/\(∑i:T,|W i (YZ c k d) z|)<=a.FH):=by
 have u:4*d<=c.f8/2:=V;refine ⟨λz y=>?_,λz y=>?_⟩
 . have h:‖d•z‖=d*‖z‖:=(by rw[da,aG,ch b]);have t:=a.X7 (d•z) (by rw[h];nlinarith);rw[c.fH]at t;have v:(Nat.factorial k:O)⁻¹*N (Zv k c.f0) (d•z)=d^k*N a.P z:=(by have G:N a.P (d•z)=(Nat.factorial k:O)⁻¹*N (Zv k c.f0) (d•z):=(by rw[a.xl];unfold N;simp);rw[<-G,Yr a.F4 d z]);rw[v,h,cR]at t;have q:|YZ c k d z-N a.P z|<=a.Cc*2^(k+1)*d:=by
    rw[show YZ c k d z-N a.P z=(c.f0 (d•z)-1-d^k*N a.P z)/d^k by
     dsimp[YZ];field_simp[(cI b k).ne'],
     co,ch (cI b k),dI (cI b k)]
    exact (t.trans (c2 (c2 (cz (d8 z) y _) (cE b.le _)) a.FZ)).trans_eq (by rw[cK];ring)
   have l:|YZ c k d z|<=a.Mc:=by
    have w:|YZ c k d z|<=|N a.P z|+|YZ c k d z-N a.P z|:=by
     conv_lhs=>rw[(rr:YZ c k d z=N a.P z+(YZ c k d z-N a.P z))]
     exact aL
    have K:=a.X6 z (QT y);have A:0<=a.Cc*2^(k+1):= c9 a.FZ (cE Y _);dsimp[Y0.Mc];nlinarith
   have m:|c.f0 (d•z)-1|<=a.Mc*d^k:=(by rw[show c.f0 (d•z)-1=YZ c k d z*d^k by dsimp[YZ];field_simp[(cI b k).ne'],cl,ch (cI b k)];exact c3 l (cE b.le k));have r:1/2<=c.f0 (d•z):=by
    have F:=a.FP (d•z) (by rw[h];nlinarith);rw[c.fH,h]at F
    have p:|c.f0 (d•z)-1|<=1/16:=(F.trans (c2 (cz J (nl:d*‖z‖<=4*d) k) a.fO)).trans ((by
     nlinarith[a.Ff,cE (J:0<=4*d) k] :
     a.fF*(4*d)^k<=(a.fF+a.Fq)*(4*d)^k).trans e)
    linarith[(aM p).1]
   exact ⟨q,l,m,r⟩
 . have h:‖d•z‖=d*‖z‖:=(by rw[da,aG,ch b]);have fk:d•z∈gi (0:X) c.f8:=by rw[gg,gk,h];nlinarith
   have s:∀i:T,|W i (YZ c k d) z-W i (N a.P) z|<=a.xL i*2^k*d:=λi=>by
    have t:=a.xY i (d•z) (by rw[h];nlinarith);rw[U1 i a.P z,NO c b fk i];rw[Yr (U9 a.F4 i) d z,h,cR]at t;have x:d^(1-(k:ℤ))=(d^(k-1))⁻¹:=by rw[<-d0,<-d1];congr 1;have:=a.xP;omega
    rw[show d^(1-(k:ℤ))*W i c.f0 (d•z)-N (bA i a.P) z=(W i c.f0 (d•z)-d^(k-1)*N (bA i a.P) z)/d^(k-1) by
     rw[x];field_simp[(cI b (k-1)).ne'],
     co,ch (cI b (k-1)),dI (cI b (k-1))]
    have B:d^k=d*d^(k-1):=(by conv_lhs=>rw[show k=(k-1)+1 by have:=a.xP;omega,cJ]);exact (t.trans (c2 (c2 (cz (d8 z) y k) (cE b.le _)) (a.FX i))).trans_eq (by rw[B];ring)
   have j:∑i:T,|W i (YZ c k d) z-W i (N a.P) z|<=a.Cd*2^k*d:=(eu λi _=>s i).trans_eq (by rw[a.xQ];simp only[eJ];ring);have n:∑i:T,|W i (YZ c k d) z|<=a.FH:=by
    have w:∑i:T,|W i (YZ c k d) z|<=(∑i:T,|W i (N a.P) z|)+(∑i:T,|W i (YZ c k d) z-W i (N a.P) z|):=by
     rw[<-eo];exact eu λi _=>by
      conv_lhs=>rw[(rr:W i (YZ c k d) z=W i (N a.P) z+(W i (YZ c k d) z-W i (N a.P) z))]
      exact aL
    have K:=(dc _).trans (a.X0 z (QT y));have A:0<=a.Cd*2^k:=c9 a.xx (cE Y _);dsimp[Y0.FH];nlinarith
   exact ⟨j,n⟩
lemma MV {a:Z2}{k m:ℕ}(c:Y0 a k){d:O}(h:d=D m/16)(g:20*d<a.f8)(e:(c.fF+c.Fq)*(4*d)^k<=1/16)(l:d<=1): (∀z∈U 2,C9 (YU a k d) z)/\(∀z:X,1/2<=‖z‖->‖z‖<=2->|YU a k d z|<=c.Mη)/\Z4 2 (λz=>(ZC z)^2*∑i:T,(W i (YU a k d) z)^2)<=c.x9:=by
 have n:0<d:=(by rw[h];exact dN (Zd m) Y);have R:d^k<=d:=(by simpa using cy n.le l (by have:=c.xP;omega:1<=k));have x:4*d<=a.f8/2:=V;obtain ⟨s,q⟩:=Md c n g e l
 have A:∀z∈U 2,C9 (YU a k d) z:=λz hz=>by
  by_cases hl:‖z‖<1/4
  . exact gO.congr_of_eventuallyEq (eS (mN (gX gE gq) hl) λy hy=>by
     dsimp[YU];rw[hT hy.le])
  . push Not at hl;have hn:‖z‖<=4:=(by rw[Uc]at hz;have ht:‖z‖^2<=4^2:=(by rw[<-o,Zy];nlinarith[hz.1.1,hz.1.2,hz.2.1.1,hz.2.1.2,hz.2.2.1,hz.2.2.2]);nlinarith[d8 z]);have hi:z≠0:=nQ V;have fk:d•z∈gi (0:X) a.f8:=(by rw[gg,gk,da,aG,ch n];nlinarith);have v:C9 (λy:X=>d•y) z:=(d•bg O X).contDiff.contDiffAt;have hb:C9 (λy=>a.fa (d•y)) z :=
     ((show C9 a.fa (d•z) by
      rw[show a.fa=λu=>(1/2:O)*(a.fm u)^2 from funext a.fE]
      exact gO.mul ((a.F5 _ fk (smul_ne_zero n.ne' hi)).pow 2))).comp z v
    have hp:C9 (λy:X=>sT (8*‖y‖-2)*((a.fa (d•y)-(1/2:O)*o (d•y))/d^(k+2))) z:=(ao.comp z ((gO.mul (Yj hi)).sub gO)).mul ((hb.sub (gO.mul (Z3.contDiffAt.comp z v))).div_const _);refine hp.congr_of_eventuallyEq ?_
    by_cases hr:1/4<‖z‖
    . filter_upwards[mN (gX gq gE) hr] with y hy;dsimp[YU];rw[hO (eg.mpr hy)]
    . filter_upwards[mN (gX gq gE) (V:(1/8:O)<‖z‖)] with y _
      dsimp[YU];split_ifs with hu
      . rw[s0 V,e6]
      . rfl
 have K:∀z:X,1/2<=‖z‖->‖z‖<=2->|YU a k d z|<=c.Mη:=λz h3 r=>by
  have p:‖d•z‖=d*‖z‖:=(by rw[da,aG,ch n]);have f7:0<‖d•z‖:=(by rw[p];exact J);have t:d*‖z‖<=2*d:=(by linarith only[c2 r n.le]);have M:2*‖d•z‖<a.f8:=(by rw[p];linarith only[t,g,n]);have fk:d•z∈gi (0:X) a.f8:=(by rw[gg,gk];linarith only[M,f7]);have P:0<a.fm (d•z):= a.FK (d•z) fk (nQ f7);let ε:O:=(c.fF+c.Fq)*(4*d)^k;have h7:0<=ε:=by dsimp[ε];have:=c.fO;have:=c.Ff;exact J
  have ha:=a.Fk (d•z) f7 M ε h7 e (λw hw=>by
   have h0:‖w‖<=4*d:=(by rw[p]at hw;linarith only[hw,t]);have h1:=c.FP w (by linarith only[h0,x]);rw[a.fH]at h1;exact (h1.trans (c2 (cz (d8 w) h0 k) c.fO)).trans (c3 (by linarith only[c.Ff]) (cE (by linarith only[n]) k)))
   (λw hw=>by
    have h0:‖w‖<=4*d:=(by rw[p]at hw;linarith only[hw,t]);have h1:=c.xC w (by linarith only[h0,x,a.fi]);rw[Zm]at h1;exact (h1.trans (c2 (cz (d8 w) h0 k) c.Ff)).trans (c3 (by linarith only[c.fO]) (cE (by linarith only[n]) k)))
  have h4:a.fm (d•z)+‖d•z‖<=5/2*‖d•z‖:=(by linarith only[(aM ha).2,c3 (by linarith only[e]:4*ε<=1/4) f7.le,f7]);have G:|a.fa (d•z)-(1/2:O)*o (d•z)|<=10*ε*‖d•z‖^2:=(by rw[a.fE,o,(rr:(1/2:O)*(a.fm (d•z))^2-(1/2:O)*‖d•z‖^2=(1/2:O)*((a.fm (d•z)-‖d•z‖)*(a.fm (d•z)+‖d•z‖))),cl,cl,ch ph,cg (by linarith only[P,f7]:(0:O)<=a.fm (d•z)+‖d•z‖)];have h1:=c2 (c8 ha h4 (by linarith only[P,f7]) J) (Y:(0:O)<=1/2);linarith only[h1,(rr:(1/2:O)*(4*ε*‖d•z‖*(5/2*‖d•z‖))=5*ε*‖d•z‖^2),c9 h7 (cv ‖d•z‖)]);rw[(QV a k d (by linarith only[h3])).eq_of_nhds,co,ch (cI n (k+2)),dI (cI n (k+2))];rw[p,cR]at G;exact (G.trans (c2 (c2 (by linarith only[cz (d8 z) r 2]:‖z‖^2<=4) (cv d)) J)).trans_eq (by dsimp[ε,Y0.Mη];rw[cR,cP];ring)
 have he:0<=c.FH:=(by dsimp[Y0.FH];have:=c.xt;have:=c.xx;exact J);have hf:0<=c.Mη:=(by dsimp[Y0.Mη];have:=c.fO;have:=c.Ff;exact J);have hj:0<=c.MF:=by dsimp[Y0.MF,Y0.Mc];have:=c.xR;have:=c.FZ;exact J
 have Z:Z4 2 (λz=>(ZC z)^2*∑i:T,(W i (YU a k d) z)^2)<=c.x9:=QF (b:=λi z=>(1/2:O)*(a.f0 (d•z))⁻¹*d^k*W i (YZ a k d) z) (F:=λz=>3*YZ a k d z-(1/2:O)*(a.f0 (d•z))⁻¹*E (YZ a k d) z) (B:=c.FH) (Mη:=c.Mη) (MF:=c.MF) c.X3 he hf hj (λz hz=>(A z hz).of_le tL) (λi z _ _ r=>by
  have hc:=(s z r).2.2.2;have hq:|W i (YZ a k d) z|<=c.FH:=(et (f:=λj=>|W j (YZ a k d) z|) (λj _=>aN) (eE i)).trans (q z r).2;have h2:(a.f0 (d•z))⁻¹<=2:=(dq (by linarith only[hc]) Y).mpr (by linarith only[hc]);rw[cl,cl,cl,ch ph,ch (ds.mpr (by linarith only[hc])),ch (cI n k)];exact (c8 (c7 (by linarith only[h2]) (cE n.le k) (R.trans l)) hq aN dY).trans_eq (e9 _))
  (λz _ h3 r=>K z h3 r)
  (λz _ _ r=>by
   have hc:=s z r;have fp:0<a.f0 (d•z):=(by linarith only[hc.2.2.2]);have h2:(a.f0 (d•z))⁻¹<=2:=(dq fp Y).mpr (by linarith only[hc.2.2.2]);have hk:=Ro r (q z r).2;refine (ck _ _).trans ?_
   rw[cl,ch (Y:(0:O)<3),cl,cl,ch ph,ch (ds.mpr fp)];have hh:=c8 (by linarith only[h2]:(1/2:O)*(a.f0 (d•z))⁻¹<=1) hk aN dY;dsimp[Y0.MF];linarith only[hc.2.1,hh])
  (λz _ h3 r=>by
   simpa[eG,ee] using (RL a k m c.xP h g h3 r).2)
 exact ⟨A,K,Z⟩
abbrev Y0.A1 {d:Z2}{k:ℕ}(a:Y0 d k)(b c:O): O:=b*(4*a.Cc*2^(k+1)+2*a.Mη*a.Mc)+c*(a.Cd*2^k+3*a.Cc*2^(k+1)+2*a.Mc*a.FH+a.FH)
lemma Mu {c:Z2}{k p m:ℕ}(a:Y0 c k){b:O}(l:b=D m/16){n:ZS}(u:n.IsHomogeneous p)(s:Y5 n=0){d e:O}(v:0<=d)(w:0<=e)(x:∀z∈U 2,|V6 (Vx p) n z|<=d)(y:∀z∈U 2,|V6 (VG p) n z|<=e)(q:20*b<c.f8)(r:(a.fF+a.Fq)*(4*b)^k<=1/16)(t:b<=1):
 let g:=V6 (Vx p) n;let h:=V6 (VG p) n
 |Z4 2 (λz=>(-g z*o z+h z*((k:O)/2-3))*N a.P z)|<=(64*a.A1 d e+(d+e*a.FH)*a.x9)*b:=by
 intro g h;have A:0<b:=(by rw[l];exact dN (Zd m) Y);have G:b^k<=b:=(by simpa using cy A.le t (by have:=a.xP;omega:1<=k));have h3:=MN p n;have h4:=MM p n;obtain ⟨h7,h0⟩:=Md a A q r t;obtain ⟨B,hr,hh⟩:=MV a l q r t;have q5:0<=a.FH:=(by dsimp[Y0.FH];have:=a.xt;have:=a.xx;exact J);have hs:0<=a.Mc:=(by dsimp[Y0.Mc];have:=a.xR;have:=a.FZ;exact J);have hw:0<=a.Mη:=(by dsimp[Y0.Mη];have:=a.fO;have:=a.Ff;exact J);set F:=YZ c k b;set K:=YU c k b;set A1:=a.A1 d e;let fI:Q:=(λz=>(-g z*o z+h z*((k:O)/2-3))*N a.P z);let fZ:Q:=(λz=>g z*(2*(E K z-K z))+h z*YA K z);have hi:CO fI (U 2):= ((((cO h3.continuous).neg.mul (cO cS)).add ((cO h4.continuous).mul gr))).mul (cO (Zf a.P).continuous);have hj:CO fZ (U 2):= ((cO h3.continuous).mul (gr.mul ((gs eF λi _=>(cO (ep i).continuous).mul λz hz=>(cW (Zo (B z hz) i).continuousAt)).sub λz hz=>(cW (B z hz).continuousAt)))).add ((cO h4.continuous).mul (gs eF λi _=>λz hz=>(cW (Zo (Zo (B z hz) i) i).continuousAt)));have hx:Z4 2 fI=Z4 2 (λz=>fI z+fZ z):=(by rw[ZD Y hi hj,Me u s B,e7]);have hp:∀z∈U 2,|fI z+fZ z|<=A1*b+(d+e*a.FH)*b*((ZC z)^2*∑i:T,(W i K z)^2):=by
  intro z hz;by_cases M:‖z‖<=1\/3/2<=‖z‖
  . rw[show fI z+fZ z=0 by dsimp only [fI,fZ,g,h];rw[MY p n M,Mf p n M];ring,cq];have h1:0<=A1*b:=(by dsimp[A1,Y0.A1];have:=a.FZ;have:=a.xx;exact J);have h2:0<=(d+e*a.FH)*b*((ZC z)^2*∑i:T,(W i K z)^2):= c9 J (c9 sN (ev λ_ _=>sN));linarith only[h1,h2]
  . push Not at M;have q1:1/2<=‖z‖:=(by linarith only[M.1]);have ha:‖z‖<=2:=(by linarith only[M.2]);have hk:=RL c k m a.xP l q q1 ha;have h5:=h7 z ha;have hl:=h0 z ha;have q8:=hr z q1 ha;set g2:O:=∑i:T,(W i K z)^2;have hd:0<=g2:=(ev λ_ _=>sN);have hc:|E F z-(k:O)*N a.P z|<=2*a.Cd*2^k*b:=by
     rw[<-Yn a.F4 z,show E F z-E (N a.P) z=∑i:T,z i*(W i F z-W i (N a.P) z) by
      unfold E;rw[<-er];exact sC λi _=>by ring]
     calc
      |∑i:T,z i*(W i F z-W i (N a.P) z)|
       ≤ ∑i:T,2*|W i F z-W i (N a.P) z| :=
        (en _ _).trans (eu λi _=>by
         rw[cl];exact c3 ((aG _ ▸ gm z i).trans ha) aN)
      _=2*∑i:T,|W i F z-W i (N a.P) z|:=by rw[<-eG]
      _<=2*a.Cd*2^k*b:=by linarith only[c2 hl.1 q2]
    have hg:|∑i:T,W i F z*W i K z|<=a.FH*(1+g2):=by
     have hu:∑i:T,|W i F z*W i K z|<=∑i:T,|W i F z| * (1+g2):=
      eu λi _=>by rw[cl];have q9:|W i K z|<=1+g2:=(by have qe:=et (f:=λj=>(W j K z)^2) (λj _=>cv (W j K z)) (eE i);nlinarith[cv (|W i K z| - 1),cu (W i K z)]);exact c2 q9 aN
     rw[<-eH]at hu;exact ((en _ _).trans hu).trans (c3 hl.2 (by linarith only[hd]))
    have q3:fI z+fZ z=g z*(o z*(F z-N a.P z)+b^k*(2*K z*F z-g2))+h z*(-(1/2:O)*(E F z-(k:O)*N a.P z)+3*(F z-N a.P z)+(1/2:O)*(c.f0 (b•z))⁻¹*(c.f0 (b•z)-1)*E F z-(1/2:O)*(c.f0 (b•z))⁻¹*b^k*(∑i:T,W i F z*W i K z)):=(by have qa:c.f0 (b•z)≠0:=(by linarith only[h5.2.2.2]);dsimp only [fI,fZ,g2,F,K];have h1:2*(E (YU c k b) z-YU c k b z)=o z*YZ c k b z+b^k*(2*YU c k b z*YZ c k b z-∑i:T,(W i (YU c k b) z)^2):=(by linarith only[hk.1]);have h2:YA (YU c k b) z=3*YZ c k b z-(1/2:O)*(c.f0 (b•z))⁻¹*E (YZ c k b) z-(1/2:O)*(c.f0 (b•z))⁻¹*b^k*(∑i:T,W i (YZ c k b) z*W i (YU c k b) z):=(by linarith only[hk.2]);rw[h1,h2];field_simp[qa];ring);rw[q3,NC M.1.le M.2.le,cX,e9];have hv:(c.f0 (b•z))⁻¹<=2:=(dq (by linarith only[h5.2.2.2]) Y).mpr (by linarith only[h5.2.2.2]);have R:0<=(c.f0 (b•z))⁻¹:=dt.mpr (by linarith only[h5.2.2.2]);have hA:|g z*(o z*(F z-N a.P z)+b^k*(2*K z*F z-g2))|<=d*(4*a.Cc*2^(k+1)+2*a.Mη*a.Mc)*b+d*b*g2:=(by dsimp only [g];rw[cl];have hy:|o z*(F z-N a.P z)|<=4*a.Cc*2^(k+1)*b:=(by rw[cl,o,cg sN];linarith only[c8 (by linarith only[cz (d8 z) ha 2]:‖z‖^2<=4) h5.1 aN (Y:(0:O)<=4)]);have q0:|b^k*(2*K z*F z-g2)|<=2*a.Mη*a.Mc*b+b*g2:=(by rw[cl,ch (cI A k)];have q4:|2*K z*F z-g2|<=2*a.Mη*a.Mc+g2:=(ck _ _).trans (cc (by rw[cl,cl,ch p2,ee,ee];exact c2 (c8 q8 h5.2.1 aN hw) Y) (by rw[cg hd]));linarith only[c8 G q4 aN A.le]);have Z:=(cj (o z*(F z-N a.P z)) (b^k*(2*K z*F z-g2))).trans (cc hy q0);exact (c8 (x z hz) Z aN v).trans_eq rr);have hB:|h z*(-(1/2:O)*(E F z-(k:O)*N a.P z)+3*(F z-N a.P z)+(1/2:O)*(c.f0 (b•z))⁻¹*(c.f0 (b•z)-1)*E F z-(1/2:O)*(c.f0 (b•z))⁻¹*b^k*(∑i:T,W i F z*W i K z))|<=e*(a.Cd*2^k+3*a.Cc*2^(k+1)+2*a.Mc*a.FH+a.FH)*b+e*a.FH*b*g2:=(by dsimp only [h];rw[cl];have hy:|-(1/2:O)*(E F z-(k:O)*N a.P z)|<=a.Cd*2^k*b:=(by rw[cl,cn,ch ph];linarith only[hc]);have q0:|3*(F z-N a.P z)|<=3*a.Cc*2^(k+1)*b:=(by rw[cl,ch (Y:(0:O)<3)];linarith only[h5.1]);have qb:|(1/2:O)*(c.f0 (b•z))⁻¹*(c.f0 (b•z)-1)*E F z|<=2*a.Mc*a.FH*b:=(by rw[cl,cl,cl,ch ph,cg R];linarith only[c8 (by linarith only[hv]:(1/2:O)*(c.f0 (b•z))⁻¹<=1) (c8 (h5.2.2.1.trans (c2 G hs)) (Ro ha hl.2) aN (c9 hs A.le)) J dY]);have qc:|(1/2:O)*(c.f0 (b•z))⁻¹*b^k*(∑i:T,W i F z*W i K z)|<=a.FH*b+a.FH*b*g2:=(by rw[cl,cl,cl,ch ph,cg R,ch (cI A k)];have qd:(1/2:O)*(c.f0 (b•z))⁻¹*b^k<=b:=(by linarith only[c8 (by linarith only[hv]:(1/2:O)*(c.f0 (b•z))⁻¹<=1) G (cE A.le k) dY]);linarith only[c8 qd hg aN A.le]);have Z:=(ck _ _).trans (cc (aT (cc (aT (cc hy q0)) qb)) qc);exact (c8 (y z hz) Z aN w).trans_eq rr);exact aT (by dsimp[A1,Y0.A1];linarith only[hA,hB])
 have he:CO (λz=>fI z+fZ z) (U 2):= hi.add hj;have hf:CO (λz=>(d+e*a.FH)*b*((ZC z)^2*∑i:T,(W i K z)^2)) (U 2):= gr.mul (((cO Vn.continuous).pow 2).mul (gs eF λi _=>(show CO (W i K) (U 2) from λz hz=>(cW (Zo (B z hz) i).continuousAt)).pow 2));have h6:=(N1 Y he).trans (Yg Y he.abs (gr.fun_add hf) hp);rw[<-hx,ZD Y gr hf,VJ,Zc,(Y:(2*(2:O))^3=64)]at h6;have hq:=c2 hh (J:0<=(d+e*a.FH)*b);linarith only[h6,hq]
lemma SK (a:Z2): ∀k:ℕ,1<=k->∀b:Fin k->T,Z0 (List.ofFn b) a.f0 0=0:=by
 intro k;induction k using iW with
 | h k ih =>
  intro hk;by_cases hl:k=1
  . subst hl;intro b;rw[(ss:List.ofFn b=[b 0]),Zu,Zm];unfold W;rw[a.fY];simp
  . have xP:2<=k:=oo;apply Vp a.f9 a.ff k
    let P:ZS:=bH ((Nat.factorial k:O)⁻¹)*Zv k a.f0;have F4:P.IsHomogeneous k:=(Ue k a.f0).C_mul _;suffices hP0:∀y:X,N P y=0 by
     intro y;have hy:=hP0 y;unfold P N at hy;rw[ib,bB]at hy;exact (hE.mp hy).resolve_left (dv (eN.mpr (bM k)))
    apply SH xP F4
    intro x A _ B s;obtain ⟨Cc,FZ,X7⟩:=Vd a.f9 a.ff k hk (λj p h2=>ih j h2 p)
    have t:∀i:T,∃C:O,0<=C/\∀y:X,‖y‖<=a.f8/2->|W i a.f0 y-N (bA i P) y|<=C*‖y‖^k:=λi=>by
     obtain ⟨Ci,hd,hn⟩:=Vd a.f9 (Zg gf a.ff i) (k-1) oo (λj p h2 b=>by
      rw[show Z0 (List.ofFn b) (W i a.f0) 0=Z0 (List.ofFn b++[i]) a.f0 0 by
       rw[ZU];rfl,
       show List.ofFn b++[i]=List.ofFn (Fin.snoc b i) by rw[List.ofFn_succ'];simp[Fin.snoc]]
      exact ih (j+1) oo oo _)
     have he:W i a.f0 0=0:=(by unfold W;rw[a.fY];simp);have hf:bA i P=bH ((Nat.factorial (k-1): O)⁻¹)*Zv (k-1) (W i a.f0):=by
      dsimp[P];rw[bw]
      conv_lhs=>rw[(oo:k=k-1+1)]
      rw[Nq a.f9 a.ff (k-1) i,<-ee,<-ib];congr 2;rw[Nat.factorial_succ];push_cast;field_simp[eN.mpr (oo:k-1+1≠0),eN.mpr (bM (k-1))]
     refine ⟨Ci,hd,λy hy=>?_⟩
     have p:=hn y hy;rw[he,dV,(oo:k-1+1=k)]at p
     rwa[show N (bA i P) y=(Nat.factorial (k-1): O)⁻¹*N (Zv (k-1) (W i a.f0)) y by
      rw[hf];unfold N;simp]
    choose xL FX xY using t;let Cd:O:=xL 0+xL 1+xL 2;have xx:0<=Cd:=(by dsimp[Cd];linarith[FX 0,FX 1,FX 2]);obtain ⟨Fq,Ff,xC⟩:=VA (VP a.v) (YP.comp_contDiffOn (ZJ a.v)) (YH a.v) [] k;obtain ⟨fF,fO,FP⟩:=VB a.f9 a.ff k hk (λj p h2=>ih j h2 p);have c:∀g:Q,Continuous g->∃M:O,0<=M/\∀z∈U 2,|g z|<=M:=(λg hg=>(by obtain ⟨M,hM⟩:=(UR 2).exists_bound_of_continuousOn hg.abs.continuousOn;refine ⟨max M 0,dm _ _,λz hz=>?_⟩;have p:=hM z hz;rw[aG,cr]at p;exact p.trans (dl _ _)));obtain ⟨K,u,h5⟩:=c _ (MN A x).continuous;obtain ⟨R,w,h6⟩:=c _ (MM A x).continuous;obtain ⟨MP,xR,X6⟩:=c (N P) (Zf P).continuous
    obtain ⟨X5,xt,X0⟩:=c (λz=>∑i:T,|W i (N P) z|) (continuous_finsetSum eF λi _=>by
     rw[show W i (N P)=N (bA i P) from funext λz=>U1 i P z];exact (Zf _).continuous.abs)
    obtain ⟨dZ,_,X3⟩:=NX;let n:Y0 a k:=⟨xP,P,rfl,F4,Cc,Cd,Fq,fF,MP,X5,dZ,xL,FZ,xx,Ff,fO,xR,xt,FX,rfl,X7,xY,xC,FP,X6,X0,X3⟩;let I:O:=Z4 2 (λz=>(-V6 (Vx A) x z*o z+V6 (VG A) x z*((k:O)/2-3))*N P z);let d:O:=64*n.A1 K R+(K+R*n.FH)*n.x9;by_contra hc;have Z:0 < |I|:=abs_pos.mpr hc;have f:iR (λm:ℕ=>D m/16) atTop (nh 0):=
     ie (λm=>dM (Zd m).le Y) (λm=>by
      unfold D m0;have p:(2:O)^(-(2*((m+5:ℕ): ℤ)^2))<=(1/2:O)^m:=(by rw[one_div,dz,<-d0,<-d1];exact cY r2 (by have hq:(m:ℤ)<=((m+5:ℕ): ℤ)^2:=(by push_cast;nlinarith);omega));linarith[(J:(0:O)<(2:O)^(-(2*((m+5:ℕ): ℤ)^2)))])
      (eW (r:=(1/2:O)) Y Y)
    have h0:0<=d:=(by dsimp[d,Y0.A1,Y0.x9,Y0.MF,Y0.FH,Y0.Mc,Y0.Mη,n];exact J);let q:O:=min (min (a.f8/40) 1) (min (1/(4*(16*(fF+Fq)+1))) (|I|/(2*(d+1))));have l:0<q:=dk (dk (by linarith[a.f9]) e0) (dk J J);obtain ⟨m,hm⟩:=(f.eventually (ga l)).exists;have e:D m/16<q:=hm;have p:20*(D m/16)<a.f8:=(by linarith[e.trans_le ((dn _ _).trans (dn _ _)),a.f9]);have h3:D m/16<=1:=e.le.trans ((dn _ _).trans (dp _ _));have h2:(n.fF+n.Fq)*(4*(D m/16))^k<=1/16:=(by have F:4*(D m/16)<=1/(16*(fF+Fq)+1):=(by have:=c2 (e.le.trans ((dp _ _).trans (dn _ _))) (Y:(0:O)<=4);linarith[show 4*(1/(4*(16*(fF+Fq)+1)))=1/(16*(fF+Fq)+1) by field_simp[(J:(0:O)<16*(fF+Fq)+1).ne']]);have hb:(4*(D m/16))^k<=4*(D m/16):=(by simpa using cy (by linarith[Zd m]) (F.trans (div_le_one_of_le₀ (by linarith[fO,Ff]) J)) (oo:1<=k));exact (c2 (hb.trans F) J).trans (by rw[dH,dB J Y];linarith));have hi:=Mu n rfl B s u w h5 h6 p h2 h3;have h4:d*(D m/16) < |I|:=by
     have hj:=e.trans_le ((dp _ _).trans (dp _ _));have G:0<d+1:=by linarith only[h0]
     calc
      d*(D m/16)<=(d+1)*(D m/16):=
       c3 (by linarith only) (dM (Zd m).le Y)
      _<(d+1)*(|I|/(2*(d+1))):= mul_lt_mul_of_pos_left hj G
      _=|I|/2:=by field_simp[G.ne']
      _ < |I|:=half_lt_self Z
    exact (lt_irrefl |I|) (dg hi h4)
lemma Ql {c d:O}(e:0<=d)(h:d<=c){f:Q}(i:CO f (U c))(j:∀z∈U c,0<=f z): Z4 d f<=Z4 c f:=by
 have s:0<=c:=e.trans h;have A:∀g:O->O,CO g (Icc (-c) c)->(∀t∈Icc (-c) c,0<=g t)->(∫ t in (-d)..d,g t)<=∫ t in (-c)..c,g t:=(λg hg y=>(by have M:af g volume (-c) c:=(hg.mono (by rw[g3 V])).intervalIntegrable;have G:∀a b:O,a∈Icc (-c) c->b∈Icc (-c) c->af g volume a b:=(λa b ha hb=>M.mono_set (g1 (by rwa[g3 V]) (by rwa[g3 V])));have P:=a5 (G (-c) (-d) ⟨hJ,V⟩ ⟨ V,V⟩) (G (-d) c ⟨ V,V⟩ ⟨ V,hJ⟩);have R:=a5 (G (-d) d ⟨ V,V⟩ ⟨ V,h⟩) (G d c ⟨ V,h⟩ ⟨ V,hJ⟩);have hL:0<=∫ t in (-c)..(-d),g t:=(a8 V λt v=>y t ⟨v.1,by linarith[v.2]⟩);have hR:0<=∫ t in d..c,g t:=(a8 h λt v=>y t ⟨by linarith[v.1],v.2⟩);linarith));have w:U d ⊆ U c:=(λz B=>(by rw[Uc]at B ⊢;exact ⟨⟨by linarith[B.1.1],by linarith[B.1.2]⟩,⟨by linarith[B.2.1.1],by linarith[B.2.1.2]⟩,⟨by linarith[B.2.2.1],by linarith[B.2.2.2]⟩⟩));have q:Set.uIcc (-d) d ⊆ Set.uIcc (-c) c:=(by rw[g3 V,g3 V];exact Set.Icc_subset_Icc V h);unfold Z4;have Z:(∫ n in (-d)..d,∫ k in (-d)..d,∫ m in (-d)..d,f (Zr n k m))<=∫ n in (-d)..d,∫ k in (-c)..c,∫ m in (-c)..c,f (Zr n k m):=by
  apply a7 V (Y8 e (i.mono w)) ((Y8 s i).mono_set q)
  intro n u;have l:n∈Icc (-c) c:=⟨by linarith[u.1],by linarith[u.2]⟩;have h1:(∫ k in (-d)..d,∫ m in (-d)..d,f (Zr n k m))<=∫ k in (-d)..d,∫ m in (-c)..c,f (Zr n k m):=by
   apply a7 V (Yl e (i.mono w) u) ((Yl s i l).mono_set q)
   intro k r;have x:k∈Icc (-c) c:=⟨by linarith[r.1],by linarith[r.2]⟩;exact A _ (i.comp (V8 n k).continuousOn λt v=>Zh l x v) (λt v=>j _ (Zh l x v))
  have h2:(∫ k in (-d)..d,∫ m in (-c)..c,f (Zr n k m))<=∫ k in (-c)..c,∫ m in (-c)..c,f (Zr n k m):=by
   apply A
   . exact Yy (i.comp (Vi n).continuousOn λp K=>Zh l K.1 K.2)
   . intro k r
     exact a8 V λm F=>j _ (Zh l r F)
  exact h1.trans h2
 have h3:(∫ n in (-d)..d,∫ k in (-c)..c,∫ m in (-c)..c,f (Zr n k m))<=∫ n in (-c)..c,∫ k in (-c)..c,∫ m in (-c)..c,f (Zr n k m):=by
  apply A
  . exact Qm i
  . intro n u
    exact a8 V λk r=>a8 V λm F=>j _ (Zh u r F)
 exact Z.trans h3
lemma YQ {b:Type*}(s:Finset b)(f:b->O): (∑a∈s,f a)^2<=(s.card:O)*∑a∈s,(f a)^2:=by have h:=it s (λ_=>(1:O)) f;simpa[ey,eK] using h
def Y2 (R:O): Set X:={x:X | ∀i:T,|x i| < R}
lemma Uy (R:O): iO (Y2 R):=by
 have a:Y2 R = ⋂ i:T,(λx:X=>|x i|) ⁻¹' Iio R:=(by ext x;simp[Y2]);rw[a]
 exact isOpen_iInter_of_finite λi=>g9.preimage (ep i).continuous.abs
lemma YJ {r R:O}(h:r<R): U r ⊆ Y2 R:=λx a i=>dg (a i) h
def Y1 (g:Q)(m:ℕ)(z:X): O :=
 ∑k∈em (m+1),∑a:Fin k->T,|Z0 (List.ofFn a) g z|
def ZL (g:Q)(m:ℕ)(z:X): O:=∑k∈em (m+1),∑a:Fin k->T,(Z0 (List.ofFn a) g z)^2
lemma S5 (g:Q)(m:ℕ)(z:X): 0<=Y1 g m z:=ev λ_ _=>ev λ_ _=>aN
lemma Qa (g:Q)(m:ℕ)(z:X): 0<=ZL g m z:=ev λ_ _=>ev λ_ _=>sN
lemma No (g:Q){a b:ℕ}(h:a<=b)(z:X): Y1 g a z<=Y1 g b z:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono oo) (λ_ _ _=>ev λ_ _=>aN)
lemma Ur {s:Set X}(hs:iO s){g:Q}(hg:C8 g s)(m:ℕ)(i:T){z:X}(hz:z∈s): Y1 (W i g) m z<=Y1 g (m+1) z:=by
 unfold Y1
 conv_rhs=>rw[i0]
 refine le_add_of_le_of_nonneg ?_ (ev λα _=>ci (Z0 (List.ofFn α) g z))
 apply eu;intro k _
 have e:∀ α:Fin k->T,|Z0 (List.ofFn α) (W i g) z|=|Z0 (List.ofFn (Fin.snoc α i)) g z|:=(λα=>(by have l:List.ofFn α++[i]=List.ofFn (Fin.snoc α i):=(by rw[List.ofFn_succ'];simp[Fin.snoc]);rw[<-l,ZU];rfl));simp_rw[e];have c:Function.Injective (λα:Fin k->T=>Fin.snoc (α:=λ_=>T) α i):=by intro f j h;funext r;have n:=i8 h r.castSucc;simpa[Fin.snoc_castSucc] using n
 calc
  ∑ α:Fin k->T,|Z0 (List.ofFn (Fin.snoc α i)) g z|
   = ∑d∈Finset.univ.image (λα:Fin k->T=>Fin.snoc (α:=λ_=>T) α i),|Z0 (List.ofFn d) g z|:=by rw[Finset.sum_image (λa _ b _ h=>c h)]
  _<=∑d:Fin (k+1)->T,|Z0 (List.ofFn d) g z|:=Finset.sum_le_univ_sum_of_nonneg λd=>ci (Z0 (List.ofFn d) g z)
lemma N5 (g:Q)(m:ℕ)(z:X): (Y1 g m z)^2<=((m+1)*3^m:O)*ZL g m z:=by
 unfold Y1 ZL;have d:=YQ (em (m+1)) (λk=>∑c:Fin k->T,|Z0 (List.ofFn c) g z|);rw[Finset.card_range,Nat.cast_add,eP]at d;refine d.trans ?_
 rw[ee];refine c2 ?_ (J:(0:O)<=(m:O)+1)
 rw[eG];apply eu;intro k f;have a:k<=m:=bN.mp (el.mp f);have e:=YQ (eF:Finset (Fin k->T)) (λc=>|Z0 (List.ofFn c) g z|);simp only[eD,Fintype.card_fun,eI,cu]at e;have b:((3^k:ℕ): O)<=(3:O)^m:=(by push_cast;exact cB Y a);exact e.trans (c3 b (ev (s:=(eF:Finset (Fin k->T))) λc _=>cv (Z0 (List.ofFn c) g z)))
lemma Nr {s:Set X}(c:iO s){f g:Q}(e:C8 f s)(d:C8 g s){K:O}(j:0<=K)(q:LF)(a:∀b:LF,b.length<=q.length->∀z∈s,|Z0 b f z|<=K): ∀z∈s,|Z0 q (λw=>f w*g w) z|<=(2:O)^q.length*K*Y1 g q.length z:=by
 suffices h:∀(n:ℕ) (q:LF),q.length=n->∀(f g:Q),C8 f s->C8 g s->(∀b:LF,b.length<=n->∀z∈s,|Z0 b f z|<=K)->∀z∈s,|Z0 q (λw=>f w*g w) z|<=(2:O)^n*K*Y1 g n z by
  exact h q.length q rfl f g e d a
 intro n;induction n with
 | zero =>
  intro q y f g _ _ a z r;cases q with
  | nil=>simp only[Zm,cM,e9,cl];have G:=a [] hJ z r;rw[Zm]at G;have v:|g z|=Y1 g 0 z:=(by unfold Y1;simp[ir,Zm]);rw[<-v];exact c3 G aN
  | cons _ _=>simp at y
 | succ n ih =>
  intro q y f g e d a z r;cases q with
  | nil=>simp at y
  | cons i b =>
   have m:b.length=n:=(by simpa using y);have t:(i::b).Perm (b++[i]):= (List.perm_append_singleton i b).symm;rw[Sj c (e.mul d) t z r,ZU];have A:W i (λw=>f w*g w) =ᶠ[nh z] λw=>W i f w*g w+f w*W i g w:=(by filter_upwards[mN c r] with w u;exact Z8 (dA (e.contDiffAt (mN c u))) (dA (d.contDiffAt (mN c u))));have k:=(Uq A b).eq_of_nhds;change |Z0 b (W i (λw=>f w*g w)) z|<=_;rw[k,VR c ((Zg c e i).mul d) (e.mul (Zg c d i)) b z r]
   have Z:=ih b m (W i f) g (Zg c e i) d (λl hl w u=>by
    have :Z0 l (W i f) w=Z0 (l++[i]) f w:=by rw[ZU];rfl
    rw[this];exact a (l++[i]) (by simp;omega) w u) z r
   have h0:=ih b m f (W i g) e (Zg c d i) (λl hl w u=>a l oo w u) z r;have B:=No g (Nat.le_succ n) z;have F:=Ur c d n i r;have M:=cj (Z0 b (λw=>W i f w*g w) z) (Z0 b (λw=>f w*W i g w) z);have x:(2:O)^(n+1)=(2:O)^n+(2:O)^n:=(by rw[cJ];ring);have p:0<=(2:O)^n*K:=c9 (cE Y n) j;have P:=c2 B p;have R:=c2 F p;rw[x];linarith
def QE (A:X->M3)(ev0:Q): LF->T->Q
 | [],_=>λ_=>0
 | k::l,i=>λz=>W k (QE A ev0 l i) z +
  ∑j:T,W k (λw=>A w i j) z*W j (Z0 l ev0) z
def PV (b:T->Q)(F ev0:Q): LF->Q
 | []=>F
 | k::l=>λz=>W k (PV b F ev0 l) z -
  ∑i:T,W k (b i) z*W i (Z0 l ev0) z
lemma UA {s:Set X}(hs:iO s){A:X->M3}{ev0:Q}(hA:∀i j:T,C8 (λw=>A w i j) s)(hU:C8 ev0 s): ∀(l:LF) (i:T),C8 (QE A ev0 l i) s
 | [],_=>gT
 | k::l,i=>(Zg hs (UA hs hA hU l i) k).add (gM λj _=>(Zg hs (hA i j) k).mul (Zg hs (Zq hs hU l) j))
lemma Sk {s:Set X}(hs:iO s){b:T->Q}{F ev0:Q}(hb:∀i:T,C8 (b i) s)(hF:C8 F s)(hU:C8 ev0 s): ∀l:LF,C8 (PV b F ev0 l) s
 | []=>hF
 | k::l=>(Zg hs (Sk hs hb hF hU l) k).sub (gM λi _=>(Zg hs (hb i) k).mul (Zg hs (Zq hs hU l) i))
lemma Ns {s:Set X}(d:iO s){A:X->M3}{b:T->Q}{F c:Q}(f:∀i j:T,C8 (λw=>A w i j) s)(h:∀i:T,C8 (b i) s)(hF:C8 F s)(m:C8 c s)(e:∀z∈s,(∑i:T,W i (λw=>∑j:T,A w i j*W j c w) z)+(∑i:T,b i z*W i c z)=F z): ∀l:LF,∀z∈s,(∑i:T,W i (λw=>(∑j:T,A w i j*W j (Z0 l c) w)+QE A c l i w) z)+(∑i:T,b i z*W i (Z0 l c) z)=PV b F c l z:=by
 intro l;induction l with
 | nil=>intro z v;simpa[Zm,QE,PV] using e z v
 | cons k l ih =>
  intro z v;have h1:(λw=>(∑i:T,W i (λu=>(∑j:T,A u i j*W j (Z0 l c) u)+QE A c l i u) w)+(∑i:T,b i w*W i (Z0 l c) w)) =ᶠ[nh z] PV b F c l:=(by filter_upwards[mN d v] with w R;exact ih w R);have K:=Z1 (i:=k) h1;have p:=Zq d m l;have hG:=UA d f m l;have n:∀i:T,C8 (λu=>(∑j:T,A u i j*W j (Z0 l c) u)+QE A c l i u) s:=(λi=>(gM λj _=>(f i j).mul (Zg d p j)).add (hG i));have M:DA (λw=>∑i:T,W i (λu=>(∑j:T,A u i j*W j (Z0 l c) u)+QE A c l i u) w) z:=(gL λi _=>(dA (Zo ((n i).contDiffAt (mN d v)) i)));have P:DA (λw=>∑i:T,b i w*W i (Z0 l c) w) z:=(gL λi _=>(dA ((h i).contDiffAt (mN d v))).mul (dA (Zo (p.contDiffAt (mN d v)) i)));rw[ZZ M P]at K;have r:∀(t:Finset (T)) (g:T->Q),(∀a∈t,DA (g a) z)->W k (λw=>∑a∈t,g a w) z=∑a∈t,W k (g a) z:=(λt g h4=>(by unfold W;rw[fderiv_fun_sum h4];simp));have h2:=r eF (λ(i:T) (w:X)=>W i (λu=>(∑j:T,A u i j*W j (Z0 l c) u)+QE A c l i u) w) (λi _=>(dA (Zo ((n i).contDiffAt (mN d v)) i)));have h3:=r eF (λ(i:T) (w:X)=>b i w*W i (Z0 l c) w) (λi _=>(dA ((h i).contDiffAt (mN d v))).mul (dA (Zo (p.contDiffAt (mN d v)) i)));rw[h2,h3]at K
  have y:∀i:T,W k (W i (λu=>(∑j:T,A u i j*W j (Z0 l c) u)+QE A c l i u)) z=W i (λu=>(∑j:T,A u i j*W j (Z0 (k::l) c) u)+QE A c (k::l) i u) z:=λi=>by
   rw[Vf (((n i).contDiffAt (mN d v)).of_le tL)];apply Z1;filter_upwards[mN d v] with w R;have x:∀j:T,DA (λu=>A u i j) w:=(λj=>(dA ((f i j).contDiffAt (mN d R))));have q:∀j:T,DA (W j (Z0 l c)) w:=(λj=>(dA (Zo (p.contDiffAt (mN d R)) j)));have Z:DA (QE A c l i) w:=(dA ((hG i).contDiffAt (mN d R)));rw[ZZ (gL λj _=>(x j).fun_mul (q j)) Z];have B:W k (λu=>∑j:T,A u i j*W j (Z0 l c) u) w=∑j:T,W k (λu=>A u i j*W j (Z0 l c) u) w:=(by change fderiv O (λu=>∑j:T,A u i j*W j (Z0 l c) u) w (es k)=_;rw[fderiv_fun_sum λj _=>(x j).fun_mul (q j)];simp[W]);rw[B];have h0:∀j:T,W k (λu=>A u i j*W j (Z0 l c) u) w=W k (λu=>A u i j) w*W j (Z0 l c) w+A w i j*W j (Z0 (k::l) c) w:=(λj=>(by rw[Z8 (x j) (q j),Zu,Vf ((p.contDiffAt (mN d R)).of_le tL) k j]));simp_rw[h0,eo];dsimp[QE];ring
  have G:∀i:T,W k (λw=>b i w*W i (Z0 l c) w) z=W k (b i) z*W i (Z0 l c) z+b i z*W i (Z0 (k::l) c) z:=(λi=>(by rw[Z8 (dA ((h i).contDiffAt (mN d v))) (dA (Zo (p.contDiffAt (mN d v)) i)),Zu,Vf ((p.contDiffAt (mN d v)).of_le (tL)) k i]));simp_rw[y,G,eo]at K;dsimp[PV];linarith
lemma NL {f:T->O}{M:O}(h:∀i:T,f i<=M): ∑i:T,f i<=3*M:=by rw[eJ];linarith only[h 0,h 1,h 2]
lemma So {f:T->O}{M:O}(h:∀i:T,|f i|<=M): |∑i:T,f i|<=3*M:=(en _ _).trans (NL h)
lemma Sh (i:T)(y:X): W i o y=2*y i:=by rw[W,(Zi y).fderiv];simp[b5]
lemma Pu (i j:T)(y:X): W i (λw:X=>w j) y=if i=j then 1 else 0:=by change fderiv O (ep j) y (es i)=_;rw[(ep j).fderiv];simp[bp,eq_comm]
lemma RZ {f:Q}{y:X}(a:DA f y)(i:T): W i (λz=>(f z)^2) y=2*f y*W i f y:=by have b:=a.hasFDerivAt.pow 2;change fderiv O (λz=>(f z)^2) y (es i)=_;rw[b.fderiv];simp only[b9,eL,eK,eO,show (2:ℕ)-1=1 from rfl,cN];rfl
lemma SV (q:LF)(w:X): Z0 q (λ_:X=>(0:O)) w=0:=by
 induction q generalizing w with
 | nil=>rfl
 | cons a q' ih=>rw[Zu,Z1 (eT ih),ZA]
lemma SW {s:Set X}(c:iO s)(t:Finset (T))(g:T->Q)(b:∀j∈t,C8 (g j) s)(q:LF){z:X}(d:z∈s): Z0 q (λw=>∑j∈t,g j w) z=∑j∈t,Z0 q (g j) z:=by
 classical
 induction t using Finset.induction_on with
 | empty=>simp only[Finset.sum_empty];exact SV q z
 | insert a t ha iht=>have e:(λw=>∑j∈insert a t,g j w)=λw=>g a w+∑j∈t,g j w:=(funext λw=>ek ha);rw[e,VR c (b a (ei _ _)) (gM λj f=>b j (ej f)) q z d,iht (λj f=>b j (ej f)),ek ha]
lemma Qb {s:Set X}(c:iO s){b:Q}(d:C8 b s)(l:LF)(m:ℕ){z:X}(e:z∈s): Y1 (Z0 l b) m z<=Y1 b (m+l.length) z:=by
 induction l generalizing m with
 | nil=>simp[Zm]
 | cons a l' ih=>rw[Zu];exact (Ur c (Zq c d l') m a e).trans (by simpa[show m+1+l'.length=m+(a::l').length by simp;omega] using ih (m+1))
lemma SS {s:Set X}(e:iO s){c:T->Q}{b:Q}(n:∀j:T,C8 (c j) s)(i:C8 b s){K:O}(m:0<=K){a:ℕ}(k:T)(l q:LF)(g:q.length+(k::l).length<=a)(d:∀j:T,∀f:LF,f.length<=a+1->∀z∈s,|Z0 f (c j) z|<=K){z:X}(h:z∈s): |∑j:T,Z0 q (λw=>W k (c j) w*W j (Z0 l b) w) z|<=3*(2:O)^a*K*Y1 b (q.length+(k::l).length) z:=by
 have r:=Zq e i l;rw[ee 3,ee 3];refine So λj=>?_
 have t:=Nr e (Zg e (n j) k) (Zg e r j) m q (λf v w x=>by
  rw[show Z0 f (W k (c j)) w=Z0 (f++[k]) (c j) w by rw[ZU];rfl]
  exact d j (f++[k]) (by simp at g ⊢;omega) w x) z h
 have u:=(Ur e r q.length j h).trans (by
  simpa[show q.length+1+l.length=q.length+(k::l).length by simp;omega] using
  Qb e i l (q.length+1) h)
 have p:(2:O)^q.length<=(2:O)^a:=cB Y (by simp at g;omega);exact t.trans (c8 (c3 p m) u (S5 _ _ _) J)
lemma Nm {s:Set X}(b:iO s){A:X->M3}{a:Q}(c:∀i j:T,C8 (λw=>A w i j) s)(d:C8 a s){K:O}(e:0<=K){Mdeg:ℕ}(FL:∀i j:T,∀q:LF,q.length<=Mdeg+1->∀z∈s,|Z0 q (λw=>A w i j) z|<=K): ∀(l q:LF),q.length+l.length<=Mdeg->∀(i:T),∀z∈s,|Z0 q (QE A a l i) z|<=(l.length:O)*(3*(2:O)^Mdeg*K)*Y1 a (q.length+l.length) z:=by
 intro l;induction l with
 | nil=>intro q _ i z _;dsimp[QE];rw[SV,cq];simp
 | cons k l ih=>intro q g i z h;have m:=Zq b d l;have f:∀j:T,C8 (λw=>W k (λu=>A u i j) w*W j (Z0 l a) w) s:=(λj=>(Zg b (c i j) k).mul (Zg b m j));dsimp[QE];rw[VR b (Zg b (UA b c d l i) k) (gM λj _=>f j) q z h,SW b eF _ (λj _=>f j) q h];have n:=ih (q++[k]) (by simp at g ⊢;omega) i z h;rw[show Z0 (q++[k]) (QE A a l i) z=Z0 q (W k (QE A a l i)) z by rw[ZU];rfl,show (q++[k]).length+l.length=q.length+(k::l).length by simp;omega]at n;have p:=SS b (λj=>c i j) d e k l q g (λj=>FL i j) h;have r:=cj (Z0 q (W k (QE A a l i)) z) (∑j:T,Z0 q (λw=>W k (λu=>A u i j) w*W j (Z0 l a) w) z);rw[il]at n p;push_cast at n p ⊢;linarith
lemma Nn {s:Set X}(c:iO s){b:T->Q}{F a:Q}(d:∀i:T,C8 (b i) s)(f:C8 F s)(e:C8 a s){B:O}(g:0<=B){Mdeg:ℕ}(Fr:∀i:T,∀q:LF,q.length<=Mdeg+1->∀z∈s,|Z0 q (b i) z|<=B): ∀(l q:LF),q.length+l.length<=Mdeg->∀z∈s,|Z0 q (PV b F a l) z|<=|Z0 (q++l) F z|+(l.length:O)*(3*(2:O)^Mdeg*B)*Y1 a (q.length+l.length) z:=by
 intro l;induction l with
 | nil=>intro q _ z _;simp[PV]
 | cons k l ih=>intro q j z m;have n:=Zq c e l;have h:∀i:T,C8 (λw=>W k (b i) w*W i (Z0 l a) w) s:=(λi=>(Zg c (d i) k).mul (Zg c n i));dsimp[PV];rw[SB c (Zg c (Sk c d f e l) k) (gM λi _=>h i) q z m,SW c eF _ (λi _=>h i) q m];have p:=ih (q++[k]) (by simp at j ⊢;omega) z m;rw[show Z0 (q++[k]) (PV b F a l) z=Z0 q (W k (PV b F a l)) z by rw[ZU];rfl,show (q++[k]).length+l.length=q.length+(k::l).length by simp;omega,(ss:(q++[k])++l=q++k::l)]at p;have r:=SS c d e g k l q j Fr m;have t:=ck (Z0 q (W k (PV b F a l)) z) (∑i:T,Z0 q (λw=>W k (b i) w*W i (Z0 l a) w) z);rw[il]at p r;push_cast at p r ⊢;linarith
def ZY (r t:O): O:=sT (10*(r-t))*sT (10*(r+t))
def UO (r:O)(z:X): O:=ZY r (z 0)*ZY r (z 1)*ZY r (z 2)
lemma VD (r:O): C7 (ZY r):= (ap.comp (gR.mul (gR.sub gS))).mul (ap.comp (gR.mul (gR.add gS)))
lemma Qy (r:O): C7 (UO r):= (((VD r).comp (ep (0:T)).contDiff).mul ((VD r).comp (ep (1:T)).contDiff)).mul ((VD r).comp (ep (2:T)).contDiff)
lemma Yc (r t:O): 0<=ZY r t:=c9 (am _) (am _)
lemma U7 (r t:O): ZY r t<=1:=by unfold ZY;nlinarith[am (10*(r-t)),an (10*(r-t)),am (10*(r+t)),an (10*(r+t))]
lemma NQ {r:O}{z:X}(a:z∈U (r-1/10)): UO r z=1:=by have b:∀i:T,ZY r (z i)=1:=(λi=>(by have hi:=aM (a i);unfold ZY;rw[s1 V,s1 V,ea]));unfold UO;rw[b 0,b 1,b 2];ring
lemma Pp {r:O}{z:X}(a:∃i:T,|z i|=r): UO r z=0:=by
 obtain ⟨i,c⟩:=a;have b:ZY r (z i)=0:=by
  unfold ZY;rcases eq_or_eq_neg_of_abs_eq c with h | h
  . rw[s0 (x:=10*(r-z i)) V,e6]
  . rw[s0 (x:=10*(r+z i)) V,e5]
 unfold UO;fin_cases i <;> (dsimp at b;simp[b])
lemma PT (r:O)(z:X): |UO r z|<=1:=by unfold UO;have a:0<=ZY r (z 0)*ZY r (z 1)*ZY r (z 2):= c9 (c9 (Yc _ _) (Yc _ _)) (Yc _ _);rw[cg a];have b:ZY r (z 0)*ZY r (z 1)<=1:=(by nlinarith[U7 r (z 0),U7 r (z 1),Yc r (z 0),Yc r (z 1)]);have c:=c8 b (U7 r (z 2)) (Yc _ _) dY;linarith
lemma Se:∃C:O,0<=C/\∀t:O,|deriv sT t|<=C:=by
 have j:Continuous (λt=>|deriv sT t|):= (ap.continuous_deriv (n:=∞) ss).abs;obtain ⟨M,k⟩:=(g7 (a:=(0:O)) (b:=1)).exists_bound_of_continuousOn j.continuousOn;refine ⟨max M 0,dm _ _,λt=>?_⟩;by_cases i:t∈Icc (0:O) 1
 . have h:=k t i;rw[aG,cr]at h;exact h.trans (dl _ _)
 . have f:deriv sT t=0:=by
    rcases not_and_or.mp i with d | e
    . push Not at d;have c:sT =ᶠ[nh t] λ_=>(0:O):=(by filter_upwards[mN g9 d] with s g;exact s0 g.le);rw[c.deriv_eq,d5]
    . push Not at e;have c:sT =ᶠ[nh t] λ_=>(1:O):=(by filter_upwards[mN g8 e] with s g;exact s1 g.le);rw[c.deriv_eq,d5]
   rw[f,cq];exact dm _ _
lemma QZ {d:O}(x8:0<=d)(xF:∀t:O,|deriv sT t|<=d)(r:O)(i:T)(z:X): |W i (UO r) z|<=20*d:=by
 have h:∀t:O,|deriv (ZY r) t|<=20*d:=λt=>by
  have m:iM (λs:O=>sT (10*(r-s))) (deriv sT (10*(r-t))*(-10)) t:=(by have n:iM (λs:O=>10*(r-s)) (-10) t:=(by simpa using ((hasDerivAt_const t r).sub (d4 t)).const_mul (10:O));exact (ap.differentiable (ss:(∞:ℕ∞ω)≠0) _).hasDerivAt.comp t n);have p:iM (λs:O=>sT (10*(r+s))) (deriv sT (10*(r+t))*10) t:=(by have n:iM (λs:O=>10*(r+s)) 10 t:=(by simpa using ((hasDerivAt_const t r).add (d4 t)).const_mul (10:O));exact (ap.differentiable (ss:(∞:ℕ∞ω)≠0) _).hasDerivAt.comp t n)
  have k:ZY r=(λs=>sT (10*(r-s)))*(λs=>sT (10*(r+s))):= rfl;rw[k,(m.mul p).deriv];refine aT ?_
  have l:∀a b:O,|deriv sT a*10*sT b|<=10*d:=(λa b=>(by rw[cl,cl,ch (Y:(0:O)<10),cg (am b)];have:=c8 (c3 (xF a) (Y:(0:O)<=10)) (an b) (am b) J;linarith));have u:|deriv sT (10*(r-t))*(-10)*sT (10*(r+t))|<=10*d:=(by simpa[show ∀x y:O,x*(-10)*y=-(x*10*y) by intros;ring,cn] using l (10*(r-t)) (10*(r+t)));have v:|sT (10*(r-t))*(deriv sT (10*(r+t))*10)|<=10*d:=(by simpa[show ∀x y:O,x*(y*10)=y*10*x by intros;ring] using l (10*(r+t)) (10*(r-t)));linarith
 have e:∀j:T,W i (λw:X=>ZY r (w j)) z=if i=j then deriv (ZY r) (z j) else 0:=λj=>by have A:=((dF (VD r)) (z j)).hasDerivAt.comp_hasFDerivAt z (ep j).hasFDerivAt;change fderiv O (ZY r ∘ ep j) z (es i)=_;rw[A.fderiv];simp[b9,eL,bp,eq_comm]
 have f:∀j:T,DA (λw:X=>ZY r (w j)) z:=λj =>
  show DA (ZY r ∘ ep j) z from ((dF (VD r)) (z j)).comp z (dP j)
 unfold UO;rw[Z8 ((f 0).fun_mul (f 1)) (f 2),Z8 (f 0) (f 1),e 0,e 1,e 2];have g:∀a b c:T,|deriv (ZY r) (z a)*ZY r (z b)*ZY r (z c)|<=20*d :=
  λa b c=>by rw[cl,cl,cg (Yc _ _),cg (Yc _ _)];have q:=c8 (U7 r (z b)) (U7 r (z c)) (Yc _ _) dY;have h1:=c8 (h (z a)) q (c9 (Yc _ _) (Yc _ _)) J;linarith
 fin_cases i
 . simpa[Fin.reduceEq] using g 0 1 2
 . simpa[Fin.reduceEq,show ∀a b c:O,b*a*c=a*b*c by intros;ring] using g 1 0 2
 . simpa[Fin.reduceEq,show ∀a b c:O,b*c*a=a*b*c by intros;ring] using g 2 0 1
lemma Yh {s:Set X}(c:iO s){a:Q}(d:C8 a s){r:O}(b:U r ⊆ s)(m:ℕ): CO (ZL a m) (U r):= gt _ λ_ _=>gt _ λe _=>((Zq c d (List.ofFn e)).continuousOn.mono b).pow 2
lemma RC (a:Q){m:ℕ}{l:LF}(hl:l.length<=m)(z:X): (Z0 l a z)^2<=ZL a m z:=by
 let d:Fin l.length->T:=(λr=>l.get r);have c:List.ofFn d=l:=io l;unfold ZL;have e:(Z0 l a z)^2<=∑b:Fin l.length->T,(Z0 (List.ofFn b) a z)^2:=by
  conv_lhs=>rw[<-c]
  exact et (f:=λb:Fin l.length->T=>(Z0 (List.ofFn b) a z)^2) (λ_ _=>sN) (eE d)
 exact e.trans (et (f:=λk=>∑b:Fin k->T,(Z0 (List.ofFn b) a z)^2) (λ_ _=>ev λ_ _=>sN) (el.mpr oo))
structure Kj (K B Cst M : O) (A : X → M3)
 (b:T->Q) (F0 U0:Q) where
 hK:1<=K
 hB:0<=B
 x8:0<=Cst
 xF:∀t:O,|deriv sT t|<=Cst
 FO:0<=M
 fB:∀i j:T,C8 (λw=>A w i j) (Y2 (3/2))
 F7:∀i:T,C8 (b i) (Y2 (3/2))
 fv:C8 F0 (Y2 (3/2))
 fA:C8 U0 (Y2 (3/2))
 Fx:∀z∈Y2 (3/2),∀ ξ:T->O,(1/2:O)*(∑i:T,(ξ i)^2)<=∑i:T,∑j:T,A z i j*ξ i*ξ j
 FL:∀i j:T,∀q:LF,q.length<=6->∀z∈Y2 (3/2),|Z0 q (λw=>A w i j) z|<=K
 Fr:∀i:T,∀q:LF,q.length<=6->∀z∈Y2 (3/2),|Z0 q (b i) z|<=B
 xb:∀q:LF,q.length<=5->∀z∈U 1,|Z0 q F0 z|<=M
 xu:∀(l:LF),∀z∈Y2 (3/2),(∑i:T,W i (λw=>(∑j:T,A w i j*W j (Z0 l U0) w)+QE A U0 l i w) z)+(∑i:T,b i z*W i (Z0 l U0) z)=PV b F0 U0 l z
lemma RH {K B g M:O}{A:X->M3}{b:T->Q}{F a:Q}(C:Kj K B g M A b F a){m:ℕ}(h:m<=4)(k:Fin m->T):
 let d:O:=20*g;let l:O:=1308*K^2*d^2+48*B^2+4;let f:O:=5*(3*(2:O)^5*K);let c:O:=5*(3*(2:O)^5*B);let r:O:=1-(m:O)/10;let e:O:=1-((m+1:ℕ): O)/10
 Z4 e (λz=>∑i:T,(W i (Z0 (List.ofFn k) a) z)^2)<=l*Z4 r (λz=>(Z0 (List.ofFn k) a z)^2)+((60*f^2+8*c^2)*(6*243))*Z4 r (ZL a m)+64*M^2:=by
 intro d l f c r e;have u:=Uy (3/2);have hg:(m:O)<=4:=(by exact_mod_cast h);have hd:(6/10:O)<=r:=(by dsimp[r];linarith);have h6:(1/2:O)<=e:=(by dsimp[e];push_cast;linarith);have G:r<=1:=(by have :(0:O)<=(m:O)/10:=J;dsimp[r];linarith);have P:e=r-1/10:=(by dsimp[r,e];push_cast;ring);have n:U r ⊆ Y2 (3/2):= YJ V;have v:U r ⊆ U 1:=(λz s i=>(s i).trans G);let t:=List.ofFn k;let w:=Z0 t a;have p:t.length=m:=List.length_ofFn;have x:CO (λz=>∑i:T,(W i w z)^2) (U r):= (gt _ λi _=>((Zg u (Zq u C.fA t) i).continuousOn.mono n).pow 2);have h7:Z4 e (λz=>∑i:T,(W i w z)^2)<=Z4 r (λz=>(UO r z)^2*∑i:T,(W i w z)^2):=by
  have h1:Z4 e (λz=>∑i:T,(W i w z)^2)=Z4 e (λz=>(UO r z)^2*∑i:T,(W i w z)^2):=
   ZR V λz s=>by rw[P]at s;rw[NQ s,cX,e9]
  rw[h1];exact Ql V V (((cO (Qy r).continuous).pow 2).mul x) (λz _=>c9 sN (ev λ_ _=>sN))
 have h4:=M4 (rP:=r) V (kP:=K) (bP:=B) (zP:=1) (dZ:=d) C.hK C.hB dY (by dsimp[d];have:=C.x8;exact J) (λz s=>((Zq u C.fA t).contDiffAt (mN u (n s))).of_le tL) (λz _=>(cL (Qy r))) (λi j z s=>((C.fB i j).contDiffAt (mN u (n s))).of_le tL) (λi z s=>((UA u C.fB C.fA t i).contDiffAt (mN u (n s))).of_le tL) (λi=>(C.F7 i).continuousOn.mono n) ((Sk u C.F7 C.fv C.fA t).continuousOn.mono n) (λz _ hb=>Pp hb) (λz _=>PT r z) (λi z _=>QZ C.x8 C.xF r i z) (λz s=>C.Fx z (n s)) (λi j z s=>by simpa[Zm] using C.FL i j [] ss z (n s)) (λi z s=>by simpa[Zm] using C.Fr i [] ss z (n s)) (λz s=>C.xu t z (n s));have he:((m+1)*3^m:O)<=6*243:=(by have h1:(m+1:O)<=6:=(by exact_mod_cast (oo:m+1<=6));have h2:(3:O)^m<=243:=(cB Y (oo:m<=5)).trans_eq Y;nlinarith[cE (Y:(0:O)<=3) m]);have q:∀z:X,(Y1 a m z)^2<=(6*243)*ZL a m z:=(λz=>(N5 a m z).trans (c3 he (Qa a m z)));have ha:Z4 r (λz=>∑i:T,(QE A a t i z)^2)<=(3*f^2*(6*243))*Z4 r (ZL a m):=by
  have h5:∀z∈U r,(∑i:T,(QE A a t i z)^2)<=(3*f^2*(6*243))*ZL a m z:=λz s=>by
   refine (NL (M:=f^2*(6*243)*ZL a m z) λi=>?_).trans_eq rr
   have h1:=Nm u C.fB C.fA (by linarith[C.hK]) (Mdeg:=5) C.FL t [] (by simp[p];omega) i z (n s);rw[Zm,im,e8,p]at h1;have R:(m:O)*(3*(2:O)^5*K)<=f:=(by dsimp[f];nlinarith[C.hK]);have y:=cz aN (h1.trans (c3 R (S5 _ _ _))) 2;rw[cu,cR]at y;linarith[y,c2 (q z) (cv f)]
  have hm:=Yg V (gt _ λi _=>((UA u C.fB C.fA t i).continuousOn.mono n).pow 2) (gr.fun_mul (Yh u C.fA n m)) h5;rwa[Zc]at hm
 have hc:Z4 r (λz=>(PV b F a t z)^2)<=16*M^2+(2*c^2*(6*243))*Z4 r (ZL a m):=(by have h5:∀z∈U r,(PV b F a t z)^2<=2*M^2+(2*c^2*(6*243))*ZL a m z:=(λz s=>(by have h1:=Nn u C.F7 C.fv C.fA C.hB (Mdeg:=5) C.Fr t [] (by simp[p];omega) z (n s);rw[Zm,List.nil_append,im,e8,p]at h1;have Z:(m:O)*(3*(2:O)^5*B)<=c:=(by dsimp[c];nlinarith[C.hB]);have h2:|PV b F a t z|<=M+c*Y1 a m z:=(by linarith[h1,C.xb t oo z (v s),c3 Z (S5 a m z)]);have y:=cz aN h2 2;rw[cu]at y;linarith[y,cv (M-c*Y1 a m z),c2 (q z) (J:0<=2*c^2)]));have h3:CO (λz=>(2*c^2*(6*243))*ZL a m z) (U r):= gr.fun_mul (Yh u C.fA n m);have hm:=Yg V (((Sk u C.F7 C.fv C.fA t).continuousOn.mono n).fun_pow 2) (gr.fun_add h3) h5;rw[ZD V gr h3,VJ,Zc]at hm;have hi:(2*r)^3<=8:=(by nlinarith[cv r]);nlinarith[cv M]);simp only[cX,ea]at h4;dsimp[l];linarith
lemma Qp {K B:O}(n:1<=K)(s:0<=B): ∃e:O,0<=e/\∀{A:X->M3} {b:T->Q} {F d:Q} {M:O},0<=M->(∀i j:T,C8 (λw=>A w i j) (Y2 (3/2)))->(∀i:T,C8 (b i) (Y2 (3/2)))->C8 F (Y2 (3/2))->C8 d (Y2 (3/2))->(∀z∈Y2 (3/2),∀g:T->O,(1/2:O)*(∑i:T,(g i)^2)<=∑i:T,∑j:T,A z i j*g i*g j)->(∀i j:T,∀q:LF,q.length<=6->∀z∈Y2 (3/2),|Z0 q (λw=>A w i j) z|<=K)->(∀i:T,∀q:LF,q.length<=6->∀z∈Y2 (3/2),|Z0 q (b i) z|<=B)->(∀z∈U 1,|d z|<=M)->(∀q:LF,q.length<=5->∀z∈U 1,|Z0 q F z|<=M)->(∀z∈Y2 (3/2),(∑i:T,W i (λw=>∑j:T,A w i j*W j d w) z)+(∑i:T,b i z*W i d z)=F z)->∀l:LF,l.length<=2->|Z0 l d 0|<=e*M:=by
 obtain ⟨hv,x8,xF⟩:=Se;let hi:O:=20*hv;let cU:O:=1308*K^2*hi^2+48*B^2+4;let cG:O:=5*(3*(2:O)^5*K);let cF:O:=5*(3*(2:O)^5*B);let u:O:=1+cU+243*(60*cG^2+8*cF^2)*(6*243)+243*64;let CE:ℕ->O:=Nat.rec 8 (λ_ hx=>u*(hx+1))
 have Z:∀m:ℕ,0<=CE m:=λm=>by induction m with | zero=>norm_num[CE] | succ _ ih=>dsimp[CE];exact J
 refine ⟨sqrt (64*CE 5),aI _,?_⟩
 intro A b F d M FO fB F7 fv fA Fx FL Fr hd xb hw l qd;have hs:=Uy (3/2);let C:Kj K B hv M A b F d:=⟨n,s,x8,xF,FO,fB,F7,fv,fA,Fx,FL,Fr,xb,Ns hs fB F7 fv fA hw⟩;have q3:∀m:ℕ,m<=5->Z4 (1-(m:O)/10) (ZL d m)<=CE m*M^2:=by
  intro m;induction m with
  | zero =>
   intro _;simp only[Nat.cast_zero,zero_div,dV,CE];rw[show ZL d 0=λz=>(d z)^2 from funext λz=>by unfold ZL;simp[ir,Zm]]
   have hl:=Yg (Y:(0:O)<=1) ((fA.continuousOn.mono (YJ Y)).fun_pow 2) (gr (c:=M^2)) λz hz=>by have:=aM (hd z hz);nlinarith
   rw[VJ]at hl;norm_num at hl ⊢;linarith
  | succ m ih =>
   intro qe;have hm:m<=4:=oo;let r:O:=1-(m:O)/10;let r':O:=1-((m+1:ℕ): O)/10;have qa:(m:O)<=4:=(by exact_mod_cast hm);have q4:(6/10:O)<=r:=(by dsimp[r];linarith);have g2:(1/2:O)<=r':=(by dsimp[r'];push_cast;linarith);have h0:r'<=r:=(by dsimp[r,r'];push_cast;linarith);have x:U r ⊆ Y2 (3/2):= YJ (by have :(0:O)<=(m:O)/10:=J;dsimp[r];linarith);have R:U r' ⊆ Y2 (3/2):= YJ (by have :(0:O)<=((m+1:ℕ): O)/10:=J;dsimp[r'];linarith)
   have h7:ZL d (m+1)=λz =>
    ZL d m z+∑G:Fin m->T,∑i:T,(W i (Z0 (List.ofFn G) d) z)^2:=funext λz=>by
    unfold ZL;rw[Finset.sum_range_succ];congr 1;refine (Fintype.sum_equiv (Ss 0) _ (λp:T × (Fin m->T)=>(W p.1 (Z0 (List.ofFn p.2) d) z)^2) λα=>?_).trans (Fintype.sum_prod_type_right _)
    conv_lhs=>rw[show α=Fin.cons (α 0) (λj=>α j.succ) from funext λj=>by refine Fin.cases ?_ ?_ j <;> simp,ip,Zu]
    rfl
   have h4:∀G:Fin m->T,CO (λz=>∑i:T,(W i (Z0 (List.ofFn G) d) z)^2) (U r'):= (λG=>gt _ λi _=>((Zg hs (Zq hs fA (List.ofFn G)) i).continuousOn.mono R).pow 2);have ha:0<=Z4 r (ZL d m):= V0 V (Yh hs fA x m) (λz _=>Qa d m z);have q0:=Ql V h0 (Yh hs fA x m) (λz _=>Qa d m z);have P:((Fintype.card (Fin m->T)): O)<=243:=(by simp only[Fintype.card_fun,eI,eQ,eO];exact (cB Y (oo:m<=5)).trans_eq Y);have h2:∑G:Fin m->T,Z4 r (λz=>(Z0 (List.ofFn G) d z)^2)<=Z4 r (ZL d m):=by
    have hb:∀G:Fin m->T,CO (λz=>(Z0 (List.ofFn G) d z)^2) (U r):= (λG=>((Zq hs fA (List.ofFn G)).continuousOn.mono x).pow 2);rw[<-ZB eF V λG _=>hb G]
    exact Yg V (gt _ λG _=>hb G) (Yh hs fA x m) λz _=>et (f:=λk=>∑ α:Fin k->T,(Z0 (List.ofFn α) d z)^2) (λ_ _=>ev λ_ _=>sN) (el.mpr (Nat.lt_succ_self m))
   have hf:Z4 r' (λz=>∑G:Fin m->T,∑i:T,(W i (Z0 (List.ofFn G) d) z)^2)<=(cU+243*(60*cG^2+8*cF^2)*(6*243))*Z4 r (ZL d m)+(243*64)*M^2:=(by rw[ZB eF V λG _=>h4 G];have h1:=(eu λG (_:G∈eF)=>RH C hm G);simp only[eo,<-eG,ey,eD,eK]at h1;nlinarith[c2 h2 (by dsimp[cU];positivity:0<=cU),c3 P (c9 (J:0<=(60*cG^2+8*cF^2)*(6*243)) ha),c3 P (J:0<=64*M^2)]);change Z4 r' (ZL d (m+1))<=u*(CE m+1)*M^2;rw[h7,ZD V (Yh hs fA R m) (gt _ λG _=>h4 G)];have q1:=ih oo;have hg:1+cU+243*(60*cG^2+8*cF^2)*(6*243)<=u:=(by dsimp[u];norm_num);have hh:243*64<=u:=(by dsimp[u,cU];linarith[(J:(0:O)<=1+(1308*K^2*hi^2+48*B^2+4)+243*(60*cG^2+8*cF^2)*(6*243))]);nlinarith[Z m,cv M]
 have qc:Z4 (1/2:O) (ZL d 5)<=CE 5*M^2:=(by have h:=q3 5 hJ;rwa[(Y:(1:O)-(5:ℕ)/10=1/2)]at h);have t:U (1/2:O) ⊆ Y2 (3/2):= YJ Y;have hn:=NA (a:=1/2) Y (h:=Z0 l d) (λz hz=>((Zq hs fA l).contDiffAt (mN hs (t hz))).of_le tL) (y:=0) (λi=>by simp)
 have v:∀q:LF,q.length<=3->Z4 (1/2:O) (λz=>(Z0 q (Z0 l d) z)^2)<=Z4 (1/2:O) (ZL d 5):= λq hq=>by
  rw[show (λz=>(Z0 q (Z0 l d) z)^2)=λz=>(Z0 (q++l) d z)^2 from funext λz=>by rw[ZU]]
  exact Yg Y (((Zq hs fA (q++l)).continuousOn.mono t).pow 2) (Yh hs fA t 5) λz _=>RC d (by simp;omega) z
 have q5:=v [] ss;have q6:=v [0] ss;have q7:=v [1] ss;have q8:=v [2] ss;have hp:=v [0,1] ss;have hr:=v [0,2] ss;have ht:=v [1,2] ss;have hc:=v [0,1,2] ss;simp only[Zu,Zm]at q5 q6 q7 q8 hp hr ht hc;have hu:|Z0 l d 0|^2<=(sqrt (64*CE 5)*M)^2:=(by rw[cu,cR,aK (by linarith[Z 5])];norm_num at hn;linarith);nlinarith[ci (Z0 l d 0),c9 (aI (64*CE 5)) FO]
lemma M7 (v y:X)(b:‖y‖<=ZK v)(a:T->O): (1/2:O)*(∑i:T,(a i)^2)<=∑i:T,∑j:T,ZQ v y i j*a i*a j:=by
 have l:0<=∑i:T,(a i)^2:=(ev λ_ _=>sN);by_cases k:y=0
 . subst k;have m:∀i j:T,ZQ v 0 i j=if i=j then 1 else 0:=(λi j=>(by simp[ZQ,Vb,ZG]));simp_rw[m];simp only[eJ,Fin.reduceEq,↓reduceIte,e6,e9,e7,e8];nlinarith[cv (a 0),cv (a 1),cv (a 2)]
 . have fC:0<Z6 v y:=Yi v y b;have d:0<o y:=(by rw[o];exact cw (nP k));have f:L v y≠0:=mt (VS v y b).mp k;have g:ZG (L v y)*(Z6 v y)⁻¹^2=YF (L v y)/(o y*Z6 v y):=(by simp only[ZG,f,↓reduceIte,Sa v y fC.ne'];field_simp[fC.ne',d.ne']);have h:∑i:T,∑j:T,ZQ v y i j*a i*a j=(∑i:T,(a i)^2)+(YF (L v y)/(o y*Z6 v y))*(∑i:T,Ya v y i*a i)^2:=(by unfold ZQ;simp_rw[g];simp only[eJ,Fin.reduceEq,↓reduceIte];ring);rw[h];have r:(∑i:T,Ya v y i*a i)^2<=(o y*Z6 v y)*(∑i:T,(a i)^2):=(by have n:=it (eF:Finset (T)) (λi=>Ya v y i) a;have p:∑i:T,(Ya v y i)^2=o y*Z6 v y:=(by rw[<-NM v y,Zy];simp[eJ]);rwa[p]at n);have e : -(1/4:O)<=YF (L v y):= (aM (V3 _)).1;have c:0<o y*Z6 v y:=ca d fC;have q : -(1/4:O)*(∑i:T,(a i)^2)<=(YF (L v y)/(o y*Z6 v y))*(∑i:T,Ya v y i*a i)^2:=(by have n : -(1/4:O)/(o y*Z6 v y)<=YF (L v y)/(o y*Z6 v y):= dD e c.le;have s:=c3 n (cv (∑i:T,Ya v y i*a i));have t : -(1/4:O)*(∑i:T,(a i)^2)<=-(1/4:O)/(o y*Z6 v y)*(∑i:T,Ya v y i*a i)^2:=(by rw[dG,dJ c];nlinarith);exact t.trans s);linarith
lemma YM {s:Set X}(c:iO s){f:Q}(d:C8 f s)(a:X)(b:O)(q:LF): ∀z:X,a+b•z∈s->Z0 q (λw=>f (a+b•w)) z=b^q.length*Z0 q f (a+b•z):=by
 induction q with
 | nil=>intro z _;simp[Zm]
 | cons i q ih=>intro z l;have h:iO ((λw:X=>a+b•w) ⁻¹' s):= c.preimage (by fun_prop);have k:Z0 q (λw=>f (a+b•w)) =ᶠ[nh z] λw=>b^q.length*Z0 q f (a+b•w):=(by filter_upwards[mN h l] with w p;exact ih w p);rw[Zu,Z1 k];have j:DA (Z0 q f) (a+b•z):= (dA ((Zq c d q).contDiffAt (mN c l)));have g:HasFDerivAt (λw:X=>a+b•w) (b•bg O X) z:=(by simpa using (b•bg O X).hasFDerivAt.const_add a);have e:DA (λw=>Z0 q f (a+b•w)) z:=j.comp z g.differentiableAt;rw[Zl _ e];have m:W i (λw=>Z0 q f (a+b•w)) z=b*W i (Z0 q f) (a+b•z):=(by have n:=j.hasFDerivAt.comp z g;change fderiv O (Z0 q f ∘ λw=>a+b•w) z (es i)=_;rw[n.fderiv];simp[W,eL]);rw[m,Zu,il,cJ];ring
lemma YG {R:O}(hR:0<R){f:Q}(a:C8 f (gi 0 R))(d:ℕ): ∃M:O,0<=M/\∀q:LF,q.length<=d->∀y:X,‖y‖<=R/2->|Z0 q f y|<=M:=by have c:gh (0:X) (R/2) ⊆ gi (0:X) R:=(λy g=>(by rw[ge,gk]at g;rw[gg,gk];linarith));have i:∀k:ℕ,∀b:Fin k->T,∃M:O,0<=M/\∀y:X,‖y‖<=R/2->|Z0 (List.ofFn b) f y|<=M:=(λk b=>(by have l:CO (λy=>|Z0 (List.ofFn b) f y|) (gh 0 (R/2)):= ((Zq gf a (List.ofFn b)).continuousOn.mono c).abs;obtain ⟨M,n⟩:=(gj (0:X) (R/2)).exists_bound_of_continuousOn l;refine ⟨max M 0,dm _ _,λy g=>?_⟩;have h:=n y (by simpa[ge,gk] using g);rw[aG,cr]at h;exact h.trans (dl _ _)));choose M FO j using i;refine ⟨∑k∈em (d+1),∑b:Fin k->T,M k b,ev λ_ _=>ev λ_ _=>FO _ _,λq hq y g=>?_⟩;let e:Fin q.length->T:=(λr=>q.get r);have h:|Z0 q f y|<=M q.length e:=(by simpa[e,io] using j q.length e y g);have m:M q.length e<=∑b:Fin q.length->T,M q.length b:=et (f:=λb:Fin q.length->T=>M q.length b) (λ_ _=>FO _ _) (eE e);exact (h.trans m).trans (et (f:=λk=>∑b:Fin k->T,M k b) (λ_ _=>ev λ_ _=>FO _ _) (el.mpr oo))
lemma Ym {R:O}(c:0<R){f:Q}(e:C8 f (gi 0 R))(b:∀l:LF,Z0 l f 0=0)(d a:ℕ): ∃M:O,0<=M/\∀q:LF,q.length<=d->∀y:X,‖y‖<=R/2->|Z0 q f y|<=M*‖y‖^a:=by have i:∀k:ℕ,∀g:Fin k->T,∃M:O,0<=M/\∀y:X,‖y‖<=R/2->|Z0 (List.ofFn g) f y|<=M*‖y‖^a:=(λk g=>VA c e b (List.ofFn g) a);choose M FO j using i;refine ⟨∑k∈em (d+1),∑g:Fin k->T,M k g,ev λ_ _=>ev λ_ _=>FO _ _,λq hq y p=>?_⟩;let h:Fin q.length->T:=(λr=>q.get r);have m:|Z0 q f y|<=M q.length h*‖y‖^a:=(by simpa[h,io] using j q.length h y p);have n:M q.length h<=∑k∈em (d+1),∑g:Fin k->T,M k g:=(et (f:=λg:Fin q.length->T=>M q.length g) (λ_ _=>FO _ _) (eE h)).trans (et (f:=λk=>∑g:Fin k->T,M k g) (λ_ _=>ev λ_ _=>FO _ _) (el.mpr oo));exact m.trans (c3 n (cE (d8 y) a))
lemma Ub {a:Set X}(d:iO a){f:T->Q}(b:∀i,C8 (f i) a){l:LF}{x:X}(e:x∈a)(c:∀i,Z0 l (f i) x=0): Z0 l (λy=>∑i:T,f i y) x=0:=by have g:(λy=>∑i:T,f i y)=λy=>(f 0 y+f 1 y)+f 2 y:=(funext λy=>eJ _);rw[g,VR d ((b 0).add (b 1)) (b 2) l x e,VR d (b 0) (b 1) l x e,c 0,c 1,c 2,e7,e7]
lemma Vy {b:Set X}(d:iO b){g:Q}(f:C8 g b)(c:O)(l:LF){x:X}(e:x∈b): Z0 l (λw=>c*g w) x=c*Z0 l g x:=by
 induction l generalizing x with
 | nil=>rfl
 | cons a l' ih=>have h:Z0 l' (λw=>c*g w) =ᶠ[nh x] λu=>c*Z0 l' g u:=(by filter_upwards[mN d e] with u i;exact ih i);rw[Zu,Z1 h,Zl c (dA ((Zq d f l').contDiffAt (mN d e))),Zu]
lemma Vo (c:Z2)(l:LF): Z0 l (λy=>c.f0 y-1) 0=0:=by
 cases l with
 | nil=>simp[Zm,c.fH]
 | cons i l' =>
  rw[SB gf c.ff gT (i::l') 0 (gd c.f9)];have d:∀q:LF,1<=q.length->∀w:X,Z0 q (λ_:X=>(1:O)) w=0:=by
   intro q;induction q with
   | nil=>intro h;simp at h
   | cons a q' ih =>
    intro _ w;cases q' with
    | nil=>rw[Zu,Zm,ZA]
    | cons b q''=>rw[Zu,Z1 (eT λu=>ih ss u),ZA]
  rw[d (i::l') ss 0,dV,<-io (i::l')];exact SK c (i::l').length ss _
lemma PO {n c:O}(q:0<n)(e:0<c){f:Q}(l:∀y∈gi (0:X) n,y≠0->C9 f y)(d:ℕ){C_small:O}(p:0<=C_small)(m:∀y:X,0<‖y‖->‖y‖<=c->|f y|<=C_small*‖y‖^(d+2)/\(∀i:T,|W i f y|<=C_small*‖y‖^(d+1))/\(∀i j:T,|W i (W j f) y|<=C_small*‖y‖^d)): ∃C:O,0<=C/\∀y:X,0<‖y‖->‖y‖<=n/4->|f y|<=C*‖y‖^(d+2)/\(∀i:T,|W i f y|<=C*‖y‖^(d+1))/\(∀i j:T,|W i (W j f) y|<=C*‖y‖^d):=by
 let z:Set X:=gh 0 (n/4) ∩ {y:X | c<=‖y‖};have A:iP z:=(gj 0 (n/4)).inter_right (isClosed_le gq gE);have s:∀g:Q,CO g z->∃M:O,0<=M/\∀y∈z,|g y|<=M:=(λg hg=>(by obtain ⟨M,hM⟩:=A.exists_bound_of_continuousOn hg.abs;refine ⟨max M 0,dm _ _,λy G=>?_⟩;have h1:=hM y G;rw[aG,cr]at h1;exact h1.trans (dl _ _)));have u:∀y∈z,C9 f y:=(λy G=>l y (by rw[gg,gk];have h:=Metric.mem_closedBall.mp G.1;rw[gk]at h;linarith) (nQ (dh e G.2)))
 obtain ⟨M0,hb,h4⟩:=s f λy G=>(cW (u y G).continuousAt)
 have K:∀i:T,∃M:O,0<=M/\∀y∈z,|W i f y|<=M:=(λi=>s (W i f) λy G=>(cW (Zo (u y G) i).continuousAt));choose M1 h0 h5 using K;have P:∀i j:T,∃M:O,0<=M/\∀y∈z,|W i (W j f) y|<=M:=(λi j=>s (W i (W j f)) λy G=>(cW (Zo (Zo (u y G) j) i).continuousAt));choose M2 F h6 using P;let r:O:=M0+(∑i:T,M1 i)+∑i:T,∑j:T,M2 i j;have he:0<=∑i:T,M1 i:=(ev λi _=>h0 i);have hf:0<=∑i:T,∑j:T,M2 i j:=(ev λi _=>ev λj _=>F i j);have R:0<=r:=(by dsimp[r];linarith);let x:O:=max C_small (r/c^(d+2)+r/c^(d+1)+r/c^d);refine ⟨x,p.trans (dl _ _),λy f7 h3=>?_⟩;by_cases Z:‖y‖<=c
 . have h:=m y f7 Z;have hC:C_small<=x:=dl _ _;exact ⟨h.1.trans (c3 hC (cE f7.le _)),λi=>(h.2.1 i).trans (c3 hC (cE f7.le _)),λi j=>(h.2.2 i j).trans (c3 hC (cE f7.le _))⟩
 . push Not at Z;have w:y∈z:=⟨by rw[ge,gk];exact h3,Z.le⟩;have h2:∀k:ℕ,r/c^k<=x->∀v:O,v<=r->v<=x*‖y‖^k:=(λk B v hv=>hv.trans (((dJ (cI e k)).mpr (c2 (cz e.le Z.le k) R)).trans_eq (dG _ _ _).symm |>.trans (c3 B (cE f7.le _))));have hh:0<=r/c^(d+2):= J;have hi:0<=r/c^(d+1):= J;have hj:0<=r/c^d:=J;have B:∀t:O,t<=r/c^(d+2)+r/c^(d+1)+r/c^d->t<=x:=(λt ht=>ht.trans (dm _ _));refine ⟨h2 (d+2) (B _ V) _ ((h4 y w).trans (by dsimp[r];linarith)),λi=>h2 (d+1) (B _ V) _ ((h5 i y w).trans (by dsimp[r];linarith[et (λj _=>h0 j) (eE i)])),λi j=>h2 d (B _ V) _ ((h6 i j y w).trans (by dsimp[r];linarith[et (λb _=>F i b) (eE j),et (λa _=>ev λb (_:b∈eF)=>F a b) (eE i)]))⟩
abbrev PS (a:Z2)(i:T)(y:X): O:=(1/2:O)*(a.f0 y)⁻¹*∑j:T,ZQ a.v y i j*W j a.f0 y
abbrev M6 (a:Z2)(y:X): O:=3*(1+YF (L a.v y))*a.f0 y-3-(∑i:T,W i (λz=>∑j:T,(ZQ a.v z i j-(if i=j then 1 else 0))*z j) y)-∑i:T,PS a i y*y i
lemma MH (a:Z2):
 let b:=gi (0:X) a.f8;let c:Q:=(λy=>a.fa y-(1/2:O)*o y)
 (∀i:T,C8 (PS a i) b) /\
 C8 (M6 a) b /\
 (∀l:LF,Z0 l (M6 a) 0=0) /\
 (∀y∈b,y≠0->C9 c y) /\
 (∀y∈b,y≠0->(∑i:T,W i (λz=>∑j:T,ZQ a.v z i j*W j c z) y)+(∑i:T,PS a i y*W i c y)=M6 a y):=by
 intro b c;have d:iO b:=gf;have e:(0:X)∈b:=gd a.f9;have f:b ⊆ gi (0:X) (ZK a.v):= gb a.fi;have fB:∀i j:T,C8 (λy=>ZQ a.v y i j) b:=(λi j=>(SJ a.v i j).mono f);have k:C8 (λy=>YF (L a.v y)) b:=(YP.comp_contDiffOn (ZJ a.v)).mono f;have w:C8 (λy=>ZG (L a.v y)) b:=(Ud.comp_contDiffOn (ZJ a.v)).mono f;have g:C8 (λy=>(a.f0 y)⁻¹) b:=(a.ff.inv λy B=>(a.Fi y B).ne');have F7:∀i:T,C8 (PS a i) b:=(λi=>(gT.mul g).mul (gM λj _=>(fB i j).mul (Zg d a.ff j)));have n:∀i:T,C8 (W i (λz=>∑j:T,(ZQ a.v z i j-(if i=j then 1 else 0))*z j)) b:=(λi=>Zg d (gM λj _=>((fB i j).sub gT).mul (ep j).contDiff.contDiffOn) i);have s:∀i:T,C8 (λy=>PS a i y*y i) b:=(λi=>(F7 i).mul (ep i).contDiff.contDiffOn);have fv:C8 (M6 a) b:=(((gT.mul (gT.add k)).mul a.ff).sub gT |>.sub (gM λi _=>n i)).sub (gM λi _=>s i);have x:∀(j:T) (l:LF),Z0 l (W j a.f0) 0=0:=(λj l=>(by have F:Z0 l (W j a.f0) 0=Z0 (l++[j]) a.f0 0:=(by rw[ZU];rfl);rw[F,<-io (l++[j])];exact SK a (l++[j]).length ss _));have G:∀l:LF,Z0 l (M6 a) 0=0:=by
  have h0:C8 (λy=>(Z6 a.v y)⁻¹^2) b:=(((gR.add (gR.mul (innerSL O a.v).contDiff)).add (gR.mul Z3)).contDiffOn.inv λy B=>(Yi a.v y (de (by have h:=mB' (f B);rwa[gk]at h))).ne').pow 2;have fT:∀i:T,C8 (λy=>Ya a.v y i) b:=(λi=>(ep i).contDiff.contDiffOn.comp (((gR.add (gR.mul (innerSL O a.v).contDiff)).smul gS).sub (Z3.smul gR)).contDiffOn (λ_ _=>mem_univ _));have m:∀(i j:T) (l:LF),Z0 l (λz=>(ZQ a.v z i j-(if i=j then 1 else 0))*z j) 0=0:=(λi j l=>(by have F:(λz=>(ZQ a.v z i j-(if i=j then 1 else 0))*z j)=λz=>ZG (L a.v z)*((Z6 a.v z)⁻¹^2*Ya a.v z i*Ya a.v z j*z j):=(by ext z;unfold ZQ;ring);rw[F];exact VH d w (((h0.mul (fT i)).mul (fT j)).mul (ep j).contDiff.contDiffOn) e (SQ a.v) l))
  have K:∀(i:T) (l:LF),Z0 l (λy=>PS a i y*y i) 0=0:=λi l=>by
   have h3:(λy=>PS a i y*y i)=λy=>∑j:T,W j a.f0 y*((1/2:O)*(a.f0 y)⁻¹*ZQ a.v y i j*y i):=(by ext y;dsimp[PS];rw[eG,eH];exact sC λj _=>by ring);rw[h3]
   exact Ub d (λj=>(Zg d a.ff j).mul (((gT.mul g).mul (fB i j)).mul (ep i).contDiff.contDiffOn)) e λj=>VH d (Zg d a.ff j) (((gT.mul g).mul (fB i j)).mul (ep i).contDiff.contDiffOn) e (x j) l
  intro l
  have R:M6 a=λy=>((3*(a.f0 y-1)+3*(YF (L a.v y)*a.f0 y))-∑i:T,W i (λz=>∑j:T,(ZQ a.v z i j-(if i=j then 1 else 0))*z j) y)-∑i:T,PS a i y*y i:=funext λy=>by dsimp[M6];ring
  rw[R];have h1:C8 (λy=>3*(a.f0 y-1)) b:=gT.mul (a.ff.sub gT);have h2:C8 (λy=>3*(YF (L a.v y)*a.f0 y)) b:=gT.mul (k.mul a.ff)
  rw[SB d ((h1.add h2).sub (gM λi _=>n i)) (gM λi _=>s i) l 0 e,SB d (h1.add h2) (gM λi _=>n i) l 0 e,VR d h1 h2 l 0 e,Vy d (a.ff.sub gT) 3 l e,Vo a l,Vy d (k.mul a.ff) 3 l e,VH d k a.ff e (YH a.v) l,Ub d n e (λi=>by
   rw[show Z0 l (W i _) 0=Z0 (l++[i]) _ 0 by rw[ZU];rfl]
   exact Ub d (λj=>((fB i j).sub gT).mul (ep j).contDiff.contDiffOn) e λj=>m i j _),
   Ub d s e λi=>K i l]
  ring
 have p:∀y∈b,y≠0->C9 c y:=(λy B A=>(by have F:a.fa=λu=>(1/2:O)*(a.fm u)^2:=funext a.fE;dsimp[c];rw[F];exact (gO.mul ((a.F5 y B A).pow 2)).sub (gO.mul Z3.contDiffAt)));have M:∀y∈b,y≠0->(∑i:T,W i (λz=>∑j:T,ZQ a.v z i j*W j c z) y)+(∑i:T,PS a i y*W i c y)=M6 a y:=(λy B A=>(by have Z:=gB (λt=>(1+YF (L a.v y))*t) (a.xy y B A);have fe:0<1+YF (L a.v y):= ZF _;rw[eb,<-ee,dx fe.ne',e9]at Z;have h4:∀z∈b,z≠0->∀j:T,W j a.fa z=z j+W j c z:=(λz hz he j=>(by have hb:W j (λu=>(1/2:O)*o u) z=z j:=(by rw[Zl _ (Zi z).differentiableAt,show W j o z=2*z j by rw[W,(Zi z).fderiv];simp[b5]];ring);rw[show a.fa=λu=>(1/2:O)*o u+c u from funext λu=>by dsimp[c];ring,ZZ ((Zi z).differentiableAt.const_mul _) (dA (p z hz he)),hb]));have r:∀i:T,W i (λz=>∑j:T,ZQ a.v z i j*W j a.fa z) y=1+W i (λz=>∑j:T,(ZQ a.v z i j-(if i=j then 1 else 0))*z j) y+W i (λz=>∑j:T,ZQ a.v z i j*W j c z) y:=(λi=>(by have hc:(λz=>∑j:T,ZQ a.v z i j*W j a.fa z) =ᶠ[nh y] λz=>(z i+∑j:T,(ZQ a.v z i j-(if i=j then 1 else 0))*z j)+∑j:T,ZQ a.v z i j*W j c z:=(by filter_upwards[mN (d.inter gW) ⟨B,A⟩] with z hz;simp_rw[h4 z hz.1 hz.2];simp only[eJ,Fin.reduceEq,↓reduceIte];fin_cases i <;> simp <;> ring);rw[Z1 hc];have h5:DA (λz:X=>z i) y:=(dP i);have h6:DA (λz=>∑j:T,(ZQ a.v z i j-(if i=j then 1 else 0))*z j) y:=(gL λj _=>((dA ((fB i j).contDiffAt (mN d B))).sub (gJ _)).mul (dP j));have hd:DA (λz=>∑j:T,ZQ a.v z i j*W j c z) y:=(gL λj _=>(dA ((fB i j).contDiffAt (mN d B))).mul (dA (Zo (p y B A) j)));have h7:W i (λz:X=>z i) y=1:=(by change fderiv O (ep i) y (es i)=1;rw[(ep i).fderiv];simp);rw[ZZ (h5.fun_add h6) hd,ZZ h5 h6,h7]));have q:(1+YF (L a.v y))*((1/2:O)*(a.f0 y)⁻¹*∑i:T,∑j:T,YE a.v y i j*W i a.f0 y*W j a.fa y)=(∑i:T,PS a i y*y i)+∑i:T,PS a i y*W i c y:=(by have P:∀i j:T,ZQ a.v y i j=ZQ a.v y j i:=(λi j=>(by unfold ZQ;by_cases h:i=j <;> simp[h,eq_comm];ring));unfold YE;simp only[bK,eL];simp_rw[h4 y B A];dsimp[PS];simp only[eJ];rw[P 0 1,P 0 2,P 1 2];field_simp[fe.ne'];ring);simp_rw[r]at Z;rw[q]at Z;simp only[eo,ey,eD,eI,eK,eO,ea]at Z;dsimp[M6];linarith));exact ⟨F7,fv,G,p,M⟩
lemma K4 (a:Z2)(b:ℕ):
 let c:Q:=λy=>a.fa y-(1/2:O)*o y
 ∃C:O,0<=C/\∀y:X,0<‖y‖->‖y‖<=a.f8/4->|c y|<=C*‖y‖^(b+2)/\(∀i:T,|W i c y|<=C*‖y‖^(b+1))/\(∀i j:T,|W i (W j c) y|<=C*‖y‖^b):=by
 intro c;let B0:=gi (0:X) a.f8;have t:iO B0:=gf;have R:B0 ⊆ gi (0:X) (ZK a.v):= gb a.fi;have fB:∀i j:T,C8 (λy=>ZQ a.v y i j) B0:=(λi j=>(SJ a.v i j).mono R);have hf:C8 (λy=>YF (L a.v y)) B0:=(YP.comp_contDiffOn (ZJ a.v)).mono R;obtain ⟨F7,fv,hn,he,hp⟩:=MH a
 choose MA hs qv using λi j:T=>YG a.f9 (fB i j) 6
 let K:O:=1+∑i:T,∑j:T,MA i j;have w1:1<=K:=by dsimp[K];linarith[ev λi (_:i∈eF)=>ev λj (_:j∈eF)=>hs i j]
 choose Mb q6 qw using λi:T=>YG a.f9 (F7 i) 6
 let B:O:=∑i:T,Mb i;have w2:0<=B:=(ev λi _=>q6 i);obtain ⟨CF,qo,qp⟩:=Ym a.f9 fv hn 5 b;obtain ⟨Cc,FZ,qq⟩:=VA a.f9 (a.ff.sub gT) (Vo a) [] (b+1);obtain ⟨Cp,qr,qs⟩:=VA a.f9 hf (YH a.v) [] (b+1);obtain ⟨hr,qt,q4⟩:=Qp w1 w2;let h0:O:=min (a.f8/8) (min (1/2) (1/(4*(16*(Cc+Cp)+1))));have h5:0<h0:=dk (by linarith[a.f9]) (dk Y J);have qy:h0<=a.f8/8:=dn _ _;have qc:h0<=1/2:=(dp _ _).trans (dn _ _);have h6:∀y:X,0<‖y‖->‖y‖<=2*h0->|c y|<=(10*(Cc+Cp)*2^(b+1))*‖y‖^(b+2):=by
  intro y f7 w8;have hy:2*‖y‖<a.f8:=(by linarith[a.f9]);have ha:0<a.fm y:=a.FK y (by rw[gg,gk];linarith) (nQ f7);let ε:O:=(Cc+Cp)*(2*‖y‖)^(b+1);have g2:ε<=1/16:=by
   have qz:h0<=1/(4*(16*(Cc+Cp)+1)):= (dp _ _).trans (dp _ _);have hb:2*‖y‖<=1/(16*(Cc+Cp)+1):=(by have qf:0<16*(Cc+Cp)+1:=J;have qg:4*(1/(4*(16*(Cc+Cp)+1)))=1/(16*(Cc+Cp)+1):=(by field_simp[qf.ne']);linarith);have q8:(2*‖y‖)^(b+1)<=2*‖y‖:=by simpa using cy J (hb.trans (div_le_one_of_le₀ V J)) (Nat.succ_pos b)
   calc
    (Cc+Cp)*(2*‖y‖)^(b+1)<=(Cc+Cp)*(1/(16*(Cc+Cp)+1)):= c2 (q8.trans hb) J
    _<=1/16:=by rw[dH,dB J Y];linarith
  have q5:=a.Fk y f7 hy ε (by dsimp[ε];exact J) g2 (λw hw=>by
   have P:=qq w V;rw[Zm]at P;exact (P.trans (c2 (cz (d8 w) hw (b+1)) FZ)).trans (by dsimp[ε];nlinarith[cE (J:0<=2*‖y‖) (b+1)]))
   (λw hw=>by
    have P:=qs w V;rw[Zm]at P;exact (P.trans (c2 (cz (d8 w) hw (b+1)) qr)).trans (by dsimp[ε];nlinarith[cE (J:0<=2*‖y‖) (b+1)]))
  have q0:a.fm y+‖y‖<=5/2*‖y‖:=(by have:=(aM q5).2;nlinarith);dsimp[c];rw[a.fE,o,(rr:(1/2:O)*(a.fm y)^2-(1/2:O)*‖y‖^2=(1/2:O)*(a.fm y-‖y‖)*(a.fm y+‖y‖)),cl,cl,ch ph,cg (show 0<=a.fm y+‖y‖ by linarith[ha,d8 y])];have P:=c8 q5 q0 (by linarith[ha,d8 y]) J;dsimp[ε]at P;rw[cR]at P;have hg:‖y‖^(b+1)*‖y‖^2<=‖y‖^(b+2):=(by rw[<-cP,(oo:b+1+2=(b+2)+1),cK];exact c4 (cE f7.le _) V);have h2:(1/2:O)*|a.fm y-‖y‖| * (a.fm y+‖y‖)<=5*(Cc+Cp)*2^(b+1)*(‖y‖^(b+1)*‖y‖^2):= V;have:=c2 hg (J:0<=5*(Cc+Cp)*2^(b+1));nlinarith[cE f7.le (b+2),(J:(0:O)<=(Cc+Cp)*2^(b+1))]
 let C_small:O:=64*hr*max (10*(Cc+Cp)*2^(2*b+3)) (CF*2^b);refine PO a.f9 h5 he b (C_small:=C_small) (by dsimp[C_small];exact J) λd r qe=>?_
 set m:=‖d‖/8;have e:0 < m:=dN r Y;have A:m<=1:=(by dsimp[m];linarith);let hh:Q:=(λz=>c (d+m•z));let q1:X->M3:=(λz=>ZQ a.v (d+m•z));let q9:T->Q:=(λi z=>m*PS a i (d+m•z));let qa:Q:=(λz=>m^2*M6 a (d+m•z));have k:∀z∈Y2 (3/2),(1/2:O)*‖d‖<=‖d+m•z‖/\‖d+m•z‖<=2*‖d‖/\d+m•z∈B0/\d+m•z≠0:=(λz F=>(by have qh:‖z‖<=3:=(by have we:‖z‖^2<=3^2:=(by rw[<-o,Zy];have:=i9.mp (F 0);have:=i9.mp (F 1);have:=i9.mp (F 2);nlinarith);nlinarith[d8 z]);have wb:‖m•z‖<=(3/8:O)*‖d‖:=(by rw[da,aG,ch e];dsimp[m];nlinarith);have qi:(1/2:O)*‖d‖<=‖d+m•z‖:=(by have:=norm_sub_le (d+m•z) (m•z);rw[gC]at this;linarith);have w3:‖d+m•z‖<=2*‖d‖:=(norm_add_le _ _).trans V;exact ⟨qi,w3,by rw[gg,gk];linarith[a.f9],λh=>by rw[h,db]at qi;linarith⟩));have p:C7 (λz:X=>d+m•z):= gR.add ((m•bg O X).contDiff);have s:iO (B0 ∩ {x:X | x≠0}):= t.inter gW;have G:C8 c (B0 ∩ {x:X | x≠0}):= (λx hx=>(he x hx.1 hx.2).contDiffWithinAt);have fA:C8 hh (Y2 (3/2)):= (G.comp p.contDiffOn λz F=>⟨(k z F).2.2.1,(k z F).2.2.2⟩);have hi:∀i j:T,C8 (λz=>q1 z i j) (Y2 (3/2)):= (λi j=>(fB i j).comp p.contDiffOn λz F=>(k z F).2.2.1);have hj:∀i:T,C8 (q9 i) (Y2 (3/2)):= (λi=>gT.mul ((F7 i).comp p.contDiffOn λz F=>(k z F).2.2.1));have hk:C8 qa (Y2 (3/2)):= gT.mul (fv.comp p.contDiffOn λz F=>(k z F).2.2.1);let M:O:=max (10*(Cc+Cp)*2^(2*b+3)) (CF*2^b)*‖d‖^(b+2);have FO:0<=M:=by dsimp[M];exact J
 have qb:=q4 FO hi hj hk fA (λz F ξ=>M7 a.v (d+m•z) ((de (by have h:=mB' (k z F).2.2.1;rwa[gk]at h)).trans a.fi) ξ) (λi j q hq z F=>by
  rw[YM t (fB i j) d m q z (k z F).2.2.1,cl,ch (cI e _)];have P:|Z0 q (λw=>ZQ a.v w i j) (d+m•z)|<=MA i j:=qv i j q hq _ (by linarith[(k z F).2.1]);have h2:MA i j<=K:=(by dsimp[K];have:=et (f:=λj'=>MA i j') (λ_ _=>hs i _) (eE j);have:=et (f:=λi'=>∑j':T,MA i' j') (λ_ _=>ev λ_ _=>hs _ _) (eE i);linarith);have:=c8 (cC (n:=q.length) e.le A) (P.trans h2) aN dY;linarith)
  (λi q hq z F=>by
   have w4:C8 (λu=>PS a i (d+m•u)) (Y2 (3/2)):= ((F7 i).comp p.contDiffOn λu hu=>(k u hu).2.2.1);dsimp[q9];rw[Vy (Uy (3/2)) w4 m q F,YM t (F7 i) d m q z (k z F).2.2.1,cl,cl,ch e,ch (cI e _)];have P:|Z0 q (PS a i) (d+m•z)|<=Mb i:=qw i q hq _ (by linarith[(k z F).2.1]);have h2:Mb i<=B:=et (f:=Mb) (λ_ _=>q6 _) (eE i);have:=c8 (c7 A (cE e.le _) (cC (n:=q.length) e.le A)) (P.trans h2) aN dY;linarith)
  (λz F=>by
   have hm:=k z (YJ Y F);have P:=h6 (d+m•z) (nP hm.2.2.2) (hm.2.1.trans V);have h2:|hh z|<=(10*(Cc+Cp)*2^(2*b+3))*‖d‖^(b+2):= (P.trans (c2 (cz (d8 _) hm.2.1 _) J)).trans_eq (by rw[cR,(oo:2*b+3=(b+1)+(b+2)),cP];ring);exact h2.trans (c3 (dl _ _) (cE r.le _)))
  (λq hq z F=>by
   have qj:z∈Y2 (3/2):= YJ Y F;have hm:=k z qj;have w5:C8 (λu=>M6 a (d+m•u)) (Y2 (3/2)):= (fv.comp p.contDiffOn λu hu=>(k u hu).2.2.1);dsimp[qa];rw[Vy (Uy (3/2)) w5 (m^2) q qj,YM t fv d m q z hm.2.2.1,cl,cl,ch (cw e),ch (cI e _)];have P:=qp q hq (d+m•z) (by linarith[hm.2.1,a.f9]);have h2:m^2*(m^q.length*|Z0 q (M6 a) (d+m•z)|)<=(CF*2^b)*‖d‖^(b+2):= (c8 (by dsimp[m];nlinarith:m^2<=‖d‖^2) (c8 (cC (n:=q.length) e.le A) (P.trans (c2 (cz (d8 _) hm.2.1 b) qo)) aN dY) J sN).trans_eq (by rw[e9,cR,cP];ring);exact h2.trans (c3 (dm _ _) (cE r.le _)))
  (λz F=>by
   have hm:=k z F;have qk:∀w∈Y2 (3/2),∀j:T,W j hh w=m*W j c (d+m•w):= (λw hw j=>(by simpa[Zu,Zm] using YM s G d m [j] w ⟨(k w hw).2.2.1,(k w hw).2.2.2⟩))
   have ql:∀i:T,W i (λw=>∑j:T,q1 w i j*W j hh w) z=m^2*W i (λx=>∑j:T,ZQ a.v x i j*W j c x) (d+m•z):= λi=>by
    have w6:(λw=>∑j:T,q1 w i j*W j hh w) =ᶠ[nh z] λw=>m*(λx=>∑j:T,ZQ a.v x i j*W j c x) (d+m•w):=by
     filter_upwards[mN (Uy (3/2)) F] with w hw
     rw[eG];exact sC λj _=>by dsimp[q1];rw[qk w hw j];ring
    have hd:C8 (λx=>∑j:T,ZQ a.v x i j*W j c x) (B0 ∩ {x:X | x≠0}):= (gM λj _=>((fB i j).mono Set.inter_subset_left).mul (Zg s G j));have q3:DA (λw=>(λx=>∑j:T,ZQ a.v x i j*W j c x) (d+m•w)) z:=DifferentiableAt.comp (g:=λx=>∑j:T,ZQ a.v x i j*W j c x) z (dA (hd.contDiffAt (mN s ⟨hm.2.2.1,hm.2.2.2⟩))) ((dF p) z);rw[Z1 w6,Zl m q3];have P:=YM s hd d m [i] z ⟨hm.2.2.1,hm.2.2.2⟩;simp only[Zu,Zm,iq,cN]at P;rw[P];ring
   simp_rw[ql,qk z F];dsimp[q9,qa];rw[<-hp _ hm.2.2.1 hm.2.2.2];simp only[eJ];ring)
 have h7:d∈B0 ∩ {x:X | x≠0}:=⟨by rw[gg,gk];linarith[a.f9],nQ r⟩;have Z:∀l:LF,l.length<=2->|Z0 l c d|<=C_small*‖d‖^(b+2-l.length):= (λl hl=>(by have P:=qb l hl;have qm:=YM s G d m l 0 (by simpa using h7);simp only[smul_zero,e7]at qm;rw[qm,cl,ch (cI e _)]at P;have qn:(8:O)^l.length<=64:=(cB Y hl).trans_eq Y;have h2:‖d‖^l.length*|Z0 l c d|<=64*(hr*M):=(by have qg:‖d‖^l.length*|Z0 l c d|=(8:O)^l.length*(m^l.length*|Z0 l c d|):=(by dsimp[m];rw[cT];field_simp);rw[qg];exact c8 qn P J Y);refine c6 (h2.trans_eq ?_) (cI r l.length);dsimp[C_small,M];rw[show ‖d‖^(b+2)=‖d‖^l.length*‖d‖^(b+2-l.length) by rw[<-cP,(oo:l.length+(b+2-l.length)=b+2)]];ring));exact ⟨by have h:=Z [] ss;simpa only[Zm,im,Nat.sub_zero] using h,λi=>by have h:=Z [i] ss;simpa only[Zu,Zm,iq,(oo:b+2-1=b+1)] using h,λi j=>by have h:=Z [i,j] ss;simpa only[Zu,Zm,il,im,(oo:b+2-2=b)] using h⟩
lemma Qv (i:T){y:X}(a:o y≠0): W i (λw=>(o w)⁻¹) y=-2*y i/(o y)^2:=by have b:=Yq (Zi y) a;unfold W;rw[b.fderiv];simp only[b9,eL,bh,b5,e9,conj_trivial];field_simp[a]
lemma MJ (d:Z2)(c:ℕ):
 let u:Q:=λy=>(d.fa y-(1/2:O)*o y)/o y
 ∃C:O,0<=C/\∀y:X,0<‖y‖->‖y‖<=d.f8/4->|u y|<=C*‖y‖^c/\(∀i:T,|W i u y|<=C*‖y‖^c)/\(∀i j:T,|W i (W j u) y|<=C*‖y‖^c):=by
 intro u;let h:Q:=(λy=>d.fa y-(1/2:O)*o y);obtain ⟨g,p,R⟩:=K4 d (c+4);set x:=16*g*(1+(d.f8/4)^2+(d.f8/4)^4);refine ⟨x,J,λy f7 q=>?_⟩;have e:0<o y:=(by rw[o];exact cw f7);have F1:y≠0:=nQ f7;have fk:y∈gi (0:X) d.f8:=(by rw[gg,gk];linarith[d.f9]);have m:∀z∈gi (0:X) d.f8,z≠0->C9 h z:=(λz F v=>(by dsimp[h];rw[show d.fa=λw=>(1/2:O)*(d.fm w)^2 from funext d.fE];exact (gO.mul ((d.F5 z F v).pow 2)).sub (gO.mul Z3.contDiffAt)));have G:∀z∈gi (0:X) d.f8,z≠0->∀j:T,W j u z=W j h z/o z-2*z j*h z/(o z)^2:=(λz F v j=>(by have A:0<o z:=(by rw[o];exact cw (nP v));rw[show u=λw=>h w*(o w)⁻¹ from funext λw=>by dsimp[u,h];rw[dE],Z8 (dA (m z F v)) (Yq (Zi z) A.ne').differentiableAt,Qv j A.ne'];field_simp[A.ne'];ring));have K:∀i j:T,W i (W j u) y=W i (W j h) y/o y-2*(y i*W j h y+y j*W i h y+(if i=j then (1:O) else 0)*h y)/(o y)^2+8*y i*y j*h y/(o y)^3:=(λi j=>(by have h5:W j u =ᶠ[nh y] λz=>W j h z*(o z)⁻¹-2*(z j*h z*((o z)⁻¹)^2):=(by filter_upwards[mN (gf.inter gW) ⟨fk,F1⟩] with z F;rw[G z F.1 F.2 j];ring);have r:DA h y:=(dA (m y fk F1));have s:DA (W j h) y:=(dA (Zo (m y fk F1) j));have f:DA (λw=>(o w)⁻¹) y:=(Yq (Zi y) e.ne').differentiableAt;have n:DA (λw:X=>w j) y:=(dP j);rw[Z1 h5,YS (s.fun_mul f) (((n.fun_mul r).fun_mul (f.fun_pow 2)).const_mul 2),Z8 s f,Zl 2 ((n.fun_mul r).fun_mul (f.fun_pow 2)),Z8 (n.fun_mul r) (f.fun_pow 2),Z8 n r,RZ f i,Qv i e.ne',Pu i j y];field_simp[e.ne'];ring));have l:=R y f7 q;have F3:∀k:T,|y k|<=‖y‖:=(λk=>aG _ ▸ gm y k);have t:‖y‖^4<=(d.f8/4)^4:=cz f7.le q 4;have B:‖y‖^2<=(d.f8/4)^2:=cz f7.le q 2;have Z:0<=(d.f8/4)^2:=J;have h0:0<=(d.f8/4)^4:=J;refine ⟨?_,λi=>?_,λi j=>?_⟩
 . dsimp[u,h];rw[co,ch e,dI e,o];have h1:|d.fa y-1/2*‖y‖^2|<=g*‖y‖^4*‖y‖^c*‖y‖^2:=l.1.trans_eq (by rw[(oo:c+4+2=4+c+2),cP,cP];ring);have FM:g*‖y‖^4<=x:=(by dsimp[x];nlinarith[c2 t p]);exact h1.trans (c3 (c3 FM (cE f7.le c)) (cv ‖y‖))
 . rw[G y fk F1 i];have h1:|W i h y/o y|<=g*‖y‖^3*‖y‖^c:=(by rw[co,ch e,dI e,o];exact (l.2.1 i).trans_eq (by rw[(oo:c+4+1=3+c+2),cP,cP];ring));have h2:|2*y i*h y/(o y)^2|<=2*g*‖y‖^3*‖y‖^c:=by rw[co,ch (cw e),dI (cw e),cl,cl,ch p2,o];exact (c8 (c2 (F3 i) Y) l.1 aN J).trans_eq (by rw[(oo:c+4+2=2+c+4),cP,cP];ring)
   have h6:‖y‖^3<=1+(d.f8/4)^4:=(by nlinarith[cv (‖y‖^2-‖y‖),cv (‖y‖-1),f7,t]);refine (ck _ _).trans ?_
   have :3*g*‖y‖^3<=x:=(by dsimp[x];nlinarith[c2 h6 p]);nlinarith[cE f7.le c]
 . rw[K i j];have h1:|W i (W j h) y/o y|<=g*‖y‖^2*‖y‖^c:=(by rw[co,ch e,dI e,o];exact (l.2.2 i j).trans_eq (by rw[(oo:c+4=2+c+2),cP,cP];ring));have h2:|2*(y i*W j h y+y j*W i h y+(if i=j then (1:O) else 0)*h y)/(o y)^2|<=6*g*‖y‖^2*‖y‖^c:=by
    rw[co,ch (cw e),dI (cw e),cl,ch p2,o];have M:∀a b:T,|y a*W b h y|<=g*‖y‖^(c+6):= (λa b=>(by rw[cl];exact (c8 (F3 a) (l.2.1 b) aN f7.le).trans_eq (by rw[(oo:c+6=(c+4+1)+1),cK];ring)));have hc:|(if i=j then (1:O) else 0)*h y|<=g*‖y‖^(c+6):=by
     split_ifs
     . rw[e9,(oo:c+6=c+4+2)];exact l.1
     . rw[e6,cq];exact J
    have P:=aT (cc (aT (cc (M i j) (M j i))) hc);have ha:6*g*‖y‖^(c+6)=6*g*‖y‖^2*‖y‖^c*(‖y‖^2)^2:=(by rw[(oo:c+6=2+c+4),cP,cP];ring);linarith
   have h3:|8*y i*y j*h y/(o y)^3|<=8*g*‖y‖^2*‖y‖^c:=(by rw[co,ch (cI e 3),dI (cI e 3),cl,cl,cl,ch (Y:(0:O)<8),o];exact (c8 (c8 (c2 (F3 i) Y) (F3 j) aN J) l.1 aN J).trans_eq (by rw[(oo:c+4+2=c+6),cP];ring));have P:=aT (cc ((ck _ _).trans (cc h1 h2)) h3);have he:15*g*‖y‖^2<=x:=(by dsimp[x];nlinarith[c2 B p]);nlinarith[cE f7.le c]
def V5 (v y:X): X:=((⟪v,y⟫+2*⟪v,y⟫^2-o v*o y)/Z6 v y)•y-(((1+⟪v,y⟫)*o y)/Z6 v y)•v
def Vm (v y:X): O:=(o v*o y-⟪v,y⟫^2)/Z6 v y
lemma K5 (v y:X)(a:Z6 v y≠0): V5 v y=((1+⟪v,y⟫)/Z6 v y)•Ya v y-y:=by ext i;unfold V5 Ya;simp only[gp,gn,eL];field_simp[a];unfold Z6;ring
lemma ME (v y:X)(a:Z6 v y≠0): ∑i:T,y i*V5 v y i=-o y*Vm v y:=by unfold V5 Vm;have c:⟪v,y⟫=v 0*y 0+v 1*y 1+v 2*y 2:=(by simp only[b4,dotProduct,ic,eJ];ring);have b:o y=(y 0)^2+(y 1)^2+(y 2)^2:=Zy y;simp only[eJ,gp,gn,eL];field_simp[a];rw[c,b];ring
lemma Ma (v y:X): ∑i:T,Ya v y i*y i=o y*(1+⟪v,y⟫):=by unfold Ya;have b:⟪v,y⟫=v 0*y 0+v 1*y 1+v 2*y 2:=(by simp only[b4,dotProduct,ic,eJ];ring);have a:o y=(y 0)^2+(y 1)^2+(y 2)^2:=Zy y;simp only[eJ,gp,gn,eL];rw[b,a];ring
structure Zt where
 v:X
 f8:O
 f9:0<f8
 fi:f8<=ZK v
 u:Q
 fT:∀y∈gi (0:X) f8,y≠0->C9 u y
 xm:∀evN:ℕ,∃C:O,0<=C/\∀y:X,0<‖y‖->‖y‖<=f8/4->|u y|<=C*‖y‖^evN/\(∀i:T,|W i u y|<=C*‖y‖^evN)/\(∀i j:T,|W i (W j u) y|<=C*‖y‖^evN)
 fb:O
 fd:0<fb
 F8:∀y:X,0<‖y‖->‖y‖<=f8/4->|Yx u y+(1+YF (L v y))⁻¹*E (λz=>YF (L v z)) y|<=fb*o y*(|u y|+‖y‖*∑i:T,|W i u y|+o y*∑i:T,∑j:T,|W i (W j u) y|)+fb*(‖y‖*|YF (L v y)|+o y*∑i:T,|W i (λz=>YF (L v z)) y|)
def ZW (a:Z2)(y:X): O:=(a.fa y-(1/2:O)*o y)/o y
def Rk (a:Z2)(y:X): O :=
 let u:=ZW a;let p:=(λz=>YF (L a.v z))
 (-(p y/(1+p y))*(1+2*u y)*Vm a.v y)+2*(p y/(1+p y))*(∑j:T,V5 a.v y j*W j u y)+((1+2*u y)*(1+p y))⁻¹*(o y*(∑j:T,(W j u y)^2)+(p y/Z6 a.v y)*(∑j:T,Ya a.v y j*W j u y)^2)
lemma Qk (a:Z2){y:X}(c:y∈gi 0 a.f8)(b:y≠0): C9 (ZW a) y:=by have d:o y≠0:=(cw (nP b)).ne';have f:C9 a.fa y:=(by have e:a.fa=λz=>(1/2:O)*(a.fm z)^2:=funext a.fE;rw[e];exact gO.mul ((a.F5 y c b).pow 2));exact (f.sub (gO.mul Z3.contDiffAt)).div Z3.contDiffAt d
lemma Rp (a:Z2){y:X}(c:y∈gi 0 a.f8)(b:y≠0)(j:T): W j a.fa y=(1+2*ZW a y)*y j+o y*W j (ZW a) y:=by have f:a.fa =ᶠ[nh y] λz=>o z*(1/2+ZW a z):=(by filter_upwards[mN gW b] with z i;have g:o z≠0:=(cw (nP i)).ne';dsimp[ZW];field_simp[g];ring);rw[Z1 f];have d:DA (ZW a) y:=(dA (Qk a c b));have e:DA (λz=>(1/2:O)+ZW a z) y:=(gJ _).add d;rw[Z8 (Zi y).differentiableAt e,ZZ (gJ _) d,ZA,e8];have h:W j o y=2*y j:=(by rw[W,(Zi y).fderiv];simp[b5]);rw[h];ring
lemma RG (a:Z2){y:X}(c:y∈gi 0 a.f8)(b:y≠0)(i:T): ∑j:T,ZQ a.v y i j*W j a.fa y=(1+2*ZW a y)*((1+YF (L a.v y))*y i+YF (L a.v y)*V5 a.v y i)+o y*W i (ZW a) y+(YF (L a.v y)/Z6 a.v y)*(∑j:T,Ya a.v y j*W j (ZW a) y)*Ya a.v y i:=by
 have e:‖y‖<=ZK a.v:=(de (by have h:=mB' c;rwa[gk]at h)).trans a.fi;have k:Z6 a.v y≠0:=(Yi a.v y e).ne';have f:o y≠0:=(cw (nP b)).ne';have l:L a.v y≠0:=mt (VS a.v y e).mp b;have g:ZG (L a.v y)*(Z6 a.v y)⁻¹^2=YF (L a.v y)/(o y*Z6 a.v y):=(by simp only[ZG,l,↓reduceIte,Sa a.v y k];field_simp[k,f]);have m:V5 a.v y i=((1+⟪a.v,y⟫)/Z6 a.v y)*Ya a.v y i-y i:=(by simpa[gp,gn,eL] using gB (λx:X=>x i) (K5 a.v y k));have d:=Ma a.v y;simp_rw[Rp a c b];unfold ZQ;simp_rw[g,m];simp only[eJ]at d ⊢;fin_cases i
 . simp only[iH,iI,Fin.reduceFinMk,Fin.reduceEq,↓reduceIte];field_simp[k,f];linear_combination (1+2*ZW a y)*YF (L a.v y)*(Ya a.v y 0)*d
 . simp only[iH,iI,Fin.reduceFinMk,Fin.reduceEq,↓reduceIte];field_simp[k,f];linear_combination (1+2*ZW a y)*YF (L a.v y)*(Ya a.v y 1)*d
 . simp only[iH,iI,Fin.reduceFinMk,Fin.reduceEq,↓reduceIte];field_simp[k,f];linear_combination (1+2*ZW a y)*YF (L a.v y)*(Ya a.v y 2)*d
lemma Ru (a:Z2){y:X}(d:y∈gi 0 a.f8)(c:y≠0)(b:1+2*ZW a y≠0): a.f0 y=1+2*ZW a y+2*E (ZW a) y+Rk a y:=by have g:‖y‖<=ZK a.v:=(de (by have h:=mB' d;rwa[gk]at h)).trans a.fi;have A:Z6 a.v y≠0:=(Yi a.v y g).ne';have r:o y≠0:=(cw (nP c)).ne';have n:1+YF (L a.v y)≠0:=(ZF _).ne';have e:=a.xU y d c;have s:∑i:T,∑j:T,YE a.v y i j*W i a.fa y*W j a.fa y=(1+YF (L a.v y))⁻¹*∑i:T,W i a.fa y*(∑j:T,ZQ a.v y i j*W j a.fa y):=(by unfold YE;simp only[bK,eL,eJ];ring);rw[s]at e;simp_rw[RG a d c,Rp a d c]at e;have q:2*a.fa y=o y*(1+2*ZW a y):=(by dsimp[ZW];field_simp[r];ring);rw[q]at e;have B:=ME a.v y A;have F:=Ma a.v y;have t:=Zy y;have k:∀j:T,((1+⟪a.v,y⟫)/Z6 a.v y)*Ya a.v y j=y j+V5 a.v y j:=(λj=>(by have G:=gB (λx:X=>x j) (K5 a.v y A);simp only[gp,gn,eL]at G;linarith));have l:(1+⟪a.v,y⟫)/Z6 a.v y*(∑j:T,Ya a.v y j*W j (ZW a) y)=E (ZW a) y+∑j:T,V5 a.v y j*W j (ZW a) y:=(by unfold E;rw[eG,<-eo];apply sC;intro j _;rw[<-ee,k j];ring);have m:∑i:T,y i*((YF (L a.v y)/Z6 a.v y)*(∑j:T,Ya a.v y j*W j (ZW a) y)*Ya a.v y i)=o y*YF (L a.v y)*(E (ZW a) y+∑j:T,V5 a.v y j*W j (ZW a) y):=(by have G:∑i:T,y i*((YF (L a.v y)/Z6 a.v y)*(∑j:T,Ya a.v y j*W j (ZW a) y)*Ya a.v y i)=(YF (L a.v y)/Z6 a.v y)*(∑j:T,Ya a.v y j*W j (ZW a) y)*(∑i:T,Ya a.v y i*y i):=(by simp only[eJ];ring);rw[G,F];have R:YF (L a.v y)/Z6 a.v y*(∑j:T,Ya a.v y j*W j (ZW a) y)*(o y*(1+⟪a.v,y⟫))=o y*YF (L a.v y)*((1+⟪a.v,y⟫)/Z6 a.v y*∑j:T,Ya a.v y j*W j (ZW a) y):= rr;rw[R,l]);have w:∑i:T,((1+2*ZW a y)*y i+o y*W i (ZW a) y)*((1+2*ZW a y)*((1+YF (L a.v y))*y i+YF (L a.v y)*V5 a.v y i)+o y*W i (ZW a) y+(YF (L a.v y)/Z6 a.v y)*(∑j:T,Ya a.v y j*W j (ZW a) y)*Ya a.v y i)=o y*(1+2*ZW a y)*(1+YF (L a.v y))*(1+2*ZW a y+2*E (ZW a) y+Rk a y):=(by set u:=ZW a y;set p:=YF (L a.v y);set r2:=o y;set K:=E (ZW a) y;set M:=∑j:T,V5 a.v y j*W j (ZW a) y;set z:=∑j:T,Ya a.v y j*W j (ZW a) y;set P:=∑j:T,(W j (ZW a) y)^2;have Z:∑i:T,((1+2*u)*y i+r2*W i (ZW a) y)*((1+2*u)*((1+p)*y i+p*V5 a.v y i)+r2*W i (ZW a) y+(p/Z6 a.v y)*z*Ya a.v y i)=(1+2*u)^2*((1+p)*((y 0)^2+(y 1)^2+(y 2)^2)+p*(∑i:T,y i*V5 a.v y i))+(1+2*u)*r2*((2+p)*K+p*M)+(1+2*u)*(∑i:T,y i*((p/Z6 a.v y)*z*Ya a.v y i))+r2*(r2*P+(p/Z6 a.v y)*z^2):=(by dsimp[K,M,z,P];unfold E;simp only[eJ];ring);rw[Z,<-t,B,m];dsimp only [Rk,u,p,r2,K,M,z,P]at n b ⊢;field_simp[n,b,A];ring);rw[w]at e;have f:o y*(1+2*ZW a y)*a.f0 y=o y*(1+2*ZW a y)*(1+2*ZW a y+2*E (ZW a) y+Rk a y):=(by rw[<-e];field_simp[n]);exact iw (e4 r b) f
lemma Nv (v:X): ∃C:O,1<=C/\∀y:X,‖y‖<=ZK v/2->(∀j:T,|V5 v y j|<=C*‖y‖^2 /\ |Ya v y j|<=C*‖y‖) /\ |Vm v y|<=C*‖y‖^2/\(∀i j:T,|W i (λz=>V5 v z j) y|<=C*‖y‖ /\ |W i (λz=>Ya v z j) y|<=C)/\(∀i:T,|W i (Vm v) y|<=C*‖y‖ /\ |W i (λz=>(Z6 v z)⁻¹) y|<=C):=by
 let B:=gi (0:X) (ZK v);have hB:iO B:=gf;have he:C7 (Z6 v):= (gR.add (gR.mul (innerSL O v).contDiff)).add (gR.mul Z3);have d:C8 (λz=>(Z6 v z)⁻¹) B :=
  he.contDiffOn.inv λz hz=>(Yi v z (de (by have h:=mB' hz;rwa[gk]at h))).ne'
 have R:∀j:T,C8 (λz=>V5 v z j) B:=(λj=>(by have hu:(λz=>V5 v z j)=λz=>(⟪v,z⟫+2*⟪v,z⟫^2-o v*o z)*(Z6 v z)⁻¹*z j-((1+⟪v,z⟫)*o z)*(Z6 v z)⁻¹*v j:=(funext λz=>(by unfold V5;simp only[gp,gn,eL,dE]));rw[hu];have hs:C8 (λz:X=>⟪v,z⟫) B:=(innerSL O v).contDiff.contDiffOn;exact ((((hs.add (gT.mul (hs.pow 2))).sub (gT.mul Z3.contDiffOn)).mul d).mul (ep j).contDiff.contDiffOn).sub ((((gT.add hs).mul Z3.contDiffOn).mul d).mul gT)));have x:C8 (Vm v) B:=((((gT (c:=o v)).mul Z3.contDiffOn).sub ((innerSL O v).contDiff.contDiffOn.pow 2)).mul d |>.congr λz _=>(by unfold Vm;simp only[dE,bh]));have A:∀j:T,C8 (λz=>Ya v z j) B:=(λj=>(ep j).contDiff.contDiffOn.comp (((gR.add (gR.mul (innerSL O v).contDiff)).smul gS).sub (Z3.smul gR)).contDiffOn (λ_ _=>mem_univ _));have hv:(0:X)∈B:=gd (VP v);have q:DA (λz:X=>⟪v,z⟫) 0:=(innerSL O v).differentiableAt;have Z:DA (λz=>(Z6 v z)⁻¹) 0:=(dA (d.contDiffAt (mN hB hv)));have m:DA o 0:=(Zi 0).differentiableAt;have hw:∀j:T,V5 v 0 j=0:=(λj=>by simp[V5,o])
 have hb:∀i j:T,W i (λz=>V5 v z j) 0=0:=λi j=>by
  rw[show (λz=>V5 v z j)=λz=>((⟪v,z⟫+2*⟪v,z⟫^2-o v*o z)*(Z6 v z)⁻¹)*z j-o z*((1+⟪v,z⟫)*(Z6 v z)⁻¹*v j) from funext λz=>by
   unfold V5;simp only[gp,gn,eL,dE];ring]
  have hc:=((q.fun_add ((q.fun_pow 2).const_mul 2)).fun_sub (m.const_mul (o v))).fun_mul Z;have hd:=(((gJ (1:O)).fun_add q).fun_mul Z).mul_const (v j);have s:DA (λz:X=>z j) 0:=(dP j);rw[YS (hc.fun_mul s) (m.fun_mul hd),Z8 hc s,Z8 m hd,Sh];simp[o]
 have hj:Vm v 0=0:=(by simp[Vm,o]);have h2:∀i:T,W i (Vm v) 0=0:=(λi=>(by rw[show Vm v=λz=>(o v*o z-⟪v,z⟫^2)*(Z6 v z)⁻¹ from funext λz=>by unfold Vm;rw[dE],Z8 ((m.const_mul (o v)).fun_sub (q.fun_pow 2)) Z,YS (m.const_mul (o v)) (q.fun_pow 2),Zl _ m,Sh,RZ q i];simp[o]));have r:∀g:Q,C8 g B->g 0=0->∃M:O,0<=M/\∀y:X,‖y‖<=ZK v/2->|g y|<=M*‖y‖:=(λg hg h0=>(by obtain ⟨M,FO,h4⟩:=VB (VP v) hg 1 hJ (λ_ _ _=>by omega);exact ⟨M,FO,λy P=>by simpa[h0] using h4 y P⟩))
 have F:∀g:Q,C8 g B->g 0=0->(∀i:T,W i g 0=0)->∃M:O,0<=M/\∀y:X,‖y‖<=ZK v/2->|g y|<=M*‖y‖^2:=λg hg h0 h1=>by
  obtain ⟨M,FO,h4⟩:=VB (VP v) hg 2 Y (λk qb xP α=>by
   have hk:k=1:=oo;subst hk;rw[(ss:List.ofFn α=[α 0]),Zu,Zm];exact h1 (α 0))
  exact ⟨M,FO,λy P=>by simpa[h0] using h4 y P⟩
 choose MW t hm using λj:T=>F _ (R j) (hw j) (λi=>hb i j)
 choose h5 n hh using λi j:T=>r _ (Zg hB (R j) i) (hb i j)
 obtain ⟨hx,g2,hf⟩:=F _ x hj h2
 choose K e h6 using λi:T=>r _ (Zg hB x i) (h2 i)
 choose h7 p hi using λj:T=>r _ (A j) (by simp[Ya,o])
 have h3:∀i j:T,∃M:O,0<=M/\∀y:X,‖y‖<=ZK v/2->|W i (λz=>Ya v z j) y|<=M:=(λi j=>(by obtain ⟨M,FO,h4⟩:=YG (VP v) (A j) 1;exact ⟨M,FO,λy P=>by simpa[Zu,Zm] using h4 [i] ss y P⟩));choose u l ha using h3;obtain ⟨MD,q5,hl⟩:=YG (VP v) d 1;let C:O:=1+hx+MD+(∑j:T,(MW j+h7 j+K j))+(∑i:T,∑j:T,(h5 i j+u i j));have hp:0<=∑a:T,(MW a+h7 a+K a):=
  ev λa _=>by linarith[t a,p a,e a]
 have hq:0<=∑a:T,∑b:T,(h5 a b+u a b):=
  ev λa _=>ev λb _=>by linarith[n a b,l a b]
 have w:∀j:T,MW j<=C/\h7 j<=C/\K j<=C:=λj=>by
  have hs:=et (f:=λa=>MW a+h7 a+K a) (λa _=>by linarith[t a,p a,e a]) (eE j)
  dsimp[C];exact ⟨by linarith[t j,p j,e j],by linarith[t j,p j,e j],
   by linarith[t j,p j,e j]⟩
 have G:∀i j:T,h5 i j<=C/\u i j<=C:=λi j=>by have q7:=et (f:=λb=>h5 i b+u i b) (λb _=>by linarith[n i b,l i b]) (eE j);have q8:=et (f:=λa=>∑b:T,(h5 a b+u a b)) (λa _=>ev λb _=>by linarith[n a b,l a b]) (eE i);dsimp[C];exact ⟨by linarith[n i j,l i j],by linarith[n i j,l i j]⟩
 refine ⟨C,by dsimp[C];linarith,λy P=>⟨λj=>⟨(hm j y P).trans (c3 (w j).1 sN),(hi j y P).trans (c3 (w j).2.1 (d8 _))⟩,(hf y P).trans (c3 (by dsimp[C];linarith) sN),λi j=>⟨(hh i j y P).trans (c3 (G i j).1 (d8 _)),(ha i j y P).trans (G i j).2⟩,λi=>⟨(h6 i y P).trans (c3 (w i).2.2 (d8 _)),(show |W i (λz=>(Z6 v z)⁻¹) y|<=MD by
  simpa[Zu,Zm] using hl [i] ss y P).trans (by dsimp[C];linarith)⟩⟩⟩
abbrev ZT (a:Z2)(z:X): O:=YF (L a.v z)
abbrev YR (a:Z2)(y:X): O:=∑i:T,|W i (ZW a) y|
abbrev RF (a:Z2)(y:X): O:=∑i:T,∑j:T,|W i (W j (ZW a)) y|
abbrev PB (a:Z2)(y:X): O:=∑i:T,|W i (ZT a) y|
abbrev Nw (a:Z2)(z:X): O:=∑j:T,Ya a.v z j*W j (ZW a) z
abbrev Kn (a:Z2)(z:X): O:=∑j:T,V5 a.v z j*W j (ZW a) z
abbrev Ng (a:Z2)(z:X): O:=∑j:T,(W j (ZW a) z)^2
abbrev Kp (a:Z2)(z:X): O:=o z*Ng a z+(ZT a z*(Z6 a.v z)⁻¹)*(Nw a z)^2
abbrev MQ (a:Z2)(z:X)(i:T): O:=(1+2*ZW a z)*ZT a z*V5 a.v z i+(ZT a z*(Z6 a.v z)⁻¹)*Nw a z*Ya a.v z i
abbrev Km (a:Z2)(y:X): O:=(1+ZT a y)⁻¹*∑i:T,W i a.f0 y*((1+2*ZW a y)*ZT a y*V5 a.v y i+o y*W i (ZW a) y+(ZT a y/Z6 a.v y)*Nw a y*Ya a.v y i)
structure Ze (ev0 : Z2) (y : X) where
 Cm:O
 fV:O
 fK:O
 Fp:O
 K0:O
 fk:y∈gi (0:X) ev0.f8
 F1:y≠0
 f7:0<‖y‖
 fU:‖y‖<=1
 fL:1<=Cm
 fu:0<=fV
 fs:0<=fK
 fX:0<=Fp
 xB:1/2<=Z6 ev0.v y/\Z6 ev0.v y<=2
 fC:0<Z6 ev0.v y
 Fd:(Z6 ev0.v y)⁻¹<=2
 FV:(3/4:O)<=1+ZT ev0 y
 fe:0<1+ZT ev0 y
 fG:(1+ZT ev0 y)⁻¹<=4/3
 xK:|ZT ev0 y|<=1/4
 xp:|ZW ev0 y|<=fV*‖y‖^2/\(∀i:T,|W i (ZW ev0) y|<=fV*‖y‖^2)/\(∀i j:T,|W i (W j (ZW ev0)) y|<=fV*‖y‖^2)
 FY:|ZT ev0 y|<=fK*‖y‖^2
 xa:∀i:T,|W i (ZT ev0) y|<=fK*‖y‖^2
 xe:∀i:T,|W i ev0.f0 y|<=Fp*‖y‖^2
 Fm:(1/2:O)<=1+2*ZW ev0 y
 F9:1+2*ZW ev0 y<=3/2
 FC:1+2*ZW ev0 y≠0
 fp:0<ev0.f0 y
 FU:(ev0.f0 y)⁻¹<=4/3
 hm:(∀j:T,|V5 ev0.v y j|<=Cm*‖y‖^2 /\ |Ya ev0.v y j|<=Cm*‖y‖) /\ |Vm ev0.v y|<=Cm*‖y‖^2/\(∀i j:T,|W i (λz=>V5 ev0.v z j) y|<=Cm*‖y‖ /\ |W i (λz=>Ya ev0.v z j) y|<=Cm)/\(∀i:T,|W i (Vm ev0.v) y|<=Cm*‖y‖ /\ |W i (λz=>(Z6 ev0.v z)⁻¹) y|<=Cm)
 xA:K0=1+Cm+fV+fK+Fp
 fw:1<=K0
 Fa:Cm<=K0
 Fy:fV<=K0
 Fv:fK<=K0
 FR:Fp<=K0
 FE:K0<=K0^2
 Fg:K0^2<=K0^3
 Ft:K0^3<=K0^4
 FT:K0^4<=K0^5
 fl:0<=YR ev0 y
 FA:0<=RF ev0 y
 Fu:0<=PB ev0 y
 xs:∀i:T,|W i (ZW ev0) y|<=YR ev0 y
 xI:∀i:T,|W i (ZT ev0) y|<=PB ev0 y
 F3:∀i:T,|y i|<=‖y‖
 xi:|E (ZW ev0) y|<=‖y‖*YR ev0 y
 Fw:|E (ZT ev0) y|<=‖y‖*PB ev0 y
 xE:|YA (ZW ev0) y|<=RF ev0 y
 Fh:|E ev0.f0 y|<=3*Fp*‖y‖^3
 FB:YR ev0 y<=3*fV*‖y‖^2
 xj:|Kn ev0 y|<=Cm*o y*YR ev0 y
 Fz:|Nw ev0 y|<=Cm*‖y‖*YR ev0 y
 xk:Ng ev0 y<=3*fV*‖y‖^2*YR ev0 y
 ft:‖y‖^2<=‖y‖
 FQ:iO (gi (0:X) ev0.f8 ∩ {z:X | z≠0})
 xz:y∈gi (0:X) ev0.f8 ∩ {z:X | z≠0}
 fT:C9 (ZW ev0) y
 fy:DA (λz=>(Z6 ev0.v z)⁻¹) y
 FF:DA (λz=>(1+ZT ev0 z)⁻¹) y
 xg:∀j:T,DA (λz=>V5 ev0.v z j) y
 x7:DA (Vm ev0.v) y
 FW:∀j:T,DA (λz=>Ya ev0.v z j) y
 fM:∀j:T,DA (W j (ZW ev0)) y
 xc:DA (ZW ev0) y
 Fe:DA (ZT ev0) y
lemma Ze.fr {a:Z2}{y:X}(C:Ze a y): 0<1+2*ZW a y:=by linarith only[C.Fm]
lemma Ze.fS {a:Z2}{y:X}(C:Ze a y): DA (λz=>1+2*ZW a z) y:=(gJ _).add (C.xc.const_mul 2)
lemma Ze.xd {a:Z2}{y:X}(C:Ze a y): DA (λz=>1+ZT a z) y:=(gJ _).add C.Fe
lemma Ze.FJ {a:Z2}{y:X}(C:Ze a y): DA (Nw a) y:=gL λj _=>(C.FW j).mul (C.fM j)
lemma Ze.xo {a:Z2}{y:X}(C:Ze a y): DA (Kn a) y:=gL λj _=>(C.xg j).mul (C.fM j)
lemma Ze.xN {a:Z2}{y:X}(C:Ze a y): DA (Ng a) y:=gL λj _=>(C.fM j).pow 2
lemma Ze.X2 {a:Z2}{y:X}(C:Ze a y): DA (Kp a) y:=((Zi y).differentiableAt.mul C.xN).add ((C.Fe.mul C.fy).mul (C.FJ.pow 2))
lemma Ze.xh {a:Z2}{y:X}(C:Ze a y): DA (λz=>((1+2*ZW a z)*(1+ZT a z))⁻¹) y:=(C.fS.mul C.xd).inv (e4 C.FC C.fe.ne')
lemma Ze.x3 {a:Z2}{y:X}(C:Ze a y)(i:T): W i (λz=>1+2*ZW a z) y=2*W i (ZW a) y:=by rw[ZZ (gJ _) (C.xc.const_mul 2),ZA,e8,Zl 2 C.xc]
lemma Ze.xV {a:Z2}{y:X}(C:Ze a y)(i:T): W i (λz=>1+ZT a z) y=W i (ZT a) y:=by rw[ZZ (gJ _) C.Fe,ZA,e8]
lemma Ze.xJ {a:Z2}{y:X}(C:Ze a y)(i:T): W i (λz=>ZT a z*(1+ZT a z)⁻¹) y=W i (ZT a) y/(1+ZT a y)^2:=by have b:W i (λz=>(1+ZT a z)⁻¹) y=-W i (ZT a) y/(1+ZT a y)^2:=(by have c:=Yq ((gV (1:O) y).fun_add C.Fe.hasFDerivAt) C.fe.ne';unfold W;rw[c.fderiv];simp only[b9,ba,bc,e8,eL];rw[dE,dz];ring);rw[Z8 C.Fe C.FF,b];field_simp[C.fe.ne'];ring
lemma Ze.FG {a:Z2}{y:X}(C:Ze a y){x:O}(b:0<=x)(c:x<=C.K0): C.Cm^2*x<=C.K0^3:=by have d:C.Cm^2<=C.K0^2:=(by nlinarith only[C.Fa,C.fL,C.fw]);nlinarith only[d,c,b,cv C.Cm,cv C.K0]
lemma Ze.xO {a:Z2}{y:X}(C:Ze a y): |Nw a y|^2<=3*C.Cm^2*C.fV*(‖y‖*(‖y‖*YR a y)):=by
 have b:=cz aN C.Fz 2;have c:YR a y^2<=3*C.fV*YR a y:=by have d:YR a y<=3*C.fV:=C.FB.trans (c4 (by have:=C.fu;exact J) (by nlinarith only[C.f7,C.fU]));have:=c3 d C.fl;linarith only[this]
 calc
  |Nw a y|^2<=C.Cm^2*‖y‖^2*YR a y^2:=by
   have :(C.Cm*‖y‖*YR a y)^2=C.Cm^2*‖y‖^2*YR a y^2:=rr;linarith only[b,this]
  _<=C.Cm^2*‖y‖^2*(3*C.fV*YR a y):= c2 c (by have:=C.fL;exact J)
  _=3*C.Cm^2*C.fV*(‖y‖*(‖y‖*YR a y)):= rr
lemma Ze.xr {c:Z2}{y:X}(C:Ze c y)(i:T): |W i (Nw c) y|<=C.Cm*YR c y+C.Cm*‖y‖*RF c y:=by
 rw[YT eF λj _=>(C.FW j).fun_mul (C.fM j)];refine (en _ _).trans ?_
 have e:∀j:T,|W i (λz=>Ya c.v z j*W j (ZW c) z) y|<=C.Cm*|W j (ZW c) y|+C.Cm*‖y‖*|W i (W j (ZW c)) y|:=λj=>by rw[Z8 (C.FW j) (C.fM j)];exact aT (cc (by rw[cl];exact c3 (C.hm.2.2.1 i j).2 aN) (by rw[cl];exact c3 (C.hm.1 j).2 aN))
 calc
  ∑j:T,|W i (λz=>Ya c.v z j*W j (ZW c) z) y|
   ≤ ∑j:T,(C.Cm*|W j (ZW c) y|+C.Cm*‖y‖*|W i (W j (ZW c)) y|):= eu λj _=>e j
  _=C.Cm*YR c y+C.Cm*‖y‖*∑j:T,|W i (W j (ZW c)) y|:=by rw[eo,<-eG,<-eG]
  _<=C.Cm*YR c y+C.Cm*‖y‖*RF c y:=by have d:(∑j:T,|W i (W j (ZW c)) y|)<=RF c y:=et (f:=λa=>∑b:T,|W a (W b (ZW c)) y|) (λ_ _=>ev λ_ _=>aN) (eE i);linarith only[c2 d (c9 (by linarith only[C.fL]:0<=C.Cm) C.f7.le)]
abbrev PM (a:Z2)(y:X): O:=o y*(|ZW a y|+‖y‖*YR a y+o y*RF a y)+‖y‖*|ZT a y|+o y*PB a y
abbrev QL (a:Z2)(y:X): O:=‖y‖*(|ZW a y|+‖y‖*YR a y+o y*RF a y)+|ZT a y|+‖y‖*PB a y
lemma Mh {a b x y:O}(e:0<=x)(f:0<=b)(c:a<=b)(d:x<=y): a*x<=b*y:=c8 c d e f
lemma Ze.xS {a:Z2}{y:X}(C:Ze a y): ((1+2*ZW a y)*(1+ZT a y))⁻¹<=3:=by rw[dq (ca C.fr C.fe) Y];nlinarith only[C.Fm,C.FV]
lemma Ze.FD {a:Z2}{y:X}(C:Ze a y): |ZT a y| * (Z6 a.v y)⁻¹<=1/2:=by nlinarith only[C.xK,C.Fd,ci (ZT a y)]
lemma Ze.xq {a:Z2}{y:X}(C:Ze a y): |ZT a y| * (Z6 a.v y)⁻¹<=2*C.fK*o y:=by rw[o];nlinarith only[C.FY,C.Fd,ci (ZT a y)]
lemma Ze.xW {a:Z2}{y:X}(C:Ze a y): |ZT a y|<=C.fK*‖y‖:=C.FY.trans (c2 C.ft C.fs)
lemma Ze.xH {a:Z2}{y:X}(C:Ze a y)(i:T): |W i (ZT a) y|<=C.fK:=(C.xa i).trans (c4 C.fs (by nlinarith only[C.f7,C.fU]))
lemma Ze.xn {a:Z2}{y:X}(C:Ze a y): 2*(|ZT a y| * (1+ZT a y)⁻¹)<=3*C.fK*‖y‖:=by have b:=c8 C.xW C.fG (dt.mpr C.fe.le) (c9 C.fs C.f7.le);linarith only[b,c9 C.fs C.f7.le]
lemma Ze.xf {a:Z2}{y:X}(C:Ze a y): 3*C.fV+2*C.Cm^2*C.fV<=5*C.K0^3:=by linarith only[C.Fy,C.FE,C.Fg,C.FG C.fu C.Fy]
lemma Ze.fJ {a:Z2}{y:X}(C:Ze a y): 0<=o y*|ZW a y| /\ 0<=o y*(‖y‖*YR a y)/\0<=o y*(o y*RF a y)/\0<=‖y‖*|ZT a y| /\ 0<=o y*PB a y:=⟨c9 sN aN,c9 sN (c9 C.f7.le C.fl),c9 sN (c9 sN C.FA),c9 C.f7.le aN,c9 sN C.Fu⟩
lemma Ze.Fj {a:Z2}{y:X}(C:Ze a y): 0<=‖y‖*|ZW a y| /\ 0<=‖y‖*(‖y‖*YR a y)/\0<=‖y‖*(o y*RF a y)/\0<=|ZT a y| /\ 0<=‖y‖*PB a y:=⟨c9 C.f7.le aN,c9 C.f7.le (c9 C.f7.le C.fl),c9 C.f7.le (c9 sN C.FA),aN,c9 C.f7.le C.Fu⟩
lemma Ze.xD {a:Z2}{y:X}(C:Ze a y): PM a y=o y*|ZW a y|+o y*(‖y‖*YR a y)+o y*(o y*RF a y)+‖y‖*|ZT a y|+o y*PB a y:=by dsimp[PM];ring
lemma Ze.x4 {a:Z2}{y:X}(C:Ze a y): QL a y=‖y‖*|ZW a y|+‖y‖*(‖y‖*YR a y)+‖y‖*(o y*RF a y)+|ZT a y|+‖y‖*PB a y:=by dsimp[QL];ring
lemma Ze.F6 {a:Z2}{y:X}(C:Ze a y)(k:ℕ): 0<=C.K0^k:=cE (by linarith only[C.fw]) k
lemma Ze.xM {a:Z2}{y:X}(C:Ze a y): C.Cm<=C.K0^4:=by linarith only[C.Fa,C.FE,C.Fg,C.Ft]
lemma Ze.xZ {a:Z2}{y:X}(C:Ze a y): C.Cm*C.fK<=C.K0^4:=by have :C.Cm*C.fK<=C.K0^2:=(by nlinarith only[C.Fa,C.Fv,C.fL,C.fs]);linarith only[this,C.Fg,C.Ft]
lemma Ze.X4 {a:Z2}{y:X}(C:Ze a y): C.Cm^2*C.fK<=C.K0^4:=(C.FG C.fs C.Fv).trans C.Ft
lemma Ze.xT {a:Z2}{y:X}(C:Ze a y): 0<=PM a y/\o y*(‖y‖*YR a y)<=PM a y/\o y*(o y*RF a y)<=PM a y/\‖y‖*|ZT a y|<=PM a y/\o y*PB a y<=PM a y:=by
 have ⟨h1,h2,h3,h4,h5⟩:=C.fJ;have b:=C.xD
 exact ⟨by linarith only[b,h1,h2,h3,h4,h5],by linarith only[b,h1,h3,h4,h5],
  by linarith only[b,h1,h2,h4,h5],by linarith only[b,h1,h2,h3,h5],by linarith only[b,h1,h2,h3,h4]⟩
lemma Ze.X1 {a:Z2}{y:X}(C:Ze a y): 0<=QL a y/\‖y‖*(‖y‖*YR a y)<=QL a y/\‖y‖*(o y*RF a y)<=QL a y /\ |ZT a y|<=QL a y/\‖y‖*PB a y<=QL a y:=by
 have ⟨h1,h2,h3,h4,h5⟩:=C.Fj;have b:=C.x4
 exact ⟨by linarith only[b,h1,h2,h3,h4,h5],by linarith only[b,h1,h3,h4,h5],
  by linarith only[b,h1,h2,h4,h5],by linarith only[b,h1,h2,h3,h5],by linarith only[b,h1,h2,h3,h4]⟩
lemma Ze.xv {b:Z2}{y:X}(C:Ze b y)(k:ℕ)(a c:O){t:O}(d:0<=t)(f:t<=PM b y)(e:a<=c*C.K0^k)(g:0<=c): a*t<=c*(C.K0^k*PM b y):= (Mh d (c9 g (C.F6 k)) e f).trans_eq (ee _ _ _)
lemma Ze.xG {b:Z2}{y:X}(C:Ze b y)(k:ℕ)(a c:O){t:O}(d:0<=t)(f:t<=QL b y)(e:a<=c*C.K0^k)(g:0<=c): a*t<=c*(C.K0^k*QL b y):= (Mh d (c9 g (C.F6 k)) e f).trans_eq (ee _ _ _)
lemma NI {a:Z2}{y:X}(C:Ze a y): |Rk a y|<=20*C.K0^3*(o y*(‖y‖*YR a y)+‖y‖*|ZT a y|):=by
 have b:0<=o y:=cv ‖y‖;set c:=o y*(‖y‖*YR a y);set k:=‖y‖*|ZT a y|;have d:0<=c:=C.fJ.2.1;have l:0<=k:=C.fJ.2.2.2.1;have r:|-(ZT a y/(1+ZT a y))*(1+2*ZW a y)*Vm a.v y|<=2*C.Cm*k:=(by rw[cl,cl,cn,co,ch C.fe,ch C.fr];have h:|ZT a y|/(1+ZT a y)<=4/3*|ZT a y|:=(by rw[dE];linarith only[c2 C.fG (ci (ZT a y))]);have s:|Vm a.v y|<=C.Cm*‖y‖:=C.hm.2.1.trans (c2 C.ft (by linarith only[C.fL]));have m:|ZT a y|/(1+ZT a y)*(1+2*ZW a y)<=2*|ZT a y|:=(by linarith only[c8 h C.F9 C.fr.le J]);exact (c8 m s aN J).trans_eq (by dsimp[k];ring));have t:|2*(ZT a y/(1+ZT a y))*Kn a y|<=3*C.K0^2*c:=(by rw[cl,cl,ch p2,co,ch C.fe,dE];have g:=(c8 C.xn C.xj aN (by have:=C.fs;have:=C.f7;exact J)).trans_eq (by dsimp[c];ring:3*C.fK*‖y‖*(C.Cm*o y*YR a y)=(3*(C.Cm*C.fK))*c);have u:3*(C.Cm*C.fK)<=3*C.K0^2:=(by nlinarith only[C.Fa,C.Fv,C.fL,C.fs]);exact g.trans (c3 u d));have w:|((1+2*ZW a y)*(1+ZT a y))⁻¹*(o y*Ng a y+ZT a y/Z6 a.v y*(Nw a y)^2)|<=15*C.K0^3*c:=by
  rw[cl,ch (ds.mpr (ca C.fr C.fe))];have x:|o y*Ng a y|<=3*C.fV*c:=(by rw[cg (c9 b (ev λ_ _=>sN))];have e:=C.xk.trans (c3 (c2 C.ft (by linarith only[C.fu])) C.fl);exact (c2 e b).trans_eq (by dsimp[c];ring));have z:|ZT a y/Z6 a.v y*(Nw a y)^2|<=2*C.Cm^2*C.fV*c:=by
   rw[cl,dE,cl,ch (ds.mpr C.fC),cp];have n:|Nw a y|^2<=3*C.Cm^2*C.fV*c :=
    (cz aN C.Fz 2).trans (by
     have A:=c3 (C.FB.trans (c2 C.ft (by linarith only[C.fu]))) C.fl
     calc
      (C.Cm*‖y‖*YR a y)^2=C.Cm^2*o y*YR a y^2:=by rw[o];ring
      _<=C.Cm^2*o y*(3*C.fV*‖y‖*YR a y):= c2 (by linarith only[A]) (by have:=C.fL;exact J)
      _=3*C.Cm^2*C.fV*c:=by dsimp[c];ring)
   linarith only[c8 C.FD n sN Y,c9 (c9 (cv C.Cm) C.fu) d]
  have i:|o y*Ng a y+ZT a y/Z6 a.v y*(Nw a y)^2|<=5*C.K0^3*c:=(aT (cc x z)).trans (by rw[<-ec];exact c3 C.xf d);exact (c8 C.xS i aN Y).trans_eq rr
 have f:=aT (cc (aT (cc r t)) w);rw[eb];have p:2*C.Cm<=20*C.K0^3:=(by linarith only[C.Fa,C.FE,C.Fg,C.fw]);have q:3*C.K0^2<=5*C.K0^3:=(by linarith only[C.Fg,C.F6 3]);have e:=c3 q d;rw[ee 3,ee 5]at e;have j:=c3 p l;rw[ee 20]at j;rw[ee 3,ee 15]at f;rw[ee 20,ee 20];exact f.trans (by linarith only[e,j])
lemma MG {c:Z2}{y:X}(C:Ze c y)(i:T): |W i (λz=>((1+2*ZW c z)*(1+ZT c z))⁻¹*Kp c z) y|<=200*C.K0^4*(‖y‖*(‖y‖*YR c y+o y*RF c y)):=by
 have d:0<=o y:=cv ‖y‖;set g:=‖y‖*(‖y‖*YR c y);set l:=‖y‖*(o y*RF c y);have e:0<=g:=C.Fj.2.1;have h:0<=l:=C.Fj.2.2.1;have n:‖y‖*(‖y‖*YR c y+o y*RF c y)=g+l:=(by dsimp[g,l];ring);rw[n,Z8 C.xh C.X2];have t:|Kp c y|<=5*C.K0^3*g:=(by have m:|o y*Ng c y|<=3*C.fV*g:=(by rw[cg (c9 d (ev λ_ _=>sN))];have u:=C.xk.trans (c3 (c4 (by linarith only[C.fu]) (by nlinarith only[C.f7,C.fU])) C.fl);exact (c2 u d).trans_eq (by dsimp[g];rw[o];ring));have P:|ZT c y*(Z6 c.v y)⁻¹*(Nw c y)^2|<=2*C.Cm^2*C.fV*g:=(by rw[cl,cl,ch (ds.mpr C.fC),cp];linarith only[c8 C.FD C.xO sN Y,c9 (c9 (cv C.Cm) C.fu) e]);exact (aT (cc m P)).trans (by rw[<-ec];exact c3 C.xf e));have p:|W i (λz=>((1+2*ZW c z)*(1+ZT c z))⁻¹) y|<=25*C.K0:=by
  have hd:=Yq (C.fS.hasFDerivAt.fun_mul C.xd.hasFDerivAt) (e4 C.FC C.fe.ne');unfold W;rw[hd.fderiv];simp only[b9,ba,eL];have w:((1+2*ZW c y)*(1+ZT c y))⁻¹^2<=8:=(by have m:((1+2*ZW c y)*(1+ZT c y))⁻¹<=8/3:=(by rw[dq (ca C.fr C.fe) Y];nlinarith only[C.Fm,C.FV]);nlinarith only[m,dt.mpr (ca C.fr C.fe).le]);change |-((1+2*ZW c y)*(1+ZT c y))⁻¹^2*((1+2*ZW c y)*W i (λz=>1+ZT c z) y+(1+ZT c y)*W i (λz=>1+2*ZW c z) y)|<=_;rw[C.x3 i,C.xV i,cl,cn,cg sN];have q:|W i (ZW c) y|<=C.fV:=(C.xp.2.1 i).trans (c4 C.fu (by nlinarith only[C.f7,C.fU]));have k:|(1+2*ZW c y)*W i (ZT c) y+(1+ZT c y)*(2*W i (ZW c) y)|<=3*(C.fV+C.fK):=by
   refine aT ?_
   rw[cl,cl,cl,ch C.fr,ch C.fe,ch p2];nlinarith only[C.F9,q,C.xH i,(aM C.xK).2,ci (W i (ZT c) y),ci (W i (ZW c) y)]
  have r:C.fV+C.fK<=C.K0:=(by linarith only[C.xA,C.fL,C.fX]);linarith only[c8 w k aN Y,r,C.fu,C.fs,C.fw]
 have A:|W i (Kp c) y|<=20*C.K0^4*(g+l):=by
  rw[ZZ ((Zi y).differentiableAt.fun_mul C.xN) ((C.Fe.fun_mul C.fy).fun_mul (C.FJ.fun_pow 2)),Z8 (Zi y).differentiableAt C.xN,Z8 (C.Fe.fun_mul C.fy) (C.FJ.fun_pow 2),Z8 C.Fe C.fy];have B:|W i (Ng c) y|<=2*C.fV*‖y‖*RF c y:=by
   rw[YT eF λj _=>(C.fM j).fun_pow 2];refine (en _ _).trans ?_
   have hj:∀j:T,|W i (λz=>(W j (ZW c) z)^2) y|<=2*C.fV*‖y‖*|W i (W j (ZW c)) y|:=(λj=>(by rw[RZ (C.fM j) i,cl,cl,ch p2];have u:=(C.xp.2.1 j).trans (c2 C.ft C.fu);linarith only[c3 (c2 u q2) (ci (W i (W j (ZW c)) y))]));exact (eu λj _=>hj j).trans (by rw[<-eG];exact c2 (et (f:=λa=>∑b:T,|W a (W b (ZW c)) y|) (λ_ _=>ev λ_ _=>aN) (eE i)) (by have:=C.fu;have:=C.f7;exact J))
  have x:|W i (λz=>(Nw c z)^2) y|<=6*C.Cm^2*C.fV*(g+l):=by
   rw[RZ C.FJ i,cl,cl,ch p2];have R:|Nw c y|<=3*C.Cm*C.fV*o y :=
    (C.Fz.trans (c2 C.FB (by have:=C.fL;have:=C.f7;exact J))).trans (by rw[o];have :‖y‖*‖y‖^2<=‖y‖^2:=(by nlinarith only[C.f7,C.fU]);linarith only[c2 this (by have:=C.fL;have:=C.fu;positivity:0<=3*C.Cm*C.fV)])
   exact (c8 (c2 R q2) (C.xr i) aN (by have:=C.fL;have:=C.fu;exact J)).trans_eq (by dsimp[g,l];rw[o];ring)
  have F:|W i o y*Ng c y|<=6*C.fV*g:=(by rw[Sh,cl,cl,ch p2,show |Ng c y|=Ng c y from cg (ev λ_ _=>sN)];exact (c8 (c2 (C.F3 i) q2) (C.xk.trans (c3 (c2 C.ft (by linarith only[C.fu])) C.fl)) (ev λ_ _=>sN) (by have:=C.f7;exact J)).trans_eq (by dsimp[g];ring));have G:|o y*W i (Ng c) y|<=2*C.fV*l:=(by rw[cl,cg d];exact (c2 B d).trans_eq (by dsimp[l];ring));have Z:|(W i (ZT c) y*(Z6 c.v y)⁻¹+ZT c y*W i (λz=>(Z6 c.v z)⁻¹) y)*(Nw c y)^2|<=(2*C.fK+C.Cm)*(3*C.Cm^2*C.fV)*g:=(by rw[cl,cp];have m:|W i (ZT c) y*(Z6 c.v y)⁻¹+ZT c y*W i (λz=>(Z6 c.v z)⁻¹) y|<=2*C.fK+C.Cm:=aT (cc (by rw[cl,ch (ds.mpr C.fC)];nlinarith only[C.xH i,C.Fd,ci (W i (ZT c) y)]) (by rw[cl];linarith only[c8 C.xK (C.hm.2.2.2 i).2 aN Y,C.fL]));exact (c8 m C.xO sN (by linarith only[C.fs,C.fL])).trans_eq (by dsimp[g];ring));have K:|ZT c y*(Z6 c.v y)⁻¹*W i (λz=>(Nw c z)^2) y|<=3*(C.Cm^2*C.fV)*(g+l):=(by rw[cl,cl,ch (ds.mpr C.fC)];exact (c8 C.FD x aN Y).trans_eq rr);refine (aT (cc aL aL)).trans ?_
  have r:C.fV<=C.K0^4:=(by linarith only[C.Fy,C.FE,C.Fg,C.Ft]);have M:C.Cm^2*C.fV<=C.K0^4:=(C.FG C.fu C.Fy).trans C.Ft;have h0:(2*C.fK+C.Cm)*(3*C.Cm^2*C.fV)<=9*C.K0^4:=(by have m:2*C.fK+C.Cm<=3*C.K0:=(by linarith only[C.Fv,C.Fa]);linarith only[c8 m (c2 (C.FG C.fu C.Fy) (Y:(0:O)<=3)) (by have:=C.fL;have:=C.fu;exact J) (by linarith only[C.fw])]);rw[eb,ee 3,ee 3]at K;rw[ee 6]at F;rw[ee 2]at G;rw[eb,ee 20,ee 20];have s:=c3 h0 e;rw[ee 9]at s;linarith only[F,G,Z,K,s,c3 r e,c3 r h,c3 M e,c3 M h,c9 (C.F6 4) e,c9 (C.F6 4) h]
 have m:|W i (λz=>((1+2*ZW c z)*(1+ZT c z))⁻¹) y*Kp c y|<=125*C.K0^4*g:=(by rw[cl];exact (c8 p t aN (by linarith only[C.fw])).trans_eq rr);have P:|((1+2*ZW c y)*(1+ZT c y))⁻¹*W i (Kp c) y|<=60*C.K0^4*(g+l):=(by rw[cl,ch (ds.mpr (ca C.fr C.fe))];exact (c8 C.xS A aN Y).trans_eq rr);refine aT ?_
 rw[ee 60,eb (C.K0^4),eb 60]at P;rw[ee 125]at m;rw[ee 200,eb (C.K0^4),eb 200];linarith only[m,P,c9 (C.F6 4) e,c9 (C.F6 4) h]
lemma Ny {c:Z2}{y:X}(C:Ze c y)(i:T): |W i (Rk c) y|<=250*C.K0^4*QL c y:=by
 have h:0<=o y:=cv ‖y‖;have ⟨_,hng1,hng2,hnp,hngp⟩:=C.Fj;have ⟨Fj,hle_g1,hle_g2,hle_p,hle_gp⟩:=C.X1;have d:DA (λz=>ZT c z*(1+ZT c z)⁻¹) y:=C.Fe.mul C.FF;have k:Rk c=λz=>((-(ZT c z*(1+ZT c z)⁻¹)*(1+2*ZW c z)*Vm c.v z)+(2*(ZT c z*(1+ZT c z)⁻¹)*Kn c z))+((1+2*ZW c z)*(1+ZT c z))⁻¹*Kp c z:=(funext λz=>(by dsimp[Rk,ZT,Kn,Kp,Ng,Nw];simp only[dE]));rw[k,ZZ (((d.fun_neg.fun_mul C.fS).fun_mul C.x7).fun_add ((d.const_mul 2).fun_mul C.xo)) (C.xh.fun_mul C.X2),ZZ ((d.fun_neg.fun_mul C.fS).fun_mul C.x7) ((d.const_mul 2).fun_mul C.xo)];have e:0<=C.K0^4*QL c y:=c9 (C.F6 4) Fj;have x:|W i (λz=>-(ZT c z*(1+ZT c z)⁻¹)*(1+2*ZW c z)*Vm c.v z) y|<=10*(C.K0^4*QL c y):=(by have l:W i (λz=>-(ZT c z*(1+ZT c z)⁻¹)) y=-(W i (ZT c) y/(1+ZT c y)^2):=(by rw[show (λz=>-(ZT c z*(1+ZT c z)⁻¹))=λz=>(-1:O)*(ZT c z*(1+ZT c z)⁻¹) by ext z;ring,Zl (-1) d,C.xJ i];ring);rw[Z8 (d.fun_neg.fun_mul C.fS) C.x7,Z8 d.fun_neg C.fS,l,C.x3 i,ec];have q:|(-(W i (ZT c) y/(1+ZT c y)^2)*(1+2*ZW c y))*Vm c.v y|<=3*(C.K0^4*QL c y):=(by rw[cl,cl,cn,co,ch (cw C.fe),ch C.fr];have g:|W i (ZT c) y|/(1+ZT c y)^2<=2*PB c y:=(by have :(9/16:O)<=(1+ZT c y)^2:=(by nlinarith only[C.FV]);rw[dI (cw C.fe)];nlinarith only[this,C.xI i,C.Fu]);have r:|W i (ZT c) y|/(1+ZT c y)^2*(1+2*ZW c y)<=3*PB c y:=(by linarith only[c8 g C.F9 C.fr.le (by linarith only[C.Fu])]);exact ((c8 r (C.hm.2.1.trans (c2 C.ft (by linarith only[C.fL]))) aN (by linarith only[C.Fu])).trans_eq rr).trans (C.xG 4 (3*C.Cm) 3 hngp hle_gp (by linarith only[C.xM]) Y));have s:|(-(ZT c y*(1+ZT c y)⁻¹)*(2*W i (ZW c) y))*Vm c.v y|<=1*(C.K0^4*QL c y):=(by rw[cl,cl,cn,cl,ch (ds.mpr C.fe),cl,ch p2];have g:|ZT c y| * (1+ZT c y)⁻¹*(2*|W i (ZW c) y|)<=YR c y:=(by have m:|ZT c y| * (1+ZT c y)⁻¹<=1/3:=(by nlinarith only[C.xK,C.fG,ci (ZT c y)]);nlinarith only[m,C.xs i,ci (W i (ZW c) y)]);exact ((c8 g C.hm.2.1 aN C.fl).trans_eq rr).trans (C.xG 4 C.Cm 1 hng1 hle_g1 (by linarith only[C.xM]) dY));have t:|-(ZT c y*(1+ZT c y)⁻¹)*(1+2*ZW c y)*W i (Vm c.v) y|<=2*(C.K0^4*QL c y):=(by rw[cl,cl,cn,cl,ch (ds.mpr C.fe),ch C.fr];have g:|ZT c y| * (1+ZT c y)⁻¹*(1+2*ZW c y)<=2*|ZT c y|:=(by have m:(1+ZT c y)⁻¹*(1+2*ZW c y)<=2:=(by nlinarith only[C.fG,C.F9,C.Fm,ds.mpr C.fe]);nlinarith only[m,ci (ZT c y)]);exact ((c8 g ((C.hm.2.2.2 i).1.trans (c4 (by linarith only[C.fL]) C.fU)) aN J).trans_eq rr).trans (C.xG 4 (2*C.Cm) 2 hnp hle_p (by linarith only[C.xM]) Y));linarith only[aT (cc (aT (cc q s)) t),e]);have A:|W i (λz=>2*(ZT c z*(1+ZT c z)⁻¹)*Kn c z) y|<=20*(C.K0^4*QL c y):=by
  rw[Z8 (d.const_mul 2) C.xo,Zl 2 d,C.xJ i];have n:|W i (Kn c) y|<=C.Cm*‖y‖*YR c y+C.Cm*o y*RF c y:=by
   rw[YT eF λj _=>(C.xg j).fun_mul (C.fM j)];refine (en _ _).trans ?_
   have p:=eu λj (_:j∈eF) =>
    show |W i (λz=>V5 c.v z j*W j (ZW c) z) y|<=C.Cm*‖y‖*|W j (ZW c) y|+C.Cm*o y*|W i (W j (ZW c)) y| by
     rw[Z8 (C.xg j) (C.fM j)];exact aT (cc (by rw[cl];exact c3 (C.hm.2.2.1 i j).1 aN) (by rw[cl,o];exact c3 (C.hm.1 j).1 aN))
   refine p.trans ?_
   rw[eo,<-eG,<-eG];linarith only[c2 (et (f:=λa=>∑b:T,|W a (W b (ZW c)) y|) (λ_ _=>ev λ_ _=>aN) (eE i)) (c9 (by linarith only[C.fL]:0<=C.Cm) h)]
  have u:|2*(W i (ZT c) y/(1+ZT c y)^2)*Kn c y|<=4*(C.K0^4*QL c y):=(by rw[cl,cl,ch p2,co,ch (cw C.fe)];have g:2*(|W i (ZT c) y|/(1+ZT c y)^2)<=4*C.fK:=(by have :(9/16:O)<=(1+ZT c y)^2:=(by nlinarith only[C.FV]);rw[<-mul_div_assoc,dI (cw C.fe)];nlinarith only[this,C.xH i,ci (W i (ZT c) y)]);exact ((c8 g C.xj aN (by linarith only[C.fs])).trans_eq (by rw[o];ring)).trans (C.xG 4 (4*(C.Cm*C.fK)) 4 hng1 hle_g1 (by linarith only[C.xZ]) Y));have w:|2*(ZT c y*(1+ZT c y)⁻¹)*W i (Kn c) y|<=3*(C.K0^4*QL c y):=(by rw[cl,cl,ch p2,cl,ch (ds.mpr C.fe)];exact ((c8 C.xn n aN (by have:=C.fs;have:=C.f7;exact J)).trans_eq rr).trans (C.xG 4 (3*(C.Cm*C.fK)) 3 (cb hng1 hng2) (by have ⟨g,_,_,h4,h5⟩:=C.Fj;linarith only[C.x4,g,h4,h5]) (by linarith only[C.xZ]) Y));linarith only[aT (cc u w),e]
 have B:|W i (λz=>((1+2*ZW c z)*(1+ZT c z))⁻¹*Kp c z) y|<=200*(C.K0^4*QL c y):=
  ((MG C i).trans (c2 (by
   have ⟨g,_,_,h4,h5⟩:=C.Fj;linarith only[C.x4,g,h4,h5,
   show ‖y‖*(‖y‖*YR c y+o y*RF c y)=‖y‖*(‖y‖*YR c y)+‖y‖*(o y*RF c y) by ring]) J)).trans_eq (ee _ _ _)
 rw[ee 250];linarith only[aT (cc (aT (cc x A)) B),e]
lemma Ml {a:Z2}{y:X}(C:Ze a y): (∑i:T,W i (λz=>∑j:T,ZQ a.v z i j*W j a.fa z) y=3*(1+2*ZW a y)*(1+ZT a y)+2*(1+ZT a y)*E (ZW a) y+(1+2*ZW a y)*E (ZT a) y+(2*E (ZW a) y+o y*YA (ZW a) y)+∑i:T,W i (λz=>MQ a z i) y)/\(E a.f0 y=2*E (ZW a) y+2*(E (ZW a) y+∑i:T,∑j:T,y i*y j*W i (W j (ZW a)) y)+E (Rk a) y):=by
 constructor
 . have h:∀i:T,W i (λz=>∑j:T,ZQ a.v z i j*W j a.fa z) y=((1+2*ZW a y)*(1+ZT a y)+2*(1+ZT a y)*y i*W i (ZW a) y+(1+2*ZW a y)*y i*W i (ZT a) y)+(2*y i*W i (ZW a) y+o y*W i (W i (ZW a)) y)+W i (λz=>MQ a z i) y:=(λi=>(by have k:(λz=>∑j:T,ZQ a.v z i j*W j a.fa z) =ᶠ[nh y] λz=>((1+2*ZW a z)*(1+ZT a z)*z i+o z*W i (ZW a) z)+MQ a z i:=(by filter_upwards[mN C.FQ C.xz] with z p;rw[RG a p.1 p.2 i,dE];dsimp[MQ,ZT,Nw];ring);have c:DA (λz:X=>z i) y:=(dP i);have f:=(C.fS.fun_mul C.xd).fun_mul c;have g:=(Zi y).differentiableAt.fun_mul (C.fM i);have l:DA (λz=>MQ a z i) y:=((C.fS.fun_mul C.Fe).fun_mul (C.xg i)).fun_add (((C.Fe.fun_mul C.fy).fun_mul C.FJ).fun_mul (C.FW i));rw[Z1 k,ZZ (f.fun_add g) l,ZZ f g,Z8 (C.fS.fun_mul C.xd) c,Z8 C.fS C.xd,Z8 (Zi y).differentiableAt (C.fM i),C.x3 i,C.xV i,Pu i i y,hT rfl,Sh];ring));simp_rw[h];unfold E YA;simp only[eJ];ring
 . have e:∀ᶠ z in nh y,1+2*ZW a z≠0:=(gD.add (gD.mul C.fT.continuousAt)).eventually (mN gW C.FC);have k:a.f0 =ᶠ[nh y] λz=>1+2*ZW a z+2*E (ZW a) z+Rk a z:=(by filter_upwards[mN C.FQ C.xz,e] with z p q;exact Ru a p.1 p.2 q);have b:DA (E (ZW a)) y:=(gL λj _=>(dP j).mul (C.fM j));have m:DA (Rk a) y:=(by have d:DA (λz=>ZT a z*(1+ZT a z)⁻¹) y:=C.Fe.mul C.FF;rw[show Rk a=λz=>(( -(ZT a z*(1+ZT a z)⁻¹)*(1+2*ZW a z)*Vm a.v z)+(2*(ZT a z*(1+ZT a z)⁻¹)*Kn a z))+((1+2*ZW a z)*(1+ZT a z))⁻¹*Kp a z from funext λz=>by dsimp[Rk,ZT,Kn,Kp,Ng,Nw];simp only[dE]];exact (((d.neg.mul C.fS).mul C.x7).add ((d.const_mul 2).mul C.xo)).add (C.xh.mul C.X2));have r:∀i:T,W i a.f0 y=2*W i (ZW a) y+2*(W i (ZW a) y+∑j:T,y j*W i (W j (ZW a)) y)+W i (Rk a) y:=(λi=>(by rw[Z1 k,ZZ (((gJ (1:O)).fun_add (C.xc.const_mul 2)).fun_add (b.const_mul 2)) m,ZZ ((gJ (1:O)).fun_add (C.xc.const_mul 2)) (b.const_mul 2),ZZ (gJ (1:O)) (C.xc.const_mul 2),ZA,e8,Zl 2 C.xc,Zl 2 b];have n:W i (E (ZW a)) y=W i (ZW a) y+∑j:T,y j*W i (W j (ZW a)) y:=(by rw[show E (ZW a)=λx:X=>∑j:T,(ep j x)*W j (ZW a) x from rfl,YT eF λj _=>(dP j).fun_mul (C.fM j)];have s:∀j:T,W i (λz:X=>(ep j z)*W j (ZW a) z) y=(if i=j then 1 else 0)*W j (ZW a) y+y j*W i (W j (ZW a)) y:=(λj=>(by rw[Z8 (dP j) (C.fM j)];exact gB (λt=>t*_+_) (Pu i j y)));simp_rw[s,eo];congr 1;simp only[eJ];fin_cases i <;> simp);rw[n]));unfold E;simp_rw[r];simp only[eJ];ring
lemma NV {a:Z2}{y:X}(C:Ze a y): |∑i:T,W i (λz=>MQ a z i) y|<=200*C.K0^4*PM a y:=by
 have g:0<=o y:=cv ‖y‖;have ⟨_,hng1,hng2,hnp,hngp⟩:=C.fJ;have ⟨fJ,hle_g1,hle_g2,hle_p,hle_gp⟩:=C.xT;have b:0<=C.K0^4*PM a y:=c9 (C.F6 4) fJ;have d:C.Cm^2*(C.fK+C.Cm*C.fK)<=2*C.K0^4:=(by have e:=C.FG C.fs C.Fv;have h:C.Cm^3*C.fK<=C.K0^4:=(c8 e C.Fa (by linarith only[C.fL]) (C.F6 3)).trans_eq' rr |>.trans_eq rr;linarith only[e,h,C.Ft]);refine (So (M:=60*(C.K0^4*PM a y)) λi=>?_).trans (by rw[ee 200];linarith only[b]);rw[ZZ ((C.fS.fun_mul C.Fe).fun_mul (C.xg i)) (((C.Fe.fun_mul C.fy).fun_mul C.FJ).fun_mul (C.FW i)),Z8 (C.fS.fun_mul C.Fe) (C.xg i),Z8 C.fS C.Fe,Z8 ((C.Fe.fun_mul C.fy).fun_mul C.FJ) (C.FW i),Z8 (C.Fe.fun_mul C.fy) C.FJ,Z8 C.Fe C.fy,C.x3 i];have m:|(2*W i (ZW a) y*ZT a y+(1+2*ZW a y)*W i (ZT a) y)*V5 a.v y i|<=4*(C.K0^4*PM a y):=by
  rw[cl];have j:|2*W i (ZW a) y*ZT a y|<=2*C.fK*‖y‖*YR a y:=(by rw[cl,cl,ch p2];linarith only[c8 (c2 (C.xs i) q2) C.xW aN (by linarith only[C.fl])]);have k:|(1+2*ZW a y)*W i (ZT a) y|<=2*PB a y:=by rw[cl,ch C.fr];nlinarith only[C.F9,C.Fm,C.xI i,ci (W i (ZT a) y)]
  have c:=(c8 (aT (cc j k)) (C.hm.1 i).1 aN (cb (by have:=C.fs;have:=C.f7;have:=C.fl;exact J) (by linarith only[C.Fu]))).trans_eq (by
   rw[o];ring:(2*C.fK*‖y‖*YR a y+2*PB a y)*(C.Cm*‖y‖^2) =
   (2*(C.Cm*C.fK))*(o y*(‖y‖*YR a y))+(2*C.Cm)*(o y*PB a y))
  linarith only[c,C.xv 4 (2*(C.Cm*C.fK)) 2 hng1 hle_g1 (by linarith only[C.xZ]) Y,C.xv 4 (2*C.Cm) 2 hngp hle_gp (by linarith only[C.xM]) Y]
 have n:|(1+2*ZW a y)*ZT a y*W i (λz=>V5 a.v z i) y|<=2*(C.K0^4*PM a y):=(by rw[cl,cl,ch C.fr];exact ((c8 (by nlinarith only[C.F9,ci (ZT a y)]:(1+2*ZW a y)*|ZT a y|<=2*|ZT a y|) (C.hm.2.2.1 i i).1 aN J).trans_eq rr).trans (C.xv 4 (2*C.Cm) 2 hnp hle_p (by linarith only[C.xM]) Y));have p:|((W i (ZT a) y*(Z6 a.v y)⁻¹+ZT a y*W i (λz=>(Z6 a.v z)⁻¹) y)*Nw a y+ZT a y*(Z6 a.v y)⁻¹*W i (Nw a) y)*Ya a.v y i|<=20*(C.K0^4*PM a y):=by
  rw[cl];have f:|W i (ZT a) y*(Z6 a.v y)⁻¹+ZT a y*W i (λz=>(Z6 a.v z)⁻¹) y|<=(2*C.fK+C.Cm*C.fK)*‖y‖:=by
   rw[ec];refine aT (cc ?_ ?_)
   . rw[cl,ch (ds.mpr C.fC)];nlinarith only[(C.xa i).trans (c2 C.ft C.fs),C.Fd,ci (W i (ZT a) y)]
   . rw[cl];linarith only[c8 C.xW (C.hm.2.2.2 i).2 aN (c9 C.fs C.f7.le)]
  have j:|(W i (ZT a) y*(Z6 a.v y)⁻¹+ZT a y*W i (λz=>(Z6 a.v z)⁻¹) y)*Nw a y|<=(2*C.fK+C.Cm*C.fK)*C.Cm*(o y*YR a y):=(by rw[cl];exact (c8 f C.Fz aN (by have:=C.fs;have:=C.fL;have:=C.f7;exact J)).trans_eq (by rw[o];ring));have k:|ZT a y*(Z6 a.v y)⁻¹*W i (Nw a) y|<=2*C.fK*C.Cm*(o y*YR a y+‖y‖*o y*RF a y):=by rw[cl,cl,ch (ds.mpr C.fC)];exact (c8 C.xq (C.xr i) aN (by have:=C.fs;exact J)).trans_eq rr
  have c:=(c8 (aT (cc j k)) (C.hm.1 i).2 aN (by have:=C.fs;have:=C.fL;have:=C.fl;have:=C.FA;have:=C.f7;exact J)).trans_eq (by
   rw[o];ring:((2*C.fK+C.Cm*C.fK)*C.Cm*(o y*YR a y) +
   2*C.fK*C.Cm*(o y*YR a y+‖y‖*o y*RF a y))*(C.Cm*‖y‖) =
   C.Cm^2*(4*C.fK+C.Cm*C.fK)*(o y*(‖y‖*YR a y)) +
   (2*(C.Cm^2*C.fK))*(o y*(o y*RF a y)))
  have l:C.Cm^2*(4*C.fK+C.Cm*C.fK)<=10*C.K0^4:=(by have q:=c2 (by nlinarith only[C.fs,C.fL]:4*C.fK+C.Cm*C.fK<=5*(C.fK+C.Cm*C.fK)) (cv C.Cm);linarith only[q,d,(rr:C.Cm^2*(5*(C.fK+C.Cm*C.fK))=5*(C.Cm^2*(C.fK+C.Cm*C.fK)))]);linarith only[c,C.xv 4 (C.Cm^2*(4*C.fK+C.Cm*C.fK)) 10 hng1 hle_g1 l Y,C.xv 4 (2*(C.Cm^2*C.fK)) 2 hng2 hle_g2 (by linarith only[C.X4]) Y,b]
 have r:|ZT a y*(Z6 a.v y)⁻¹*Nw a y*W i (λz=>Ya a.v z i) y|<=2*(C.K0^4*PM a y):=(by rw[cl,cl,cl,ch (ds.mpr C.fC)];exact ((c8 (c8 C.xq C.Fz aN (by have:=C.fs;exact J)) (C.hm.2.2.1 i i).2 aN (by have:=C.fs;have:=C.fL;have:=C.f7;have:=C.fl;exact J)).trans_eq rr).trans (C.xv 4 (2*(C.Cm^2*C.fK)) 2 hng1 hle_g1 (by linarith only[C.X4]) Y));linarith only[aT (cc (aT (cc m n)) (aT (cc p r))),b]
lemma Kf {a:Z2}{y:X}(C:Ze a y): (∑i:T,∑j:T,YE a.v y i j*W i a.f0 y*W j a.fa y=(1+2*ZW a y)*E a.f0 y+Km a y)/\(|(1/2:O)*(a.f0 y)⁻¹*Km a y|<=20*C.K0^3*(o y*(‖y‖*YR a y)+‖y‖*|ZT a y|)):=by
 have b:0<=o y:=cv ‖y‖;set e:=o y*(‖y‖*YR a y);set f:=‖y‖*|ZT a y|;have g:0<=e:=C.fJ.2.1;have h:0<=f:=C.fJ.2.2.2.1;constructor
 . have k:∑i:T,∑j:T,YE a.v y i j*W i a.f0 y*W j a.fa y=(1+ZT a y)⁻¹*∑i:T,W i a.f0 y*(∑j:T,ZQ a.v y i j*W j a.fa y):=(by unfold YE;simp only[bK,eL,eJ];ring);rw[k];simp_rw[RG a C.fk C.F1];unfold E Km ZT Nw;simp only[eJ];field_simp[C.fe.ne'];ring
 . rw[cl,cl,cl,ch ph,ch (ds.mpr C.fp),ch (ds.mpr C.fe)];have l:(1/2:O)*(a.f0 y)⁻¹*(1+ZT a y)⁻¹<=1:=(by nlinarith only[C.FU,C.fG,ds.mpr C.fp,ds.mpr C.fe]);have c:0<=C.K0^3*(e+f):= c9 (C.F6 3) (cb g h);have m:|∑i:T,W i a.f0 y*((1+2*ZW a y)*ZT a y*V5 a.v y i+o y*W i (ZW a) y+(ZT a y/Z6 a.v y)*Nw a y*Ya a.v y i)|<=20*C.K0^3*(e+f):=by
    refine (So (M:=6*C.K0^3*(e+f)) λi=>?_).trans (by rw[ee 6,<-ee 3,ee 20];linarith only[c])
    rw[cl];have t:|(1+2*ZW a y)*ZT a y*V5 a.v y i|<=2*C.Cm*‖y‖*|ZT a y|:=(by rw[cl,cl,ch C.fr];have u:=(C.hm.1 i).1.trans (c2 C.ft (by linarith only[C.fL]));linarith only[c8 (by nlinarith only[C.F9,ci (ZT a y)]:(1+2*ZW a y)*|ZT a y|<=2*|ZT a y|) u aN J]);have w:|o y*W i (ZW a) y|<=o y*YR a y:=(by rw[cl,cg b];exact c2 (C.xs i) b);have p:|(ZT a y/Z6 a.v y)*Nw a y*Ya a.v y i|<=C.Cm^2*o y*YR a y:=(by rw[cl,cl,dE,cl,ch (ds.mpr C.fC)];have q:=c8 (c8 C.FD C.Fz aN Y) (C.hm.1 i).2 aN (by have:=C.fL;have:=C.f7;have:=C.fl;exact J);have r:0<=C.Cm^2*o y*YR a y:=c9 (c9 sN b) C.fl;linarith only[q,r,show 1/2*(C.Cm*‖y‖*YR a y)*(C.Cm*‖y‖)=1/2*(C.Cm^2*o y*YR a y) by rw[o];ring]);have s:=(C.xe i).trans (c2 C.ft C.fX)
    have d:=(c8 s ((aT (cc aL hJ)).trans (cc (cc t w) p)) aN (c9 C.fX C.f7.le)).trans_eq (by
     dsimp[e,f];ring:C.Fp*‖y‖*(2*C.Cm*‖y‖*|ZT a y|+o y*YR a y+C.Cm^2*o y*YR a y) =
     (2*C.Fp*C.Cm*‖y‖)*f+C.Fp*(1+C.Cm^2)*e)
    have x:2*C.Fp*C.Cm*‖y‖<=6*C.K0^3:=(by have :C.Fp*C.Cm<=C.K0^3:=(by linarith only[show C.Fp*C.Cm<=C.K0^2 by nlinarith only[C.FR,C.Fa,C.fX,C.fL],C.Fg]);nlinarith only[this,C.fU,c9 C.fX (by linarith only[C.fL]:0<=C.Cm)]);have q:C.Fp*(1+C.Cm^2)<=6*C.K0^3:=(by have n:1+C.Cm^2<=2*C.K0^2:=(by nlinarith only[C.Fa,C.fL,C.fw]);linarith only[c8 C.FR n J (by linarith only[C.fw]),C.F6 3]);rw[eb];linarith only[d,c3 x h,c3 q g]
   rw[<-ee];exact (c8 l m aN dY).trans (by rw[e9])
lemma NW {a:Z2}{y:X}(C:Ze a y): |Yx (ZW a) y+(1+ZT a y)⁻¹*E (ZT a) y|<=(10000*C.K0^5)*PM a y:=by
 have b:0<=o y:=cv ‖y‖;have ⟨hnu,hng1,hng2,hnp,hngp⟩:=C.fJ;have he:=C.xD;have ⟨fJ,_,_,_,hle_gp⟩:=C.xT;have m:0<=C.K0^5*PM a y:=c9 (C.F6 5) fJ;have n:C.K0^3<=C.K0^5:=(by linarith only[C.Ft,C.FT]);have s:C.fV<=C.K0^5:=(by linarith only[C.Fy,C.FE,C.Fg,C.Ft,C.FT]);have t:C.fK<=C.K0^5:=(by linarith only[C.Fv,C.FE,C.Fg,C.Ft,C.FT]);have c:=NI C;obtain ⟨g,h⟩:=Ml C;obtain ⟨v,r⟩:=Kf C;have k:Yx (ZW a) y+(1+ZT a y)⁻¹*E (ZT a) y=3*Rk a y-(1+ZT a y)⁻¹*(2*ZW a y*E (ZT a) y)+(ZT a y/(1+ZT a y))*(2*E (ZW a) y+o y*YA (ZW a) y)-(1+ZT a y)⁻¹*(∑i:T,W i (λz=>MQ a z i) y)-(1/2:O)*E (Rk a) y+(1/2:O)*(a.f0 y)⁻¹*(2*E (ZW a) y+Rk a y)*E a.f0 y-(1/2:O)*(a.f0 y)⁻¹*Km a y:=(by have w:=a.xy y C.fk C.F1;have p:=Ru a C.fk C.F1 C.FC;rw[g,v]at w;have l:(a.f0 y)⁻¹*(1+2*ZW a y)=1-(a.f0 y)⁻¹*(2*E (ZW a) y+Rk a y):=(by field_simp[C.fp.ne'];linarith[p]);have h1:(1+ZT a y)⁻¹*(3*(1+2*ZW a y)*(1+ZT a y)+2*(1+ZT a y)*E (ZW a) y+(1+2*ZW a y)*E (ZT a) y+(2*E (ZW a) y+o y*YA (ZW a) y))=3*(1+2*ZW a y)+4*E (ZW a) y+o y*YA (ZW a) y+(1+ZT a y)⁻¹*E (ZT a) y+(1+ZT a y)⁻¹*(2*ZW a y*E (ZT a) y)-(ZT a y/(1+ZT a y))*(2*E (ZW a) y+o y*YA (ZW a) y):=(by field_simp[C.fe.ne'];ring);have F:(1/2:O)*(a.f0 y)⁻¹*((1+2*ZW a y)*E a.f0 y)=(1/2:O)*(2*E (ZW a) y+2*(E (ZW a) y+∑i:T,∑j:T,y i*y j*W i (W j (ZW a)) y)+E (Rk a) y)-(1/2:O)*(a.f0 y)⁻¹*(2*E (ZW a) y+Rk a y)*E a.f0 y:=(by rw[<-ee,ee (1/2:O),l,mul_sub,ea,sub_mul,h];ring);have d:(1+ZT a y)⁻¹*(3*(1+2*ZW a y)*(1+ZT a y)+2*(1+ZT a y)*E (ZW a) y+(1+2*ZW a y)*E (ZT a) y+(2*E (ZW a) y+o y*YA (ZW a) y))+(1+ZT a y)⁻¹*(∑i:T,W i (λz=>MQ a z i) y)+(1/2:O)*(a.f0 y)⁻¹*((1+2*ZW a y)*E a.f0 y)+(1/2:O)*(a.f0 y)⁻¹*Km a y=3*a.f0 y:=(by linarith only[w]);rw[h1,F]at d;unfold Yx;linarith only[d,p]);rw[k];have f:o y*(‖y‖*YR a y)+‖y‖*|ZT a y|<=PM a y:=(by linarith only[he,hnu,hng2,hngp]);have G:|3*Rk a y|<=60*(C.K0^5*PM a y):=(by rw[cl,ch (Y:(0:O)<3)];exact (by linarith only[c]:3*|Rk a y|<=60*C.K0^3*_).trans (C.xv 5 (60*C.K0^3) 60 (cb hng1 hnp) f (by linarith only[n]) Y));have K:|(1+ZT a y)⁻¹*(2*ZW a y*E (ZT a) y)|<=3*(C.K0^5*PM a y):=(by rw[cl,cl,cl,ch (ds.mpr C.fe),ch p2,<-ee,<-ee];exact ((c8 (c8 (by linarith only[C.fG]:(1+ZT a y)⁻¹*2<=3) (C.xp.1.trans (c2 C.ft C.fu)) aN Y) C.Fw aN (by have:=C.fu;have:=C.f7;exact J)).trans_eq (by rw[o];ring)).trans (C.xv 5 (3*C.fV) 3 hngp hle_gp (by linarith only[s]) Y));have P:|(ZT a y/(1+ZT a y))*(2*E (ZW a) y+o y*YA (ZW a) y)|<=4*(C.K0^5*PM a y):=(by rw[cl,co,ch C.fe];have R:|ZT a y|/(1+ZT a y)<=2*C.fK*o y:=(by rw[dE,o];nlinarith only[C.FY,C.fG,ci (ZT a y)]);have x:|2*E (ZW a) y+o y*YA (ZW a) y|<=2*(‖y‖*YR a y+o y*RF a y):=(by rw[eb];exact aT (cc (by rw[cl,ch p2];linarith only[C.xi]) (by rw[cl,cg b];linarith only[c2 C.xE b,c9 b C.FA])));exact ((c8 R x aN (by have:=C.fs;exact J)).trans_eq rr).trans (C.xv 5 (4*C.fK) 4 (cb hng1 hng2) (by linarith only[he,hnu,hnp,hngp]) (by linarith only[t]) Y));have Z:|(1+ZT a y)⁻¹*(∑i:T,W i (λz=>MQ a z i) y)|<=300*(C.K0^5*PM a y):=(by rw[cl,ch (ds.mpr C.fe)];exact ((c8 (by linarith only[C.fG]:(1+ZT a y)⁻¹<=3/2) (NV C) aN Y).trans_eq (rr:3/2*(200*C.K0^4*PM a y)=(300*C.K0^4)*PM a y)).trans (C.xv 5 (300*C.K0^4) 300 fJ hJ (by linarith only[C.FT]) Y));have h0:|(1/2:O)*E (Rk a) y|<=400*(C.K0^5*PM a y):=by
  rw[cl,ch ph];have q:|E (Rk a) y|<=750*C.K0^4*PM a y :=
   (So (M:=250*C.K0^4*PM a y) λi=>by
    rw[cl];exact (c8 (C.F3 i) (Ny C i) aN C.f7.le).trans_eq (by dsimp[PM,QL];rw[o];ring)).trans_eq rr
  exact ((by linarith only[q]:1/2*|E (Rk a) y|<=(375*C.K0^4)*PM a y)).trans (C.xv 5 (375*C.K0^4) 400 fJ hJ (by linarith only[C.FT,C.F6 5]) Y)
 have h4:|(1/2:O)*(a.f0 y)⁻¹*(2*E (ZW a) y+Rk a y)*E a.f0 y|<=80*(C.K0^5*PM a y):=(by rw[cl,cl,cl,ch ph,ch (ds.mpr C.fp)];have e:o y<=1:=(by rw[o];nlinarith only[C.f7,C.fU]);have F:|2*E (ZW a) y+Rk a y|<=(2+20*C.K0^3)*(‖y‖*YR a y)+20*C.K0^3*(‖y‖*|ZT a y|):=(by rw[eb]at c;exact aT (by rw[cl,ch p2,ec];linarith only[C.xi,c,c2 (c5 (c9 C.f7.le C.fl) e) (by have:=C.fw;positivity:0<=20*C.K0^3)]));have h3:|E a.f0 y|<=3*C.Fp*o y:=C.Fh.trans (by rw[o];linarith only[c2 (by nlinarith only[C.f7,C.fU]:‖y‖^3<=‖y‖^2) (by linarith only[C.fX]:0<=3*C.Fp)]);have u:=(c8 (c8 (by linarith only[C.FU]:(1/2:O)*(a.f0 y)⁻¹<=1) F aN dY) h3 aN (by have:=C.fw;have:=C.f7;have:=C.fl;exact J)).trans_eq (rr:1*((2+20*C.K0^3)*(‖y‖*YR a y)+20*C.K0^3*(‖y‖*|ZT a y|))*(3*C.Fp*o y)=(3*C.Fp*(2+20*C.K0^3))*(o y*(‖y‖*YR a y))+(3*C.Fp*(20*C.K0^3)*o y)*(‖y‖*|ZT a y|));have A:3*C.Fp*(2+20*C.K0^3)<=80*C.K0^4:=(by have :2+20*C.K0^3<=22*C.K0^3:=(by linarith only[C.fw,C.FE,C.Fg]);nlinarith only[this,C.FR,C.fX,C.fw,C.FE,C.Fg]);have B:3*C.Fp*(20*C.K0^3)*o y<=80*C.K0^4:=(by have h5:3*C.Fp*(20*C.K0^3)<=80*C.K0^4:=(by nlinarith only[C.FR,C.fX,C.F6 3]);nlinarith only[h5,e,c9 (by linarith only[C.fX]:0<=3*C.Fp) (by have:=C.fw;positivity:0<=20*C.K0^3)]);exact u.trans (((cc (c3 A hng1) (c3 B hnp)).trans_eq (eb _ _ _).symm).trans (C.xv 5 (80*C.K0^4) 80 (cb hng1 hnp) f (by linarith only[C.FT]) Y)));have h6:|(1/2:O)*(a.f0 y)⁻¹*Km a y|<=20*(C.K0^5*PM a y):= r.trans (C.xv 5 (20*C.K0^3) 20 (cb hng1 hnp) f (by linarith only[n]) Y);rw[ee 10000];linarith only[(ck _ _).trans (cc (aT (cc ((ck _ _).trans (cc ((ck _ _).trans (cc (aT (cc ((ck _ _).trans (cc G K)) P)) Z)) h0)) h4)) h6),m]
def K1 (a:Z2){Cm fV fK Fp:O}(fL:1<=Cm)(fu:0<=fV)(fs:0<=fK)(fX:0<=Fp)(c:C8 (ZT a) (gi 0 a.f8)){y:X}(f7:0<‖y‖)(fU:‖y‖<=1)(e:‖y‖<=a.f8/4)(b:‖y‖<=1/(4*(fV+Fp+1)))(xp:|ZW a y|<=fV*‖y‖^2/\(∀i:T,|W i (ZW a) y|<=fV*‖y‖^2)/\(∀i j:T,|W i (W j (ZW a)) y|<=fV*‖y‖^2))(FY:|ZT a y|<=fK*‖y‖^2)(xa:∀i:T,|W i (ZT a) y|<=fK*‖y‖^2)(d:|a.f0 y-1|<=Fp*‖y‖^2)(xe:∀i:T,|W i a.f0 y|<=Fp*‖y‖^2)(hm:(∀j:T,|V5 a.v y j|<=Cm*‖y‖^2 /\ |Ya a.v y j|<=Cm*‖y‖) /\ |Vm a.v y|<=Cm*‖y‖^2/\(∀i j:T,|W i (λz=>V5 a.v z j) y|<=Cm*‖y‖ /\ |W i (λz=>Ya a.v z j) y|<=Cm)/\(∀i:T,|W i (Vm a.v) y|<=Cm*‖y‖ /\ |W i (λz=>(Z6 a.v z)⁻¹) y|<=Cm)): Ze a y:=by
 let K0:O:=1+Cm+fV+fK+Fp;have fk:y∈gi (0:X) a.f8:=(by rw[gg,gk];linarith[a.f9]);have F1:y≠0:=nQ f7;have xB:=Sc a.v y (by linarith[a.fi,VP a.v]);have fC:0<Z6 a.v y:=dh Y xB.1;have fe:0<1+ZT a y:=ZF _;have ft:‖y‖^2<=‖y‖:=(by nlinarith only[f7,fU]);have k:|ZW a y|<=1/4:=(xp.1.trans (c2 ft fu)).trans ((c2 b fu).trans (by rw[dH,dB J Y];linarith));have l:|a.f0 y-1|<=1/4:=(d.trans (c2 ft fX)).trans ((c2 b fX).trans (by rw[dH,dB J Y];linarith));have fp:0<a.f0 y:=(by linarith[(aM l).1]);have fw:1<=K0:=(by dsimp[K0];linarith);have fl:0<=YR a y:=(ev λ_ _=>aN);have F3:∀i:T,|y i|<=‖y‖:=(λi=>aG _ ▸ gm y i)
 have g:∀f:Q,|E f y|<=‖y‖*∑i:T,|W i f y|:=λf=>by
  unfold E
  calc
   |∑i:T,y i*W i f y|<=∑i:T,|y i*W i f y|:=en _ _
   _<=∑i:T,‖y‖*|W i f y|:=eu λi _=>by rw[cl];exact c3 (F3 i) aN
   _=‖y‖*∑i:T,|W i f y|:=by rw[<-eG]
 have m:C7 (Z6 a.v):= (gR.add (gR.mul (innerSL O a.v).contDiff)).add (gR.mul Z3);have fy:DA (λz=>(Z6 a.v z)⁻¹) y:=((dF m) y).inv fC.ne';have fT:=Qk a fk F1;have h:=c.contDiffAt (mN gf fk)
 exact {
  Cm:=Cm,fV:=fV,fK:=fK,Fp:=Fp,K0:=K0
  fk:=fk,F1:=F1,f7:=f7,fU:=fU
  fL:=fL,fu:=fu,fs:=fs,fX:=fX
  xB:=xB,fC:=fC
  Fd:=(dq fC Y).mpr (by linarith[xB.1])
  FV:=SC _,fe:=fe
  fG:=(dq fe Y).mpr (by linarith[SC (L a.v y)])
  xK:=V3 _,xp:=xp,FY:=FY,xa:=xa,xe:=xe
  Fm:=by linarith[(aM k).1],F9:=by linarith[(aM k).2]
  FC:=by linarith[(aM k).1]
  fp:=fp,FU:=(dq fp Y).mpr (by linarith[(aM l).1])
  hm:=hm,xA:=rfl,fw:=fw
  Fa:=by dsimp[K0];linarith,Fy:=by dsimp[K0];linarith
  Fv:=by dsimp[K0];linarith,FR:=by dsimp[K0];linarith
  FE:=by simpa using cB fw (Y:1<=2)
  Fg:=cB fw (Y:2<=3)
  Ft:=cB fw (Y:3<=4)
  FT:=cB fw (Y:4<=5)
  fl:=fl
  FA:=ev λ_ _=>ev λ_ _=>aN
  Fu:=ev λ_ _=>aN
  xs:=λi=>et (f:=λj=>|W j (ZW a) y|) (λ_ _=>aN) (eE i)
  xI:=λi=>et (f:=λj=>|W j (ZT a) y|) (λ_ _=>aN) (eE i)
  F3:=F3,xi:=g (ZW a),Fw:=g (ZT a)
  xE:=(en _ _).trans (eu λi _=>et (f:=λj=>|W i (W j (ZW a)) y|) (λ_ _=>aN) (eE i))
  Fh:=(g a.f0).trans (by
   calc
    ‖y‖*∑i:T,|W i a.f0 y|<=‖y‖*∑_i:T,(Fp*‖y‖^2):=
     c2 (eu λi _=>xe i) f7.le
    _=3*Fp*‖y‖^3:=by simp only[ey,eD,eI,eK,eO];ring)
  FB:=(eu λi _=>xp.2.1 i).trans_eq (by simp only[ey,eD,eI,eK,eO];ring)
  xj:=by
   calc
    |Kn a y|<=∑j:T,|V5 a.v y j*W j (ZW a) y|:=en _ _
    _<=∑j:T,(Cm*o y)*|W j (ZW a) y|:=eu λj _=>by rw[cl];exact c3 (hm.1 j).1 aN
    _=Cm*o y*YR a y:=by rw[<-eG]
  Fz:=by
   calc
    |Nw a y|<=∑j:T,|Ya a.v y j*W j (ZW a) y|:=en _ _
    _<=∑j:T,(Cm*‖y‖)*|W j (ZW a) y|:=eu λj _=>by rw[cl];exact c3 (hm.1 j).2 aN
    _=Cm*‖y‖*YR a y:=by rw[<-eG]
  xk:=by
   have q:Ng a y<=fV*‖y‖^2*YR a y:=by
    calc
     ∑j:T,(W j (ZW a) y)^2=∑j:T,|W j (ZW a) y| * |W j (ZW a) y| :=
      sC λj _=>by rw[<-sq,cu]
     _<=∑j:T,(fV*‖y‖^2)*|W j (ZW a) y|:=eu λj _=>c3 (xp.2.1 j) aN
     _=fV*‖y‖^2*YR a y:=by rw[<-eG]
   linarith only[q,c9 (c9 fu (cv ‖y‖)) fl]
  ft:=ft,FQ:=gf.inter gW,xz:=⟨fk,F1⟩
  fT:=fT,fy:=fy
  FF:=((gJ _).add (dA h)).inv fe.ne'
  xg:=λj=>by
   rw[show (λz=>V5 a.v z j)=λz=>(⟪a.v,z⟫+2*⟪a.v,z⟫^2-o a.v*o z)*(Z6 a.v z)⁻¹*z j-((1+⟪a.v,z⟫)*o z)*(Z6 a.v z)⁻¹*a.v j from funext λz=>by
    unfold V5;simp only[gp,gn,eL,dE]]
   have p:=(innerSL O a.v).differentiableAt (x:=y);have n:=(Zi y).differentiableAt;exact ((((p.add ((p.pow 2).const_mul 2)).sub (n.const_mul _)).mul fy).mul (dP j)).sub ((((gJ _).add p).mul n).mul fy |>.mul_const _)
  x7:=by rw[show Vm a.v=λz=>(o a.v*o z-⟪a.v,z⟫^2)*(Z6 a.v z)⁻¹ from funext λz=>by unfold Vm;rw[dE]];exact (((Zi y).differentiableAt.const_mul _).sub ((innerSL O a.v).differentiableAt.pow 2)).mul fy
  FW:=λj=>(dP j).comp y ((((gJ _).add ((innerSL O a.v).differentiableAt.const_mul 2)).smul gK).sub ((Zi y).differentiableAt.smul (gJ _)))
  fM:=λj=>(dA (Zo fT j))
  xc:=(dA fT),Fe:=(dA h)
 }
lemma Pk (a:Z2): Nonempty Zt:=by
 obtain ⟨fV,fu,m⟩:=MJ a 2;have g:C8 (ZT a) (gi 0 a.f8):= (YP.comp_contDiffOn (ZJ a.v)).mono (gb a.fi);obtain ⟨fK,fs,k⟩:=Ym a.f9 g (YH a.v) 1 2;obtain ⟨Fp,fX,l⟩:=Ym a.f9 (a.ff.sub gT) (Vo a) 1 2;obtain ⟨z,fL,q⟩:=Nv a.v;let d:O:=min (a.f8/4) (min 1 (1/(4*(fV+Fp+1))));have j:0<d:=dk (by linarith[a.f9]) (dk e0 J);let e:O:=min a.f8 (4*d);have b:e<=a.f8:=dn _ _;let K0:O:=1+z+fV+fK+Fp;let fb:O:=10000*K0^5
 refine ⟨⟨a.v,e,dk a.f9 V,b.trans a.fi,ZW a,λy A s=>Qk a (gb b A) s,λt=>by
  obtain ⟨C,x5,r⟩:=MJ a t;exact ⟨C,x5,λy n u=>r y n (u.trans (by linarith[b]))⟩,
  fb,by dsimp[fb,K0];positivity,λy f7 w=>?_⟩⟩
 have c:‖y‖<=d:=(by have :e<=4*d:=dp _ _;linarith);have f:‖y‖<=a.f8/4:=c.trans (dn _ _);have fk:y∈gi (0:X) a.f8:=by rw[gg,gk];linarith[a.f9]
 let C:=K1 a fL fu fs fX g f7 (c.trans ((dp _ _).trans (dn _ _))) f (c.trans ((dp _ _).trans (dp _ _))) (m y f7 f) (by simpa[Zm] using k [] ss y V) (λi=>by simpa[Zu,Zm] using k [i] ss y V) (by simpa[Zm] using l [] ss y V) (λi=>by
  have x:=l [i] ss y V;simp only[Zu,Zm]at x;rwa[YS (dA (a.ff.contDiffAt (mN gf fk))) (gJ _),ZA,dV]at x)
  (q y (by linarith[a.fi]))
 have p:C.K0=K0:=rfl;have h:=NW C;rw[p]at h;exact h.trans_eq (by dsimp[fb,PM,YR,RF,PB,ZT];ring)
lemma Vc {f:Q}(a:C7 f)(i:T): C7 (W i f):= (a.fderiv_right ss).clm_apply gR
lemma Zw {x:X}(b:x≠0)(a:O): C9 (λy:X=>‖y‖^a) x:=by have c:(λy:X=>‖y‖^a)=λy=>(o y)^(a/2):= (funext λy=>(by rw[o,<-ax ‖y‖ 2,<-aD (d8 y)];congr 1;ring));rw[c];have d:o x≠0:=(by rw[o];exact ii 2 (nZ b));exact (aq (p:=a/2) d).comp x Z3.contDiffAt
lemma VM {x:X}(b:x≠0)(a:O)(i:T): W i (λy:X=>‖y‖^a) x=a*‖x‖^(a-2)*x i:=by have e:(λy:X=>‖y‖^a)=λy=>(o y)^(a/2):= (funext λy=>(by rw[o,<-ax ‖y‖ 2,<-aD (d8 y)];congr 1;ring));rw[e];have c:0<o x:=(by rw[o];exact cw (nP b));have f:=(Real.hasDerivAt_rpow_const (p:=a/2) (gx c.ne')).comp_hasFDerivAt x (Zi x);change (fderiv O ((λt:O=>t^(a/2)) ∘ o) x) (es i)=_;rw[f.fderiv];simp only[b9,eL,bh,b5,conj_trivial];have d:(o x)^(a/2-1)=‖x‖^(a-2):=(by rw[o,<-ax ‖x‖ 2,<-aD (d8 x)];congr 1;ring);rw[d];ring
lemma YY {R a:O}(hR:0<=R)(c:R<=a){g:O->O}(b:Continuous g)(d:∀t,R<=|t|->g t=0): (∫ t in (-R)..R,g t)=∫ t in (-a)..a,g t:=by
 have h1:(∫ t in (-a)..(-R),g t)=0:=by
  rw[a9 (g:=λ_=>(0:O)) λt e=>by
   rw[g3 V]at e;exact d t (by rw[abs_of_nonpos (by linarith[e.2])];linarith[e.2])]
  simp
 have h2:(∫ t in R..a,g t)=0:=by
  rw[a9 (g:=λ_=>(0:O)) λt e=>by
   rw[g3 c]at e;exact d t (by rw[cg (by linarith[e.1])];linarith[e.1])]
  simp
 have ha:=a5 (b.intervalIntegrable (μ:=volume) (-a) (-R)) (b.intervalIntegrable (μ:=volume) (-R) R);have hb:=a5 (b.intervalIntegrable (μ:=volume) (-a) R) (b.intervalIntegrable (μ:=volume) R a);linarith
lemma V9 {R a:O}(d:0<=R)(c:R<=a){f:Q}(e:Continuous f)(b:∀x:X,R<=‖x‖->f x=0): Z4 R f=Z4 a f:=by
 have l:∀g j k:O,(R<=|g| \/ R<=|j| \/ R<=|k|)->f (Zr g j k)=0:=by
  intro g j k h;apply b;have n:o (Zr g j k)=g^2+j^2+k^2:=(by rw[Zy];simp);have p:R^2<=‖Zr g j k‖^2:=by
   rw[<-o,n];rcases h with h0 | y | w <;> nlinarith[cu g,cu j,cu k]
  exact cx p (d8 _)
 unfold Z4;have w:∀g j:O,(∫ k in (-R)..R,f (Zr g j k))=∫ k in (-a)..a,f (Zr g j k):= (λg j=>YY d c (e.comp (V8 g j)) λk t=>l g j k (gy (gy t)));simp_rw[w];have r:∀g:O,Continuous (λj:O=>∫ k in (-a)..a,f (Zr g j k)):= (λg=>a3 (f:=λj k=>f (Zr g j k)) (e.comp (Vi g)) (-a) a)
 have y:∀g:O,(∫ j in (-R)..R,∫ k in (-a)..a,f (Zr g j k))=∫ j in (-a)..a,∫ k in (-a)..a,f (Zr g j k):= λg =>
  YY d c (r g) λj u=>by simp[λk=>l g j k (gy (gx u))]
 simp_rw[y];have m:Continuous (λq:(O × O) × O=>f (Zr q.1.1 q.1.2 q.2)):=
  e.comp ((bo 2 (λ_:T=>O)).comp (gI λi=>by
   fin_cases i
   . exact gG.comp gG
   . exact gH.comp gG
   . exact gH))
 have s:Continuous (λg:O=>∫ j in (-a)..a,∫ k in (-a)..a,f (Zr g j k)):= a3 (a3 m (-a) a) (-a) a
 exact YY d c s λg v=>by simp[λj k=>l g j k (gx v)]
def Rn (a b:O): X:=Zr (sin a*cos b) (sin a*sin b) (cos a)
def YV (h:Q): O:=∫ θ in (0:O)..Pi,∫ φ in (-Pi)..Pi,sin θ*h (Rn θ φ)
lemma N6 (a b:O): o (Rn a b)=1:=by rw[Zy];simp only[Rn,RY,RX,QR];nlinarith[aZ b,aZ a]
lemma Mg (a b:O): ‖Rn a b‖=1:=by have h:=N6 a b;rw[o]at h;nlinarith[d8 (Rn a b),cv (‖Rn a b‖-1)]
lemma Mo:Continuous (λp:O × O=>Rn p.1 p.2):=
 (bo 2 (λ_:T=>O)).comp (gI λi=>by
  fin_cases i
  . exact (aX.comp gG).mul (aY.comp gH)
  . exact (aX.comp gG).mul (aX.comp gH)
  . exact aY.comp gG)
lemma Y9 {a b c d:O}(e:a<=b)(f:c<=d){g:O × O->O}(h:Continuous g): (∫ x in a..b,∫ y in c..d,g (x,y))=∫ y in c..d,∫ x in a..b,g (x,y):=by have i:Integrable g ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))):=(by rw[Measure.prod_restrict];exact (h.continuousOn.integrableOn_compact (g7.prod g7)).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self));simp_rw[ab e,ab f];exact MeasureTheory.integral_integral_swap i
lemma PY {R:O}(c:0<R){g:O × O->O}(b:Continuous g)(a:∀p:O × O,R^2<=p.1^2+p.2^2->g p=0): (∫ x in (-R)..R,∫ y in (-R)..R,g (x,y))=∫ φ in (-Pi)..Pi,∫ ρ in (0:O)..R,ρ*g (ρ*cos φ,ρ*sin φ):=by
 have v : -R<=R:=V;have u : -Pi<=Pi:=(by linarith[aV]);have r:iP (Icc (-R) R ×ˢ Icc (-R) R):= g7.prod g7
 have i:Integrable g volume:=b.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact r λp q=>by
  by_contra n;simp only[Set.mem_prod,Set.mem_Icc,iy,eg]at n;exact q (a p (by rcases n with (h | h) | (h | h) <;> nlinarith[cv p.1,cv p.2])))
 have m:∀(h:O->O),(∀t,R<=|t|->h t=0)->(∫ t in (-R)..R,h t)=∫ t,h t:=λh M=>by
  rw[ab v]
  exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero λt F=>by
   apply M;simp only[Set.mem_Ioc,iy,not_lt,eg]at F
   rcases F with j | j <;> [rw[abs_of_nonpos V];rw[ch V]] <;> linarith
 have G:(∫ x in (-R)..R,∫ y in (-R)..R,g (x,y))=∫ p:O × O,g p:=by
  have s:(∫ p:O × O,g p)=∫ x:O,∫ y:O,g (x,y):= MeasureTheory.integral_prod g i
  rw[s,m _ (λx hx=>by
   have w:∀y,g (x,y)=0:=(λy=>a (x,y) (by nlinarith[cu x,cv y]));simp[w])]
  exact MeasureTheory.integral_congr_ae (eT λx=>m _ λy hy=>a (x,y) (by nlinarith[cu y,cv x]))
 rw[G,<-integral_comp_polarCoord_symm g,polarCoord_target];have d:Continuous (λp:O × O=>p.1*g (p.1*cos p.2,p.1*sin p.2)):= gG.mul (b.comp ((gG.mul (aY.comp gH)).prodMk (gG.mul (aX.comp gH))));have e:IntegrableOn (λp:O × O=>p.1•g (polarCoord.symm p)) (Ioi 0 ×ˢ Ioo (-Pi) Pi) (volume.prod volume):=by
  have j:IntegrableOn (λp:O × O=>p.1*g (p.1*cos p.2,p.1*sin p.2)) (Icc 0 R ×ˢ Icc (-Pi) Pi) (volume.prod volume):= d.continuousOn.integrableOn_compact (g7.prod g7);rw[<-integrable_indicator_iff (measurableSet_Ioi.prod measurableSet_Ioo)];have z:(Ioi 0 ×ˢ Ioo (-Pi) Pi).indicator (λp:O × O=>p.1•g (polarCoord.symm p))=(Ioi 0 ×ˢ Ioo (-Pi) Pi).indicator ((Icc 0 R ×ˢ Icc (-Pi) Pi).indicator (λp:O × O=>p.1*g (p.1*cos p.2,p.1*sin p.2))):=by
   ext p;by_cases q:p∈Ioi 0 ×ˢ Ioo (-Pi) Pi
   . rw[g0 q,g0 q];by_cases l:p.1<=R
     . rw[g0 (show p∈Icc 0 R ×ˢ Icc (-Pi) Pi from ⟨⟨q.1.le,l⟩,⟨q.2.1.le,q.2.2.le⟩⟩)];rfl
     . push Not at l;rw[eZ (λh=>l.not_ge h.1.2)];have K:(p.1*cos p.2)^2+(p.1*sin p.2)^2=p.1^2:=(by nlinarith[aZ p.2]);change p.1*g (p.1*cos p.2,p.1*sin p.2)=0;rw[a _ nl,e5]
   . simp[eZ q]
  rw[z];exact ((integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr j).indicator (measurableSet_Ioi.prod measurableSet_Ioo)
 rw[show (volume:Measure (O × O))=volume.prod volume from Measure.volume_eq_prod O O,MeasureTheory.setIntegral_prod _ e];have k:∀ ρ:O,(∫ φ in Ioo (-Pi) Pi,ρ•g (polarCoord.symm (ρ,φ)))=∫ φ in (-Pi)..Pi,ρ*g (ρ*cos φ,ρ*sin φ):= (λρ=>(by rw[ab u,MeasureTheory.integral_Ioc_eq_integral_Ioo];rfl));simp_rw[k];have f:(∫ ρ in Ioi (0:O),∫ φ in (-Pi)..Pi,ρ*g (ρ*cos φ,ρ*sin φ))=∫ ρ in (0:O)..R,∫ φ in (-Pi)..Pi,ρ*g (ρ*cos φ,ρ*sin φ):=by
  rw[ab c.le,<-iJ measurableSet_Ioi,<-iJ measurableSet_Ioc];congr 1;ext ρ;by_cases j:ρ∈Ioc (0:O) R
  . rw[g0 j,g0 (show ρ∈Ioi (0:O) from j.1)]
  . rw[eZ j];by_cases B:ρ∈Ioi (0:O)
    . rw[g0 B];have l:R<ρ:=by simp only[Set.mem_Ioc,iy,not_lt,eg]at j;exact j.resolve_left (eg.mpr B)
      have w:∀ φ,g (ρ*cos φ,ρ*sin φ)=0:=λφ =>
       a _ (by dsimp only;have A:(ρ*cos φ)^2+(ρ*sin φ)^2=ρ^2:=(by nlinarith[aZ φ]);rw[A];nlinarith)
      simp[w]
    . rw[eZ B]
 rw[f];exact Y9 c.le u d
lemma Nc {R:O}(d:0<R){f:Q}(c:Continuous f)(b:∀x0 x1 x2:O,R^2<=x0^2+x1^2+x2^2->f (Zr x0 x1 x2)=0)(a:O): (∫ x2 in (-R)..R,∫ ρ in (0:O)..R,ρ*f (Zr (ρ*cos a) (ρ*sin a) x2))=∫ r in (0:O)..R,∫ θ in (0:O)..Pi,r^2*sin θ*f (r•Rn θ a):=by
 have x : -Pi<=Pi:=(by linarith[aV]);let l:O × O->O:=(λq=>if 0<=q.2 then q.2*f (Zr (q.2*cos a) (q.2*sin a) q.1) else 0);have m:Continuous (λq:O × O=>Zr (q.2*cos a) (q.2*sin a) q.1):=
  (bo 2 (λ_:T=>O)).comp (gI λi=>by
   fin_cases i
   . exact gH.mul gq
   . exact gH.mul gq
   . exact gG)
 have j:Continuous l:=Continuous.if_le (gH.mul (c.comp m)) gq gq gH (λq F=>by simp[<-F])
 have n:∀q:O × O,R^2<=q.1^2+q.2^2->l q=0:=λq F=>by
  dsimp[l];split_ifs with h
  . have :(q.2*cos a)^2+(q.2*sin a)^2+q.1^2=q.1^2+q.2^2:=(by nlinarith[aZ a]);rw[b _ _ _ V,e5]
  . rfl
 have G:(∫ x2 in (-R)..R,∫ ρ in (0:O)..R,ρ*f (Zr (ρ*cos a) (ρ*sin a) x2))=∫ x2 in (-R)..R,∫ ρ in (-R)..R,l (x2,ρ):=by
  refine a9 λx2 _=>?_
  have v:(∫ ρ in (-R)..0,l (x2,ρ))=0:=by
   rw[a9 (g:=λ_=>(0:O)) λρ u=>by
    rw[g3 V]at u
    dsimp[l];split_ifs with h
    . have :ρ=0:=dj u.2 h;simp[this]
    . rfl]
   simp
  have w:(∫ ρ in (0:O)..R,ρ*f (Zr (ρ*cos a) (ρ*sin a) x2))=∫ ρ in (0:O)..R,l (x2,ρ):=
   a9 λρ u=>by rw[g3 d.le]at u;dsimp[l];rw[hT u.1]
  have s:=a5 ((j.comp ((gq (y:=x2)).prodMk gF)).intervalIntegrable (μ:=volume) (-R) 0) ((j.comp ((gq (y:=x2)).prodMk gF)).intervalIntegrable (μ:=volume) 0 R);dsimp only [Function.comp_apply,id_eq]at s;linarith
 rw[G,PY d j n];have e:Continuous (λp:O × O=>p.2*l (p.2*cos p.1,p.2*sin p.1)):= gH.mul (j.comp ((gH.mul (aY.comp gG)).prodMk (gH.mul (aX.comp gG))));rw[Y9 x d.le e];refine a9 λr A=>?_
 rw[g3 d.le]at A;have v:(∫ θ in (-Pi)..0,r*l (r*cos θ,r*sin θ))=0:=by
  rw[a9 (g:=λ_=>(0:O)) λθ k=>by
   rw[g3 (by linarith[aV])]at k;have t:sin θ<=0:=by
    rcases di k.2 with rfl | B
    . simp
    . rcases di k.1 with rfl | K
      . simp
      . have:=Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr B) V;rw[Real.sin_neg]at this;linarith
   dsimp[l];split_ifs with h
   . have :r*sin θ=0:=dj (mul_nonpos_of_nonneg_of_nonpos A.1 t) h;rw[this,e6,e5]
   . rw[e5]]
  simp
 have w:(∫ θ in (0:O)..Pi,r*l (r*cos θ,r*sin θ))=∫ θ in (0:O)..Pi,r^2*sin θ*f (r•Rn θ a):=by
  refine a9 λθ k=>?_
  rw[g3 aV.le]at k;have t:0<=sin θ:=i4 k.1 k.2;have z:Zr (r*sin θ*cos a) (r*sin θ*sin a) (r*cos θ)=r•Rn θ a:=(by ext i;fin_cases i <;> simp[Rn,Zr] <;> ring);dsimp[l];rw[hT (c9 A.1 t),z];ring
 have s:=a5 ((e.comp (gF.prodMk (gq (y:=r)))).intervalIntegrable (μ:=volume) (-Pi) 0) ((e.comp (gF.prodMk (gq (y:=r)))).intervalIntegrable (μ:=volume) 0 Pi);dsimp only [Function.comp_apply,id_eq]at s;linarith
lemma Nj {R:O}(c:0<R){f:Q}(a:Continuous f)(b:∀x0 x1 x2:O,R^2<=x0^2+x1^2+x2^2->f (Zr x0 x1 x2)=0): Z4 R f=∫ φ in (-Pi)..Pi,∫ x2 in (-R)..R,∫ ρ in (0:O)..R,ρ*f (Zr (ρ*cos φ) (ρ*sin φ) x2):=by
 have d : -R<=R:=V;have l : -Pi<=Pi:=(by linarith[aV]);have e:Z4 R f=∫ x2 in (-R)..R,∫ x0 in (-R)..R,∫ x1 in (-R)..R,f (Zr x0 x1 x2):=by
  unfold Z4;have j:∀x0∈uIcc (-R) R,(∫ x1 in (-R)..R,∫ x2 in (-R)..R,f (Zr x0 x1 x2))=∫ x2 in (-R)..R,∫ x1 in (-R)..R,f (Zr x0 x1 x2):= (λx0 _=>Y9 d d (a.comp (Vi x0)));rw[a9 j];have k:Continuous (λq:(O × O) × O=>f (Zr q.1.1 q.2 q.1.2)):=
   a.comp ((bo 2 (λ_:T=>O)).comp (gI λi=>by
    fin_cases i
    . exact gG.comp gG
    . exact gH
    . exact gH.comp gG))
  exact Y9 d d (a3 (f:=λ(p:O × O) (x1:O)=>f (Zr p.1 x1 p.2)) k (-R) R)
 have g:∀x2:O,(∫ x0 in (-R)..R,∫ x1 in (-R)..R,f (Zr x0 x1 x2))=∫ φ in (-Pi)..Pi,∫ ρ in (0:O)..R,ρ*f (Zr (ρ*cos φ) (ρ*sin φ) x2):= λx2 =>
  PY c (a.comp ((bo 2 (λ_:T=>O)).comp (gI λi=>by
   fin_cases i <;> [exact gG;exact gH;exact gq])))
   (λp hp=>b p.1 p.2 x2 (by nlinarith[cv x2]))
 rw[e];simp_rw[g];have h:Continuous (λq:(O × O) × O=>q.2*f (Zr (q.2*cos q.1.2) (q.2*sin q.1.2) q.1.1)):=
  gH.mul (a.comp ((bo 2 (λ_:T=>O)).comp (gI λi=>by
   fin_cases i
   . exact gH.mul (aY.comp (gH.comp gG))
   . exact gH.mul (aX.comp (gH.comp gG))
   . exact gG.comp gG)))
 exact Y9 d l (a3 (f:=λ(p:O × O) (ρ:O)=>ρ*f (Zr (ρ*cos p.2) (ρ*sin p.2) p.1)) h 0 R)
lemma RU:Continuous (λq:O × (O × O)=>q.1•Rn q.2.1 q.2.2):=by
 have a:(λq:O × (O × O)=>q.1•Rn q.2.1 q.2.2)=λq=>Zr (q.1*(sin q.2.1*cos q.2.2)) (q.1*(sin q.2.1*sin q.2.2)) (q.1*cos q.2.1):=(by funext q;ext i;fin_cases i <;> simp[Rn,Zr]);rw[a]
 exact (bo 2 (λ_:T=>O)).comp (gI λi=>by
  fin_cases i
  . exact gG.mul ((aX.comp (gG.comp gH)).mul (aY.comp (gH.comp gH)))
  . exact gG.mul ((aX.comp (gG.comp gH)).mul (aX.comp (gH.comp gH)))
  . exact gG.mul (aY.comp (gG.comp gH)))
lemma UU {R:O}(c:0<R){f:Q}(a:Continuous f)(b:∀x:X,R<=‖x‖->f x=0): Z4 R f=∫ r in (0:O)..R,r^2*YV (λu=>f (r•u)):=by
 have k : -Pi<=Pi:=(by linarith[aV]);have d:∀m n l:O,R^2<=m^2+n^2+l^2->f (Zr m n l)=0:=(λm n l h=>b _ (cx (by rw[<-o,Zy];simpa using h) (d8 _)));have i:Continuous (λq:(O × O) × O=>q.1.2^2*sin q.2*f (q.1.2•Rn q.2 q.1.1)):= ((gH.comp gG).pow 2 |>.mul (aX.comp gH)).mul (a.comp (RU.comp ((gH.comp gG).prodMk (gH.prodMk (gG.comp gG)))))
 calc
  Z4 R f
   = ∫ g in (-Pi)..Pi,∫ l in (-R)..R,∫ ρ in (0:O)..R,ρ*f (Zr (ρ*cos g) (ρ*sin g) l):= Nj c a d
  _=∫ g in (-Pi)..Pi,∫ r in (0:O)..R,∫ e in (0:O)..Pi,r^2*sin e*f (r•Rn e g):= a9 λg _=>Nc c a d g
  _=∫ r in (0:O)..R,∫ g in (-Pi)..Pi,∫ e in (0:O)..Pi,r^2*sin e*f (r•Rn e g):= Y9 k c.le (a3 (f:=λ(p:O × O) (e:O)=>p.2^2*sin e*f (p.2•Rn e p.1)) i 0 Pi)
  _=∫ r in (0:O)..R,r^2*YV (λu=>f (r•u)):=by
   refine a9 λr _=>?_
   have j:Continuous (λp:O × O=>r^2*sin p.2*f (r•Rn p.2 p.1)):= (gq.mul (aX.comp gH)).mul (a.comp (RU.comp (gq.prodMk (gH.prodMk gG))))
   calc
    (∫ g in (-Pi)..Pi,∫ e in (0:O)..Pi,r^2*sin e*f (r•Rn e g))
     = ∫ e in (0:O)..Pi,∫ g in (-Pi)..Pi,r^2*sin e*f (r•Rn e g):= Y9 k aV.le j
    _=∫ e in (0:O)..Pi,r^2*(∫ g in (-Pi)..Pi,sin e*f (r•Rn e g)):=
     a9 λe _=>by
      rw[<-a6]
      exact a9 λg _=>ee _ _ _
    _=r^2*YV (λu=>f (r•u)):=by unfold YV;exact a6 _ _
def Z5 (x:X): O:=if x=0 then 0 else ‖x‖^(-3:O)
def wt (γ:O)(x:X): O:=if x=0 then 0 else ‖x‖^(-(3+2*γ))
def A0 (a R:O)(f:Q): Prop:=C7 f/\∀x:X,‖x‖<=a\/R<=‖x‖->f x=0
lemma NS {x:X}(b:x≠0)(a:O): E (λy:X=>‖y‖^a) x=a*‖x‖^a:=by unfold E;simp_rw[VM b a];have c:∑i:T,x i*(a*‖x‖^(a-2)*x i)=a*‖x‖^(a-2)*o x:=(by rw[Zy];simp only[eJ];ring);rw[c,o,<-ax ‖x‖ 2,ee,<-aC (nP b)];simp
lemma NR {x:X}(c:x≠0)(b:O)(a:T): S a (λy:X=>‖y‖^b) x=0:=by fin_cases a <;> (simp only[S,VM c b];ring)
lemma MK {f g:Q}{x:X}(a:DA f x)(b:DA g x): E (λy=>f y*g y) x=E f x*g x+f x*E g x:=by unfold E;simp_rw[Z8 a b];simp only[eJ];ring
lemma YL {a:O}{f:Q}{x:X}(h:∀y∈gi x a,f y=0)(fc:0<a)(i:T): W i f x=0:=by rw[Z1 (eS (gc x fc) h),ZA]
lemma A0.fg {a R:O}(fc:0<a){f:Q}(b:A0 a R f)(i:T): A0 a R (W i f):=by
 refine ⟨Vc b.1 i,λx t=>?_⟩
 by_cases c:‖x‖<a\/R<‖x‖
 . rcases c with j | k
   . exact YL (λy l=>b.2 y (gx (by rw[gg,gl]at l;linarith[d6 y x]))) (dQ.mpr j) i
   . exact YL (λy l=>b.2 y (gy (by rw[gg,dist_comm,gl]at l;linarith[d6 x y]))) (dQ.mpr k) i
 . have e:iL (W i f) x:=(cA (Vc b.1 i).continuous);rcases t with q | r
   . have p:‖x‖=a:=dj q (not_lt.mp (λh=>c (gx h)));let d:ℕ->X:=(λn=>(1-((n:O)+2)⁻¹)•x);have g:iR d atTop (nh x):=(by simpa[d] using ((eX (x:=(1:O))).sub (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (eX (x:=(2:O)))))).smul (eX (x:=x)));have m:∀n:ℕ,W i f (d n)=0:=(λn=>(by have j:‖d n‖<a:=(by dsimp[d];rw[da,aG,ch (by have :((n:O)+2)⁻¹<1:=inv_lt_one_of_one_lt₀ (by linarith[eM (α:=O) n]);linarith)];have :(0:O)<((n:O)+2)⁻¹:=J;nlinarith);exact YL (λy l=>b.2 y (gx (by rw[gg,gl]at l;linarith[d6 y (d n)]))) (dQ.mpr j) i));exact eY (e.tendsto.comp g) (eX.congr λn=>(m n).symm)
   . have p:‖x‖=R:=dj (not_lt.mp (λh=>c (gy h))) r;have s:0<‖x‖:=(by by_contra m;push Not at m;exact c (gx (by linarith[d8 x])));let d:ℕ->X:=(λn=>(1+((n:O)+1)⁻¹)•x);have g:iR d atTop (nh x):=(by simpa[d] using ((eX (x:=(1:O))).add (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (eX (x:=(1:O)))))).smul (eX (x:=x)));have m:∀n:ℕ,W i f (d n)=0:=(λn=>(by have k:R<‖d n‖:=(by dsimp[d];rw[da,aG,ch J];have :(0:O)<((n:O)+1)⁻¹:=J;nlinarith);exact YL (λy l=>b.2 y (gy (by rw[gg,dist_comm,gl]at l;linarith[d6 (d n) y]))) (dQ.mpr k) i));exact eY (e.tendsto.comp g) (eX.congr λn=>(m n).symm)
lemma A0.add {a R:O}{f g:Q}(b:A0 a R f)(c:A0 a R g): A0 a R (λx=>f x+g x):= ⟨b.1.add c.1,λx d=>by dsimp only;rw[b.2 x d,c.2 x d,e7]⟩
lemma A0.const_mul {a R:O}(c:O){f:Q}(b:A0 a R f): A0 a R (λx=>c*f x):= ⟨gR.mul b.1,λx d=>by dsimp only;rw[b.2 x d,e5]⟩
lemma A0.fh {a R:O}(fc:0<a){f:Q}(b:A0 a R f): A0 a R (E f):= ⟨gN λi _=>(ep i).contDiff.mul (b.fg fc i).1,λx c=>ez λi _=>by rw[(b.fg fc i).2 x c,e5]⟩
lemma A0.fj {c R:O}(fc:0<c)(a:T){f:Q}(b:A0 c R f): A0 c R (S a f):=by
 have e:∀j:T,C7 (λx:X=>x j):= (λj=>(ep j).contDiff);fin_cases a
 . exact ⟨((e 1).mul (b.fg fc 2).1).sub ((e 2).mul (b.fg fc 1).1),λx d=>by simp[S,(b.fg fc 1).2 x d,(b.fg fc 2).2 x d]⟩
 . exact ⟨((e 2).mul (b.fg fc 0).1).sub ((e 0).mul (b.fg fc 2).1),λx d=>by simp[S,(b.fg fc 0).2 x d,(b.fg fc 2).2 x d]⟩
 . exact ⟨((e 0).mul (b.fg fc 1).1).sub ((e 1).mul (b.fg fc 0).1),λx d=>by simp[S,(b.fg fc 0).2 x d,(b.fg fc 1).2 x d]⟩
lemma A0.fo {b R:O}(fc:0<b){f:Q}(c:A0 b R f): A0 b R (Z9 f):= ⟨gN λa _=>((c.fj fc a).fj fc a).1,λx d=>ez λa _=>((c.fj fc a).fj fc a).2 x d⟩
lemma A0.Fs {a R:O}(fc:0<a){f:Q}(b:A0 a R f): A0 a R (Yx f):=by have c:∀j:T,C7 (λx:X=>x j):= (λj=>(ep j).contDiff);refine ⟨(Z3.mul (gN λi _=>((b.fg fc i).fg fc i).1)).add (gN λi _=>gN λj _=>((c i).mul (c j)).mul ((b.fg fc j).fg fc i).1),λx d=>?_⟩;unfold Yx YA;simp[λi j=>((b.fg fc j).fg fc i).2 x d]
lemma A0.rpow_mul {a R:O}(fc:0<a)(c:O){f:Q}(b:A0 a R f): A0 a R (λx=>if x=0 then 0 else ‖x‖^c*f x):=by
 refine ⟨h9.mpr λx=>?_,λx i=>by
  dsimp only;split_ifs <;> [rfl;rw[b.2 x i,e5]]⟩
 by_cases g:‖x‖<a
 . exact gO.congr_of_eventuallyEq (eS (gc x (dQ.mpr g)) λy h=>by
    rw[gg,gl]at h;have e:‖y‖<=a:=(by linarith[d6 y x]);dsimp only;split_ifs <;> [rfl;rw[b.2 y (gx e),e5]])
 . have d:x≠0:=nQ V;exact ((Zw d c).mul b.1.contDiffAt).congr_of_eventuallyEq (eS (mN gW d) λy h=>by dsimp only;rw[hO h])
lemma ZM {f:Q}{x:X}(c:iK O 2 f x)(i j:T): W i (W j f) x=W j (W i f) x:=by have d:=c.isSymmSndFDerivAt Y;have e:∀a b:T,W a (W b f) x=fderiv O (fderiv O f) x (es a) (es b):= (λa b=>(by unfold W;have g:=(dA (c.fderiv_right (m:=(1:ℕ∞ω)) Y)).hasFDerivAt.clm_apply (gV (es b) x);rw[g.fderiv];simp));rw[e i j,e j i,d.eq]
lemma Si {f:Q}{x:X}(a:iK O 2 f x)(i:T): W i (E f) x=W i f x+E (W i f) x:=by have b:∀j:T,DA (λy:X=>y j) x:=(λj=>(dP j));have fM:∀j:T,DA (W j f) x:=(λj=>(dA ((a.fderiv_right (m:=(1:ℕ∞ω)) Y).clm_apply gO)));have c:∀j:T,DA (λy:X=>y j*W j f y) x:=(λj=>(b j).mul (fM j));unfold E;rw[YT eF λj _=>c j];have d:∀j:T,W i (λy:X=>y j*W j f y) x=(if j=i then 1 else 0)*W j f x+x j*W j (W i f) x:=(λj=>(by rw[Z8 (b j) (fM j),Ua i j x,ZM a i j]));simp_rw[d,eo];congr 1;simp[ite_mul,eA]
lemma SP {f:Q}{x:X}(a:iK O 2 f x): Yx f x=2*E (E f) x+Z9 f x:=by rw[Vu a];have b:E (E f) x=E f x+∑i:T,∑j:T,x i*x j*W i (W j f) x:=(by change (∑i:T,x i*W i (E f) x)=_;have c:∀i:T,W i (E f) x=W i f x+E (W i f) x:=Si a;simp_rw[c];unfold E;simp only[eJ];rw[ZM a 1 0,ZM a 2 0,ZM a 2 1];ring);rw[b];unfold Yx;ring
lemma RB {f:Q}{x:X}(b:iK O 2 f x)(a i:T): W i (S a f) x=S a (W i f) x+match a with
 | ⟨0,_⟩=>(if (1:T)=i then W 2 f x else 0)-(if (2:T)=i then W 1 f x else 0)
 | ⟨1,_⟩=>(if (2:T)=i then W 0 f x else 0)-(if (0:T)=i then W 2 f x else 0)
 | ⟨2,_⟩=>(if (0:T)=i then W 1 f x else 0)-(if (1:T)=i then W 0 f x else 0):=by
 have d:∀j:T,DA (λy:X=>y j) x:=(λj=>(dP j));have fM:∀j:T,DA (W j f) x:=(λj=>(dA ((b.fderiv_right (m:=(1:ℕ∞ω)) Y).clm_apply gO)));have c:∀j k:T,DA (λy:X=>y j*W k f y) x:=(λj k=>(d j).mul (fM k));have e:∀j k:T,W i (λy:X=>y j*W k f y) x=(if j=i then W k f x else 0)+x j*W k (W i f) x:=(λj k=>(by rw[Z8 (d j) (fM k),Ua i j x,ZM b i k];split_ifs <;> ring));fin_cases a
 . change W i (λy=>y 1*W 2 f y-y 2*W 1 f y) x=_;rw[YS (c 1 2) (c 2 1),e,e];dsimp[S];ring
 . change W i (λy=>y 2*W 0 f y-y 0*W 2 f y) x=_;rw[YS (c 2 0) (c 0 2),e,e];dsimp[S];ring
 . change W i (λy=>y 0*W 1 f y-y 1*W 0 f y) x=_;rw[YS (c 0 1) (c 1 0),e,e];dsimp[S];ring
lemma R6 {f:Q}{x:X}(b:iK O 2 f x)(a:T): E (S a f) x=S a (E f) x:=by have c:=ZM b 0 1;have d:=ZM b 0 2;have e:=ZM b 1 2;fin_cases a <;> (simp only[E,S,RB b,Si b,eJ,Fin.reduceEq,↓reduceIte];rw[c,d,e];ring)
lemma Qc {f:Q}{x:X}(b:iK O 3 f x): E (Z9 f) x=Z9 (E f) x:=by have c:∀a:T,iK O 2 (S a f) x:=(λa=>(by have h:∀j:T,iK O 2 (λy:X=>y j) x:=(λj=>(cL (ep j).contDiff));have e:∀j:T,iK O 2 (W j f) x:=(λj=>(b.fderiv_right (m:=(2:ℕ∞ω)) Y).clm_apply gO);fin_cases a <;> exact ((h _).mul (e _)).sub ((h _).mul (e _))));have g:∀a:T,DA (S a (S a f)) x:=(λa=>(by have h:∀j:T,DA (λy:X=>y j) x:=(λj=>(dP j));have e:∀j:T,DA (W j (S a f)) x:=(λj=>(dA (((c a).fderiv_right (m:=(1:ℕ∞ω)) Y).clm_apply gO)));fin_cases a <;> exact ((h _).mul (e _)).sub ((h _).mul (e _))));have d:E (Z9 f) x=∑a:T,E (S a (S a f)) x:=(by unfold E Z9;simp_rw[YT eF λa _=>g a,eG];rw[eB]);rw[d];unfold Z9;apply sC;intro a _;rw[R6 (c a) a];have i:E (S a f) =ᶠ[nh x] S a (E f):= ((b.eventually ss).mono λy k=>R6 (k.of_le Y) a);fin_cases a <;> simp only[S,Z1 i]
lemma Yb {f:Q}{x:X}(a:iK O 2 f x): (S 0 (S 1 f) x-S 1 (S 0 f) x=-S 2 f x)/\(S 1 (S 2 f) x-S 2 (S 1 f) x=-S 0 f x)/\(S 2 (S 0 f) x-S 0 (S 2 f) x=-S 1 f x):=by have b:=ZM a 0 1;have c:=ZM a 0 2;have d:=ZM a 1 2;refine ⟨?_,?_,?_⟩ <;> (simp only[S,RB a,Fin.reduceEq,↓reduceIte];rw[b,c,d];ring)
lemma Ui {f g:Q}{x:X}(a:T)(h:f =ᶠ[nh x] g): S a f x=S a g x:=by fin_cases a <;> simp only[S,Z1 h]
lemma Kl {f g:Q}{x:X}(a:T)(b:DA f x)(c:DA g x): S a (λy=>f y-g y) x=S a f x-S a g x:=by fin_cases a <;> (simp only[S,YS b c];ring)
lemma Ry {f:Q}{x:X}(a:T)(c:O)(b:DA f x): S a (λy=>c*f y) x=c*S a f x:=by fin_cases a <;> (simp only[S,Zl c b];ring)
lemma R5 {b:Type*}(s:Finset b){f:b->Q}{x:X}(a:T)(c:∀i∈s,DA (f i) x): S a (λy=>∑i∈s,f i y) x=∑i∈s,S a (f i) x:=by have d:∀j:T,W j (λy=>∑i∈s,f i y) x=∑i∈s,W j (f i) x:=(λj=>YT s c);fin_cases a <;> simp only[S,d,eG,er]
lemma PC {f:Q}{x:X}(b:iK O 3 f x)(a:T): iK O 2 (S a f) x:=by have d:∀j:T,iK O 2 (λy:X=>y j) x:=(λj=>(cL (ep j).contDiff));have c:∀j:T,iK O 2 (W j f) x:=(λj=>(b.fderiv_right (m:=(2:ℕ∞ω)) Y).clm_apply gO);fin_cases a <;> exact ((d _).mul (c _)).sub ((d _).mul (c _))
lemma UZ {f:Q}{x:X}(b:iK O 2 f x)(a:T): DA (S a f) x:=by have d:∀j:T,DA (λy:X=>y j) x:=(λj=>(dP j));have c:∀j:T,DA (W j f) x:=(λj=>(dA ((b.fderiv_right (m:=(1:ℕ∞ω)) Y).clm_apply gO)));fin_cases a <;> exact ((d _).mul (c _)).sub ((d _).mul (c _))
lemma N9 {f:Q}{x:X}(d:iK O 3 f x)(b:T): S b (Z9 f) x=Z9 (S b f) x:=by
 have e:∀a:T,iK O 2 (S a f) x:=(λa=>PC d a);have n:S b (Z9 f) x=∑a:T,S b (S a (S a f)) x:=(R5 eF b λa _=>UZ (e a) a);rw[n];unfold Z9;have l:∀a c:T,S a (S c (S c f)) x-S c (S c (S a f)) x=(S a (S c (S c f)) x-S c (S a (S c f)) x)+S c (λy=>S a (S c f) y-S c (S a f) y) x:=(λa c=>(by rw[Kl c (UZ (e c) a) (UZ (e a) c)];ring));have j:∀ᶠ y in nh x,iK O 2 f y:=((d.eventually ss).mono λy h=>h.of_le Y);have i:∀a:T,DA (S a f) x:=(λa=>(dA (e a)));have m:∀(a c k:T) (s:O),(∀y,iK O 2 f y->S a (S c f) y-S c (S a f) y=s*S k f y)->(S a (S c (S c f)) x-S c (S a (S c f)) x=s*S k (S c f) x)->S a (S c (S c f)) x-S c (S c (S a f)) x=s*(S k (S c f) x+S c (S k f) x):= (λa c k s p q=>(by rw[l a c,q,Ui (f:=λy=>S a (S c f) y-S c (S a f) y) (g:=λy=>s*S k f y) c (j.mono p),Ry c s (i k)];ring));simp only[eJ];fin_cases b <;> dsimp only [iH,iI,Fin.reduceFinMk]
 . linarith[m 0 1 2 (-1) (λy h=>by linarith[(Yb h).1]) (by linarith[(Yb (e 1)).1]),m 0 2 1 1 (λy h=>by linarith[(Yb h).2.2]) (by linarith[(Yb (e 2)).2.2])]
 . linarith[m 1 0 2 1 (λy h=>by linarith[(Yb h).1]) (by linarith[(Yb (e 0)).1]),m 1 2 0 (-1) (λy h=>by linarith[(Yb h).2.1]) (by linarith[(Yb (e 2)).2.1])]
 . linarith[m 2 0 1 (-1) (λy h=>by linarith[(Yb h).2.2]) (by linarith[(Yb (e 0)).2.2]),m 2 1 0 1 (λy h=>by linarith[(Yb h).2.1]) (by linarith[(Yb (e 1)).2.1])]
lemma Uj {g:Q}{x:X}(b:x≠0)(a:O)(c:DA g x): E (λy=>‖y‖^a*g y) x=‖x‖^a*(E g x+a*g x):=by rw[MK (dA (Zw b a)) c,NS b a];ring
lemma UP {g:Q}{x:X}(c:x≠0)(b:O)(a:T)(d:DA g x): S a (λy=>‖y‖^b*g y) x=‖x‖^b*S a g x:=by rw[Q8 a (dA (Zw c b)) d,NR c b a];ring
lemma QK {g:Q}{x:X}(c:x≠0)(b:O)(d:iK O 2 g x): Z9 (λy=>‖y‖^b*g y) x=‖x‖^b*Z9 g x:=by have e:∀ᶠ y in nh x,y≠0/\DA g y:=eV (mN gW c) ((d.eventually ss).mono λy f=>(dA f));unfold Z9;rw[eG];apply sC;intro a _;rw[Ui a (e.mono λy f=>UP f.1 b a f.2),UP c b a (UZ d a)]
lemma N3 {g:Q}{x:X}(c:x≠0)(a:O)(b:iK O 2 g x): Yx (λy=>‖y‖^a*g y) x=‖x‖^a*(2*E (E g) x+4*a*E g x+Z9 g x+2*a^2*g x):=by
 have n:iK O 2 (λy=>‖y‖^a*g y) x:=((Zw c a).of_le tL).mul b;rw[SP n,QK c a b];have f:∀ᶠ y in nh x,y≠0/\DA g y:=eV (mN gW c) ((b.eventually ss).mono λy l=>(dA l));have p:E (λy=>‖y‖^a*g y) =ᶠ[nh x] λy=>‖y‖^a*(E g y+a*g y):= (f.mono λy l=>Uj l.1 a l.2);have d:E (E (λy=>‖y‖^a*g y)) x=E (λy=>‖y‖^a*(E g y+a*g y)) x:=by
  unfold E
  exact sC λi _=>gB (x i * ·) (Z1 p)
 have h:DA g x:=(dA b);have j:DA (E g) x:=(gL λi _=>(dP i).mul (dA ((b.fderiv_right (m:=(1:ℕ∞ω)) Y).clm_apply gO)));have e:DA (λy=>E g y+a*g y) x:=j.add (h.const_mul a);rw[d,Uj c a e];have k:E (λy=>E g y+a*g y) x=E (E g) x+a*E g x:=by
  have q:∀i:T,W i (λy=>E g y+a*g y) x=W i (E g) x+a*W i g x:=(λi=>(by have r:DA (λy=>a*g y) x:=h.const_mul a;rw[ZZ j r,Zl a h]));change (∑i:T,x i*W i (λy=>E g y+a*g y) x)=(∑i:T,x i*W i (E g) x)+a*∑i:T,x i*W i g x;simp_rw[q,eb,eo];congr 1
  rw[eG];exact sC λi _=>by ring
 rw[k];ring
def VO (R:O)(f g:Q): O:=Z4 R (λx=>Z5 x*f x*g x)
def ZX (R:O)(f:Q): O:=VO R f f
lemma Zn {a R:O}(fc:0<a){f:Q}(b:A0 a R f): C7 (λx=>Z5 x*f x):=by
 have c:(λx=>Z5 x*f x)=λx=>if x=0 then 0 else ‖x‖^(-3:O)*f x :=
  funext λx=>by unfold Z5;split_ifs <;> simp
 rw[c];exact (b.rpow_mul fc (-3)).1
lemma YI {a R:O}(fc:0<a)(c:0<=R){f:Q}(b:A0 a R f): 0<=ZX R f:=by
 have d:CO (λx=>Z5 x*f x*f x) (U R):= (cO (Zn fc b).continuous).mul (cO b.1.continuous);refine V0 c d λx _=>?_
 unfold Z5;split_ifs
 . simp
 . nlinarith[aw (d8 x) (-3:O),cv (f x)]
lemma YD (R:O)(f g:Q): VO R f g=VO R g f:=by unfold VO;congr 1;ext x;ring
lemma V7 {e R:O}(fc:0<e)(h:0<=R){a b g:Q}(c:A0 e R a)(d:A0 e R b)(f:A0 e R g): VO R (λx=>a x+b x) g=VO R a g+VO R b g:=by unfold VO;have i:(λx=>Z5 x*(a x+b x)*g x)=λx=>Z5 x*a x*g x+Z5 x*b x*g x:=(funext λx=>by ring);rw[i];have j:CO (λx=>Z5 x*a x*g x) (U R):= (cO (Zn fc c).continuous).mul (cO f.1.continuous);have k:CO (λx=>Z5 x*b x*g x) (U R):= (cO (Zn fc d).continuous).mul (cO f.1.continuous);exact ZD h j k
lemma ZV (R c:O)(f g:Q): VO R (λx=>c*f x) g=c*VO R f g:=by unfold VO;rw[<-Zc];congr 1;ext x;ring
lemma Vv {c R:O}(fc:0<c)(d:0<=R){f g:Q}(a:A0 c R f)(b:A0 c R g): VO R (E f) g=-VO R f (E g):=by
 let F:T->Q:=(λi x=>x i*(Z5 x*f x)*g x);have fv:∀i:T,C7 (F i):= (λi=>((ep i).contDiff.mul (Zn fc a)).mul b.1)
 have k:Z4 R (λx=>∑i:T,W i (F i) x)=0:=Sn d (λi x _=>(dF (fv i)) x) (λi=>(cO (Vc (fv i) i).continuous)) (λi x _ w=>by
  have l:R<=‖x‖:=(by rw[<-w,<-aG];exact gm x i);dsimp[F];rw[a.2 x (gy l),e5,e5,e6])
 have q:∀x∈U R,(∑i:T,W i (F i) x)=Z5 x*E f x*g x+Z5 x*f x*E g x:=λx _=>by
  by_cases n:‖x‖<c
  . have A:∀i,W i (F i) x=0:=λi=>YL (λy z=>by
     rw[gg,gl]at z;dsimp[F];rw[a.2 y (gx (by linarith[d6 y x])),e5,e5,e6])
     (dQ.mpr n) i
    simp only[A,ex];rw[a.2 x (gx n.le),(a.fh fc).2 x (gx n.le)];ring
  . have e:x≠0:=nQ V;have h:∀i:T,DA (λy:X=>y i) x:=(λi=>(dP i))
    have r:∀i:T,F i =ᶠ[nh x] λy=>(y i*‖y‖^(-3:O))*(f y*g y):= λi =>
     eS (mN gW e) λy z=>by dsimp[F,Z5];rw[hO z];ring
    have m:∀i:T,W i (F i) x=(‖x‖^(-3:O)+(-3:O)*‖x‖^(-5:O)*(x i)^2)*(f x*g x)+x i*‖x‖^(-3:O)*(W i f x*g x+f x*W i g x):= (λi=>(by rw[Z1 (r i)];have j:DA (λy:X=>‖y‖^(-3:O)) x:=(dA (Zw e (-3)));have s:DA (λy:X=>y i*‖y‖^(-3:O)) x:=(h i).mul j;have t:DA (λy:X=>f y*g y) x:=((dF a.1) x).mul ((dF b.1) x);rw[Z8 s t,Z8 (h i) j,Ua i i x,hT rfl,e9,VM e (-3) i,Z8 ((dF a.1) x) ((dF b.1) x)];rw[(Y:(-3:O)-2=-5)];ring));simp_rw[m];have B:(3:O)*‖x‖^(-3:O)+(-3:O)*‖x‖^(-5:O)*o x=0:=(by rw[o,<-ax ‖x‖ 2,ee,<-aC (nP e)];norm_num);have p:(∑i:T,((‖x‖^(-3:O)+(-3:O)*‖x‖^(-5:O)*(x i)^2)*(f x*g x)+x i*‖x‖^(-3:O)*(W i f x*g x+f x*W i g x)))=((3:O)*‖x‖^(-3:O)+(-3:O)*‖x‖^(-5:O)*o x)*(f x*g x)+‖x‖^(-3:O)*(E f x*g x+f x*E g x):=(by rw[Zy];unfold E;simp only[eJ];ring);rw[p,B,e6,e8];unfold Z5;rw[hO e];ring
 have u:CO (λx=>Z5 x*E f x*g x) (U R):= (cO (Zn fc (a.fh fc)).continuous).mul (cO b.1.continuous);have v:CO (λx=>Z5 x*f x*E g x) (U R):= (cO (Zn fc a).continuous).mul (cO (b.fh fc).1.continuous);rw[ZR d q,ZD d u v]at k;unfold VO;linarith
def QQ (a R:O)(x:X): O:=if x=0 then 0 else
 sT (4*‖x‖/a-1)*sT (2*(R+1/2-‖x‖))*‖x‖^(-3:O)
lemma M9 {b R:O}(fc:0<b)(hR:0<=R): ContDiff O ∞ (QQ b R)/\(∀x,0<=QQ b R x)/\(∀a:T,∀x,S a (QQ b R) x=0)/\(∀x,b<=‖x‖->‖x‖<=R->QQ b R x=Z5 x)/\(∀x,‖x‖<=b/4\/R+1/2<=‖x‖->QQ b R x=0):=by
 have f:C8 (λt:O=>sT (4*sqrt t/b-1)*sT (2*(R+1/2-sqrt t))*t^(-3/2:O)) (Ioi 0):=(by intro t w;have j:t≠0:=ne_of_gt w;have m:C9 sqrt t:=(aq (p:=(1/2:O)) j).congr_of_eventuallyEq (eS (mN g8 w) λs hs=>by rw[Real.sqrt_eq_rpow]);have n:C9 (λs:O=>sT (4*sqrt s/b-1)) t:=ap.contDiffAt.comp t ((((gO (c:=(4:O))).mul m).div_const b).sub (gO (c:=(1:O))));have q:C9 (λs:O=>sT (2*(R+1/2-sqrt s))) t:=ap.contDiffAt.comp t ((gO (c:=(2:O))).mul ((gO (c:=R+1/2)).sub m));have z:C9 (λs:O=>s^(-3/2:O)) t:=aq j;exact ((n.mul q).mul z).contDiffWithinAt);have g:∀x:X,x≠0->QQ b R x=sT (4*sqrt (o x)/b-1)*sT (2*(R+1/2-sqrt (o x)))*(o x)^(-3/2:O):= (λx v=>(by unfold QQ;rw[hO v,o,aO (d8 x),<-ax ‖x‖ 2,<-aD (d8 x)];congr 2;ring));refine ⟨h9.mpr λx=>?_,λx=>?_,λa x=>?_,λx n q=>?_,λx v=>?_⟩
 . by_cases k:‖x‖<b/4
   . exact gO.congr_of_eventuallyEq (eS (gc x (dQ.mpr k)) λy l=>by
      rw[gg,gl]at l;have h:4*‖y‖/b-1<=0:=(by rw[dO,dK fc];linarith[d6 y x]);unfold QQ;split_ifs <;> [rfl;rw[s0 h,e6,e6]])
   . have d:x≠0:=nQ V;have e:0<o x:=(by rw[o];exact cw (nP d));exact ((f.contDiffAt (mN g8 e)).comp x Z3.contDiffAt).congr_of_eventuallyEq (eS (mN gW d) λy l=>g y l)
 . unfold QQ;split_ifs
   . exact hJ
   . exact c9 (c9 (am _) (am _)) (aw (d8 x) _)
 . by_cases k:‖x‖<b/4
   . have A:∀i,W i (QQ b R) x=0:=λi=>YL (λy l=>by
      rw[gg,gl]at l;have h:4*‖y‖/b-1<=0:=(by rw[dO,dK fc];linarith[d6 y x]);unfold QQ;split_ifs <;> [rfl;rw[s0 h,e6,e6]])
      (dQ.mpr k) i
     fin_cases a <;> simp[S,A]
   . have d:x≠0:=nQ V;have e:0<o x:=(by rw[o];exact cw (nP d));have r:QQ b R =ᶠ[nh x] λy=>sT (4*sqrt (o y)/b-1)*sT (2*(R+1/2-sqrt (o y)))*(o y)^(-3/2:O):= (eS (mN gW d) λy l=>g y l);have u:S a (QQ b R) x=S a (λy=>sT (4*sqrt (o y)/b-1)*sT (2*(R+1/2-sqrt (o y)))*(o y)^(-3/2:O)) x:=(by fin_cases a <;> simp only[S,Z1 r]);rw[u];exact UI a (dA (f.contDiffAt (mN g8 e)))
 . have d:x≠0:=nQ V;unfold QQ Z5;rw[hO d,hO d,s1 (show 1<=4*‖x‖/b-1 by rw[dR,dJ fc];linarith),s1 (V:1<=2*(R+1/2-‖x‖)),e9,e9]
 . unfold QQ;split_ifs
   . rfl
   . rcases v with n | q
     . rw[s0 (show 4*‖x‖/b-1<=0 by rw[dO,dK fc];linarith),e6,e6]
     . rw[s0 (V:2*(R+1/2-‖x‖)<=0),e5,e6]
lemma Pz {c R:O}(fc:0<c)(e:0<=R)(a:T){f g:Q}(b:A0 c R f)(d:A0 c R g): VO R (S a f) g=-VO R f (S a g):=by
 obtain ⟨j,_,m,n,l⟩:=M9 fc e
 have k:∀{h:Q},A0 c R h->∀x,QQ c R x*h x=Z5 x*h x:=λy x=>by
  by_cases h:‖x‖<=c\/R<=‖x‖
  . rw[y.2 x h,e5,e5]
  . push Not at h;rw[n x h.1.le h.2.le]
 have p:=Rj (V:0<=R+1) a (λx _=>(dF j) x) (λx _=>(dF b.1) x) (λx _=>(dF d.1) x) (cO j.continuous) (cO b.1.continuous) (cO d.1.continuous) (λi=>(cO (Vc j i).continuous)) (λi=>(cO (Vc b.1 i).continuous)) (λi=>(cO (Vc d.1 i).continuous)) (λx _=>m a x) (λx _ ⟨i,t⟩=>by
  have q:R+1<=‖x‖:=(by rw[<-t,<-aG];exact gm x i);rw[l x (gy V),e6,e6])
 unfold VO;have r:Continuous (λx=>Z5 x*S a f x*g x):= (Zn fc (b.fj fc a)).continuous.mul d.1.continuous;have s:Continuous (λx=>Z5 x*f x*S a g x):= (Zn fc b).continuous.mul (d.fj fc a).1.continuous;have v:Z4 (R+1) (λx=>Z5 x*S a f x*g x)=Z4 (R+1) (λx=>QQ c R x*S a f x*g x):=
  ZR V λx _=>by rw[k (b.fj fc a) x]
 have w:Z4 (R+1) (λx=>Z5 x*f x*S a g x)=Z4 (R+1) (λx=>QQ c R x*f x*S a g x):=
  ZR V λx _=>by rw[k b x]
 rw[V9 e (V:R<=R+1) r (λx u=>by rw[(b.fj fc a).2 x (gy u),e5,e6]),V9 e (V:R<=R+1) s (λx u=>by rw[b.2 x (gy u),e5,e6]),v,w];exact p
lemma VT {b R:O}(fc:0<b)(c:0<=R){f g:Q}(d:A0 b R f)(e:A0 b R g): VO R (Z9 f) g=-∑a:T,VO R (S a f) (S a g):=by
 have h:VO R (Z9 f) g=∑a:T,VO R (S a (S a f)) g:=by
  unfold VO Z9;have i:(λx=>Z5 x*(∑a:T,S a (S a f) x)*g x)=λx=>∑a:T,Z5 x*S a (S a f) x*g x:=(funext λx=>(by rw[eG,eH]));rw[i]
  exact ZB eF c λa _=>(cO (Zn fc ((d.fj fc a).fj fc a)).continuous).mul (cO e.1.continuous)
 rw[h,<-Finset.sum_neg_distrib]
 exact sC λa _=>Pz fc c a (d.fj fc a) e
lemma Sv {b R:O}(fc:0<b)(hR:0<=R){g:Q}(c:∀x:X,x≠0->C9 g x): ∃a:Q,A0 (b/4) (R+2) a/\(∀x,b<‖x‖->‖x‖<R->a =ᶠ[nh x] g):=by
 let i:Q:=(λx=>sT (4*‖x‖/b-1)*sT (2+R-‖x‖));let a:Q:=(λx=>if x=0 then 0 else i x*g x);have f:∀x:X,b/2<=‖x‖->‖x‖<=R+1->i x=1:=(λx p q=>(by dsimp[i];rw[s1 (show 1<=4*‖x‖/b-1 by rw[dR,dJ fc];linarith),s1 (V:1<=2+R-‖x‖),ea]));refine ⟨a,⟨h9.mpr λx=>?_,λx r=>?_⟩,λx p q=>?_⟩
 . by_cases n:‖x‖<b/4
   . exact gO.congr_of_eventuallyEq (eS (gc x (dQ.mpr n)) λy j=>by
      rw[gg,gl]at j;have k:4*‖y‖/b-1<=0:=(by rw[dO,dK fc];linarith[d6 y x]);dsimp[a,i];split_ifs <;> [rfl;rw[s0 k,e6,e6]])
   . have e:x≠0:=nQ V;have d:C9 (λy:X=>‖y‖) x:=(Zw e 1).congr_of_eventuallyEq (eS (mN gW e) λ_ _=>by simp);have h:C9 i x:=(ap.contDiffAt.comp x (((gO.mul d).div_const b).sub gO)).mul (ap.contDiffAt.comp x (gO.sub d));exact (h.mul (c x e)).congr_of_eventuallyEq (eS (mN gW e) λy j=>by dsimp[a];rw[hO j])
 . dsimp[a,i];split_ifs
   . rfl
   . rcases r with p | q
     . rw[s0 (show 4*‖x‖/b-1<=0 by rw[dO,dK fc];linarith),e6,e6]
     . rw[s0 (V:2+R-‖x‖<=0),e5,e6]
 . refine eS (mN ((gX gq gE).inter (gX gE gq)) ⟨(V:b/2<‖x‖),(V:‖x‖<R+1)⟩) λy j=>?_
   have l:b/2<‖y‖:=j.1;have m:‖y‖<R+1:=j.2;dsimp[a];rw[hO (nQ V),f y l.le m.le,e9]
lemma MC {c R:O}(fc:0<c)(d:0<=R){f g:Q}(b:A0 c R f)(e:∀x:X,x≠0->C9 g x): VO R (Yx f) g=VO R f (Yx g):=by
 obtain ⟨m,l,q⟩:=Sv fc d e;have n:A0 (c/4) (R+2) f:=⟨b.1,λx t=>b.2 x (by rcases t with h | h <;> [left;right] <;> linarith)⟩;have k:0<c/4:=V;have p:0<=R+2:=V;have r:VO R (Yx f) g=VO (R+2) (Yx f) m:=by
  have u:VO R (Yx f) g=VO R (Yx f) m:=ZR d λx _=>by
   by_cases h:‖x‖<=c\/R<=‖x‖
   . rw[(b.Fs fc).2 x h];ring
   . push Not at h;rw[(q x h.1 h.2).eq_of_nhds]
  exact u.trans (V9 d V ((Zn fc (b.Fs fc)).continuous.fun_mul l.1.continuous) λx t=>by rw[(b.Fs fc).2 x (gy t),e5,e6])
 have s:VO R f (Yx g)=VO (R+2) f (Yx m):=by
  have u:VO R f (Yx g)=VO R f (Yx m):= ZR d λx _=>by
   by_cases h:‖x‖<=c\/R<=‖x‖
   . rw[b.2 x h];ring
   . push Not at h;have v:∀i j,W i (W j m) x=W i (W j g) x:=(λi j=>Z1 ((q x h.1 h.2).eventually_nhds.mono λy G=>Z1 G));have w:Yx m x=Yx g x:=(by unfold Yx YA;simp[v]);rw[w]
  exact u.trans (V9 d V ((Zn fc b).continuous.fun_mul (l.Fs k).1.continuous) λx t=>by rw[b.2 x (gy t),e5,e6])
 rw[r,s];have z:Yx f=λx=>2*E (E f) x+Z9 f x:=(funext λx=>SP (cL n.1));have A:Yx m=λx=>2*E (E m) x+Z9 m x:=(funext λx=>SP (cL l.1));rw[z,A,V7 k p (((n.fh k).fh k).const_mul 2) (n.fo k) l,ZV,YD (R+2) f,V7 k p (((l.fh k).fh k).const_mul 2) (l.fo k) n,ZV];have B:VO (R+2) (E (E f)) m=VO (R+2) (E (E m)) f:=(by rw[Vv k p (n.fh k) l,Vv k p n (l.fh k),dX,YD (R+2) f]);have F:VO (R+2) (Z9 f) m=VO (R+2) (Z9 m) f:=by
  rw[VT k p n l,VT k p l n]
  congr 1;exact sC λa _=>YD _ _ _
 linarith
lemma PE {d R γ:O}(fc:0<d)(b:0<=R){v:Q}(c:A0 d R v): ZX R (λx=>2*E (E v) x+4*γ*E v x+Z9 v x+2*γ^2*v x)=4*ZX R (E (E v))+8*γ^2*ZX R (E v)+4*(∑a:T,ZX R (S a (E v)))+ZX R (λx=>Z9 v x+2*γ^2*v x):=by
 set A:Q:=(λx=>2*E (E v) x+(Z9 v x+2*γ^2*v x));set B:Q:=(λx=>4*γ*E v x);set e:Q:=(λx=>Z9 v x+2*γ^2*v x);have f:=c.fh fc;have g:=f.fh fc;have h:=c.fo fc;have m:A0 d R e:=h.add (c.const_mul (2*γ^2));have n:A0 d R A:=(g.const_mul 2).add m;have p:A0 d R B:=f.const_mul (4*γ);rw[show (λx=>2*E (E v) x+4*γ*E v x+Z9 v x+2*γ^2*v x)=λx=>A x+B x from funext λx=>by dsimp[A,B];ring];have i:VO R A B=0:=by
  dsimp[A,B];rw[V7 fc b (g.const_mul 2) m p,ZV,YD R (E (E v)),ZV,YD R (E v),YD R e,ZV,YD R (E v)];have z:VO R (E (E v)) (E v)=0:=(by have:=Vv fc b f f;linarith[YD R (E (E v)) (E v)]);have q:VO R e (E v)=0:=by
   dsimp[e];rw[V7 fc b h (c.const_mul (2*γ^2)) f,ZV];have r:VO R v (E v)=0:=(by have:=Vv fc b c c;linarith[YD R v (E v)]);have s:VO R (Z9 v) (E v)=0:=by
    have k:=Vv fc b h c;rw[show E (Z9 v)=Z9 (E v) from funext λx=>Qc (cL c.1)]at k;have F:VO R (Z9 (E v)) v=VO R (Z9 v) (E v):=by
     rw[VT fc b f c,VT fc b c f]
     congr 1;exact sC λa _=>YD _ _ _
    linarith[YD R (Z9 v) (E v)]
   rw[r,s];ring
  rw[z,q];ring
 have l:ZX R (λx=>A x+B x)=ZX R A+ZX R B:=(by unfold ZX;rw[V7 fc b n p (n.add p),YD R A,YD R B,V7 fc b n p n,V7 fc b n p p,YD R B A];linarith[i]);have t:ZX R B=16*γ^2*ZX R (E v):=(by unfold ZX;dsimp[B];rw[ZV,YD,ZV];ring);have u:ZX R A=4*ZX R (E (E v))+4*VO R (E (E v)) e+ZX R e:=(by have z:VO R A A=VO R (λx=>2*E (E v) x) A+VO R e A:=V7 fc b (g.const_mul 2) m n;have q:VO R (λx=>2*E (E v) x) A=4*ZX R (E (E v))+2*VO R (E (E v)) e:=(by rw[YD,show A=λx=>2*E (E v) x+e x from rfl,V7 fc b (g.const_mul 2) m (g.const_mul 2),ZV,YD R (E (E v)),ZV,YD R e,ZV];unfold ZX;ring);have G:VO R e A=2*VO R (E (E v)) e+ZX R e:=(by rw[YD,show A=λx=>2*E (E v) x+e x from rfl,V7 fc b (g.const_mul 2) m m,ZV];unfold ZX;ring);unfold ZX at q G ⊢;linarith);have j:VO R (E (E v)) e=(∑a:T,ZX R (S a (E v)))-2*γ^2*ZX R (E v):=(by rw[YD];dsimp[e];rw[V7 fc b h (c.const_mul (2*γ^2)) g,ZV];have w:VO R v (E (E v))=-ZX R (E v):=(by rw[YD,Vv fc b f c,YD];rfl);have y:VO R (Z9 v) (E (E v))=∑a:T,ZX R (S a (E v)):=(by rw[YD,Vv fc b f h,show E (Z9 v)=Z9 (E v) from funext λx=>Qc (cL c.1),YD,VT fc b f f,dX];rfl);rw[w,y];ring);rw[l,u,t,j];ring
lemma QY {e R:O}(fc:0<e)(d:0<=R){v:Q}(c:A0 e R v): ∑a:T,∑b:T,ZX R (S a (S b v))=ZX R (Z9 v):=by
 rw[eB]
 have f:∀b:T,∑a:T,ZX R (S a (S b v))=VO R (Z9 v) (S b (S b v)):= λb=>by
  rw[show (∑a:T,ZX R (S a (S b v)))=-VO R (Z9 (S b v)) (S b v) by
   rw[VT fc d (c.fj fc b) (c.fj fc b),dX];rfl,
   show Z9 (S b v)=S b (Z9 v) from funext λx=>(N9 (cL c.1) b).symm,
   Pz fc d b (c.fo fc) (c.fj fc b),dX]
 simp_rw[f];unfold ZX VO Z9;rw[show (λx=>Z5 x*(∑b:T,S b (S b v) x)*(∑b:T,S b (S b v) x))=λx=>∑b:T,Z5 x*(∑a:T,S a (S a v) x)*S b (S b v) x from funext λx=>by rw[eG]];exact (ZB eF d λb _=>(cO (Zn fc (c.fo fc)).continuous).mul (cO ((c.fj fc b).fj fc b).1.continuous)).symm
lemma VF (f:Q)(x:X): o x*∑i:T,(W i f x)^2=(E f x)^2+∑a:T,(S a f x)^2:=by rw[Zy];unfold E S;simp only[eJ];ring
lemma Np {w:Q}{x:X}(c:iK O 2 w x): (o x)^2*∑i:T,∑j:T,(W i (W j w) x)^2<=2*(E (E w) x)^2+4*∑a:T,(S a (E w) x)^2+2*∑a:T,∑b:T,(S b (S a w) x)^2+6*(o x*∑j:T,(W j w x)^2):=by
 have k:(o x)^2*∑i:T,∑j:T,(W i (W j w) x)^2=o x*∑j:T,((E (W j w) x)^2+∑a:T,(S a (W j w) x)^2):=by
  rw[eB,eG,eG]
  exact sC λj _=>by rw[sq,ee,VF (W j w) x]
 have l:∑j:T,(E (W j w) x)^2<=2*∑j:T,(W j (E w) x)^2+2*∑j:T,(W j w x)^2:=by
  have f:=eu λj (_:j∈eF) =>
   show (E (W j w) x)^2<=2*(W j (E w) x)^2+2*(W j w x)^2 by
    have g:E (W j w) x=W j (E w) x-W j w x:=(by linarith[Si c j]);rw[g];nlinarith[cv (W j (E w) x+W j w x)]
  simp only[eo,<-eG]at f;linarith
 have m:∑j:T,∑a:T,(S a (W j w) x)^2<=2*(∑a:T,∑j:T,(W j (S a w) x)^2)+4*∑j:T,(W j w x)^2:=by
  rw[eB]
  have f:=eu λa (_:a∈eF)=>eu λj (_:j∈eF) =>
   show (S a (W j w) x)^2<=2*(W j (S a w) x)^2+2*(W j (S a w) x-S a (W j w) x)^2 by
    nlinarith[cv (2*W j (S a w) x-S a (W j w) x)]
  have n:∑a:T,∑j:T,(W j (S a w) x-S a (W j w) x)^2=2*∑j:T,(W j w x)^2:=(by simp only[eJ,RB c,Fin.reduceEq,↓reduceIte];ring);simp only[eo,<-eG]at f;rw[n]at f;linarith
 have e:=c2 (show ∑j:T,((E (W j w) x)^2+∑a:T,(S a (W j w) x)^2)<=2*∑j:T,(W j (E w) x)^2+2*∑a:T,∑j:T,(W j (S a w) x)^2+6*∑j:T,(W j w x)^2 by
  rw[eo];linarith[l,m]) (cv ‖x‖)
 change o x*_<=o x*_ at e
 rw[k];refine e.trans ?_
 have h:o x*(2*∑j:T,(W j (E w) x)^2+2*∑a:T,∑j:T,(W j (S a w) x)^2+6*∑j:T,(W j w x)^2)=2*(o x*∑j:T,(W j (E w) x)^2)+2*(∑a:T,o x*∑j:T,(W j (S a w) x)^2)+6*(o x*∑j:T,(W j w x)^2):=(by rw[<-eG];ring);rw[h,VF (E w) x];have d:∑a:T,o x*∑j:T,(W j (S a w) x)^2=(∑a:T,(S a (E w) x)^2)+∑a:T,∑b:T,(S b (S a w) x)^2:=(by simp_rw[VF,R6 c];rw[eo]);rw[d];linarith
lemma Vj {f:Q}(b:C7 f)(a:T): C7 (S a f):=by have c:∀i:T,C7 (λy:X=>y i):= (λi=>(ep i).contDiff);fin_cases a <;> exact ((c _).mul (Vc b _)).sub ((c _).mul (Vc b _))
lemma Ps {l m:O}(f:0<=l)(A:0 < m)(r:∀k:ℕ,m/2<=|2*m^2-(k:O)*((k:O)+1)|){w:Q}(g:C7 w)(y:∀x,0<=w x)(n:∀a:T,∀x,S a w x=0)(q:∀x∈U l,(∃i:T,|x i|=l)->w x=0)(e:ZS): ∃v:ZS,(∀x:X,Z9 (N v) x+2*m^2*N v x=N e x)/\Z4 l (λx=>w x*(N v x)^2)<=(4/m^2)*Z4 l (λx=>w x*(N e x)^2):=by
 let q5:ℕ:=e.totalDegree
 have hq:∀d:ℕ,∃c:ℕ->ZS,(∀k,(c k).IsHomogeneous k/\Y5 (c k)=0)/\e.homogeneousComponent d=∑k∈em (d+1),if (d-k) % 2=0 then Y7^((d-k)/2)*c k else 0:=λd=>by
  obtain ⟨h,h7,hz⟩:=SF d (e.homogeneousComponent d) (e.homogeneousComponent_isHomogeneous d);let c:ℕ->ZS:=(λk=>if k<=d/\(d-k) % 2=0 then h ((d-k)/2) else 0);refine ⟨c,λk=>?_,?_⟩
  . dsimp[c];split_ifs with hk
    . have hh:=(h7 ((d-k)/2) oo).1;rw[(oo:d-2*((d-k)/2)=k)]at hh;exact ⟨hh,(h7 ((d-k)/2) oo).2⟩
    . exact ⟨bG _ _ k,by simp[Y5]⟩
  . rw[hz,<-Finset.sum_filter]
    refine Finset.sum_bij (λj _=>d-2*j) (λj hj=>Finset.mem_filter.mpr ⟨el.mpr (by have:=el.mp hj;omega),by have:=el.mp hj;omega⟩) (λqj q0 qk q1 he=>by have:=el.mp q0;have:=el.mp q1;omega) (λk hk=>⟨(d-k)/2,el.mpr (by have:=el.mp (Finset.mem_filter.mp hk).1;omega),
     by have:=el.mp (Finset.mem_filter.mp hk).1;have:=(Finset.mem_filter.mp hk).2;omega⟩)
     (λj hj=>by
      have ql:j<=d/2:=bN.mp (el.mp hj);dsimp[c];rw[hT ⟨ oo,oo⟩,(oo:(d-(d-2*j))/2=j)])
 choose c M g2 using hq;let R0:=em (q5+1);let B:ℕ->ZS:=(λk=>∑d∈R0,if k<=d/\(d-k) % 2=0 then Y7^((d-k)/2)*c d k else 0);let R:ℕ->O:=(λk=>2*m^2-(k:O)*((k:O)+1))
 have h5:∀k:ℕ,R k≠0:=λk h0=>by have:=r k;rw[show 2*m^2-(k:O)*((k:O)+1)=0 from h0,cq]at this;linarith
 have hf:e=∑k∈R0,B k:=by
  conv_lhs=>rw[<-MvPolynomial.sum_homogeneousComponent e]
  rw[eB];apply sC;intro d hd;have qm:d<=q5:=bN.mp (el.mp hd);rw[g2 d,show em (d+1)=R0.filter (λk=>k<=d) by ext k;simp only[R0,Finset.mem_filter,el];omega,Finset.sum_filter];apply sC;intro k _;by_cases h1:k<=d <;> by_cases h2:(d-k) % 2=0 <;> simp[h1,h2]
 have Z:∀(j:ℕ) (p:ZS) (k:ℕ),p.IsHomogeneous k->Y5 p=0->∀x:X,Z9 (N (Y7^j*p)) x=-((k:O)*((k:O)+1))*N (Y7^j*p) x:=λj p k hn hm x=>by
  rw[show N (Y7^j*p)=λz=>(o z)^j*N p z from funext λz=>by
   unfold N;rw[ib,map_pow];exact gB (· * _) (gB (· ^ j) (QM z))]
  have hr:∀(a:T) (z:X),S a (λu=>(o u)^j*N p u) z=(o z)^j*S a (N p) z:=(λa z=>(by rw[Q8 a ((dF (Z3.pow j)) z) ((dF (Zf p)) z),UI a (φ:=λt=>t^j) (gK.pow j)];ring));have qa:Z9 (λz=>(o z)^j*N p z) x=(o x)^j*Z9 (N p) x:=(by unfold Z9;rw[eG];apply sC;intro a _;rw[show S a (λu=>(o u)^j*N p u)=λz=>(o z)^j*S a (N p) z from funext (hr a),Q8 a ((dF (Z3.pow j)) x) ((dF (Vj (Zf p) a)) x),UI a (φ:=λt=>t^j) (gK.pow j)];ring);rw[qa,VZ hn hm x];ring
 have K:∀(s:Finset ℕ) (P:ℕ->ZS) (x:X),Z9 (N (∑i∈s,P i)) x=∑i∈s,Z9 (N (P i)) x:=λs P x=>by
  rw[show N (∑i∈s,P i)=λz=>∑i∈s,N (P i) z from funext λ_=>by unfold N;rw[gA]];unfold Z9;rw[eB];apply sC;intro a _;rw[show S a (λu=>∑i∈s,N (P i) u)=λz=>∑i∈s,S a (N (P i)) z from funext λz=>R5 s a λi _=>(dF (Zf _)) z]
  exact R5 s a λi _=>(dF (Vj (Zf _) a)) x
 have hs:∀k x,Z9 (N (B k)) x=-((k:O)*((k:O)+1))*N (B k) x:=λk x=>by
  dsimp[B];rw[K,show N (∑d∈R0,if k<=d/\(d-k) % 2=0 then Y7^((d-k)/2)*c d k else 0) x=∑d∈R0,N (if k<=d/\(d-k) % 2=0 then Y7^((d-k)/2)*c d k else 0) x by unfold N;rw[gA],eG];apply sC;intro d _;split_ifs with h
  . exact Z ((d-k)/2) (c d k) k (M d k).1 (M d k).2 x
  . have h0:N 0=λ_:X=>(0:O):= funext λ_=>by simp[N]
    have ht:∀a:T,S a (λ_:X=>(0:O))=λ_:X=>(0:O):= λa=>funext λ_=>by fin_cases a <;> simp[S,ZA]
    rw[h0];simp[Z9,ht,S,ZA,eJ]
 let v:ZS:=∑k∈R0,bH (R k)⁻¹*B k;refine ⟨v,λx=>?_,?_⟩
 . dsimp[v];rw[K,hf,show N (∑k∈R0,bH (R k)⁻¹*B k) x=∑k∈R0,N (bH (R k)⁻¹*B k) x by unfold N;rw[gA],show N (∑k∈R0,B k) x=∑k∈R0,N (B k) x by unfold N;rw[gA],eG,<-eo];apply sC;intro k _
   have q6:N (bH (R k)⁻¹*B k)=λz=>(R k)⁻¹*N (B k) z:=funext λ_=>by unfold N;simp
   have hu:Z9 (N (bH (R k)⁻¹*B k)) x=(R k)⁻¹*Z9 (N (B k)) x:=(by rw[q6];unfold Z9;rw[eG];apply sC;intro a _;rw[show S a (λu=>(R k)⁻¹*N (B k) u)=λz=>(R k)⁻¹*S a (N (B k)) z from funext λz=>Ry a _ ((dF (Zf _)) z)];exact Ry a _ ((dF (Vj (Zf _) a)) x));rw[hu,hs k x,q6,show (R k)⁻¹*(-((k:O)*((k:O)+1))*N (B k) x)+2*m^2*((R k)⁻¹*N (B k) x)=(R k)⁻¹*R k*N (B k) x by dsimp[R];ring,dw (h5 k),e9]
 . have hv:CO w (U l):= (cO g.continuous);have hg:∀P:ZS,CO (N P) (U l):= (λP=>(cO (Zf P).continuous))
   have hw:∀a b:ℕ,a≠b->Z4 l (λx=>w x*N (B a) x*N (B b) x)=0:=λa b qe=>by
    let T (G F:ℕ) (x:X): O:=if (a<=G/\(G-a) % 2=0)/\(b<=F/\(F-b) % 2=0) then
     (w x*(o x)^((G-a)/2+(F-b)/2))*N (c G a) x*N (c F b) x else 0
    have hi:∀x∈U l,w x*N (B a) x*N (B b) x=∑G∈R0,∑F∈R0,T G F x:=λx _=>by
     dsimp[B,T];unfold N;rw[gA,gA,eG (s:=R0) (a:=w x),eH];apply sC;intro G _;rw[eG];apply sC;intro F _;by_cases h1:a<=G/\(G-a) % 2=0 <;> by_cases h2:b<=F/\(F-b) % 2=0
     . simp only[h1,h2,and_self,↓reduceIte,ib,map_pow];rw[show MvPolynomial.eval (⇑x) Y7=o x from QM x,cP];ring
     . simp[h1,h2]
     . simp[h1,h2]
     . simp[h1,h2]
    have h6:∀G F,CO (T G F) (U l):= λG F=>by
     dsimp[T];split_ifs
     . exact ((hv.mul ((cO cS).pow _)).mul (hg _)).mul (hg _)
     . exact gr
    rw[ZR f hi,ZB _ f λG _=>gs _ λF _=>h6 G F];refine ez λG _=>?_;rw[ZB _ f λF _=>h6 G F]
    refine ez λF _=>?_;dsimp[T];split_ifs with h
    . exact SL f (λx _=>(cL (g.mul (Z3.pow _)))) (λi x _=>by rw[Q8 i ((dF g) x) ((dF (Z3.pow _)) x),n i x,UI i (φ:=λt=>t^_) (gK.pow _)];ring) (λx hx hb=>by rw[q x hx hb,e6]) qe (M G a).1 (M G a).2 (M F b).1 (M F b).2
    . simp[Z4]
   have h3:∀(α:ℕ->O),Z4 l (λx=>w x*(∑k∈R0,α k*N (B k) x)^2)=∑k∈R0,(α k)^2*Z4 l (λx=>w x*(N (B k) x)^2):= λα=>(by have hi:∀x∈U l,w x*(∑k∈R0,α k*N (B k) x)^2=∑a∈R0,∑b∈R0,(α a*α b)*(w x*N (B a) x*N (B b) x):= (λx _=>(by rw[sq,eH,eG];apply sC;intro a _;rw[eG,eG];apply sC;intro b _;ring));have hc:∀a b,CO (λx=>(α a*α b)*(w x*N (B a) x*N (B b) x)) (U l):= (λa b=>gr.mul ((hv.mul (hg _)).mul (hg _)));rw[ZR f hi,ZB _ f λa _=>gs _ λb _=>hc a b];apply sC;intro a ha;rw[ZB _ f λb _=>hc a b,ak a (λb _ qf=>by rw[Zc,hw a b qf.symm,e5]) (λh=>absurd ha h),Zc,sq];congr 2;ext x;ring)
   have hy:∀x,N v x=∑k∈R0,(R k)⁻¹*N (B k) x:=λx=>by dsimp[v];unfold N;rw[gA];exact sC λk _=>by simp
   have q7:∀x,N e x=∑k∈R0,(1:O)*N (B k) x:=λx=>by rw[hf];unfold N;rw[gA];exact sC λk _=>by simp only[e9]
   simp_rw[hy,q7];rw[h3 (λk=>(R k)⁻¹),h3 (λ_=>1),eG];refine eu λk _=>?_
   have qc:=(V0 f (hv.fun_mul ((hg (B k)).fun_pow 2)) λx _=>c9 (y x) sN);have hl:((R k)⁻¹)^2<=(4/m^2)*(1:O)^2:=(by have qd:m^2/4<=(R k)^2:=(by have:=cz J (r k) 2;rw[cu]at this;linarith);rw[dz,cX,ea,dq (cw (abs_pos.mpr (h5 k)) |> λqg=>by rwa[cu]at qg) (J:0<4/m^2),inv_div];exact qd);rw[<-ee];exact c3 hl qc
lemma PQ {j R d:O}(fc:0<j)(l:j<R)(n:0<d)(m:∀k:ℕ,d/2<=|2*d^2-(k:O)*((k:O)+1)|){v:Q}(e:A0 j R v): ZX R v<=(4/d^2)*ZX R (λx=>Z9 v x+2*d^2*v x):=by
 have hR:0<=R:=(lt_trans fc l).le;set q:O:=R+1;have u:0<=q:=V;obtain ⟨h6,z,hj,hz,hu⟩:=M9 fc hR;set w:Q:=QQ j R;have F:CO w (U q):= (cO h6.continuous);have hp:CO v (U q):= (cO e.1.continuous);have hr:∀P:ZS,CO (N P) (U q):= (λP=>(cO (Zf P).continuous));have h7:∀x∈U q,(∃i:T,|x i|=q)->w x=0:=(λx _ ⟨i,w5⟩=>hu x (gy (by have :q<=‖x‖:=(by rw[<-w5,<-aG];exact gm x i);linarith)));set g:Q:=(λx=>Z9 v x+2*d^2*v x);have hg:A0 j R g:=(e.fo fc).add (e.const_mul (2*d^2))
 have h5:∀{h:Q},A0 j R h->∀x,w x*h x=Z5 x*h x:=λhh x=>by
  by_cases h:‖x‖<=j\/R<=‖x‖
  . rw[hh.2 x h,e5,e5]
  . push Not at h;rw[hz x h.1.le h.2.le]
 have h2:∀{h:Q},A0 j R h->Z4 q (λx=>w x*(h x)^2)=ZX R h:=λ{h} hh=>by
  unfold ZX VO;rw[V9 hR (V:R<=q) ((Zn fc hh).continuous.fun_mul hh.1.continuous) (λx hx=>by rw[hh.2 x (gy hx),e5])]
  exact ZR u λx _=>by rw[sq,<-ee,h5 hh x]
 have q4:∀{a b:Q},CO a (U q)->CO b (U q) ->
  (Z4 q (λx=>w x*a x*b x))^2<=Z4 q (λx=>w x*(a x)^2)*Z4 q (λx=>w x*(b x)^2):= λ{a b} ha hb=>by
  set A:=Z4 q (λx=>w x*(a x)^2);set B:=Z4 q (λx=>w x*a x*b x);set C:=Z4 q (λx=>w x*(b x)^2);have hq:∀t:O,0<=A*t^2+2*B*t+C:=(λt=>(by have h0:=(V0 u (F.fun_mul (((gr (c:=t).fun_mul ha).fun_add hb).fun_pow 2)) λx _=>c9 (z x) sN);have qc:CO (λx=>t^2*(w x*(a x)^2)) (U q):= gr.fun_mul (F.fun_mul (ha.fun_pow 2));have qd:CO (λx=>(2*t)*(w x*a x*b x)) (U q):= gr.fun_mul ((F.fun_mul ha).fun_mul hb);rw[ZR u (λx _=>(rr:w x*(t*a x+b x)^2=t^2*(w x*(a x)^2)+(2*t)*(w x*a x*b x)+w x*(b x)^2)),ZD u (qc.fun_add qd) (F.fun_mul (hb.fun_pow 2)),ZD u qc qd,Zc,Zc]at h0;linarith));by_cases q9:A=0
  . by_contra hl;push Not at hl
    have qe:B≠0:=λw7=>by rw[w7,cV e3,q9,e6]at hl;exact lt_irrefl 0 hl
    have h1:=hq (-(C+1)/(2*B));rw[q9,e6,e8,show 2*B*(-(C+1)/(2*B))+C=-1 by field_simp[qe];ring]at h1;linarith
  . have hy:0<A:=lt_of_le_of_ne (V0 u (F.fun_mul (ha.fun_pow 2)) λx _=>c9 (z x) sN) (Ne.symm q9);have h1:=hq (-B/A);rw[show A*(-B/A)^2+2*B*(-B/A)+C=(A*C-B^2)/A by field_simp[hy.ne'];ring,div_nonneg_iff]at h1;rcases h1 with ⟨h,_⟩ | ⟨_,h⟩ <;> linarith
 let r:ZS →ₐ[O] C(X,O):=
  { toFun:=λP=>⟨N P,(Zf P).continuous⟩,map_one':=by ext x;simp[N],
    map_mul':=λ_ _=>by ext x;simp[N],map_zero':=by ext x;simp[N],
    map_add':=λ_ _=>by ext x;simp[N],commutes':=λ_=>by ext x;simp[N] }
 have qf:r.range.SeparatesPoints:=λx y w8=>by
  obtain ⟨i,hi⟩:∃i:T,x i≠y i:=by by_contra q3;push Not at q3;exact w8 (by ext i;exact q3 i)
  exact ⟨r (MvPolynomial.X i),⟨r (MvPolynomial.X i),⟨MvPolynomial.X i,rfl⟩,rfl⟩,by simpa[r,N] using hi⟩
 have q5:∀ δ:O,0<δ->∃p:ZS,(∀x∈U q,|N p x-v x| < δ)/\(Z4 q (λx=>w x*v x*N p x))^2<=(4/d^2)*ZX R g*Z4 q (λx=>w x*(N p x)^2):= (λδ w9=>(by obtain ⟨_,⟨p,rfl⟩,happrox⟩:=ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints qf ⟨v,e.1.continuous⟩ (UR q) w9;have s:∀x∈U q,|N p x-v x| < δ:=(λx hx=>by simpa[r,aG] using happrox x hx);obtain ⟨RQ,g2,q0⟩:=Ps u n m h6 z hj h7 p;have q6:Z4 q (λx=>w x*v x*N p x)=Z4 q (λx=>w x*g x*N RQ x):=(by have qg:=RV u (λx _=>(cL h6)) (λx _=>(cL e.1)) (λx _=>(cL (Zf RQ))) (λa x _=>hj a x) h7;have hk:CO (Z9 (N RQ)) (U q):= (cO (gN λa _=>Vj (Vj (Zf RQ) a) a).continuous);have qh:CO (λx=>2*d^2*(w x*v x*N RQ x)) (U q):= gr.fun_mul ((F.fun_mul hp).fun_mul (hr RQ));rw[ZR u (λx _=>show w x*v x*N p x=w x*v x*Z9 (N RQ) x+2*d^2*(w x*v x*N RQ x) by rw[<-g2 x];ring),ZR u (λx _=>show w x*g x*N RQ x=w x*Z9 v x*N RQ x+2*d^2*(w x*v x*N RQ x) by dsimp[g];ring),ZD u ((F.fun_mul hp).fun_mul hk) qh,ZD u ((F.fun_mul (cO (e.fo fc).1.continuous)).fun_mul (hr RQ)) qh,qg]);refine ⟨p,s,?_⟩;rw[q6];have qi:=q4 (cO hg.1.continuous) (hr RQ);rw[h2 hg]at qi;linarith[qi.trans (c2 q0 (YI fc hR hg))]));obtain ⟨Mv,w3⟩:=(UR q).exists_bound_of_continuousOn hp;obtain ⟨Mw,w4⟩:=(UR q).exists_bound_of_continuousOn F;set M:O:=max Mv 1+max Mw 1;have hc:0<M:=by dsimp[M];exact J
 set hs:O:=(2*q)^3;have qz:0<=hs:=J;have qs:(ZX R v)^2<=(4/d^2)*ZX R g*ZX R v:=by
  by_contra hl;push Not at hl;set η:O:=(ZX R v)^2-(4/d^2)*ZX R g*ZX R v;have qk:0<η:=dQ.mpr hl;set C1:O:=M^2*hs;set C2:O:=3*M^2*hs;set K:O:=2*(ZX R v+C1)*C1+(4/d^2)*ZX R g*C2+1;have hd:0<K:=(by have:=YI fc hR e;have:=YI fc hR hg;dsimp[K,C1,C2];exact J);set δ:O:=min 1 (η/(2*K));have G:0<δ:=dk e0 J;have ql:δ<=1:=dn _ _;obtain ⟨p,s,qp⟩:=q5 δ G
  have qm:∀x∈U q,w x<=M:=λx hx=>by have:=w4 x hx;rw[aG,cg (z x)]at this;dsimp[M];linarith[dl Mw 1,dm Mv 1]
  have qn:∀x∈U q,|v x|<=M:=λx hx=>by have:=w3 x hx;rw[aG]at this;dsimp[M];linarith[dl Mv 1,dm Mw 1]
  have q7:CO (λx=>w x*(v x)^2) (U q):= F.fun_mul (hp.fun_pow 2);have Z:∀{f:Q} {c:O},CO f (U q)->(∀x∈U q,|f x-w x*(v x)^2|<=c*δ) ->
   |Z4 q f-ZX R v|<=c*hs*δ:=λ{f c} hf wb=>by
   rw[<-h2 e,<-UT u hf q7];exact (N1 u (hf.sub q7)).trans ((Yg u (hf.sub q7).abs (gr (c:=c*δ)) wb).trans_eq (by rw[VJ];dsimp[hs];ring))
  have w0:|Z4 q (λx=>w x*v x*N p x)-ZX R v|<=C1*δ :=
   Z (c:=M^2) ((F.fun_mul hp).fun_mul (hr p)) λx hx=>by rw[(rr:w x*v x*N p x-w x*(v x)^2=w x*v x*(N p x-v x)),cl,cl,cg (z x)];linarith[c8 (c8 (qm x hx) (qn x hx) aN hc.le) (s x hx).le aN J]
  have w1:|Z4 q (λx=>w x*(N p x)^2)-ZX R v|<=C2*δ :=
   Z (c:=3*M^2) (F.fun_mul ((hr p).fun_pow 2)) λx hx=>by
    rw[(rr:w x*(N p x)^2-w x*(v x)^2=w x*(N p x+v x)*(N p x-v x)),cl,cl,cg (z x)]
    have ht:|N p x+v x|<=3*M:=aT (by
     have:=cd (N p x) (v x);have wd:1<=M:=by dsimp[M];linarith[dm Mv 1,dm Mw 1]
     linarith[qn x hx,(s x hx).le])
    linarith[c8 (c8 (qm x hx) ht aN hc.le) (s x hx).le aN J]
  set P1:=Z4 q (λx=>w x*v x*N p x);set P2:=Z4 q (λx=>w x*(N p x)^2);have qu:(ZX R v)^2-2*(ZX R v+C1)*C1*δ<=P1^2:=(by have he:0<=C1:=(by dsimp[C1];exact J);have q8:|(ZX R v)^2-P1^2|<=2*(ZX R v+C1)*C1*δ:=(by rw[(rr:(ZX R v)^2-P1^2=-(P1-ZX R v)*(P1+ZX R v)),cl,cn];have ht:|P1+ZX R v|<=2*(ZX R v+C1):=(by have:=cd P1 (ZX R v);rw[cg (YI fc hR e)]at this;have wf:|P1|<=ZX R v+C1:=(by linarith[c4 he ql]);exact aT (by rw[cg (YI fc hR e)];linarith));linarith[c8 w0 ht aN (c9 he G.le)]);linarith[(aM q8).2]);have qo:K*δ<=η/2:=(c2 (dp 1 (η/(2*K))) hd.le).trans_eq (by field_simp[hd.ne']);have w2:=c2 (show P2<=ZX R v+C2*δ by linarith[(aM w1).2]) (c9 (J:0<=4/d^2) (YI fc hR hg));dsimp[η,K]at qo;linarith[G.le]
 rcases di (YI fc hR e) with h0 | qq
 . rw[<-h0];exact c9 J (YI fc hR hg)
 . exact le_of_mul_le_mul_right (V:ZX R v*ZX R v<=(4/d^2)*ZX R g*ZX R v) qq
lemma QP {a R γ:O}(fc:0<a){w:Q}(b:A0 a R w):
 let v:Q:=λx=>if x=0 then 0 else ‖x‖^(-γ)*w x
 (∀y:X,w y=if y=0 then 0 else ‖y‖^γ*v y) /\
 (∀(y:X) (c:O),y≠0->wt γ y*(‖y‖^γ*c)^2=Z5 y*c^2):=
 ⟨λy=>by
  by_cases d:y=0
  . rw[hT d,b.2 y (gx (by rw[d,db];exact fc.le))]
  . rw[hO d];dsimp only;rw[hO d,<-ee,<-aC (nP d),add_neg_cancel,Real.rpow_zero,e9],
  λy c d=>by
   unfold wt Z5;rw[hO d,hO d,cR,<-ee,<-ax (‖y‖^γ) 2,<-aD (d8 y),<-aC (nP d)];congr 2;ring⟩
lemma Pm {d R γ:O}(fc:0<d){w:Q}(c:A0 d R w):
 let v:Q:=λx=>if x=0 then 0 else ‖x‖^(-γ)*w x
 ∀x:X,wt γ x*((w x)^2+o x*∑i:T,(W i w x)^2+(o x)^2*∑i:T,∑j:T,(W i (W j w) x)^2)<=(1+14*γ^2+6*γ^4)*(Z5 x*v x*v x)+(14+24*γ^2)*(Z5 x*E v x*E v x)+6*(Z5 x*E (E v) x*E (E v) x)+(7+8*γ^2)*(∑a:T,Z5 x*S a v x*S a v x)+8*(∑a:T,Z5 x*S a (E v) x*S a (E v) x)+2*(∑a:T,∑b:T,Z5 x*S b (S a v) x*S b (S a v) x):=by
 intro v x;have k:A0 d R v:=c.rpow_mul fc (-γ);obtain ⟨g,f⟩:=QP (γ:=γ) fc c;by_cases h:‖x‖<=d
 . simp[c.2 x (gx h),λi=>(c.fg fc i).2 x (gx h),λi j=>((c.fg fc j).fg fc i).2 x (gx h),k.2 x (gx h),(k.fh fc).2 x (gx h),((k.fh fc).fh fc).2 x (gx h),λa=>(k.fj fc a).2 x (gx h),λa=>((k.fh fc).fj fc a).2 x (gx h),λa b=>((k.fj fc a).fj fc b).2 x (gx h)]
 . push Not at h;have e:x≠0:=nQ V;have m:0<=wt γ x:=(by unfold wt;rw[hO e];exact aw (d8 x) _);have h0:0<=Z5 x:=(by unfold Z5;rw[hO e];exact aw (d8 x) _);have r:∀y,y≠0->E w y=‖y‖^γ*(E v y+γ*v y):= (λy p=>(by have s:w =ᶠ[nh y] λz=>‖z‖^γ*v z:=(eS (mN gW p) λz hz=>by rw[g z,hO hz]);rw[show E w y=E (λz=>‖z‖^γ*v z) y by unfold E;exact sC λi _=>by rw[Z1 s],Uj p γ ((dF k.1) y)]));have t:∀a y,y≠0->S a w y=‖y‖^γ*S a v y:=(λa y p=>(by rw[Ui a (eS (mN gW p) λz hz=>by rw[g z,hO hz]),UP p γ a ((dF k.1) y)]));have q:E w =ᶠ[nh x] λy=>‖y‖^γ*(E v y+γ*v y):= (eS (mN gW e) λy p=>r y p);have l:DA (λy=>E v y+γ*v y) x:=((dF (k.fh fc).1) x).add (((dF k.1) x).const_mul γ);have u:∀i:T,W i (λy=>E v y+γ*v y) x=W i (E v) x+γ*W i v x:=(λi=>(by rw[ZZ ((dF (k.fh fc).1) x) (((dF k.1) x).const_mul γ),Zl γ ((dF k.1) x)]));have A:E (E w) x=‖x‖^γ*(E (E v) x+2*γ*E v x+γ^2*v x):=by
    rw[show E (E w) x=E (λy=>‖y‖^γ*(E v y+γ*v y)) x by unfold E;exact sC λi _=>gB (x i * ·) (Z1 q),Uj e γ l,show E (λy=>E v y+γ*v y) x=E (E v) x+γ*E v x by
     change ∑i:T,x i*W i (λy=>E v y+γ*v y) x=(∑i:T,x i*W i (E v) x)+γ*(∑i:T,x i*W i v x);simp only[u,eJ];ring]
    ring
   have B:∀a:T,S a (E w) x=‖x‖^γ*(S a (E v) x+γ*S a v x):= (λa=>(by rw[Ui a q,UP e γ a l];congr 1;fin_cases a <;> (simp only[S,u];ring)));have F:∀a b:T,S b (S a w) x=‖x‖^γ*S b (S a v) x:=(λa b=>(by rw[Ui b (eS (mN gW e) λy p=>t a y p),UP e γ b ((dF (k.fj fc a).1) x)]));have n:(w x)^2+o x*∑i:T,(W i w x)^2+(o x)^2*∑i:T,∑j:T,(W i (W j w) x)^2<=(w x)^2+7*(E w x)^2+7*∑a:T,(S a w x)^2+2*(E (E w) x)^2+4*∑a:T,(S a (E w) x)^2+2*∑a:T,∑b:T,(S b (S a w) x)^2:=(by linarith[Np (x:=x) (cL c.1),VF w x]);have h1:wt γ x*(w x)^2=Z5 x*v x*v x:=(by rw[g x,hO e,f x (v x) e];ring);have P:wt γ x*(E w x)^2<=2*(Z5 x*E v x*E v x)+2*γ^2*(Z5 x*v x*v x):=(by rw[r x e,f x _ e];nlinarith[cv (E v x-γ*v x)]);have G:wt γ x*(E (E w) x)^2<=3*(Z5 x*E (E v) x*E (E v) x)+12*γ^2*(Z5 x*E v x*E v x)+3*γ^4*(Z5 x*v x*v x):=by
    rw[A,f x _ e]
    linarith[c2 (show (E (E v) x+2*γ*E v x+γ^2*v x)^2<=3*(E (E v) x)^2+12*γ^2*(E v x)^2+3*γ^4*(v x)^2 by
     nlinarith[cv (E (E v) x-2*γ*E v x),cv (E (E v) x-γ^2*v x),cv (2*γ*E v x-γ^2*v x)]) h0]
   have Z:wt γ x*∑a:T,(S a w x)^2=∑a:T,Z5 x*S a v x*S a v x:=(by rw[eG];exact sC λa _=>by rw[t a x e,f x _ e];ring);have K:wt γ x*∑a:T,(S a (E w) x)^2<=2*(∑a:T,Z5 x*S a (E v) x*S a (E v) x)+2*γ^2*(∑a:T,Z5 x*S a v x*S a v x):=by
    rw[eG,eG,eG,<-eo]
    exact eu λa _=>by rw[B a,f x _ e];nlinarith[cv (S a (E v) x-γ*S a v x)]
   have M:wt γ x*∑a:T,∑b:T,(S b (S a w) x)^2=∑a:T,∑b:T,Z5 x*S b (S a v) x*S b (S a v) x:=by
    rw[eG];refine sC λa _=>?_
    rw[eG];exact sC λb _=>by rw[F a b,f x _ e];ring
   linarith[c2 n m]
lemma Rt {g R γ:O}(fc:0<g)(e:g<R)(h:2<=γ)(f:∀k:ℕ,γ/2<=|2*γ^2-(k:O)*((k:O)+1)|){v:Q}(d:A0 g R v):
 let c:=ZX R (λx=>2*E (E v) x+4*γ*E v x+Z9 v x+2*γ^2*v x)
 0<=c /\
 γ^2*ZX R v<=4*c /\
 γ^2*ZX R (E v)<=(1/8:O)*c /\
 ZX R (E (E v))<=(1/4:O)*c /\
 (∑a:T,ZX R (S a v))<=19*c /\
 (∑a:T,ZX R (S a (E v)))<=(1/4:O)*c /\
 (∑a:T,∑b:T,ZX R (S b (S a v)))<=34*γ^2*c:=by
 intro c;have m:0<=R:=(lt_trans fc e).le;have i:0<γ:=V;have h6:=PE (γ:=γ) fc m d;have h4:=YI fc m ((d.fh fc).fh fc);have w:=YI fc m (d.fh fc);have F:0<=8*γ^2*ZX R (E v):= c9 J w;have h5:0<=∑a:T,ZX R (S a (E v)):= (ev λa _=>YI fc m ((d.fh fc).fj fc a));have h7:=YI fc m ((d.fo fc).add (d.const_mul (2*γ^2)));have fJ:0<=c:=(by dsimp[c];linarith);have r:ZX R (E (E v))<=(1/4:O)*c:=(by dsimp[c];linarith);have y:γ^2*ZX R (E v)<=(1/8:O)*c:=(by dsimp[c];linarith);have s:∑a:T,ZX R (S a (E v))<=(1/4:O)*c:=(by dsimp[c];linarith);have n:ZX R (λx=>Z9 v x+2*γ^2*v x)<=c:=(by dsimp[c];linarith);have j:γ^2*ZX R v<=4*c:=(by have h1:=c2 ((PQ fc e i f d).trans (c2 n J)) (cv γ);have :γ^2*(4/γ^2*c)=4*c:=(by field_simp[i.ne']);linarith);have l:ZX R (Z9 v)<=34*γ^2*c:=(by have hS:A0 g R (λx=>Z9 v x+2*γ^2*v x):= (d.fo fc).add (d.const_mul (2*γ^2));have G:CO (λx=>Z5 x*Z9 v x*Z9 v x) (U R):= (cO (Zn fc (d.fo fc)).continuous).mul (cO (d.fo fc).1.continuous);have K:CO (λx=>2*(Z5 x*(Z9 v x+2*γ^2*v x)*(Z9 v x+2*γ^2*v x))) (U R):= gr.mul ((cO (Zn fc hS).continuous).mul (cO hS.1.continuous));have M:CO (λx=>8*γ^4*(Z5 x*v x*v x)) (U R):= gr.mul ((cO (Zn fc d).continuous).mul (cO d.1.continuous));have P:CO (λx=>2*(Z5 x*(Z9 v x+2*γ^2*v x)*(Z9 v x+2*γ^2*v x))+8*γ^4*(Z5 x*v x*v x)) (U R):= K.add M;have h1:=(Yg m G P λx _=>(by have z:0<=Z5 x:=(by unfold Z5;split_ifs <;> [exact hJ;exact aw (d8 x) _]);have he:=c2 (show (Z9 v x)^2<=2*(Z9 v x+2*γ^2*v x)^2+8*γ^4*(v x)^2 by nlinarith[cv (Z9 v x+4*γ^2*v x)]) z;have e1:Z5 x*Z9 v x*Z9 v x=Z5 x*(Z9 v x)^2:=rr;have e2:2*(Z5 x*(Z9 v x+2*γ^2*v x)*(Z9 v x+2*γ^2*v x))+8*γ^4*(Z5 x*v x*v x)=Z5 x*(2*(Z9 v x+2*γ^2*v x)^2+8*γ^4*(v x)^2):= rr;linarith));rw[ZD m K M,Zc,Zc]at h1;change ZX R (Z9 v)<=2*ZX R (λx=>Z9 v x+2*γ^2*v x)+8*γ^4*ZX R v at h1;nlinarith[n,j,fJ,(nl:4<=γ^2)]);have A:∑a:T,ZX R (S a v)<=19*c:=by
  have p:∑a:T,ZX R (S a v)=-VO R (Z9 v) v:=(by rw[VT fc m d d,dX];rfl);have Z:CO (λx=>γ^2*(Z5 x*v x*v x)) (U R):= gr.mul ((cO (Zn fc d).continuous).mul (cO d.1.continuous));have h2:CO (λx=>2*(Z5 x*Z9 v x*v x)) (U R):= gr.mul ((cO (Zn fc (d.fo fc)).continuous).mul (cO d.1.continuous));have u:CO (λx=>γ^2*(Z5 x*v x*v x)+2*(Z5 x*Z9 v x*v x)) (U R):= Z.add h2;have h3:CO (λx=>(γ^2)⁻¹*(Z5 x*Z9 v x*Z9 v x)) (U R):= gr.mul ((cO (Zn fc (d.fo fc)).continuous).mul (cO (d.fo fc).1.continuous));have B:CO (λx=>(γ^2*(Z5 x*v x*v x)+2*(Z5 x*Z9 v x*v x))+(γ^2)⁻¹*(Z5 x*Z9 v x*Z9 v x)) (U R):= u.add h3;have h0:0<=Z4 R (λx=>(γ^2*(Z5 x*v x*v x)+2*(Z5 x*Z9 v x*v x))+(γ^2)⁻¹*(Z5 x*Z9 v x*Z9 v x)):=
   V0 m B λx _=>by have z:0<=Z5 x:=(by unfold Z5;split_ifs <;> [exact hJ;exact aw (d8 x) _]);have hc:(γ^2*(Z5 x*v x*v x)+2*(Z5 x*Z9 v x*v x))+(γ^2)⁻¹*(Z5 x*Z9 v x*Z9 v x)=Z5 x*(γ*v x+γ⁻¹*Z9 v x)^2:=(by field_simp[i.ne'];ring);rw[hc];exact c9 z sN
  rw[ZD m u h3,ZD m Z h2,Zc,Zc,Zc]at h0;change 0<=γ^2*ZX R v+2*VO R (Z9 v) v+(γ^2)⁻¹*ZX R (Z9 v) at h0;have q:(γ^2)⁻¹*ZX R (Z9 v)<=34*c:=(by have:=c2 l (dt.mpr (cv γ));have :(γ^2)⁻¹*(34*γ^2*c)=34*c:=(by field_simp[i.ne']);linarith);linarith[p,h0,j,q]
 have t:∑a:T,∑b:T,ZX R (S b (S a v))<=34*γ^2*c:=(by rw[eB,QY fc m d];exact l);exact ⟨fJ,j,y,r,A,s,t⟩
theorem PF {d R γ:O}(fc:0<d)(c:d<R)(g:2<=γ)(f:∀k:ℕ,γ/2<=|2*γ^2-(k:O)*((k:O)+1)|){w:Q}(e:A0 d R w): Z4 R (λx=>wt γ x*((w x)^2+o x*∑i:T,(W i w x)^2+(o x)^2*∑i:T,∑j:T,(W i (W j w) x)^2))<=300*γ^2*Z4 R (λx=>wt γ x*(Yx w x)^2):=by
 have s:0<=R:=(lt_trans fc c).le;let v:Q:=(λx=>if x=0 then 0 else ‖x‖^(-γ)*w x);have p:A0 d R v:=e.rpow_mul fc (-γ);obtain ⟨K,Z⟩:=QP (γ:=γ) fc e;have u:Z4 R (λx=>wt γ x*(Yx w x)^2)=ZX R (λx=>2*E (E v) x+4*γ*E v x+Z9 v x+2*γ^2*v x):=by
  unfold ZX VO;refine ZR s λx _=>?_
  by_cases A:‖x‖<=d
  . dsimp only;rw[(e.Fs fc).2 x (gx A),((p.fh fc).fh fc).2 x (gx A),(p.fh fc).2 x (gx A),(p.fo fc).2 x (gx A),p.2 x (gx A)];ring
  . push Not at A;have B:x≠0:=nQ V;have g2:w =ᶠ[nh x] λy=>‖y‖^γ*v y :=
     eS (mN gW B) λy hy=>by rw[K y,hO hy]
    have M:Yx w x=Yx (λy=>‖y‖^γ*v y) x:=(by have q0:∀i j,W i (W j w) x=W i (W j (λy=>‖y‖^γ*v y)) x:=(λi j=>Z1 (g2.eventually_nhds.mono λy hy=>Z1 hy));unfold Yx YA;simp[q0]);rw[M,N3 B γ (cL p.1),Z x _ B];ring
 set m:O:=ZX R (λx=>2*E (E v) x+4*γ*E v x+Z9 v x+2*γ^2*v x);have hm:=Rt fc c g f p;change 0<=m/\γ^2*ZX R v<=4*m/\γ^2*ZX R (E v)<=(1/8:O)*m/\ZX R (E (E v))<=(1/4:O)*m/\(∑a:T,ZX R (S a v))<=19*m/\(∑a:T,ZX R (S a (E v)))<=(1/4:O)*m/\(∑a:T,∑b:T,ZX R (S b (S a v)))<=34*γ^2*m at hm;obtain ⟨fJ,hg,hi,h0,hj,h4,h5⟩:=hm;have h7:=YI fc s (p.fh fc);have P:CO (λx=>wt γ x*((w x)^2+o x*∑i:T,(W i w x)^2+(o x)^2*∑i:T,∑j:T,(W i (W j w) x)^2)) (U R):=(by have r:∀{h:Q},A0 d R h->CO (λx=>wt γ x*(h x)^2) (U R):= (λ{h} hh=>(by rw[show (λx=>wt γ x*(h x)^2)=λx=>(if x=0 then 0 else ‖x‖^(-(3+2*γ))*h x)*h x from funext λx=>by unfold wt;split_ifs <;> ring];exact ((hh.rpow_mul fc (-(3+2*γ))).1.continuous.mul hh.1.continuous).continuousOn));rw[show (λx=>wt γ x*((w x)^2+o x*∑i:T,(W i w x)^2+(o x)^2*∑i:T,∑j:T,(W i (W j w) x)^2))=λx=>(wt γ x*(w x)^2+o x*∑i:T,wt γ x*(W i w x)^2)+(o x)^2*∑i:T,∑j:T,wt γ x*(W i (W j w) x)^2 from funext λx=>by simp only[eJ];ring];exact ((r e).add ((cO cS).mul (gs _ λi _=>r (e.fg fc i)))).add (((cO cS).pow 2).mul (gs _ λi _=>gs _ λj _=>r ((e.fg fc j).fg fc i))));have l:∀{h:Q},A0 d R h->CO (λx=>Z5 x*h x*h x) (U R):= (λhh=>(cO (Zn fc hh).continuous).mul (cO hh.1.continuous));let f1:Q:=(λx=>(1+14*γ^2+6*γ^4)*(Z5 x*v x*v x));let f2:Q:=(λx=>(14+24*γ^2)*(Z5 x*E v x*E v x));let f3:Q:=(λx=>6*(Z5 x*E (E v) x*E (E v) x));let f4:Q:=(λx=>(7+8*γ^2)*(∑a:T,Z5 x*S a v x*S a v x));let f5:Q:=(λx=>8*(∑a:T,Z5 x*S a (E v) x*S a (E v) x));let f6:Q:=(λx=>2*(∑a:T,∑b:T,Z5 x*S b (S a v) x*S b (S a v) x));have hp:CO f1 (U R):= gr.mul (l p);have hq:CO f2 (U R):= gr.mul (l (p.fh fc));have hr:CO f3 (U R):= gr.mul (l ((p.fh fc).fh fc));have hs:CO f4 (U R):= gr.mul (gs eF λa _=>l (p.fj fc a));have ht:CO f5 (U R):= gr.mul (gs eF λa _=>l ((p.fh fc).fj fc a));have hu:CO f6 (U R):= gr.mul (gs eF λa _=>gs eF λb _=>l ((p.fj fc a).fj fc b));have h6:CO (λx=>f1 x+f2 x) (U R):= hp.add hq;have F:CO (λx=>f1 x+f2 x+f3 x) (U R):= h6.add hr;have t:CO (λx=>f1 x+f2 x+f3 x+f4 x) (U R):= F.add hs;have q:CO (λx=>f1 x+f2 x+f3 x+f4 x+f5 x) (U R):= t.add ht;have z:CO (λx=>f1 x+f2 x+f3 x+f4 x+f5 x+f6 x) (U R):= q.add hu;have G:=(Yg s P z λx _=>Pm (γ:=γ) fc e x);rw[ZD s q hu,ZD s t ht,ZD s F hs,ZD s h6 hr,ZD s hp hq]at G;have q1:Z4 R f1=(1+14*γ^2+6*γ^4)*ZX R v:=Zc _ _ _;have q3:Z4 R f2=(14+24*γ^2)*ZX R (E v):= Zc _ _ _;have q4:Z4 R f3=6*ZX R (E (E v)):= Zc _ _ _;have q5:Z4 R f4=(7+8*γ^2)*(∑a:T,ZX R (S a v)):=(by dsimp[f4];rw[Zc,ZB eF s λa _=>l (p.fj fc a)];rfl);have q6:Z4 R f5=8*(∑a:T,ZX R (S a (E v))):=(by dsimp[f5];rw[Zc,ZB eF s λa _=>l ((p.fh fc).fj fc a)];rfl);have q7:Z4 R f6=2*(∑a:T,∑b:T,ZX R (S b (S a v))):=by
  dsimp[f6];rw[Zc,ZB eF s λa _=>gs eF λb _=>l ((p.fj fc a).fj fc b)]
  congr 1;exact sC λa _=>ZB eF s λb _=>l ((p.fj fc a).fj fc b)
 rw[q1,q3,q4,q5,q6,q7]at G;rw[u];change Z4 R _<=300*γ^2*m;have n:4<=γ^2:=nl;have he:=YI fc s p;have hf:0<=∑a:T,ZX R (S a v):= (ev λa _=>YI fc s (p.fj fc a));have q8:(1+14*γ^2+6*γ^4)*ZX R v<=39*γ^2*m:=(by have h2:=c3 (nl:1+14*γ^2+6*γ^4<=(39/4:O)*γ^4) he;have h3:(39/4:O)*γ^4*ZX R v=(39/4:O)*γ^2*(γ^2*ZX R v):= rr;nlinarith[hg]);have q9:(14+24*γ^2)*ZX R (E v)<=γ^2*m:=(by have h2:=c3 (nl:14+24*γ^2<=28*γ^2) h7;nlinarith[hi,fJ]);have qa:6*ZX R (E (E v))<=γ^2*m:=(by nlinarith[h0,fJ]);have qb:(7+8*γ^2)*(∑a:T,ZX R (S a v))<=186*γ^2*m:=(by have ha:=c3 (show 7+8*γ^2<=9.75*γ^2 by nlinarith only[n]) hf;have hb:=c2 hj (J:(0:O)<=9.75*γ^2);have h1:=ha.trans hb;linarith only[h1,c9 (cv γ) fJ]);have qc:8*(∑a:T,ZX R (S a (E v)))<=γ^2*m:=(by nlinarith only[h4,fJ,n]);have qd:2*(∑a:T,∑b:T,ZX R (S b (S a v)))<=68*γ^2*m:=(by linarith only[h5]);exact G.trans (by linarith only[q8,q9,qa,qb,qc,qd,c9 (cv γ) fJ])
lemma QX:Continuous (λq:(O × O) × O=>q.1.1•Rn q.1.2 q.2):=by
 have c:(λq:(O × O) × O=>q.1.1•Rn q.1.2 q.2)=λq=>WithLp.toLp 2 (λi:T =>
  match i with
  | ⟨0,_⟩=>q.1.1*(sin q.1.2*cos q.2)
  | ⟨1,_⟩=>q.1.1*(sin q.1.2*sin q.2)
  | ⟨2,_⟩=>q.1.1*cos q.1.2):=by
  funext q;ext i;fin_cases i <;> simp[Rn]
 rw[c];refine (bo 2 (λ_:T=>O)).comp (gI λi=>?_);have d:Continuous (λq:(O × O) × O=>q.1.1):= gG.comp gG;have a:Continuous (λq:(O × O) × O=>q.1.2):= gH.comp gG;have b:Continuous (λq:(O × O) × O=>q.2):= gH;fin_cases i
 . exact d.mul ((aX.comp a).mul (aY.comp b))
 . exact d.mul ((aX.comp a).mul (aX.comp b))
 . exact d.mul (aY.comp a)
lemma VC {f:T->Q}{y:X}(a:∀i,iL (f i) y): iL (λz=>∑i:T,f i z) y:=by simp_rw[eJ];exact ((a 0).add (a 1)).add (a 2)
lemma Uv {x:X}(a:x≠0): C9 (λy:X=>‖y‖) x:=(Zw a 1).congr_of_eventuallyEq (eS (mN gW a) λ_ _=>by simp)
lemma Rf (x:X): 0<=Z5 x:=by unfold Z5;split_ifs <;> [exact hJ;exact aw (d8 x) _]
lemma Ko (a:O)(x:X): 0<=wt a x:=by unfold wt;split_ifs <;> [exact hJ;exact aw (d8 x) _]
lemma Uk {f g:Q}{x:X}(h:f =ᶠ[nh x] g): E f x=E g x:=by unfold E;exact sC λi _=>gB (x i * ·) (Z1 h)
lemma UC {f g:Q}{x:X}(h:f =ᶠ[nh x] g): Yx f x=Yx g x:=by have a:∀i j,W i (W j f) x=W i (W j g) x:=(λi j=>Z1 (h.eventually_nhds.mono λ_ b=>Z1 b));unfold Yx YA;simp[a]
lemma VQ {f:Q}{x:X}(h:f =ᶠ[nh x] λ_=>(0:O)): (∀i,W i f x=0)/\E f x=0:=⟨λi=>by rw[Z1 h,ZA],by rw[Uk h];unfold E;simp[ZA]⟩
lemma RJ {f:T->O}{M:O}(h:∀i:T,|f i|<=M): |∑i:T,f i|<=3*M:=(en _ _).trans (by rw[eJ];linarith only[h 0,h 1,h 2])
lemma P3 {f:Q}{y:X}{R:O}(a:‖y‖<=R): |E f y|<=R*∑i:T,|W i f y|:=by
 unfold E
 exact (en _ _).trans ((eu λi _=>by
  rw[cl];exact c3 ((aG _ ▸ gm y i).trans a) aN).trans_eq (eG _ _ _).symm)
lemma Rz (m:ℕ){k:ℕ}(a:1<=k): (D m)^k<=D m:=(cy (Zd m).le ((Yd m).trans Y) a).trans_eq (cN _)
lemma Rx (m:ℕ): sqrt (H m:O)<=(H m:O):= Real.sqrt_le_iff.mpr ⟨by linarith[ZE m],by nlinarith[ZE m]⟩
lemma RO (v y:X): (1+YF (L v y))⁻¹<=4/3:=(dq (ZF _) Y).mpr (by linarith[SC (L v y)])
lemma S3 {a b c d:O}(e:a<=b)(f:b<=c)(h:c<=d){g:O->O}(j:Continuous g)(i:∀t∈Icc a d,0<=g t): (∫ t in b..c,g t)<=∫ t in a..d,g t:=by have h1:=a5 (j.intervalIntegrable (μ:=volume) a b) (j.intervalIntegrable (μ:=volume) b c);have h2:=a5 (j.intervalIntegrable (μ:=volume) a c) (j.intervalIntegrable (μ:=volume) c d);have hL:0<=∫ t in a..b,g t:=(a8 e λt k=>i t ⟨k.1,k.2.trans (f.trans h)⟩);have hR:0<=∫ t in c..d,g t:=(a8 h λt k=>i t ⟨(e.trans f).trans k.1,k.2⟩);linarith
lemma St {r_lo:O}(c:0<r_lo){a:Q}(d:Continuous a)(b:∀z,‖z‖<=r_lo->a z=0): Continuous (λy=>Z5 y*a y):=by
 rw[gu];intro y;by_cases f:‖y‖<r_lo
 . exact gD.congr (eS (mN (gX gE gq) f) λz g=>by dsimp only;rw[b z g.le,e5])
 . have e:y≠0:=nQ V;exact ((Zw e (-3)).continuousAt.fun_mul d.continuousAt).congr (eS (mN gW e) λz g=>by dsimp only;unfold Z5;rw[hO g])
lemma RD (t:O): 1-t^2/2<=cos t:=by
 have c:∀x:O,0<=x->1-x^2/2<=cos x:=(λx e=>(by let g:O->O:=(λu=>cos u-(1-u^2/2));have a:∀u:O,iM g (u-sin u) u:=(λu=>(by have f:iM (λs:O=>cos s) (-sin u) u:=b3 u;have h:iM (λs:O=>1-s^2/2) (-u) u:=(by have:=((d3 2 u).div_const 2).const_sub 1;exact this.congr_deriv rr);exact (f.sub h).congr_deriv rr));have b:MonotoneOn g (Ici 0):= monotoneOn_of_deriv_nonneg (convex_Ici 0) (λu _=>(cW (a u).continuousAt)) (λu _=>(a u).differentiableAt.differentiableWithinAt) (λu j=>by rw[(a u).deriv];linarith[Real.sin_le (interior_subset j)]);have d:g 0<=g x:=b Set.self_mem_Ici e e;dsimp[g]at d;rw[Real.cos_zero]at d;linarith));by_cases i:0<=t
 . exact c t i
 . have:=c (-t) V;rw[Real.cos_neg,neg_sq]at this;exact this
lemma Um (m:ℕ): (H m:O)^2*D m=1:=by unfold H D;push_cast;rw[<-d0 (2:O) ((m0 m)^2),<-d0 ((2:O)^_) 2,<-ig,<-cZ n2];have a:(((m0 m)^2:ℕ): ℤ)*((2:ℕ): ℤ) + -(2*((m0 m:ℤ)^2))=0:=(by push_cast;ring);rw[a,zpow_zero]
lemma Ms (m:ℕ): (ZI m)^2=(H m:O)*((H m:O)+1)/2:=aK J
lemma Vs (m:ℕ): (7/10:O)*(H m:O)<=ZI m/\ZI m<=(3/4:O)*(H m:O):=by
 have hd:(1000:O)<=(H m:O):= ZE m;have a:0<=ZI m:=aI _;have b:=Ms m;constructor
 . nlinarith[cv (ZI m-(7/10:O)*(H m:O))]
 . nlinarith[cv ((3/4:O)*(H m:O)-ZI m)]
def ZH (m:ℕ): O:=ZI m+1/4
lemma VK (m:ℕ): (7/10:O)*(H m:O)<=ZH m/\ZH m<=(H m:O)/\2<=ZH m:=by have ha:=Vs m;have hd:=ZE m;unfold ZH;exact ⟨ V,V,V⟩
lemma Ke (m:ℕ)(k:ℕ): ZH m/2<=|2*(ZH m)^2-(k:O)*((k:O)+1)|:=by
 have ha:=Vs m;have hd:=ZE m;have f:2*(ZH m)^2=(H m:O)*((H m:O)+1)+ZI m+1/8:=(by unfold ZH;linarith[Ms m]);by_cases g:k<=H m
 . have c:(k:O)<=(H m:O):=(by exact_mod_cast g);have d:(k:O)*((k:O)+1)<=(H m:O)*((H m:O)+1):=(by nlinarith[eM (α:=O) k]);have a:ZH m/2<=2*(ZH m)^2-(k:O)*((k:O)+1):=(by unfold ZH at *;linarith);exact a.trans (dc _)
 . have e:H m+1<=k:=oo;have c:(H m:O)+1<=(k:O):=(by exact_mod_cast e);have d:((H m:O)+1)*((H m:O)+2)<=(k:O)*((k:O)+1):= nl;have b:ZH m/2<=(k:O)*((k:O)+1)-2*(ZH m)^2:=(by unfold ZH at *;linarith);rw[abs_sub_comm];exact b.trans (dc _)
def Sw:X →L[O] ℂ:=bm.comp (ep (0:T))+(gw•bm).comp (ep (1:T))
lemma Qx (y:X): Sw y=(y 0:ℂ)+(y 1:ℂ)*gw:=by simp[Sw,ed]
lemma SX (l:ℕ)(x:X): HasFDerivAt (λy:X=>(Sw y)^l) (((l:ℂ)*(Sw x)^(l-1))•Sw) x:=(d3 l (Sw x)).comp_hasFDerivAt x Sw.hasFDerivAt
lemma U2 (l:ℕ)(x:X): W 0 (Zp l) x=(l:O)*(((x 0:ℂ)+(x 1:ℂ)*gw)^(l-1)).re/\W 1 (Zp l) x=(l:O)*(gw*((x 0:ℂ)+(x 1:ℂ)*gw)^(l-1)).re/\W 2 (Zp l) x=0:=by have b:HasFDerivAt (Zp l) (bn.comp (((l:ℂ)*(Sw x)^(l-1))•Sw)) x:=(by rw[show Zp l=λy=>bn ((Sw y)^l) from funext λy=>by simp[Zp,Qx]];exact bn.hasFDerivAt.comp x (SX l x));have a:∀i:T,W i (Zp l) x=(((l:ℂ)*(Sw x)^(l-1))*Sw (es i)).re:=(λi=>(by rw[W,b.fderiv];rfl));refine ⟨?_,?_,?_⟩ <;> simp[a,Qx,Sw,ed]
lemma P0 (l:ℕ)(i:T)(x:X): |W i (Zp l) x|<=(l:O)*‖x‖^(l-1):=by
 have c:=U2 l x;have a:‖(x 0:ℂ)+(x 1:ℂ)*gw‖<=‖x‖:=(by have d:‖(x 0:ℂ)+(x 1:ℂ)*gw‖^2<=‖x‖^2:=(by have b:‖(x 0:ℂ)+(x 1:ℂ)*gw‖^2=(x 0)^2+(x 1)^2:=(by rw[iC,iD];simp[sq]);rw[b,<-o,Zy];nlinarith[cv (x 2)]);exact cx d (d8 x));fin_cases i <;> simp only[iH,iI,Fin.reduceFinMk]
 . rw[c.1,cl,cg (eM l)];exact c2 ((bi _).trans (by rw[iF];exact cz (d8 _) a _)) (eM l)
 . rw[c.2.1,cl,cg (eM l)];have e:|(gw*((x 0:ℂ)+(x 1:ℂ)*gw)^(l-1)).re|<=‖x‖^(l-1):= (bi _).trans (by rw[norm_mul,Complex.norm_I,e9,iF];exact cz (d8 _) a _);exact c2 e (eM l)
 . rw[c.2.2,cq];exact J
lemma SG (l:ℕ)(x:X): E (Zp l) x=(l:O)*Zp l x/\YA (Zp l) x=0/\Z9 (Zp l) x=-((l:O)*((l:O)+1))*Zp l x:=by
 have c:∀y:X,E (Zp l) y=(l:O)*Zp l y:=λy=>by
  have n:=U2 l y;unfold E;simp only[eJ,n.1,n.2.1,n.2.2,e5,e7];rcases l with _ | a
  . simp[Zp]
  . set z:ℂ:=(y 0:ℂ)+(y 1:ℂ)*gw;have p:y 0*(z^a).re+y 1*(gw*z^a).re=(z*z^a).re:=(by simp[z,iB,Complex.add_re];ring);have g:a+1-1=a:=iv a 1;rw[g];unfold Zp;change y 0*(((a+1:ℕ): O)*(z^a).re)+y 1*(((a+1:ℕ): O)*(gw*z^a).re)=((a+1:ℕ): O)*(z^(a+1)).re;rw[cJ,<-p];ring
 have e:YA (Zp l) x=0:=by
  unfold YA;simp only[eJ];have v:W 2 (W 2 (Zp l)) x=0:=(by rw[show W 2 (Zp l)=λ_=>(0:O) from funext λy=>(U2 l y).2.2,ZA]);rcases l with _ | a
  . have w:Zp 0=λ_:X=>(1:O):= (funext λ_=>by simp[Zp]);have q:∀i:T,W i (λ_:X=>(1:O))=λ_=>(0:O):= (λi=>funext λy=>ZA i 1 y);simp[w,q,ZA]
  . have r:W 0 (Zp (a+1))=λy=>((a+1:ℕ): O)*Zp a y:=(funext λy=>(U2 (a+1) y).1);have h:W 0 (W 0 (Zp (a+1))) x=((a+1:ℕ): O)*(a:O)*(((x 0:ℂ)+(x 1:ℂ)*gw)^(a-1)).re:=(by rw[r,Zl _ ((dF (Yf a)) x),(U2 a x).1];ring);have k:W 1 (W 1 (Zp (a+1))) x=-((a+1:ℕ): O)*(a:O)*(((x 0:ℂ)+(x 1:ℂ)*gw)^(a-1)).re:=by
     have s:W 1 (Zp (a+1))=λy=>((a+1:ℕ): O)*(bn ∘ λy=>gw*(Sw y)^a) y:=(funext λy=>(by rw[(U2 (a+1) y).2.1];simp only[Function.comp_apply,Qx];rfl));have m:=bn.hasFDerivAt.comp x ((SX a x).const_mul gw);rw[s,Zl _ m.differentiableAt,W,m.fderiv];have t:Sw (es 1)=gw:=(by simp[Sw]);simp only[bd,b9,t,eL,Complex.reCLM_apply]
     rw[show gw*((a:ℂ)*Sw x^(a-1)*gw)=-((a:ℂ)*Sw x^(a-1)) by
      rw[(rr:gw*((a:ℂ)*Sw x^(a-1)*gw)=(gw*gw)*((a:ℂ)*Sw x^(a-1))),Complex.I_mul_I];ring,
      Complex.neg_re,show (a:ℂ)=((a:O): ℂ) from rfl,bj,Qx];ring
    rw[h,k,v];ring
 have u:Z9 (Zp l) x=-((l:O)*((l:O)+1))*Zp l x:=(by have d:iK O 2 (Zp l) x:=(cL (Yf l));have f:E (E (Zp l)) x=(l:O)^2*Zp l x:=(by rw[show E (Zp l)=λy=>(l:O)*Zp l y from funext c];have p:∀i,W i (λy=>(l:O)*Zp l y) x=(l:O)*W i (Zp l) x:=(λi=>Zl _ ((dF (Yf l)) x));unfold E;simp_rw[p];rw[show (∑i:T,x i*((l:O)*W i (Zp l) x))=(l:O)*∑i:T,x i*W i (Zp l) x by simp only[eJ];ring];change (l:O)*E (Zp l) x=_;rw[c x];ring);have b:E (E (Zp l)) x=E (Zp l) x+∑i:T,∑j:T,x i*x j*W i (W j (Zp l)) x:=(by rw[E];simp_rw[Si d];unfold E;simp only[eJ];rw[ZM d 1 0,ZM d 2 0,ZM d 2 1];ring);rw[Vu d,e,e5,dW];linarith[c x,f,b]);exact ⟨c x,e,u⟩
def Yw (m:ℕ)(x:X): O:=if x=0 then 0 else ‖x‖^(-ZI m)*Zj m x
lemma U8 {m:ℕ}{x:X}(hx:x≠0): Zj m x=‖x‖^(-(H m:O))*Zp (H m) x:=by unfold Zj;rw[o,<-cQ,<-YO m,dE,ed,<-ax ‖x‖ (H m),<-aB (d8 x)]
lemma U5 (m:ℕ){x:X}(a:x≠0): C9 (Yw m) x:=by have b:C9 (Zj m) x:=(by have c:Zj m =ᶠ[nh x] λy=>‖y‖^(-(H m:O))*Zp (H m) y:=(eS (mN gW a) λy d=>U8 d);exact ((Zw a (-(H m:O))).mul (Yf (H m)).contDiffAt).congr_of_eventuallyEq c);exact ((Zw a (-ZI m)).mul b).congr_of_eventuallyEq (eS (mN gW a) λy d=>by unfold Yw;rw[hO d])
lemma QB (m:ℕ){x:X}(a:x≠0): |Yw m x|<=‖x‖^(-ZI m):=by unfold Yw;rw[hO a,cl,cg (aw (d8 x) _)];exact c4 (aw (d8 x) _) (Un m a)
lemma P4 (m:ℕ){x:X}(a:x≠0): E (Yw m) x=-ZI m*Yw m x/\Yx (Yw m) x=0:=by
 have b:∀{y:X},y≠0->Zj m =ᶠ[nh y] λz=>‖z‖^(-(H m:O))*Zp (H m) z:=(λf=>eS (mN gW f) λz r=>U8 r);have c:∀{y:X},y≠0->C9 (Zj m) y:=(λ{y} f=>((Zw f (-(H m:O))).mul (Yf (H m)).contDiffAt).congr_of_eventuallyEq (b f));have d:∀{y:X},y≠0->E (Zj m) y=0:=(λ{y} f=>(by have k:E (Zj m) y=E (λz=>‖z‖^(-(H m:O))*Zp (H m) z) y:=(by unfold E;exact sC λi _=>gB (y i * ·) (Z1 (b f)));rw[k,Uj f (-(H m:O)) ((dF (Yf (H m))) y),(SG (H m) y).1];ring));have g:E (E (Zj m)) x=0:=by
  have l:E (Zj m) =ᶠ[nh x] λ_=>(0:O):= (eS (mN gW a) λy f=>d f);rw[E]
  exact ez λi _=>by rw[Z1 l,ZA,e5]
 have h:Z9 (Zj m) x=-((H m:O)*((H m:O)+1))*Zj m x:=(by have n:∀i j,W i (W j (Zj m)) x=W i (W j (λz=>‖z‖^(-(H m:O))*Zp (H m) z)) x:=(λi j=>Z1 ((b a).eventually_nhds.mono λy f=>Z1 f));have k:Z9 (Zj m) x=Z9 (λz=>‖z‖^(-(H m:O))*Zp (H m) z) x:=(by rw[Vu ((c a).of_le tL),Vu (((Zw a _).mul (Yf _).contDiffAt).of_le tL)];have p:∀i,W i (Zj m) x=W i (λz=>‖z‖^(-(H m:O))*Zp (H m) z) x:=(λi=>Z1 (b a));unfold YA E;simp[p,n]);rw[k,QK a (-(H m:O)) (cL (Yf (H m))),(SG (H m) x).2.2,U8 a];ring);have e:Yw m =ᶠ[nh x] λy=>‖y‖^(-ZI m)*Zj m y :=
  eS (mN gW a) λy f=>by unfold Yw;rw[hO f]
 constructor
 . rw[Uk e,Uj a (-ZI m) (dA (c a)),d a];unfold Yw;rw[hO a];ring
 . rw[UC e,N3 a (-ZI m) ((c a).of_le tL),g,d a,h];have q:2*(-ZI m)^2=(H m:O)*((H m:O)+1):=(by linarith[Ms m]);rw[show 2*0+4 * -ZI m*0 + -((H m:O)*((H m:O)+1))*Zj m x+2*(-ZI m)^2*Zj m x=0 by rw[q];ring,e5]
lemma Q4:∃a:O,1<=a/\∀(m:ℕ) (i:T) (x:X),|W i (Zk m) x|<=a*YW m*(H m:O)/D m:=by
 obtain ⟨l,s,F⟩:=VW 1;refine ⟨2*l+5,V,λm i x=>?_⟩;have g:=Zd m;have k:=Yz m;have M:0<(H m:O):=(by exact_mod_cast PJ m);by_cases f:o x<(D m)^2/2\/(D m)^2<o x
 . have u:Zk m =ᶠ[nh x] λ_=>(0:O):=by
    rcases f with G | K
    . exact eS (mN (gX cS gq) G) λy t=>Za m (gx t.le)
    . exact eS (mN (gX gq cS) K) λy t=>Za m (gy t.le)
   rw[Z1 u,ZA,cq];exact J
 . push Not at f;have n:‖x‖<=D m:=cx (by rw[<-o];exact f.2) g.le;have v:D m/2<=‖x‖:=cx (by rw[<-o];nlinarith) (d8 x);have b:0<‖x‖:=V;have c:x≠0:=nQ b;have w:|deriv V4 (Vg m x)|<=l:=(by simpa[iE,<-norm_deriv_eq_norm_fderiv,aG] using F (Vg m x));have A:|W i (Vh m) x|<=2*l*(H m:O)/D m:=(by have h:HasFDerivAt (Vg m) ((-(H m:O)/(D m)^2)•((2:O)•(innerSL O x:X →L[O] O))) x:=(by unfold Vg;have q:=((gV (1:O) x).sub ((Zi x).const_mul ((D m)^2)⁻¹)).const_mul (H m:O);rw[show (λz=>(H m:O)*(1-o z/(D m)^2))=λz=>(H m:O)*(1-((D m)^2)⁻¹*o z) from funext λ_=>by ring,show (-(H m:O)/(D m)^2)•((2:O)•(innerSL O x:X →L[O] O))=(H m:O)•(0-((D m)^2)⁻¹•((2:O)•(innerSL O x:X →L[O] O))) by ext;simp[dS];ring];exact q);have j:=((dF U4) (Vg m x)).hasDerivAt.comp_hasFDerivAt x h;change |fderiv O (V4 ∘ Vg m) x (es i)|<=_;rw[j.fderiv];simp only[b9,bh,b5,eL,starRingEnd_apply,ic,e9];rw[(rr:deriv V4 (Vg m x)*(-(H m:O)/(D m)^2*(2*x i))=(-2*(H m:O)/(D m)^2)*deriv V4 (Vg m x)*x i),cl,cl,co,cl,cn,ch p2,ch M,ch (cw g)];have q:=c2 (c8 w ((aG _ ▸ gm x i).trans n) aN s) (J:0<=2*(H m:O)/(D m)^2);linarith[q,show 2*(H m:O)/(D m)^2*(l*D m)=2*l*(H m:O)/D m by field_simp[g.ne']]);have e:Zj m =ᶠ[nh x] λy=>‖y‖^(-(H m:O))*Zp (H m) y:=(eS (mN gW c) λy t=>U8 t);have B:|W i (Zj m) x|<=4*(H m:O)/D m:=by
    rw[Z1 e,Z8 (dA (Zw c _)) ((dF (Yf _)) x),VM c (-(H m:O)) i];have q:|(-(H m:O))*‖x‖^(-(H m:O)-2)*x i*Zp (H m) x|<=(H m:O)/‖x‖:=by
     rw[cl,cl,cl,cn,ch M,cg (aw b.le _)];have R:=c8 (c2 (aG _ ▸ gm x i) (J:0<=(H m:O)*‖x‖^(-(H m:O)-2))) (P6 (H m) x) aN J;refine R.trans_eq ?_
     rw[<-ax ‖x‖ (H m),(rr:(H m:O)*‖x‖^(-(H m:O)-2)*‖x‖*‖x‖^(H m:O)=(H m:O)*(‖x‖^(-(H m:O)-2)*‖x‖^(H m:O))*‖x‖),<-aC b,(rr : -(H m:O)-2+(H m:O)=-2),aB b.le,(Y:(2:O)=((2:ℕ): O)),ax];field_simp[b.ne']
    have Z:|‖x‖^(-(H m:O))*W i (Zp (H m)) x|<=(H m:O)/‖x‖:=by
     rw[cl,cg (aw b.le _)];refine (c2 (P0 (H m) i x) (aw b.le _)).trans_eq ?_
     rw[<-ax ‖x‖ (H m-1),<-ee,ed (‖x‖^(-(H m:O))),ee,<-aC b,Nat.cast_sub (PJ m),eP,(rr : -(H m:O)+((H m:O)-1)=-1),ay,dE]
    have P:(H m:O)/‖x‖<=2*(H m:O)/D m:=(by rw[dB b g];nlinarith);exact aT (by linarith[cc q Z,(rr:2*(2*(H m:O)/D m)=4*(H m:O)/D m)])
   have d:DA (Zj m) x:=((dA (Zw c _)).mul ((dF (Yf _)) x)).congr_of_eventuallyEq e;have p:W i (Zk m) x=YW m*(W i (Vh m) x*Zj m x+Vh m x*W i (Zj m) x):=(by rw[show Zk m=λy=>YW m*(Vh m y*Zj m y) from funext λ_=>by unfold Zk;ring,Zl _ (((dF (S0 m)) x).fun_mul d),Z8 ((dF (S0 m)) x) d]);rw[p,cl,ch k];have r:|W i (Vh m) x*Zj m x+Vh m x*W i (Zj m) x|<=(2*l+5)*(H m:O)/D m:=by
    refine aT ?_
    rw[cl,cl,cg (show 0<=Vh m x from Sg _)];have t1:=c8 A (Un m c) aN J;have t2:=c8 (show Vh m x<=1 from N0 _) B aN dY;linarith[(J:(0:O)<=(H m:O)/D m),(rr:(2*l+5)*(H m:O)/D m-(2*l*(H m:O)/D m*1+1*(4*(H m:O)/D m))=(H m:O)/D m)]
   exact (c2 r k.le).trans_eq rr
lemma MX {a:O}(FM:0<=a)(b:∀(m:ℕ) (i:T) (x:X),|W i (Zk m) x|<=a*YW m*(H m:O)/D m)(m:ℕ)(x y:X): |Zk m y-Zk m x|<=(3*a*YW m*(H m:O)/D m)*‖y-x‖:=by
 have f:=Yz m;have g:=Zd m
 have c:∀z∈(Set.univ:Set X),‖fderiv O (Zk m) z‖<=3*a*YW m*(H m:O)/D m:=λz _=>by
  refine b8 _ J λh=>?_
  have e:fderiv O (Zk m) z h=∑i:T,h i*W i (Zk m) z:=by
   have d:h=∑i:T,h i•es i:=by ext j;simp[eJ,b6];fin_cases j <;> simp
   conv_lhs=>rw[d]
   rw[gA];exact sC λi _=>by rw[map_smul,eL];rfl
  rw[aG,e]
  calc
   |∑i:T,h i*W i (Zk m) z|
    ≤ ∑i:T,|h i*W i (Zk m) z|:=en _ _
   _<=∑_i:T,(a*YW m*(H m:O)/D m)*‖h‖:=eu λi _=>by rw[cl,ed];exact c8 (b m i z) (aG _ ▸ gm h i) aN J
   _=(3*a*YW m*(H m:O)/D m)*‖h‖:=by simp[eJ];ring
 have k:=convex_univ.norm_image_sub_le_of_norm_fderiv_le (λz _=>(dF (VN m)) z) c (iG x) (iG y);rwa[aG]at k
lemma Re (v y:X)(a:‖y‖<=ZK v): ‖L v y-y‖<=(6*‖v‖+2*‖v‖^2)*o y:=by
 have g:=Sc v y a;have b:0<Z6 v y:=V;have h:L v y-y=(Z6 v y)⁻¹•(o y•v-(2*⟪v,y⟫+o v*o y)•y):=(by have c:1+2*⟪v,y⟫+o v*o y≠0:=b.ne';unfold L Z6;ext i;simp only[gp,go,gn,eL];field_simp[c];ring);rw[h,da,aG,ch (ds.mpr b)];have d:(Z6 v y)⁻¹<=2:=(dq b Y).mpr (by linarith[g.1]);have j:‖y‖<=1:=a.trans ((VL v).trans Y);have e:‖o y•v-(2*⟪v,y⟫+o v*o y)•y‖<=(3*‖v‖+‖v‖^2)*o y:=by
  refine (norm_sub_le _ _).trans ?_
  rw[da,da,aG,aG,cg (show 0<=o y from cv ‖y‖)];have f:|2*⟪v,y⟫+o v*o y|<=2*‖v‖*‖y‖+‖v‖^2*‖y‖:=by
   refine aT (cc ?_ ?_)
   . rw[cl,ch p2];linarith[ce v y]
   . rw[o,o,cg (c9 sN sN)];have :‖y‖^2<=‖y‖:=(by nlinarith[d8 y]);exact c2 this sN
  have h2:=c3 f (d8 y);unfold o at *;nlinarith[d8 v,d8 y]
 have:=c8 d e (d8 _) Y;linarith
lemma Pa {v y:X}(a:‖y‖<=ZK v){f:Q}(b:DA f (L v y))(i:T): |W i (λz=>f (L v z)) y|<=2*∑j:T,|W j f (L v y)|:=by
 have g:=Sc v y a;have c:0<Z6 v y:=V;have l:=b.hasFDerivAt.comp y (Y6 v y c.ne');change |fderiv O (f ∘ L v) y (es i)|<=_;rw[l.fderiv,bd];set w:X:=ZP v y (es i);have d:‖w‖<=2:=(by have m:‖w‖^2=(Z6 v y)⁻¹^2:=(by rw[<-cf,Q3 v y _ _ c.ne',Ye,cf,EuclideanSpace.norm_single,norm_one,cX,ea]);have h:(Z6 v y)⁻¹<=2:=(dq c Y).mpr (by linarith[g.1]);nlinarith[d8 w,dt.mpr c.le]);have e:w=∑j:T,w j•es j:=by ext k;simp[eJ,b6];fin_cases k <;> simp
 conv_lhs=>rw[e]
 rw[gA]
 calc
  |∑j:T,fderiv O f (L v y) (w j•es j)|
   ≤ ∑j:T,|w j*W j f (L v y)|:=by
    refine (en _ _).trans (eu λj _=>?_)
    rw[map_smul,eL];rfl
  _<=∑j:T,2*|W j f (L v y)|:=eu λj _=>by rw[cl];exact c3 ((aG _ ▸ gm w j).trans d) aN
  _=2*∑j:T,|W j f (L v y)|:=by rw[<-eG]
lemma R9 (m:ℕ){x:X}(a:D m/4<=‖x‖)(b:‖x‖<=4*D m): YF x=Zk m x:=by
 unfold YF;rw[iA m];intro j i;rcases lt_or_gt_of_ne i with e | f
 . have g:D m<=D (j+1):= YX.antitone e;have d:=Up j;have c:o x<=(D j)^2/2:=(by rw[o];have:=Zd m;have:=Zd j;nlinarith);exact Za j (gx c)
 . have h:D j<=D (m+1):= YX.antitone f;have d:=Up m;have c:(D j)^2<=o x:=(by rw[o];have:=Zd j;have:=Zd m;nlinarith);exact Za j (gy c)
lemma SN {t:O}(a:|t|<=1/2): |log (1+t)-t|<=2*t^2:=by have h1:1/2<=1+t:=(by linarith[(aM a).1]);have b:0<1+t:=V;have d:log (1+t)<=t:=(by linarith[ij b]);have e:t/(1+t)<=log (1+t):=(by have h:=ij (ds.mpr b);rw[Real.log_inv]at h;have f:1-(1+t)⁻¹=t/(1+t):=(by field_simp[b.ne'];ring);linarith);have c:t-2*t^2<=t/(1+t):=(by rw[dJ b];nlinarith[cv t]);rw[cs];constructor <;> nlinarith[cv t]
lemma Q1 (m:ℕ){a:O}(b:0<=a)(c:a<=H m): (1-2/(H m:O))^(-a)<=exp 4:=by
 have hd:(1000:O)<=(H m:O):= ZE m;have e:(0:O)<1-2/(H m:O):=(by have :2/(H m:O)<=1/2:=(by rw[dB V Y];linarith);linarith);have d:(1-2/(H m:O))⁻¹<=exp (4/(H m:O)):=(by have f:(1-2/(H m:O))⁻¹<=1+4/(H m:O):=(by rw[inv_le_iff_one_le_mul₀' e];have :(1-2/(H m:O))*(1+4/(H m:O))=1+(2*(H m:O)-8)/(H m:O)^2:=(by field_simp[(V:(H m:O)≠0)];ring);rw[this];have :0<=(2*(H m:O)-8)/(H m:O)^2:=dM V sN;linarith);exact f.trans (by linarith[Real.add_one_le_exp (4/(H m:O))]));rw[aB e.le,<-aF e.le]
 calc
  ((1-2/(H m:O))⁻¹)^a
   ≤ (exp (4/(H m:O)))^a:=az (dt.mpr e.le) d b
  _=exp (4/(H m:O)*a):= (Real.exp_mul _ _).symm
  _<=exp 4:=Real.exp_le_exp.mpr (by rw[dG,dI V];linarith)
lemma ML (n:ℕ)(a:6<=n): 3*n^2+3<=2^(2*n-3):=by
 induction n,a using iu with
 | base=>norm_num
 | succ k hk ih=>have b:2*(k+1)-3=(2*k-3)+2:=oo;rw[b,cP];have h2:3*(k+1)^2+3<=4*(3*k^2+3):= nl;omega
lemma Q9 {m j:ℕ}(a:m+1<=j): (4/D j)^(3+ZH m)*(H j:O)*YW j<=YW m*(D m)^4:=by
 set k:ℕ:=(m0 m)^2;set n:ℕ:=m0 j;set K:ℕ:=n^2;have c:6<=n:=(by dsimp[n,m0];omega);have i:m0 m+1<=n:=(by dsimp[n,m0];omega);have x:k+2*n-1<=K:=(by dsimp[k,K];have y:(m0 m+1)^2<=n^2:=Nat.pow_le_pow_left i 2;have u:(m0 m+1)^2=(m0 m)^2+2*m0 m+1:=rr;have z:(m0 m)^2+2*n<=n^2+1:=nl;omega);have v:25<=k:=Rq m;have l:4/D j=(2:O)^((2*K+2:ℕ): O):=(by unfold D;rw[(Y:(4:O)=(2:O)^(2:ℤ)),dE,<-d1,<-cZ n2,<-i5];congr 1;push_cast[K,n];ring);have p:(H j:O)=(2:O)^((K:ℕ): O):=(by unfold H;rw[eQ,eO,<-ax]);have d:YW j=(2:O)^(-((2^(K-2): ℕ): O)):=(by unfold YW;rw[<-i5];congr 1;push_cast[K,n];rfl);have e:YW m=(2:O)^(-((2^(k-2): ℕ): O)):=(by unfold YW;rw[<-i5];congr 1;push_cast[k];rfl);have f:(D m)^4=(2:O)^(-((8*k:ℕ): O)):=by unfold D;rw[<-d0 _ 4,<-ig,<-i5];congr 1;push_cast[k];ring
 rw[l,<-aD q2,p,d,e,f,<-aC p2,<-aC p2,<-aC p2];refine ar r2 ?_
 have A:ZH m<=(2^k:ℕ):=(by simpa[H,k] using (VK m).2.1);have g:(2*K+2)*(3+2^k)+K+2^(k-2)+8*k<=2^(K-2):=by
  have q:32<=2^k:=by
   have r:5<=k:=oo
   calc
    32=2^5:=by norm_num
    _<=2^k:=i2 Y r
  have h1:3*(2*K+2)+K+8*k<=K*2^k:=(by have s:k<=K:=oo;have w:36<=K:=(by dsimp[K];nlinarith only[c]);have t:15*K+6<=32*K:=oo;nlinarith only[s,t,q]);have z:2^(k-2)<=2^k:=i2 Y oo;have B:(2*K+2)*(3+2^k)+K+2^(k-2)+8*k<=(3*K+3)*2^k:=nl;have F:3*K+3<=2^(2*n-3):= ML n c;have r:(2*n-3)+k<=K-2:=oo
  calc
   _<=(3*K+3)*2^k:=B
   _<=2^(2*n-3)*2^k:=Nat.mul_le_mul_right _ F
   _=2^((2*n-3)+k):= (cP 2 _ _).symm
   _<=2^(K-2):= i2 Y r
 have b:((2*K+2:ℕ): O)*(3+(2^k:ℕ))+(K:O)+(2^(k-2): ℕ)+(8*k:ℕ)<=(2^(K-2): ℕ):=(by exact_mod_cast g);have h:((2*K+2:ℕ): O)*(3+ZH m)<=((2*K+2:ℕ): O)*(3+(2^k:ℕ)):= c2 V J;push_cast at b h ⊢;linarith
lemma PK:YV (λ_=>(1:O))=4*Pi:=by unfold YV;have c:∀b:O,(∫ _φ in (-Pi)..Pi,sin b*1)=2*Pi*sin b:=(λb=>(by rw[aa,eL];ring));simp_rw[c,a6];have a:(∫ b in (0:O)..Pi,sin b)=2:=(by have h:=a4 (f:=λt=>-cos t) (λt _=>(b3 t).neg.congr_deriv (dX _)) (aX.intervalIntegrable 0 Pi);rw[h,Real.cos_pi,Real.cos_zero];ring);rw[a];ring
lemma RI {rP r_lo r_hi M:O}(e:0<r_lo)(f:r_lo<=r_hi)(i:r_hi<=rP)(hM:0<=M){h:Q}(k:Continuous h)(l:∀x,0<=h x)(j:∀x,h x<=M)(d:∀x,‖x‖<=r_lo\/r_hi<=‖x‖->h x=0): Z4 rP (λx=>Z5 x*h x)<=4*Pi*((r_hi-r_lo)/r_lo)*M:=by
 have hR:0<rP:=dh e (f.trans i);have n:=(St e k λz hz=>d z (gx hz));rw[UU hR n λx hx=>by rw[d x (gy (i.trans hx)),e5]];let F:O->O:=(λr=>r^2*YV (λu=>Z5 (r•u)*h (r•u)));have Fh:Continuous F:=by
  refine (continuous_pow 2).mul ?_
  unfold YV;have K:Continuous (λq:(O × O) × O=>sin q.1.2*(Z5 (q.1.1•Rn q.1.2 q.2)*h (q.1.1•Rn q.1.2 q.2))):= (aX.comp (gH.comp gG)).mul (n.comp QX);exact a3 (a3 K (-Pi) Pi) 0 Pi
 have v:∀{a b:O},0<=a->a<=b->(∀r∈Set.Icc a b,r<=r_lo\/r_hi<=r)->∫ r in a..b,F r=0 :=
  λ{a b} ha h6 G=>by
   rw[a9 (g:=λ_=>(0:O)) λr w=>by
    rw[g3 h6]at w;have hz:∀s t,Z5 (r•Rn s t)*h (r•Rn s t)=0:=(λs t=>(by rw[d _ (by rw[da,aG,cg (ha.trans w.1),Mg,ea];exact G r w),e5]))
    dsimp[F,YV];simp[hz]];simp
 have hd:=(v hJ e.le λ_ w=>gx w.2);have he:=(v (e.le.trans f) i λ_ w=>gy w.1);have hf:=a5 (Fh.intervalIntegrable (μ:=volume) 0 r_lo) (Fh.intervalIntegrable (μ:=volume) r_lo r_hi);have hg:=a5 (Fh.intervalIntegrable (μ:=volume) 0 r_hi) (Fh.intervalIntegrable (μ:=volume) r_hi rP);change ∫ r in (0:O)..rP,F r<=_;rw[(V:∫ r in (0:O)..rP,F r=∫ r in r_lo..r_hi,F r)];have h3 : -Pi<=Pi:=(by linarith[aV]);have P:(∫ r in r_lo..r_hi,F r)<=∫ _r in r_lo..r_hi,(4*Pi*M/r_lo):=by
  refine a7 f (Fh.intervalIntegrable r_lo r_hi) (ag (μ:=(volume:Measure O))) λr w=>?_
  have m:0<r:=dh e w.1;have h4:YV (λu=>Z5 (r•u)*h (r•u))<=r^(-3:O)*M*(4*Pi):=by
   rw[<-PK];have h5:∀s t,Z5 (r•Rn s t)*h (r•Rn s t)<=r^(-3:O)*M:=(λs t=>(by have R:‖r•Rn s t‖=r:=(by rw[da,aG,ch m,Mg,ea]);unfold Z5;rw[hO (nQ (by rw[R];exact m)),R];exact c2 (j _) (aw m.le _)));unfold YV;let c:O:=r^(-3:O)*M;have Z:Continuous (λp:O × O=>sin p.1*(Z5 (r•Rn p.1 p.2)*h (r•Rn p.1 p.2))):= (aX.comp gG).mul (n.comp (Mo.const_smul r));have y:Continuous (λp:O × O=>c*(sin p.1*(1:O))):= gq.mul ((aX.comp gG).mul gq)
   have A:(∫ s in (0:O)..Pi,∫ t in (-Pi)..Pi,sin s*(Z5 (r•Rn s t)*h (r•Rn s t)))<=∫ s in (0:O)..Pi,∫ t in (-Pi)..Pi,c*(sin s*1):= a7 aV.le ((a3 Z (-Pi) Pi).intervalIntegrable 0 Pi) ((a3 y (-Pi) Pi).intervalIntegrable 0 Pi) λs h0=>a7 h3 ((Z.comp (gq.prodMk gF)).intervalIntegrable (-Pi) Pi) ((y.comp (gq.prodMk gF)).intervalIntegrable (-Pi) Pi) λt _=>by dsimp[c];linarith[c2 (h5 s t) (i4 h0.1 h0.2)]
   exact A.trans_eq (by simp_rw[a6];rfl)
  have B:r^2*r^(-3:O)=r⁻¹:=(by rw[<-ax r 2,<-aC m,eO,(Y:(2:O)+(-3:O)=-1),ay]);have h1:=c2 h4 (cv r);rw[(rr:r^2*(r^(-3:O)*M*(4*Pi))=(r^2*r^(-3:O))*(4*Pi*M)),B]at h1;exact h1.trans ((c3 (dr e w.1) J).trans_eq (by rw[div_eq_inv_mul]))
 rw[aa,eL]at P;exact P.trans_eq rr
lemma MO (l:ℕ)(b a:O): Zp l (Rn b a)=(sin b)^l*cos ((l:O)*a):=by unfold Zp Rn;have c:((sin b*cos a:O): ℂ)+((sin b*sin a:O): ℂ)*gw=(sin b:ℂ)*(Complex.cos (a:ℂ)+Complex.sin (a:ℂ)*gw):=(by simp only[bk,Complex.ofReal_cos,Complex.ofReal_sin];ring);simp only[RY,RX,c,cR,Complex.cos_add_sin_mul_I_pow];rw[<-bl,<-Complex.ofReal_natCast,<-bk,<-Complex.ofReal_cos,<-Complex.ofReal_sin,iB,iX,Complex.ofReal_im,Complex.add_re,iX,iB,iX,Complex.ofReal_im,Complex.I_re,Complex.I_im];ring
lemma PL {l:ℕ}(a:1<=l): (∫ φ in (-Pi)..Pi,(cos ((l:O)*φ))^2)=Pi:=by
 have b:(0:O)<(l:O):=(by exact_mod_cast a);let F:O->O:=(λφ=>φ/2+sin (2*(l:O)*φ)/(4*(l:O)))
 have f:∀ φ∈uIcc (-Pi) Pi,iM F ((cos ((l:O)*φ))^2) φ:=λφ _=>by
  have g:iM (λt:O=>t/2) (1/2:O) φ:=(d4 φ).div_const 2;have h:iM (λt:O=>sin (2*(l:O)*t)/(4*(l:O))) (cos (2*(l:O)*φ)*(2*(l:O))/(4*(l:O))) φ:=((Real.hasDerivAt_sin (2*(l:O)*φ)).comp φ ((d4 φ).const_mul (2*(l:O))) |>.congr_deriv rr).div_const _;refine (g.add h).congr_deriv ?_
  have c:cos (2*(l:O)*φ)=2*(cos ((l:O)*φ))^2-1:=(by rw[(rr:2*(l:O)*φ=2*((l:O)*φ)),Real.cos_two_mul]);rw[c];field_simp[b.ne'];ring
 have i:Continuous (λφ:O=>(cos ((l:O)*φ))^2):= (aY.comp (gq.mul gF)).pow 2;rw[a4 f (i.intervalIntegrable (-Pi) Pi)];have d:sin (2*(l:O)*Pi)=0:=(by rw[show 2*(l:O)*Pi=((2*l:ℕ): O)*Pi by push_cast;ring,Real.sin_nat_mul_pi]);have e:sin (2*(l:O)*(-Pi))=0:=(by rw[(rr:2*(l:O)*(-Pi)=-(2*(l:O)*Pi)),Real.sin_neg,d,neg_zero]);dsimp[F];rw[d,e];ring
lemma QC (m:ℕ): 1/sqrt (H m:O)<=YV (λu=>(Zj m u)^2):=by
 have hd:(1000:O)<=(H m:O):= ZE m;have v:1<=H m:=PJ m;have M : -Pi<=Pi:=(by linarith[aV]);have w:YV (λu=>(Zj m u)^2)=Pi*∫ c in (0:O)..Pi,(sin c)^(2*H m+1):=(by unfold YV;have x:∀c:O,(∫ q in (-Pi)..Pi,sin c*(Zj m (Rn c q))^2)=Pi*(sin c)^(2*H m+1):= (λc=>(by have y:∀q,sin c*(Zj m (Rn c q))^2=(sin c)^(2*H m+1)*(cos ((H m:O)*q))^2:=(λq=>(by unfold Zj;rw[N6,cX,div_one,MO,cR,<-cQ,ed (H m) 2,cJ];ring));simp_rw[y,a6,PL v];ring));simp_rw[x,a6]);rw[w];set e:O:=1/sqrt (4*(H m:O)+2);have i:0<e:=J;have r:e<Pi/4:=(by have P:(60:O)<=sqrt (4*(H m:O)+2):=(by rw[Real.le_sqrt Y J];linarith);have F:e<=1/60:=(by dsimp[e];rw[dB J Y];linarith);linarith[ik]);set a:O:=Pi/2-e;set b:O:=Pi/2+e;have z:0<=a:=(by dsimp[a];linarith[ik]);have j:a<=b:=(by dsimp[a,b];linarith);have k:b<=Pi:=(by dsimp[b];linarith[ik]);have G:Continuous (λc:O=>(sin c)^(2*H m+1)):= aX.pow _;have l:=(S3 z j k G λc d=>cE (i4 d.1 d.2) _);have n:(3/4:O)*(2*e)<=∫ c in a..b,(sin c)^(2*H m+1):=(by have x:=(a7 j (ag (μ:=(volume:Measure O))) (G.intervalIntegrable a b) (f:=λ_=>(3/4:O)) λc d=>(by set t:O:=c-Pi/2;have R:|t|<=e:=cs.mpr ⟨by dsimp[t,a]at d ⊢;linarith[d.1],by dsimp[t,b]at d ⊢;linarith[d.2]⟩;have A:t^2<=1/(4*(H m:O)+2):=(by have:=cz (ci t) R 2;rw[cu]at this;dsimp[e]at this;rw[cT,cX,aK J]at this;exact this);have g:1-1/(8*(H m:O)+4)<=sin c:=(by rw[show c=t+Pi/2 by dsimp[t];ring,Real.sin_add_pi_div_two];have :t^2/2<=1/(8*(H m:O)+4):=(by have:=(dJ J).mp A;rw[dB Y J];linarith);linarith[RD t]);have K:1/(8*(H m:O)+4)<=1:=(by rw[dK J];linarith);have h:=one_add_mul_le_pow (a:=-(1/(8*(H m:O)+4))) V (2*H m+1);rw[<-dS,mul_neg,<-dS]at h;have B:(3/4:O)=1-((2*H m+1:ℕ): O)*(1/(8*(H m:O)+4)):=(by push_cast;field_simp[(J:(8*(H m:O)+4)≠0)];ring);exact (B ▸ h).trans (cz V g _)));rw[aa,eL,show b-a=2*e by dsimp[a,b];ring]at x;linarith);have s:1/(3*sqrt (H m:O))<=e:=by
  dsimp[e];rw[dB J J,e9,e9,show (3:O)*sqrt (H m:O)=sqrt (9*(H m:O)) by
   rw[aQ Y,show sqrt 9=3 by rw[(Y:(9:O)=3^2),aO Y]]]
  exact Real.sqrt_le_sqrt V
 calc
  1/sqrt (H m:O)
   ≤ 3*((3/4:O)*(2*(1/(3*sqrt (H m:O))))):=by have p:0<sqrt (H m:O):= J;rw[show 3*((3/4:O)*(2*(1/(3*sqrt (H m:O)))))=(3/2:O)*(1/sqrt (H m:O)) by field_simp[p.ne'];ring];linarith[(J:0<=1/sqrt (H m:O))]
  _<=Pi*((3/4:O)*(2*e)):= c8 Real.pi_gt_three.le V J aV.le
  _<=Pi*∫ c in (0:O)..Pi,(sin c)^(2*H m+1):= c2 (n.trans l) aV.le
lemma N8 (m:ℕ): (exp (-8)/16)*YW m*(D m)^(-ZI m)/sqrt (H m:O)<=ZI m*VO (4*D m) (Zk m) (Yw m):=by
 have c:=Zd m;have M:=Yz m;have hd:=ZE m;have ha:=Vs m;have A:0<ZI m:=V;have hR:0<4*D m:=J;let B:Q:=(λx=>Z5 x*Zk m x*Yw m x);have h6:Continuous B:=by
  rw[gu];intro x;by_cases hf:o x<(D m)^2/2
  . exact gD.congr (eS (mN (gX cS gq) hf) λy hy=>by
     dsimp[B];rw[Za m (gx hy.le),e5,e6])
  . have n:x≠0:=λh=>by subst h;rw[o,db,cV e3]at hf;linarith[cw c]
    exact (((Zw n (-3)).continuousAt.fun_mul (cA (VN m).continuous)).fun_mul (U5 m n).continuousAt).congr (eS (mN gW n) λy hy=>by dsimp[B,Z5];rw[hO hy])
 unfold VO;rw[UU hR h6 λx hx=>by dsimp[B];rw[Za m (gy (by rw[o];nlinarith)),e5,e6]];let e:O->O:=(λr=>V4 ((H m:O)*(1-r^2/(D m)^2)));let a:O->O:=(λr=>if r<=0 then 0 else YW m*r^(-1-ZI m)*e r);let S2:O:=YV (λu=>(Zj m u)^2)
 have hk:∀r∈uIcc (0:O) (4*D m),r^2*YV (λu=>B (r•u))=a r*S2:=λr z=>by
  rw[g3 hR.le]at z;by_cases hg:r=0
  . subst hg;simp[a]
  . have b:0<r:=lt_of_le_of_ne z.1 (Ne.symm hg);let p:=YW m*r^(-3-ZI m)*e r
    have hl:∀g j,B (r•Rn g j)=p*(Zj m (Rn g j))^2:=λg j=>by
     have k:‖r•Rn g j‖=r:=(by rw[da,aG,ch b,Mg,ea]);have hb:r•Rn g j≠0:=nQ (by rw[k];exact b);have hc:o (r•Rn g j)=r^2:=(by rw[o,k]);have h0:Zj m (r•Rn g j)=Zj m (Rn g j):=by
      unfold Zj Zp;rw[hc,N6,cX,div_one]
      rw[show ((r•Rn g j) 0:ℂ)+((r•Rn g j) 1:ℂ)*gw=(r:ℂ)*(((Rn g j) 0:ℂ)+((Rn g j) 1:ℂ)*gw) by
       simp only[gn,eL,bk];ring,
       cR,<-bl,bj,<-cQ,<-YO m]
      field_simp[(cI b (H m)).ne']
     dsimp[B,p,e,Z5,Zk,Vh,Vg,Yw];rw[hO hb,hO hb,k,hc,h0,show r^(-3-ZI m)=r^(-3:O)*r^(-ZI m) by rw[<-aC b];ring_nf];ring
    have F:YV (λu=>B (r•u))=p*S2:=(by dsimp[S2,YV];simp_rw[show ∀g j,sin g*B (r•Rn g j)=p*(sin g*(Zj m (Rn g j))^2) from λg j=>by rw[hl g j];ring,a6]);rw[F];dsimp[a,p];rw[hO (eg.mpr b)];have q:r^2*r^(-3-ZI m)=r^(-1-ZI m):=(by rw[<-ax r 2,<-aC b];congr 1;ring);rw[(rr:r^2*(YW m*r^(-3-ZI m)*e r*S2)=YW m*(r^2*r^(-3-ZI m))*e r*S2),q]
 rw[a9 hk,intervalIntegral.integral_mul_const];have he:Continuous a:=by
  rw[gu];intro r;by_cases z:r<D m/2
  . exact gD.congr (eS (ga z) λs hs=>by
     dsimp[a,e];split_ifs with hh
     . rfl
     . push Not at hh;have h1:s^2/(D m)^2<=1/4:=(dI (cw c)).mpr (by linarith[cz hh.le hs.le 2]);rw[Vr nl,e5])
  . have b:0<r:=V;exact ((gD.mul (ContinuousAt.rpow continuousAt_id gD (gx b.ne'))).mul ((cA U4.continuous).comp (gD.mul (gD.sub ((continuousAt_id.pow 2).div_const _))))).congr (eS (Ioi_mem_nhds b) λs hs=>by dsimp[a,e];rw[hO (eg.mpr hs)])
 set G:O:=D m*(1-3/(8*(H m:O)));set r2:O:=D m*(1-1/(4*(H m:O)));have i:0<G:=ca c (by linarith[(dB J Y).mpr (V:(3:O)*2<=1*(8*(H m:O)))]);have P:G<=r2:=c2 (by linarith[(dB J J).mpr (V:(1:O)*(8*(H m:O))<=3*(4*(H m:O)))]) c.le;have l:r2<=D m:=by dsimp[r2];nlinarith[dN (Y:(0:O)<1) (J:0<4*(H m:O))]
 have R:∀r,0<=a r:=λr=>by dsimp[a,e];split_ifs with h;exact hJ;exact c9 (c9 M.le (aw (eg.mp h).le _)) (Sg _)
 have t:(exp (-8)/(8*(H m:O)))*YW m*(D m)^(-ZI m)<=∫ r in (0:O)..(4*D m),a r:=by
  have hv:=(S3 (d:=4*D m) i.le P (by linarith[l,c]) he λr _=>R r);have hw:(r2-G)*(YW m*(D m)^(-1-ZI m)*exp (-8))<=∫ r in G..r2,a r:=(by have h1:=(a7 P (ag (μ:=(volume:Measure O))) (he.intervalIntegrable G r2) (f:=λ_=>YW m*(D m)^(-1-ZI m)*exp (-8)) λr z=>(by have b:0<r:=dh i z.1;dsimp[a,e];rw[hO (eg.mpr b)];have h2:(D m)^(-1-ZI m)<=r^(-1-ZI m):=(by rw[(rr : -1-ZI m=-(1+ZI m)),aB c.le,aB b.le];exact dr (av b _) (az b.le (z.2.trans l) V));have hm:1-3/(8*(H m:O))<=r/D m:=(dJ c).mpr (by dsimp[G]at z;linarith[z.1]);have hn:r/D m<=1-1/(4*(H m:O)):= (dI c).mpr (by dsimp[r2]at z;linarith[z.2]);have Z:(H m:O)*(1-r^2/(D m)^2)=(H m:O)*(1-r/D m)*(1+r/D m):=(by rw[<-cT];ring);have hz:0<=r/D m:=dM b.le c.le;have v:(H m:O)≠0:=V;have h3:(1/4:O)<=(H m:O)*(1-r^2/(D m)^2):=(by rw[Z];have hp:(1/4:O)<=(H m:O)*(1-r/D m):= ((c2 (V:1/(4*(H m:O))<=1-r/D m) J).trans_eq' (by field_simp[v]));nlinarith);have h4:(H m:O)*(1-r^2/(D m)^2)<=3/4:=(by rw[Z];have hp:(H m:O)*(1-r/D m)<=3/8:=(c2 (V:1-r/D m<=3/(8*(H m:O))) J).trans_eq (by field_simp[v]);nlinarith[dN (Y:(0:O)<1) (J:0<4*(H m:O))]);exact c8 (c2 h2 M.le) (QO h3 h4) (aU _).le J));rwa[aa,eL]at h1);have q:D m*(D m)^(-1-ZI m)=(D m)^(-ZI m):=by
   conv_lhs=>arg 1;rw[<-Real.rpow_one (D m)]
   rw[<-aC c];congr 1;ring
  have g2:(r2-G)*(YW m*(D m)^(-1-ZI m)*exp (-8))=(exp (-8)/(8*(H m:O)))*YW m*(D m)^(-ZI m):=(by rw[show r2-G=D m/(8*(H m:O)) by dsimp[G,r2];ring,(rr:D m/(8*(H m:O))*(YW m*(D m)^(-1-ZI m)*exp (-8))=(exp (-8)/(8*(H m:O)))*YW m*(D m*(D m)^(-1-ZI m))),q]);linarith
 have w:0<sqrt (H m:O):= aJ.mpr V;have hi:0<=(D m)^(-ZI m):= aw c.le _;have h5:=c8 t (QC m) J (a8 hR.le λr _=>R r);have K:=c8 (V:(H m:O)/2<=ZI m) h5 J A.le;linarith[K,show (H m:O)/2*((exp (-8)/(8*(H m:O)))*YW m*(D m)^(-ZI m)*(1/sqrt (H m:O)))=(exp (-8)/16)*YW m*(D m)^(-ZI m)/sqrt (H m:O) by field_simp[(V:(H m:O)≠0),w.ne'];ring]
lemma Pe {b R:O}(fc:0<b)(c:0<=R){f g:Q}(a:A0 b R f)(d:∀x:X,x≠0->C9 g x): VO R (E f) g=-VO R f (E g):=by
 obtain ⟨i,e,j⟩:=Sv fc c d;have m:A0 (b/4) (R+2) f:=⟨a.1,λx l=>a.2 x (by rcases l with h | h <;> [left;right] <;> linarith)⟩;have p:VO R (E f) g=VO (R+2) (E f) i:=by
  have n:VO R (E f) g=VO R (E f) i:=ZR c λx _=>by
   by_cases h:‖x‖<=b\/R<=‖x‖
   . rw[(a.fh fc).2 x h];ring
   . push Not at h;rw[(j x h.1 h.2).eq_of_nhds]
  exact n.trans (V9 c V ((Zn fc (a.fh fc)).continuous.fun_mul e.1.continuous) λx l=>by rw[(a.fh fc).2 x (gy l),e5,e6])
 have k:VO R f (E g)=VO (R+2) f (E i):=by
  have n:VO R f (E g)=VO R f (E i):= ZR c λx _=>by
   by_cases h:‖x‖<=b\/R<=‖x‖
   . rw[a.2 x h];ring
   . push Not at h;rw[Uk (j x h.1 h.2)]
  exact n.trans (V9 c V ((Zn fc a).continuous.fun_mul (e.fh V).1.continuous) λx l=>by rw[a.2 x (gy l),e5,e6])
 rw[p,k];exact Vv V V m e
lemma S7:∃fz:O,1<=fz/\∀t:O,|deriv sT t|<=fz /\ |deriv (deriv sT) t|<=fz:=by
 have e:C7 (deriv sT):= (al.mp (ap (n:=(⊤:ℕ∞)))).2;obtain ⟨l,m⟩:=(g7 (a:=(0:O)) (b:=1)).exists_bound_of_continuousOn (cO e.continuous);obtain ⟨p,q⟩:=(g7 (a:=(0:O)) (b:=1)).exists_bound_of_continuousOn (cO (al.mp e).2.continuous);refine ⟨max 1 (max l p),dl _ _,λt=>?_⟩
 have d:∀c:O,sT =ᶠ[nh t] (λ_=>c)->|deriv sT t|<=max 1 (max l p) /\ |deriv (deriv sT) t|<=max 1 (max l p):= λc i=>by
  have w:deriv sT t=0:=(by rw[i.deriv_eq,d5]);have f:deriv sT =ᶠ[nh t] λ_=>(0:O):=
   i.eventually_nhds.mono λs j=>by have k:sT =ᶠ[nh s] λ_=>c:=j;rw[k.deriv_eq,d5]
  have x:deriv (deriv sT) t=0:=(by rw[f.deriv_eq,d5]);rw[w,x,cq];exact ⟨ J,J⟩
 by_cases g:t<0
 . exact d 0 (eS (ga g) λ_ j=>s0 j.le)
 . by_cases h:1<t
   . exact d 1 (eS (Ioi_mem_nhds h) λ_ j=>s1 j.le)
   . have r:t∈Icc (0:O) 1:=⟨df g,df h⟩;have u:=m t r;have v:=q t r;rw[aG]at u v;exact ⟨u.trans ((dl _ _).trans (dm _ _)),v.trans ((dm _ _).trans (dm _ _))⟩
lemma SA {fz s σ c:O}(Fb:1<=fz)(e:0<s)(d:|σ|=1)(g:∀t:O,|deriv sT t|<=fz /\ |deriv (deriv sT) t|<=fz){f:Q}{x:X}(p:s<=‖x‖)(q:‖x‖<=2*s)(l:iK O 2 f x):
 let b:Q:=λy=>sT (σ*‖y‖/s+c)
 |E b x|<=2*fz /\
 |Yx (λy=>b y*f y) x|<=|Yx f x|+200*fz*(|f x|+‖x‖*∑i:T,|W i f x|):=by
 intro b;let a:Q:=(λy=>σ*‖y‖/s+c);let A:Q:=(λy=>deriv sT (a y));let K:Q:=(λy=>deriv (deriv sT) (a y));have r:0<‖x‖:=V;have u:x≠0:=nQ r;have v:∀k:T,|x k|/‖x‖<=1:=(λk=>(dK r).mpr (aG _ ▸ gm x k));have R:∀{y:X},y≠0->∀i:T,W i (λz:X=>‖z‖) y=y i/‖y‖:=(λ{y} hy i=>(by rw[Z1 (eT λz=>by simp:(λz:X=>‖z‖) =ᶠ[nh y] λz=>‖z‖^(1:O)),VM hy 1 i,(Y:(1:O)-2=-1),ay];ring));have h3:∀{y:X} (hy:y≠0),HasFDerivAt a ((σ/s)•fderiv O (λz:X=>‖z‖) y) y:=(λ{y} hy=>(by have h1:=((dA (Uv hy)).hasFDerivAt.const_mul σ).const_mul s⁻¹ |>.add_const c;rw[show a=λz=>s⁻¹*(σ*‖z‖)+c from funext λ_=>by dsimp[a];ring,show (σ/s)•fderiv O (λz:X=>‖z‖) y=s⁻¹•(σ•fderiv O (λz:X=>‖z‖) y) by ext;simp[eL];ring];exact h1));have P:∀{y:X},y≠0->∀j:T,W j b y=A y*(σ/s)*(y j/‖y‖):= (λ{y} hy j=>(by have hd:=((dF (ap (n:=(⊤:ℕ∞)))) _).hasDerivAt.comp_hasFDerivAt y (h3 hy);change fderiv O (sT ∘ a) y (es j)=_;rw[hd.fderiv];simp only[b9,eL];change A y*((σ/s)*W j (λz=>‖z‖) y)=_;rw[R hy j];ring));have F:∀j:T,|W j b x|<=fz/s:=(λj=>(by rw[P u j,cl,cl,co,d,ch e,co,ch r];exact (c8 (c3 (g _).1 (J:0<=1/s)) (v j) J J).trans_eq rr));have Z:∀i j:T,|W i (W j b) x|<=3*fz/s^2:=(λi j=>(by rw[Z1 (eS (mN gW u) λy hy=>P hy j)];have hg:HasFDerivAt A ((K x*(σ/s))•fderiv O (λz=>‖z‖) x) x:=(by have h:=((dF (al.mp (ap (n:=(⊤:ℕ∞)))).2) _).hasDerivAt.comp_hasFDerivAt x (h3 u);rw[show A=deriv sT ∘ a from rfl,show (K x*(σ/s))•fderiv O (λz=>‖z‖) x=K x•((σ/s)•fderiv O (λz=>‖z‖) x) by ext;simp[ia]];exact h);have hn:DA (λy:X=>y j/‖y‖) x:=(by rw[show (λy:X=>y j/‖y‖)=λy=>y j*‖y‖^(-1:O) from funext λ_=>by rw[ay,dE]];exact (dP j).fun_mul (dA (Zw u (-1))));rw[Z8 (hg.differentiableAt.mul_const _) hn];have hp:W i (λy=>A y*(σ/s)) x=K x*(σ/s)^2*(x i/‖x‖):=(by rw[show (λy=>A y*(σ/s))=λy=>(σ/s)*A y by ext;ring,Zl _ hg.differentiableAt,W,hg.fderiv];simp only[b9,eL];change (σ/s)*(K x*(σ/s)*W i (λz=>‖z‖) x)=_;rw[R u i];ring);have hq:W i (λy:X=>y j/‖y‖) x=((if j=i then (1:O) else 0)*‖x‖-x j*(x i/‖x‖))/‖x‖^2:=(by rw[show (λy:X=>y j/‖y‖)=λy=>(ep j) y*‖y‖^(-1:O) from funext λ_=>by simp[ay,dE],Z8 (dP j) (dA (Zw u (-1))),show W i (ep j) x=if j=i then (1:O) else 0 from Ua i j x,VM u (-1) i];change (if j=i then (1:O) else 0)*‖x‖^(-1:O)+x j*(-1*‖x‖^((-1:O)-2)*x i)=_;rw[(Y:(-1:O)-2=-3),ay,show ‖x‖^(-3:O)=(‖x‖^3)⁻¹ by rw[aB r.le,aA]];field_simp[r.ne'];ring);rw[hp,hq];have hx:|K x*(σ/s)^2*(x i/‖x‖)*(x j/‖x‖)|<=fz/s^2:=(by rw[cl,cl,cl,cp,co,d,ch e,co,co,ch r];exact (c8 (c8 (c3 (g _).2 (J:0<=(1/s)^2)) (v i) J J) (v j) J J).trans_eq rr);have hz:|A x*(σ/s)*(((if j=i then (1:O) else 0)*‖x‖-x j*(x i/‖x‖))/‖x‖^2)|<=2*fz/s^2:=(by rw[cl,cl,co,d,ch e,co,ch (cw r)];have hh:|(if j=i then (1:O) else 0)*‖x‖-x j*(x i/‖x‖)|<=2*‖x‖:=(by rw[two_mul];refine (ck _ _).trans (cc (by split_ifs <;> simp[ch r,r.le]) ?_);rw[cl,co,ch r];exact (c8 (aG _ ▸ gm x j) (v i) J r.le).trans_eq (ea _));have hi:|(if j=i then (1:O) else 0)*‖x‖-x j*(x i/‖x‖)|/‖x‖^2<=2/s:=((dD hh sN).trans_eq (by field_simp[r.ne'])).trans (dC Y e p);exact (c8 (c3 (g _).1 (J:0<=1/s)) hi J J).trans_eq rr);exact aT (by linarith[(rr:fz/s^2+2*fz/s^2=3*fz/s^2)])));constructor
 . have hr:E b x=A x*(σ/s)*‖x‖:=(by unfold E;simp_rw[P u];rw[show (∑i:T,x i*(A x*(σ/s)*(x i/‖x‖)))=A x*(σ/s)*(o x/‖x‖) by rw[Zy];simp[eJ];ring,o];field_simp[r.ne']);rw[hr,cl,cl,co,d,ch e,ch r];exact (c8 (c3 (g _).1 (J:0<=1/s)) q r.le J).trans_eq (by field_simp[e.ne'])
 . have w:iK O 2 b x:=(ap.contDiffAt.comp x (((gO.mul (Uv u)).div_const s).add gO)).of_le tL;set G:O:=∑k:T,|W k f x|;have ht:0<=G:=(ev λ_ _=>aN);let h0:T->T->O:=(λi j=>W i (W j (λy=>b y*f y)) x-b x*W i (W j f) x);have M:∀i j:T,|h0 i j|<=3*fz/s^2*|f x|+2*fz/s*G:=(λi j=>(by dsimp[h0];have hu:W j (λy=>b y*f y) =ᶠ[nh x] λy=>W j b y*f y+b y*W j f y:=(((w.eventually ss).and (l.eventually ss)).mono λy ⟨h1,h2⟩=>Z8 (dA h1) (dA h2));have h4:DA (W j b) x:=(dA ((w.fderiv_right (m:=(1:ℕ∞ω)) Y).clm_apply gO));have h5:DA (W j f) x:=(dA ((l.fderiv_right (m:=(1:ℕ∞ω)) Y).clm_apply gO));rw[Z1 hu,ZZ (h4.fun_mul (dA l)) ((dA w).fun_mul h5),Z8 h4 (dA l),Z8 (dA w) h5,(rr:W i (W j b) x*f x+W j b x*W i f x+(W i b x*W j f x+b x*W i (W j f) x)-b x*W i (W j f) x=W i (W j b) x*f x+(W i b x*W j f x+W j b x*W i f x))];have h6:∀k:T,|W k f x|<=G:=(λk=>et (λm _=>ci (W m f x)) (eE k));have h1:|W i (W j b) x*f x+(W i b x*W j f x+W j b x*W i f x)|<=3*fz/s^2*|f x|+(fz/s*|W j f x|+fz/s*|W i f x|):= aT (cc (by rw[cl];exact c3 (Z i j) aN) (aT (cc (by rw[cl];exact c3 (F i) aN) (by rw[cl];exact c3 (F j) aN))));linarith[c2 (show |W i f x|+|W j f x|<=2*G by linarith[h6 i,h6 j]) (J:0<=fz/s),(rr:fz/s*(|W i f x|+|W j f x|)=fz/s*|W j f x|+fz/s*|W i f x|),(rr:fz/s*(2*G)=2*fz/s*G)]));set B:O:=12*fz*|f x|+4*fz*‖x‖*G;have hj:∀a:O,0<=a->a<=o x->a*(3*fz/s^2*|f x|+2*fz/s*G)<=B:=(λa q0 ha=>(by rw[eb];exact cc ((c3 (ha.trans (by rw[o];nlinarith:o x<=4*s^2)) J).trans_eq (by field_simp[e.ne'];ring)) ((c3 (ha.trans (by rw[o];nlinarith:o x<=2*s*‖x‖)) J).trans_eq (by field_simp[e.ne'];ring))))
   rw[show Yx (λy=>b y*f y) x=b x*Yx f x+(∑i:T,o x*h0 i i)+∑i:T,∑j:T,x i*x j*h0 i j by
    dsimp[h0,Yx,YA];simp only[eJ];ring]
   have h7:|b x*Yx f x|<=|Yx f x|:=(by rw[cl,cg (am _)];exact c5 aN (an _));have hb:|∑i:T,o x*h0 i i|<=3*B:=(RJ λi=>(by rw[cl,cg (show 0<=o x from cv ‖x‖)];exact (c2 (M i i) (cv ‖x‖)).trans (hj _ sN hJ)))
   have hc:|∑i:T,∑j:T,x i*x j*h0 i j|<=9*B:=(RJ λi=>RJ λj=>by
    rw[cl];have hk:|x i*x j|<=o x:=by rw[cl,o,sq];exact c8 (aG _ ▸ gm x i) (aG _ ▸ gm x j) aN r.le
    exact (c2 (M i j) aN).trans (hj _ aN hk)).trans_eq rr
   have hl:=aT (cc (aT (cc h7 hb)) hc);dsimp[B]at hl;linarith[(J:0<=fz*|f x|),(J:0<=fz*‖x‖*G)]
lemma Nf (v:X){m:ℕ}(fx:4*D m<ZK v)(F2:(6*‖v‖+2*‖v‖^2+1)*(2*D m)<=1/(4*(H m:O))):
 let a:=D m;let b:O:=(H m:O);let p:Q:=(λz=>YF (L v z))
 (∀y:X,‖y‖<=4*a->(3/4:O)*‖y‖<=‖L v y‖/\‖L v y‖<=(5/4:O)*‖y‖) /\
 (∀y:X,‖y‖<=2*a->‖L v y-y‖<=a/(2*b)) /\
 (∀y:X,2*a<=‖y‖->‖y‖<=4*a->p =ᶠ[nh y] λ_=>(0:O)) /\
 (∀y:X,a/2<=‖y‖->‖y‖<=2*a->p =ᶠ[nh y] λz=>Zk m (L v z)) /\
 (∀y:X,a/2<=‖y‖->‖y‖<=2*a->(‖y‖<=a*(1-2/b)\/a*(1+2/b)<=‖y‖)->(p =ᶠ[nh y] λ_=>(0:O))/\Zk m y=0) /\
 (∀y:X,0<‖y‖->‖y‖<=a/2->(p =ᶠ[nh y] λ_=>(0:O))\/∃j:ℕ,m+1<=j/\D j/4<=‖y‖/\‖y‖<=2*D j/\p =ᶠ[nh y] λz=>Zk j (L v z)):=by
 intro a b p;have n:0<a:=Zd m;have ht:(1000:O)<=b:=ZE m;set B:O:=6*‖v‖+2*‖v‖^2+1;have q:0<B:=(by dsimp[B];exact J);have e:∀y:X,‖y‖<=4*a->iL (L v) y:=(λy hy=>(ZJ v).continuousOn.continuousAt (mN gf (by rw[gg,gk];linarith)));have f:∀t:O,iO {x:X | o x<t}:=(λ_=>gX cS gq);have d:∀t:O,iO {x:X | t<o x}:=(λ_=>gX gq cS);have h1:∀y:X,‖y‖<=4*a->(3/4:O)*‖y‖<=‖L v y‖/\‖L v y‖<=(5/4:O)*‖y‖:=(λy hy=>(by have hp:=Re v y (hy.trans fx.le);have hm:B*(4*a)<=1/4:=(by linarith[(dB J Y).mpr (V:(1:O)*8<=1*(4*b))]);have F:‖L v y-y‖<=(1/4:O)*‖y‖:=(by have R:6*‖v‖+2*‖v‖^2<=B:=(by dsimp[B];linarith);rw[o,sq]at hp;nlinarith[d8 y]);exact ⟨by linarith[d6 y (L v y),norm_sub_rev (L v y) y],by linarith[d6 (L v y) y]⟩));have h2:∀y:X,‖y‖<=2*a->‖L v y-y‖<=a/(2*b):= (λy hy=>(by have hp:=Re v y ((hy.trans (V:2*a<=4*a)).trans fx.le);have R:6*‖v‖+2*‖v‖^2<=B:=(by dsimp[B];linarith);have hg:o y<=4*a^2:=(by rw[o];nlinarith[d8 y]);have hq:B*(4*a^2)<=a/(2*b):= (c3 F2 (J:0<=2*a)).trans_eq' rr |>.trans_eq rr;linarith[c8 R hg sN q.le]))
 have h3:∀y:X,2*a<=‖y‖->‖y‖<=4*a->p =ᶠ[nh y] λ_=>(0:O):= λy A i=>by
  have s:=h1 y i;have l:=e y i;cases m with
  | zero=>exact (l.eventually (mN (d ((D 0)^2)) (show (D 0)^2<o (L v y) by rw[o];nlinarith[Zd 0]))).mono λz g=>Ut g.le
  | succ m' =>
   have hv:=Up m'
   exact (l.eventually (mN ((d ((D (m'+1))^2)).inter (f ((D m')^2/2))) ⟨show (D (m'+1))^2<o (L v y) by rw[o];nlinarith[Zd (m'+1)],
    show o (L v y)<(D m')^2/2 by rw[o];have:=Zd m';have:=Zd (m'+1);nlinarith⟩)).mono λz g =>
    Sr m' g.1.le g.2.le
 have h4:∀y:X,a/2<=‖y‖->‖y‖<=2*a->p =ᶠ[nh y] λz=>Zk m (L v z):= λy A i=>by
  have s:=h1 y V
  exact ((e y V).eventually (mN ((gX gq gE).inter (gX gE gq)) ⟨show a/4<‖L v y‖ by linarith[s.1,A,n],show ‖L v y‖<4*a by linarith[s.2,i,n]⟩)).mono λz g=>R9 m g.1.le g.2.le
 have k:∀{z:X} {c:O},3/2<=c->c<=2->‖z‖<=a*(1-c/b)->o z<(D m)^2*(1-(H m:O)⁻¹):= λ{z c} g2 q0 g=>by rw[o];have Z:=cz (d8 _) g 2;rw[cR]at Z;have hs:(1-b⁻¹)-(1-c/b)^2=((2*c-1)*b-c^2)/b^2:=(by field_simp[(V:b≠0)];ring);have u:(1-c/b)^2<1-b⁻¹:=(by linarith[dN (nl:0<(2*c-1)*b-c^2) (cw (V:0<b))]);change ‖z‖^2<a^2*(1-b⁻¹);nlinarith[cw n]
 have h5:∀y:X,a/2<=‖y‖->‖y‖<=2*a->(‖y‖<=a*(1-2/b)\/a*(1+2/b)<=‖y‖)->(p =ᶠ[nh y] λ_=>(0:O))/\Zk m y=0:=λy A i r=>by
  have h7:=h4 y A i;have l:=e y V;have F:=h2 y i;rcases r with hb | P
  . have G:‖L v y‖<=a*(1-(3/2)/b):=by linarith[d6 (L v y) y,(rr:a*(1-2/b)+a/(2*b)=a*(1-(3/2)/b))]
    refine ⟨h7.trans ((l.eventually (mN (f _) (k hJ Y G))).mono λz g=>by simp[Zk,V1 m g.le]),
     by simp[Zk,V1 m (k Y hJ hb).le]⟩
  . have G:a*(1+3/(2*b))<=‖L v y‖:=(by have ha:=d6 y (L v y);rw[norm_sub_rev]at ha;linarith[(rr:a*(1+2/b)-a/(2*b)=a*(1+3/(2*b)))]);have K:a^2<o (L v y):=(by rw[o];nlinarith[show a<‖L v y‖ by nlinarith[G,n,(J:0<3/(2*b))]]);have M:a^2<=o y:=(by rw[o];nlinarith[show a<=‖y‖ by nlinarith[P,n,(J:0<2/b)]]);refine ⟨h7.trans ((l.eventually (mN (d _) K)).mono λz g=>Za m (gy g.le)),Za m (gy M)⟩
 have h6:∀y:X,0<‖y‖->‖y‖<=a/2->(p =ᶠ[nh y] λ_=>(0:O))\/∃j:ℕ,m+1<=j/\D j/4<=‖y‖/\‖y‖<=2*D j/\p =ᶠ[nh y] λz=>Zk j (L v z):= λy q1 q3=>by
  have s:=h1 y V;have l:=e y V;rcases Vt (nQ (V:0<‖L v y‖)) with ⟨j,hj⟩ | h0
  . by_cases w:(D j)^2/2<=o (L v y)/\o (L v y)<=(D j)^2
    . right
      have hh:m+1<=j:=(by by_contra u;push Not at u;have he:a<=D j:=YX.antitone oo;rw[o]at w;nlinarith[Zd j,cz (d8 _) (V:‖L v y‖<=5/8*a) 2]);rw[o]at w
      exact ⟨j,hh,by linarith[cx (nl:(D j/2)^2<=‖L v y‖^2) (d8 _)],
       by linarith[cx w.2 (Zd j).le],l.eventually hj⟩
    . left
      have r:o (L v y)<(D j)^2/2\/(D j)^2<o (L v y):=(by by_contra h;push Not at h;exact w h);rcases r with u | hk
      . exact ((l.eventually hj).and (l.eventually (mN (f _) u))).mono λz g=>g.1.trans (Za j (gx g.2.le))
      . exact ((l.eventually hj).and (l.eventually (mN (d _) hk))).mono λz g=>g.1.trans (Za j (gy g.2.le))
  . left;exact l.eventually h0
 exact ⟨h1,h2,h3,h4,h5,h6⟩
abbrev Y4 (v z:X): O:=YF (L v z)
abbrev Sz (a r:O)(f:Q)(z:X): O:=sT (‖z‖/a-1)*sT (2-‖z‖/(2*r))*f z
abbrev RK (w:Q)(y:X): O :=
 |w y|+‖y‖*∑i:T,|W i w y|+o y*∑i:T,∑j:T,|W i (W j w) y|
abbrev K6 (w:Q)(γ:O)(y:X): O:=wt γ y*((w y)^2+o y*∑i:T,(W i w y)^2+(o y)^2*∑i:T,∑j:T,(W i (W j w) y)^2)
abbrev Rw (F:Zt)(y:X): O:=|(1+Y4 F.v y)⁻¹*E (Y4 F.v) y|+F.fb*(‖y‖*|Y4 F.v y|+o y*∑i:T,|W i (Y4 F.v) y|)
abbrev Kq (F:Zt)(m:ℕ)(a:O)(w:Q)(y:X): O:=if ‖y‖<=a\/4*D m<=‖y‖ then 0 else F.fb*‖y‖^(3/4:O)*(‖y‖^(-(3/2+ZH m))*RK w y)
lemma P7 {f g:Q}{x:X}(h:f =ᶠ[nh x] g): RK f x=RK g x:=by have a:∀i,W i f x=W i g x:=(λi=>Z1 h);have b:∀i j,W i (W j f) x=W i (W j g) x:=(λi j=>Z1 (h.eventually_nhds.mono λ_ c=>Z1 c));dsimp[RK];simp_rw[h.eq_of_nhds,a,b]
lemma Sl {v y:X}(hy:‖y‖<ZK v): C9 (Y4 v) y:=(YP.comp_contDiffOn (ZJ v)).contDiffAt (mN gf (by rwa[gg,gk]))
abbrev Mi:O:=exp (-8)/16
abbrev Kc (F:Zt): O:=6*‖F.v‖+2*‖F.v‖^2+1
abbrev NH (F:Zt)(a:O): O:=48*a+2*F.fb*(1+36*a)
abbrev UQ (F:Zt)(fz a:O): O:=20*F.fb*a+1000*fz*a
abbrev Rl (F:Zt)(a:O): O:=64*Pi*exp 8*(NH F a)^2
abbrev Pw (F:Zt)(a:O): O:=32*Pi*exp 4*(12*a*Kc F)
abbrev Px:O:=64*Pi*exp 4
abbrev Mj (F:Zt)(a:O): O:=32*Pi*exp 4*F.fb*(2+72*a)
lemma N2 (w:Q)(y:X): (RK w y)^2<=13*((w y)^2+o y*∑i:T,(W i w y)^2+(o y)^2*∑i:T,∑j:T,(W i (W j w) y)^2):=by have d:(∑i:T,|W i w y|)^2<=3*∑i:T,(W i w y)^2:=(by simpa[cu] using YQ (eF:Finset (T)) (λi=>|W i w y|));have e:(∑i:T,∑j:T,|W i (W j w) y|)^2<=9*∑i:T,∑j:T,(W i (W j w) y)^2:=(by have f:=YQ (eF:Finset (T)) (λi=>∑j:T,|W i (W j w) y|);simp only[eD,eI,eO]at f;have g:∀i:T,(∑j:T,|W i (W j w) y|)^2<=3*∑j:T,(W i (W j w) y)^2:=(λi=>(by simpa[cu] using YQ (eF:Finset (T)) (λj=>|W i (W j w) y|)));have h:=(eu λi (_:i∈eF)=>g i);rw[<-eG]at h;linarith);set a:=|w y|;set b:=‖y‖*∑i:T,|W i w y|;set c:=o y*∑i:T,∑j:T,|W i (W j w) y|;have k:(a+b+c)^2<=13*(a^2+b^2/3+c^2/9):=(by nlinarith[cv (3*a-b),cv (9*a-c),cv (3*b-c)]);have l:b^2/3<=o y*∑i:T,(W i w y)^2:=(by dsimp[b];rw[cR,<-o];have:=c2 d (cv ‖y‖);rw[<-o]at this;linarith);have m:c^2/9<=(o y)^2*∑i:T,∑j:T,(W i (W j w) y)^2:=(by dsimp[c];rw[cR];nlinarith[cv (o y)]);have n:a^2=(w y)^2:=cu _;change (a+b+c)^2<=_;linarith
lemma Q5 {a r:O}(fc:0<a)(hr:0<r)(f:Q){y:X}(b:2*a<‖y‖)(c:‖y‖<2*r): Sz a r f =ᶠ[nh y] f:=by
 have d:iO ({z:X | 2*a<‖z‖} ∩ {z:X | ‖z‖<2*r}):= (gX gq gE).inter (gX gE gq);filter_upwards[mN d ⟨b,c⟩] with z h;have e:2*a<‖z‖:=h.1;have g:‖z‖/(2*r)<=1:=(dK J).mpr h.2.le;dsimp[Sz];rw[s1 (by rw[dR,dJ fc];linarith[e]),s1 (V:1<=2-‖z‖/(2*r)),e9,e9]
lemma Sx (v y:X): |log (1+Y4 v y)|<=2*|Y4 v y|:=by have a:=SN ((V3 (L v y)).trans Y);have b:=cd (log (1+Y4 v y)) (Y4 v y);have c:(Y4 v y)^2<=(1/4:O)*|Y4 v y|:=(by rw[<-cu,sq];exact c3 (V3 _) aN);linarith only[a,b,c,ci (Y4 v y)]
lemma Pq {r:O}(b:0<r)(a:O): (8*r)^3*(2*r)^(-(3+a))=64*((2:O)^(-a)*r^(-a)):=by rw[aE q2 b.le,(rr : -(3+a)=(-3:O)+(-a)),aC p2,aC b,show (2:O)^(-3:O)=(8:O)⁻¹ by rw[aB Y,aA];norm_num,show r^(-3:O)=(r^3)⁻¹ by rw[aB b.le,aA]];field_simp[b.ne'];ring
lemma Qe {v y:X}{b:O}{j:ℕ}(a:‖y‖<=ZK v)(fN:∀m i x,|W i (Zk m) x|<=b*YW m*(H m:O)/D m)(c:Y4 v =ᶠ[nh y] λz=>Zk j (L v z)): ∑i:T,|W i (Y4 v) y|<=18*b*YW j*(H j:O)/D j:=by
 calc
  ∑i:T,_<=∑_i:T,(6*b*YW j*(H j:O)/D j):= eu λi _=>by
   rw[Z1 c];refine (Pa a ((dF (VN j)) _) i).trans ?_
   calc
    2*∑k:T,|W k (Zk j) (L v y)|
     ≤ 2*∑_k:T,(b*YW j*(H j:O)/D j):= c2 (eu λk _=>fN j k _) Y
    _=6*b*YW j*(H j:O)/D j:=by simp[eJ];ring
  _=_:=by simp[eJ];ring
lemma Sp (m:ℕ){b:O}(a:0<=b)(c:b<=H m){y:X}(d:D m*(1-2/(H m:O))<=‖y‖): ‖y‖^(-b)<=exp 4*(D m)^(-b):=by have f:=Zd m;have i:=ZE m;have g:0<1-2/(H m:O):=(by have :2/(H m:O)<=1/2:=(by rw[dB J Y];linarith);linarith);have e:0<D m*(1-2/(H m:O)):= ca f g;have h:‖y‖^(-b)<=(D m*(1-2/(H m:O)))^(-b):=(by rw[aB (d8 y),aB e.le];exact dr (av e _) (az e.le d a));rw[aE f.le g.le,ed]at h;exact h.trans (c3 (Q1 m a c) (aw f.le _))
lemma MS (w:Q)(y:X): 0<=RK w y:=cb (cb aN (c9 (d8 y) (ev λ_ _=>aN))) (c9 sN (ev λ_ _=>ev λ_ _=>aN))
lemma Kg (w:Q)(γ:O)(y:X): 0<=K6 w γ y:=c9 (Ko γ y) (cb (cb sN (c9 sN (ev λ_ _=>sN))) (c9 sN (ev λ_ _=>ev λ_ _=>sN)))
lemma Ka (F:Zt)(y:X): 0<=Rw F y:=cb aN (c9 F.fd.le (cb (c9 (d8 y) aN) (c9 sN (ev λ_ _=>aN))))
lemma R4 {γ c:O}(a:0<c)(b:0<=3+2*γ){y:X}(d:c<=‖y‖): wt γ y<=c^(-(3+2*γ)):=by unfold wt;rw[hO (nQ (dh a d)),aB (d8 y),aB a.le];exact dr (av a _) (az a.le d b)
lemma VU {m:ℕ}{c:O}(a:0<c){y:X}(b:c<=‖y‖): Z5 y*|Yw m y|<=c^(-(3+ZI m)):=by have d:y≠0:=nQ (dh a b);have e:=c2 (QB m d) (Rf y);unfold Z5 at e ⊢;rw[hO d]at e ⊢;rw[<-aC (nP d),(rr:(-3:O) + -ZI m=-(3+ZI m)),aB (d8 y) (3+ZI m)]at e;rw[aB a.le (3+ZI m)];exact e.trans (dr (av a (3+ZI m)) (az a.le b (by have :0<=ZI m:=aI _;linarith)))
lemma Pr {v y:X}(a:y∈gi (0:X) (ZK v)): E (λz=>log (1+Y4 v z)) y=(1+Y4 v y)⁻¹*E (Y4 v) y:=by have c:C9 (Y4 v) y:=(YP.comp_contDiffOn (ZJ v)).contDiffAt (mN gf a);have b:∀i:T,W i (λz=>log (1+Y4 v z)) y=(1+Y4 v y)⁻¹*W i (Y4 v) y:=(λi=>(by have d:=(Real.hasDerivAt_log (ZF _).ne').comp_hasFDerivAt y ((gV (1:O) y).fun_add (dA c).hasFDerivAt);change fderiv O (log ∘ λz=>1+Y4 v z) y (es i)=_;rw[d.fderiv];simp[W,eL]));unfold E;simp_rw[b,<-ee,ed (y _) ((1+Y4 v y)⁻¹),ee,<-eG]
lemma Sq (m:ℕ){H_in:Q}{M:O}(c:0<=M)(b:∀y:X,D m*(1-2/(H m:O))<=‖y‖->‖y‖<=D m*(1+2/(H m:O))->iL H_in y)(f:∀y:X,D m/2<‖y‖->‖y‖<2*D m->(‖y‖<=D m*(1-2/(H m:O))\/D m*(1+2/(H m:O))<=‖y‖)->H_in y=0)(d:∀y:X,D m*(1-2/(H m:O))<‖y‖->‖y‖<D m*(1+2/(H m:O))->0<=H_in y)(e:∀y:X,D m*(1-2/(H m:O))<‖y‖->‖y‖<D m*(1+2/(H m:O))->H_in y<=M):
 let a:Q:=λy=>if ‖y‖<=D m/2\/2*D m<=‖y‖ then 0 else H_in y
 CO (λy=>Z5 y*a y) (U (4*D m)) /\
 Z4 (4*D m) (λy=>Z5 y*a y)<=4*Pi*(8/(H m:O))*M:=by
 intro a;set j:=D m;set k:O:=(H m:O);set r_lo:O:=j*(1-2/k);set r_hi:O:=j*(1+2/k);have F:=Zd m;have G:=ZE m;have K:2/k<=1/4:=(by rw[dB J Y];linarith);have n:j/2<r_lo:=(by dsimp[r_lo];nlinarith);have x:r_hi<2*j:=(by dsimp[r_hi];nlinarith);have q:r_lo<=r_hi:=by dsimp[r_lo,r_hi];nlinarith[dN p2 (J:0<k)]
 have i:∀y:X,‖y‖<=r_lo\/r_hi<=‖y‖->a y=0:=λy R=>by
  dsimp[a];split_ifs with h
  . rfl
  . push Not at h;exact f y h.1 h.2 R
 have l:Continuous a:=by
  rw[gu];intro y;by_cases A:‖y‖<r_lo
  . exact gD.congr (eS (mN (gX gE gq) A) λz s=>(i z (gx s.le)).symm)
  . by_cases B:r_hi<‖y‖
    . exact gD.congr (eS (mN (gX gq gE) B) λz s=>(i z (gy s.le)).symm)
    . push Not at A B;have t:iO ({z:X | j/2<‖z‖} ∩ {z:X | ‖z‖<2*j}):= (gX gq gE).inter (gX gE gq)
      exact (b y A B).congr (eS (mN t ⟨(V:j/2<‖y‖),(V:‖y‖<2*j)⟩) λz s=>by
       dsimp[a];rw[hO (eh.mpr ⟨eg.mpr s.1,eg.mpr s.2⟩)])
 have u:∀y:X,0<=a y:=λy=>by
  by_cases g:‖y‖<=r_lo\/r_hi<=‖y‖
  . rw[i y g]
  . push Not at g;dsimp[a];rw[hO (eh.mpr ⟨eg.mpr V,eg.mpr V⟩)];exact d y g.1 g.2
 have v:∀y:X,a y<=M:=λy=>by
  by_cases g:‖y‖<=r_lo\/r_hi<=‖y‖
  . rw[i y g];exact c
  . push Not at g;dsimp[a];rw[hO (eh.mpr ⟨eg.mpr V,eg.mpr V⟩)];exact e y g.1 g.2
 refine ⟨(St V l λz s=>i z (gx s)).continuousOn,?_⟩
 have A:=RI (rP:=4*j) (r_lo:=r_lo) (r_hi:=r_hi) V q V c l u v i;have r:(r_hi-r_lo)/r_lo<=8/k:=(by have p:0<r_lo:=V;have w:r_hi-r_lo=4*j/k:=(by dsimp[r_lo,r_hi];ring);rw[w,dB p J];have P:4*j/k*k=4*j:=(by field_simp[(V:k≠0)]);rw[P];linarith[n]);exact A.trans (c3 (c2 r J) c)
lemma PH {b a:O}(fc:0<b)(c:0<a){f:Q}(d:∀x:X,b<=‖x‖->‖x‖<=4*a->C9 f x): A0 b (4*a) (Sz b a f):=by
 refine ⟨h9.mpr λx=>?_,λx k=>?_⟩
 . by_cases g:‖x‖<b
   . exact gO.congr_of_eventuallyEq (eS (mN (gX gE gq) g) λy j=>by
      dsimp[Sz];rw[s0 (by rw[dO,dK fc];exact j.le),e6,e6])
   . by_cases h:4*a<‖x‖
     . exact gO.congr_of_eventuallyEq (eS (mN (gX gq gE) h) λy j=>by
        have i:4*a<‖y‖:=j;dsimp[Sz];rw[s0 (x:=2-‖y‖/(2*a)) (by rw[dO,dJ J];linarith[i]),e5,e6])
     . push Not at g h;have e:=Uv (nQ V);exact ((ap.contDiffAt.comp x ((e.div_const b).sub gO)).mul (ap.contDiffAt.comp x (gO.sub (e.div_const (2*a))))).mul (d x g h)
 . dsimp[Sz];rcases k with l | h2
   . rw[s0 (by rw[dO,dK fc];exact l),e6,e6]
   . rw[s0 (x:=2-‖x‖/(2*a)) (by rw[dO,dJ J];linarith),e5,e6]
lemma RW {b R a:O}(fc:0<b){h:Q}(c:A0 b R h): CO (λy=>wt a y*(h y)^2) (U R):=by rw[show (λy=>wt a y*(h y)^2)=λy=>(if y=0 then 0 else ‖y‖^(-(3+2*a))*h y)*h y from funext λy=>by unfold wt;split_ifs <;> ring];exact ((c.rpow_mul fc (-(3+2*a))).1.continuous.mul c.1.continuous).continuousOn
lemma NP {c R a:O}(fc:0<c){w:Q}(b:A0 c R w): CO (K6 w a) (U R):=by rw[show K6 w a=λy=>(wt a y*(w y)^2+o y*∑i:T,wt a y*(W i w y)^2)+(o y)^2*∑i:T,∑j:T,wt a y*(W i (W j w) y)^2 from funext λy=>by dsimp[K6];simp only[eJ];ring];exact ((RW fc b).add ((cO cS).mul (gs _ λi _=>RW fc (b.fg fc i)))).add (((cO cS).pow 2).mul (gs _ λi _=>gs _ λj _=>RW fc ((b.fg fc j).fg fc i)))
lemma U6 {a R:O}(fc:0<a)(m:ℕ){h:Q}(b:A0 a R h): CO (λy=>Z5 y*h y*Yw m y) (U R):=by
 have d:Continuous (λy=>Z5 y*h y*Yw m y):=by
  rw[gu];intro y;by_cases c:‖y‖<a
  . exact gD.congr (eS (mN (gX gE gq) c) λz e=>by
     dsimp only;rw[b.2 z (gx e.le),e5,e6])
  . exact ((cA (Zn fc b).continuous).mul (U5 m (nQ V)).continuousAt)
 exact d.continuousOn
lemma Rr {m j:ℕ}{y:X}(b:y≠0)(a:D j/4<=‖y‖): Z5 y*|Yw m y|<=(4/D j)^(3+ZH m):=by
 have d:=VU (m:=m) (by have:=Zd j;exact J) a;have c:(1:O)<=4/D j:=(by rw[dL (Zd j)];linarith[Yd j]);refine d.trans ?_
 rw[aB (by have:=Zd j;exact J),<-aF (by have:=Zd j;exact J),inv_div];exact ar c (by unfold ZH;linarith)
lemma Kb {m j:ℕ}{y:X}(b:y≠0)(a:D j/4<=‖y‖): wt (ZH m) y<=(4/D j)^(2*(3+ZH m)):=by
 have d:=(VK m).2.2;have e:=R4 (γ:=ZH m) (by have:=Zd j;exact J) V a;have c:(1:O)<=4/D j:=(by rw[dL (Zd j)];linarith[Yd j]);refine e.trans ?_
 rw[aB (by have:=Zd j;exact J),<-aF (by have:=Zd j;exact J),inv_div];exact ar c V
lemma QD {v y:X}{b:O}(fN:∀m i x,|W i (Zk m) x|<=b*YW m*(H m:O)/D m){j:ℕ}(a:‖y‖<=ZK v)(c:‖y‖<=2*D j)(d:Y4 v =ᶠ[nh y] λz=>Zk j (L v z)): ‖y‖*|Y4 v y|+o y*∑i:T,|W i (Y4 v) y|<=(2+72*b)*YW j*(H j:O)*D j:=by have g:=Zd j;have e:=Qe a fN d;have f:|Y4 v y|<=YW j:=(by rw[d.eq_of_nhds];exact SM j _);have h:‖y‖*|Y4 v y|<=2*YW j*(H j:O)*D j:=(by linarith only[c8 c f aN J,c2 (show (1:O)<=(H j:O) by linarith[ZE j]) (show 0<=2*YW j*D j by have:=Yz j;exact J)]);have k:o y*∑i:T,|W i (Y4 v) y|<=72*b*YW j*(H j:O)*D j:=(by have l:=c8 (by rw[o];nlinarith[d8 y]:o y<=4*(D j)^2) e (ev λ_ _=>aN) J;linarith only[l,show 4*(D j)^2*(18*b*YW j*(H j:O)/D j)=72*b*YW j*(H j:O)*D j by field_simp[g.ne'];ring]);linarith only[h,k]
lemma Qz (F:Zt){c:O}(FM:1<=c)(fN:∀m i x,|W i (Zk m) x|<=c*YW m*(H m:O)/D m){j:ℕ}{y:X}(a:‖y‖<=ZK F.v)(b:‖y‖<=2*D j)(d:Y4 F.v =ᶠ[nh y] λz=>Zk j (L F.v z)): Rw F y<=NH F c*YW j*(H j:O):=by have Fw:|E (Y4 F.v) y|<=36*c*YW j*(H j:O):= ((P3 b).trans (c2 (Qe a fN d) (by have:=Zd j;exact J))).trans_eq (by field_simp[(Zd j).ne'];ring);have e:|(1+Y4 F.v y)⁻¹*E (Y4 F.v) y|<=48*c*YW j*(H j:O):=(by rw[cl,ch (ds.mpr (ZF _))];linarith[c8 (RO F.v y) Fw aN Y]);have f:F.fb*(‖y‖*|Y4 F.v y|+o y*∑i:T,|W i (Y4 F.v) y|)<=2*F.fb*(1+36*c)*YW j*(H j:O):=(by have g:=c2 ((QD fN a b d).trans (c4 (by have:=Yz j;exact J) ((Yd j).trans Y))) F.fd.le;linarith only[g]);dsimp[Rw,NH];linarith
structure VE (F : Zt) where
 C1:O
 fz:O
 C0:O
 m:ℕ
 ε:O
 FM:1<=C1
 fN:∀m i x,|W i (Zk m) x|<=C1*YW m*(H m:O)/D m
 Fb:1<=fz
 fW:∀t,|deriv sT t|<=fz /\ |deriv (deriv sT) t|<=fz
 x5:0<=C0
 x6:∀y,0<‖y‖->‖y‖<=F.f8/4->|F.u y|<=C0/\(∀i,|W i F.u y|<=C0)/\(∀i j,|W i (W j F.u) y|<=C0)
 fQ:4*D m<=F.f8/4
 fx:4*D m<ZK F.v
 F2:(6*‖F.v‖+2*‖F.v‖^2+1)*(2*D m)<=1/(4*(H m:O))
 fc:0<ε
 xw:2*ε<D m/2
 FI:∀y:X,2*D m<=‖y‖->‖y‖<=4*D m->Y4 F.v =ᶠ[nh y] λ_=>(0:O)
 Fo:∀y:X,D m/2<=‖y‖->‖y‖<=2*D m->Y4 F.v =ᶠ[nh y] λz=>Zk m (L F.v z)
 fq:∀y:X,D m/2<=‖y‖->‖y‖<=2*D m->(‖y‖<=D m*(1-2/(H m:O))\/D m*(1+2/(H m:O))<=‖y‖)->(Y4 F.v =ᶠ[nh y] λ_=>(0:O))/\Zk m y=0
 Fl:∀y:X,0<‖y‖->‖y‖<=D m/2->(Y4 F.v =ᶠ[nh y] λ_=>(0:O))\/∃j:ℕ,m+1<=j/\D j/4<=‖y‖/\‖y‖<=2*D j/\Y4 F.v =ᶠ[nh y] λz=>Zk j (L F.v z)
 fD:A0 ε (4*D m) (Sz ε (D m) F.u)
 Fc:A0 ε (4*D m) (Sz ε (D m) (λz=>log (1+Y4 F.v z)))
abbrev VE.w {F:Zt}(a:VE F): Q:=Sz a.ε (D a.m) F.u
abbrev VE.fn {F:Zt}(a:VE F): Q:=Sz a.ε (D a.m) (λz=>log (1+Y4 F.v z))
abbrev VE.FN {F:Zt}(a:VE F)(y:X): O:=if ‖y‖<=D a.m/2\/2*D a.m<=‖y‖ then 0 else 2*‖y‖^(-2*ZH a.m)*(Rw F y)^2
abbrev VE.FS {F:Zt}(a:VE F)(y:X): O :=
 if ‖y‖<=D a.m/2\/2*D a.m<=‖y‖ then 0 else ZI a.m*|Zk a.m y-a.fn y| * |Yw a.m y|
abbrev VE.xX {F:Zt}(a:VE F)(y:X): O:=if ‖y‖<=D a.m/2\/2*D a.m<=‖y‖ then 0 else
 F.fb*(‖y‖*|Y4 F.v y|+o y*∑i:T,|W i (Y4 F.v) y|)*|Yw a.m y|
lemma Su {F:Zt}(a:VE F){y:X}(b:2*D a.m<=‖y‖)(d:‖y‖<=4*D a.m): |Yx a.w y|<=UQ F a.fz a.C0:=by have K:=Zd a.m;have h:y∈gi (0:X) F.f8:=(by rw[gg,gk];linarith[a.fQ,F.f9]);have k:y≠0:=nQ (by linarith[a.fc,a.xw]);have t:a.w =ᶠ[nh y] λz=>sT ((-1:O)*‖z‖/(2*D a.m)+2)*F.u z:=(by filter_upwards[mN (gX gq gE) (by linarith[a.xw]:2*a.ε<‖y‖)] with z Z;dsimp[VE.w,Sz];rw[s1 (by rw[dR,dJ a.fc];linarith[Z]),e9];congr 2;ring);rw[UC t];have x:=(SA a.Fb (s:=2*D a.m) (σ:=-1) (c:=2) J Y a.fW b V ((F.fT y h k).of_le tL)).2;have l:=a.FI y b d;obtain ⟨q,g⟩:=VQ l;have e:=F.F8 y V (by linarith[a.fQ]);change |Yx F.u y+(1+Y4 F.v y)⁻¹*E (Y4 F.v) y|<=F.fb*o y*RK F.u y+F.fb*(‖y‖*|Y4 F.v y|+o y*∑i:T,|W i (Y4 F.v) y|) at e;rw[l.eq_of_nhds,g,e5,e7]at e;simp only[q,cq,e5,ex,e7]at e;have f:=a.x6 y V (by linarith[a.fQ]);have M:‖y‖<=1:=d.trans (by linarith[Yd a.m]);have n:o y<=1:=(by rw[o];nlinarith[d8 y]);have p:∑i:T,|W i F.u y|<=3*a.C0:=(eu λi _=>f.2.1 i).trans_eq (by simp only[eJ];ring);have A:∑i:T,∑j:T,|W i (W j F.u) y|<=9*a.C0:=(eu λi _=>eu λj _=>f.2.2 i j).trans_eq (by simp only[eJ];ring);have fl:0<=∑i:T,|W i F.u y|:=(ev λ_ _=>aN);have FA:0<=∑i:T,∑j:T,|W i (W j F.u) y|:=(ev λ_ _=>ev λ_ _=>aN);have B:|Yx F.u y|<=20*F.fb*a.C0:=(by have P:RK F.u y<=13*a.C0:=(by dsimp[RK];nlinarith[f.1,p,A,fl,FA,d8 y]);have G:=c2 P (c9 F.fd.le (cv ‖y‖));rw[<-o]at G;have R:=c2 (c3 n (by linarith[a.x5]:0<=13*a.C0)) F.fd.le;linarith[e,G,R,c9 F.fd.le a.x5]);have r:200*a.fz*(|F.u y|+‖y‖*∑i:T,|W i F.u y|)<=1000*a.fz*a.C0:=(by have :|F.u y|+‖y‖*∑i:T,|W i F.u y|<=4*a.C0:=(by nlinarith[f.1,p,fl]);nlinarith[a.Fb]);dsimp[UQ];linarith
lemma Ni {F:Zt}(a:VE F): CO (λy=>Z5 y*a.FN y) (U (4*D a.m))/\Z4 (4*D a.m) (λy=>Z5 y*a.FN y)<=Rl F a.C1*((YW a.m)^2*(H a.m:O)*(D a.m)^(-2*ZH a.m)):=by
 set c:=D a.m;set e:O:=(H a.m:O);set l:=YW a.m;set f:=ZH a.m;set g:=NH F a.C1;have n:=Zd a.m;have K:=ZE a.m;have A:=VK a.m;have M:2/e<=1/4:=(by rw[dB J Y];linarith);have p:0<=2*exp 8*g^2*l^2*e^2*c^(-2*f):=by dsimp[g,NH];have:=F.fd;have:=Yz a.m;have:=a.FM;exact J
 obtain ⟨P,u⟩:=Sq a.m (H_in:=λy=>2*‖y‖^(-2*f)*(Rw F y)^2) p (λy z G=>by
  have b:=Sl (v:=F.v) (y:=y) (by nlinarith[a.fx]);have d:∀i,iL (W i (Y4 F.v)) y:=(λi=>(Zo b i).continuousAt);have h:iL (Rw F) y:=(((gD.add b.continuousAt).inv₀ (ZF _).ne').mul (VC λi=>(cA (ep i).continuous).mul (d i))).abs.add (gD.mul ((gE.continuousAt.mul b.continuousAt.abs).add ((cA cS).mul (VC λi=>(d i).abs))));exact (gD.mul (Zw (nQ nl) (-2*f)).continuousAt).mul (h.pow 2))
  (λy z G x=>by
   have q:=(a.fq y z.le G.le x).1;obtain ⟨w,k⟩:=VQ q;dsimp[Rw];simp[q.eq_of_nhds,w,k])
  (λy _ _=>c9 (c9 Y (aw (d8 y) _)) sN)
  (λy z G=>by
   have B:c/2<‖y‖:=nl;have r:‖y‖<2*c:=nl;have s:(Rw F y)^2<=g^2*l^2*e^2:=(by have:=cz (Ka F y) (Qz F a.FM a.fN (by linarith[a.fx]) r.le (a.Fo y B.le r.le)) 2;rwa[cR,cR]at this);have j:‖y‖^(-2*f)<=exp 8*c^(-2*f):=(by have t:=cz (aw (d8 y) _) (Sp a.m V A.2.1 z.le) 2;rw[cR,<-ax (‖y‖^(-f)) 2,<-aD (d8 y),<-ax (c^(-f)) 2,<-aD n.le,<-Real.exp_nat_mul]at t;rwa[show -f*((2:ℕ): O)=-2*f by push_cast;ring,(Y:((2:ℕ): O)*4=8)]at t);linarith only[c8 (c2 j q2) s sN (c9 Y (c9 (aU _).le (aw n.le _)))])
 refine ⟨P,u.trans_eq (by dsimp[Rl,g];field_simp[(V:e≠0)];ring)⟩
lemma PD {F:Zt}(a:VE F)(d:300*(ZH a.m)^2*26*F.fb^2*(4*D a.m)^4<=1/2){b:O}(e:0<=b)(c:∀y:X,a.ε<=‖y‖->‖y‖<=2*a.ε->wt (ZH a.m) y*(Yx a.w y)^2<=b): Z4 (4*D a.m) (K6 a.w (ZH a.m))<=600*(ZH a.m)^2*( Rl F a.C1*((YW a.m)^2*(H a.m:O)*(D a.m)^(-2*ZH a.m))+(2*(8*D a.m)^3*(NH F a.C1)^2)*((YW a.m)^2*(D a.m)^8)+(64*(UQ F a.fz a.C0)^2)*((2:O)^(-2*ZH a.m)*(D a.m)^(-2*ZH a.m))+(8*D a.m)^3*b):=by
 set g:=D a.m;set q4:O:=(H a.m:O);set r:=YW a.m;set γ:=ZH a.m;set p:=NH F a.C1;set h:=UQ F a.fz a.C0;have hp:0<g:=Zd a.m;have hR:0<4*g:=J;have hy:=VK a.m;have he:=PF a.fc (by linarith[a.xw]:a.ε<4*g) hy.2.2 (Ke a.m) a.fD;have hq:0<p:=(by dsimp[p,NH];have:=F.fd;have:=a.FM;exact J);obtain ⟨hd,h6⟩:=Ni a;set B:O:=26*F.fb^2*(4*g)^4;set f:O:=2*p^2*(r^2*g^8)+h^2*(2*g)^(-(3+2*γ))+b;have l:0<=f:=(by dsimp[f];have:=aw (J:(0:O)<=2*g) (-(3+2*γ));exact J);have z:∀y∈U (4*g),wt γ y*(Yx a.w y)^2<=B*K6 a.w γ y+Z5 y*a.FN y+f:=by
  intro y _;have n:0<=Z5 y*a.FN y:=c9 (Rf y) (by dsimp[VE.FN];split_ifs <;> [exact hJ;exact c9 (c9 Y (aw (d8 y) _)) sN]);have k:0<=B*K6 a.w γ y:=c9 (by dsimp[B];exact J) (Kg a.w γ y);by_cases h0:‖y‖<=a.ε\/4*g<=‖y‖
  . rw[(a.fD.Fs a.fc).2 y h0,cV e3,e5];linarith
  . push Not at h0;have t:y≠0:=nQ (by linarith[a.fc]);by_cases hh:‖y‖<=2*a.ε
    . have h2:b<=f:=(by dsimp[f];have:=aw (J:(0:O)<=2*g) (-(3+2*γ));linarith only[(J:0<=2*p^2*(r^2*g^8)+h^2*(2*g)^(-(3+2*γ)))]);linarith only[c y h0.1.le hh,h2,n,k]
    . push Not at hh;by_cases q:2*g<=‖y‖
      . have G:(Yx a.w y)^2<=h^2:=(by have:=cz aN (Su a q h0.2.le) 2;rwa[cu]at this);have K:=R4 (γ:=γ) J V q;have h2:h^2*(2*g)^(-(3+2*γ))<=f:=(by dsimp[f];linarith only[(J:0<=2*p^2*(r^2*g^8)+b)]);linarith only[c8 K G sN (aw J _),h2,n,k]
      . push Not at q;have x:=Q5 a.fc hp F.u hh q;have A:|Yx a.w y|<=F.fb*o y*RK a.w y+Rw F y:=(by rw[UC x,P7 x];dsimp[Rw];have hr:=cd (Yx F.u y) (-((1+Y4 F.v y)⁻¹*E (Y4 F.v) y));rw[dT,cn]at hr;linarith[F.F8 y (by linarith[a.fc]) (by linarith[a.fQ])]);set M:O:=(a.w y)^2+o y*∑i:T,(W i a.w y)^2+(o y)^2*∑i:T,∑j:T,(W i (W j a.w) y)^2;have P:(Yx a.w y)^2<=B*M+2*(Rw F y)^2:=(by have h1:=cz aN A 2;rw[cu]at h1;have g2:(o y)^2<=(4*g)^4:=(by rw[o,<-cQ];exact cz (d8 y) h0.2.le 4);have h5:=c2 (c8 g2 (N2 a.w y) sN J) (J:0<=2*F.fb^2);dsimp[B];change _<=26*F.fb^2*(4*g)^4*M+_;nlinarith only[h1,h5,cv (F.fb*o y*RK a.w y-Rw F y)]);have hx:wt γ y*(2*(Rw F y)^2)<=Z5 y*a.FN y+f:=by
         by_cases s:g/2<‖y‖
         . have q0:wt γ y*(2*(Rw F y)^2)=Z5 y*a.FN y:=(by dsimp[VE.FN];rw[hO (eh.mpr ⟨eg.mpr s,eg.mpr q⟩)];unfold wt Z5;rw[hO t,hO t,(rr : -(3+2*γ)=(-3:O)+(-2*γ)),aC (nP t)];ring);rw[q0];linarith
         . push Not at s;rcases a.Fl y (by linarith[a.fc]) s with hv | ⟨j,q1,hj,hk,hl⟩
           . obtain ⟨hu,hi⟩:=VQ hv;have hs:Rw F y=0:=(by dsimp[Rw];simp[hv.eq_of_nhds,hu,hi]);rw[hs];linarith only[n,l]
           . have R:(4/D j)^(2*(3+γ))*((H j:O)^2*(YW j)^2)<=r^2*g^8:=(by have h1:=cz (by have:=Zd j;have:=Yz j;exact J) (Q9 q1) 2;rw[cR,cR,cR,<-ax _ 2,<-aD (by have:=Zd j;exact J),<-cQ,show (3+γ)*(2:ℕ)=2*(3+γ) by push_cast;ring]at h1;linarith only[h1]);have G:=cz (Ka F y) (Qz F a.FM a.fN (h0.2.le.trans a.fx.le) hk hl) 2;rw[cR,cR]at G;have h7:=c8 (Kb (m:=a.m) t hj) G sN (aw (by have:=Zd j;exact J) _);have h3:wt γ y*(2*(Rw F y)^2)<=2*p^2*(r^2*g^8):= ((c2 h7 q2).trans_eq' rr |>.trans_eq rr).trans (c2 R J);have h4:2*p^2*(r^2*g^8)<=f:=(by dsimp[f];have:=aw (J:(0:O)<=2*g) (-(3+2*γ));linarith only[(J:0<=h^2*(2*g)^(-(3+2*γ))+b)]);linarith only[h3,h4,n]
        have h7:=c2 P (Ko γ y);have q3:wt γ y*(B*M)=B*K6 a.w γ y:=(by dsimp[K6,M];ring);linarith
 have ha:CO (K6 a.w γ) (U (4*g)):= NP a.fc a.fD;have ht:CO (λy=>B*K6 a.w γ y) (U (4*g)):= gr.mul ha;have hb:=ht.fun_add hd;have hc:=Yg hR.le (RW a.fc (a.fD.Fs a.fc)) (hb.fun_add gr) z;rw[ZD hR.le hb gr,ZD hR.le ht hd,Zc,VJ,(rr:(2*(4*g))^3=(8*g)^3)]at hc;have Z:(8*g)^3*f=2*(8*g)^3*p^2*(r^2*g^8)+64*h^2*((2:O)^(-2*γ)*g^(-2*γ))+(8*g)^3*b:=(by dsimp[f];rw[eb,eb,(rr:(8*g)^3*(h^2*(2*g)^(-(3+2*γ)))=h^2*((8*g)^3*(2*g)^(-(3+2*γ)))),Pq hp (2*γ)];ring);have h1:=he.trans (c2 hc J);have hm:=c3 d (V0 hR.le ha λy _=>Kg a.w γ y);have hg:=c2 (cc h6 (le_of_eq Z)) (J:0<=300*γ^2);change Z4 (4*g) (K6 a.w γ)<=_;dsimp[B]at h1;linarith
lemma Nu {F:Zt}(a:VE F): CO (λy=>Z5 y*a.FS y) (U (4*D a.m))/\Z4 (4*D a.m) (λy=>Z5 y*a.FS y)<=Pw F a.C1*(YW a.m*(H a.m:O)*D a.m*(D a.m)^(-ZI a.m))+Px*((YW a.m)^2*(D a.m)^(-ZI a.m)):=by
 set b:=D a.m;set c:O:=(H a.m:O);set d:=YW a.m;set q:=ZI a.m;set g:=Kc F;have r:=Zd a.m;have h0:=ZE a.m;have h3:=Vs a.m;have e:0<q:=V;have h4:2/c<=1/4:=(by rw[dB J Y];linarith);have j:0<=g:=(by dsimp[g,Kc];exact J);have s:0<=(c*(12*a.C1*g*d*c*b)+c*(2*d^2))*(exp 4*b^(-q)):=by have:=Yz a.m;have:=a.FM;exact J
 obtain ⟨hc,w⟩:=Sq a.m (H_in:=λy=>q*|Zk a.m y-a.fn y| * |Yw a.m y|) s (λy z _=>(gD.mul ((cA (VN a.m).continuous).sub (cA a.Fc.1.continuous)).abs).mul (U5 a.m (nQ nl)).continuousAt.abs) (λy z Z x=>by
  have P:=a.fq y z.le Z.le x;have A:a.fn y=0:=(by dsimp[VE.fn,Sz];rw[P.1.eq_of_nhds,e7,aW,e5]);rw[P.2,A,dU,cq,e5,e6])
  (λy _ _=>c9 (c9 e.le aN) aN)
  (λy z Z=>by
   have B:b/2<‖y‖:=nl;have t:‖y‖<2*b:=nl;have k:a.fn y=log (1+Y4 F.v y):= (Q5 a.fc r _ (by linarith[a.xw]) t).eq_of_nhds;have h:Y4 F.v y=Zk a.m (L F.v y):= (a.Fo y B.le t.le).eq_of_nhds;have n:|log (1+Y4 F.v y)-Y4 F.v y|<=2*d^2:=(by have G:=SN ((V3 (L F.v y)).trans Y);have K:(Y4 F.v y)^2<=d^2:=(by rw[h];have:=cz aN (SM a.m (L F.v y)) 2;rwa[cu]at this);linarith only[G,K]);have p:|Zk a.m (L F.v y)-Zk a.m y|<=12*a.C1*g*d*c*b:=(by have hl:=MX (by linarith[a.FM]) a.fN a.m y (L F.v y);have R:=Re F.v y (by linarith[a.fx]);have l:‖L F.v y-y‖<=4*g*b^2:=(by have:=c8 (by dsimp[g,Kc];linarith:6*‖F.v‖+2*‖F.v‖^2<=g) (by rw[o];nlinarith[d8 y]:o y<=4*b^2) sN j;linarith);have M:=c2 l (by have:=Yz a.m;have:=a.FM;positivity:0<=3*a.C1*d*c/b);have :3*a.C1*d*c/b*(4*g*b^2)=12*a.C1*g*d*c*b:=(by field_simp[r.ne'];ring);linarith);have f:|Zk a.m y-a.fn y|<=12*a.C1*g*d*c*b+2*d^2:=(by rw[k,show Zk a.m y-log (1+Y4 F.v y)=-(Zk a.m (L F.v y)-Zk a.m y)-(log (1+Y4 F.v y)-Y4 F.v y) by rw[h];ring];exact (ck _ _).trans (by rw[cn];linarith));have i:|Yw a.m y|<=exp 4*b^(-q):= (QB a.m (nQ V)).trans (Sp a.m e.le V z.le);have u:=c8 (c8 (V:q<=c) f aN J) i aN (by have:=Yz a.m;have:=a.FM;exact J);linarith only[u])
 refine ⟨hc,w.trans_eq (by dsimp[Pw,Px,g];field_simp[(V:c≠0)];ring)⟩
lemma NF {F:Zt}(a:VE F)(b:A0 a.ε (4*D a.m) (Zk a.m)): ZI a.m*VO (4*D a.m) (λy=>Zk a.m y-a.fn y) (Yw a.m)<=Pw F a.C1*(YW a.m*(H a.m:O)*D a.m*(D a.m)^(-ZI a.m))+Px*((YW a.m)^2*(D a.m)^(-ZI a.m))+(8*D a.m)^3*(2*(H a.m:O))*(YW a.m*(D a.m)^4):=by
 set d:=D a.m;set k:O:=(H a.m:O);set l:=YW a.m;set K:=ZI a.m;have M:=Zd a.m;have hR:0<4*d:=J;have h1:=ZE a.m;have h5:=Vs a.m;have f:0<K:=V;obtain ⟨s,t⟩:=Nu a
 have P:∀y∈U (4*d),K*(Z5 y*(Zk a.m y-a.fn y)*Yw a.m y)<=Z5 y*a.FS y+2*k*(l*d^4):= λy _=>by
  have e:0<=Z5 y*a.FS y:=c9 (Rf y) (by dsimp[VE.FS];split_ifs <;> [exact hJ;exact c9 (c9 f.le aN) aN]);have c:0<=2*k*(l*d^4):=(by have:=Yz a.m;exact J);by_cases G:‖y‖<=a.ε\/4*d<=‖y‖
  . have p:a.fn y=0:=a.Fc.2 y G;rw[b.2 y G,p];simp only[dU,e5,e6];linarith only[e,c]
  . push Not at G;have R:y≠0:=nQ (by linarith only[G.1,a.fc]);have g:=Rf y;by_cases h:2*d<=‖y‖
    . have p:a.fn y=0:=(by dsimp[VE.fn,Sz];rw[(a.FI y h G.2.le).eq_of_nhds,e7,aW,e5]);rw[Za a.m (gy (by rw[o];nlinarith only[h,M])),p];simp only[dU,e5,e6];linarith only[e,c]
    . push Not at h;by_cases i:d/2<‖y‖
      . have h6:K*|Z5 y*(Zk a.m y-a.fn y)*Yw a.m y|=Z5 y*a.FS y:=(by dsimp[VE.FS];rw[hO (eh.mpr ⟨eg.mpr i,eg.mpr h⟩),cl,cl,cg g];ring);linarith only[h6,c2 (dc (Z5 y*(Zk a.m y-a.fn y)*Yw a.m y)) f.le,c]
      . push Not at i;have u:Zk a.m y=0:=Za a.m (gx (by rw[o];nlinarith only[i,d8 y,M]));rcases a.Fl y (by linarith only[G.1,a.fc]) i with hb | ⟨j,hc,A,_,B⟩
        . have p:a.fn y=0:=(by dsimp[VE.fn,Sz];rw[hb.eq_of_nhds,e7,aW,e5]);rw[u,p];simp only[dU,e5,e6];linarith only[e,c]
        . have q:|a.fn y|<=2*YW j:=(by dsimp[VE.fn,Sz];rw[cl,cl,cg (am _),cg (am _)];have x:sT (‖y‖/a.ε-1)*sT (2-‖y‖/(2*d))<=1:=c7 (an _) (am _) (an _);have h7:|Y4 F.v y|<=YW j:=(by rw[B.eq_of_nhds];exact SM j _);have z:|log (1+Y4 F.v y)|<=2*YW j:=(Sx F.v y).trans (by linarith only[h7]);have w:=c8 x z aN dY;dsimp only [d]at w ⊢;linarith only[w]);have Z:K*|Z5 y*(Zk a.m y-a.fn y)*Yw a.m y|<=2*k*(l*d^4):=(by rw[u,dW,cl,cl,cn,cg g,(rr:Z5 y*|a.fn y| * |Yw a.m y|=(Z5 y*|Yw a.m y|)*|a.fn y|)];have h2:=c8 (Rr (m:=a.m) R A) q aN (aw (by have:=Zd j;exact J) _);have h3:(4/D j)^(3+ZH a.m)*(2*YW j)<=2*(l*d^4):=(by have ha:=c9 (aw (by have:=Zd j;positivity:0<=4/D j) (3+ZH a.m)) (Yz j).le;have h4:=c2 (by linarith only[ZE j]:(1:O)<=(H j:O)) ha;linarith only[h4,Q9 hc]);linarith only[c8 (show K<=k by linarith only[h5.2]) (h2.trans h3) (c9 (c9 g aN) aN) (by linarith only[h1])]);linarith only[c2 (dc (Z5 y*(Zk a.m y-a.fn y)*Yw a.m y)) f.le,Z,e]
 have n:A0 a.ε (4*d) (λy=>Zk a.m y-a.fn y):=(by convert b.add (a.Fc.const_mul (-1)) using 1;ext y;ring);have r:=Yg hR.le (gr.fun_mul (U6 a.fc a.m n)) (s.fun_add gr) P;rw[Zc,ZD hR.le s gr,VJ,(rr:(2*(4*d))^3=(8*d)^3)]at r;unfold VO;linarith only[r,t,(rr:(8*d)^3*(2*k*(l*d^4))=(8*d)^3*(2*k)*(l*d^4))]
lemma NT {F:Zt}(a:VE F): CO (λy=>Z5 y*a.xX y) (U (4*D a.m))/\Z4 (4*D a.m) (λy=>Z5 y*a.xX y)<=Mj F a.C1*(YW a.m*D a.m*(D a.m)^(-ZI a.m)):=by
 set b:=D a.m;set f:O:=(H a.m:O);set s:=YW a.m;set t:=ZI a.m;have x:=Zd a.m;have z:=ZE a.m;have A:=Vs a.m;have c:0<t:=V;have B:2/f<=1/4:=(by rw[dB J Y];linarith);have h:0<=F.fb*(2+72*a.C1)*s*f*b*(exp 4*b^(-t)):=by have:=F.fd;have:=Yz a.m;have:=a.FM;exact J
 obtain ⟨G,n⟩:=Sq a.m (H_in:=λy=>F.fb*(‖y‖*|Y4 F.v y|+o y*∑i:T,|W i (Y4 F.v) y|)*|Yw a.m y|) h (λy r w=>by
  have d:=Sl (v:=F.v) (y:=y) (by nlinarith[a.fx]);exact (gD.mul ((gE.continuousAt.mul d.continuousAt.abs).add ((cA cS).mul (VC λi=>(Zo d i).continuousAt.abs)))).mul (U5 a.m (nQ nl)).continuousAt.abs)
  (λy r w p=>by
   have j:=(a.fq y r.le w.le p).1;have k:∀i,W i (Y4 F.v) y=0:=(λi=>by rw[Z1 j,ZA]);simp[j.eq_of_nhds,k])
  (λy _ _=>by have:=F.fd;have q:0<=o y:=cv ‖y‖;have :0<=∑i:T,|W i (Y4 F.v) y|:=ev λ_ _=>aN;exact J)
  (λy r w=>by
   have u:b/2<‖y‖:=nl;have l:‖y‖<2*b:=nl;have g:=QD a.fN (by linarith[a.fx]) l.le (a.Fo y u.le l.le);have e:|Yw a.m y|<=exp 4*b^(-t):= (QB a.m (nQ V)).trans (Sp a.m c.le V r.le);linarith only[c8 (c2 g F.fd.le) e aN (by have:=F.fd;have:=Yz a.m;have:=a.FM;exact J)])
 refine ⟨G,n.trans_eq (by dsimp[Mj];field_simp[(V:f≠0)];ring)⟩
lemma Nt {F:Zt}(a:VE F){b:O}(e:0<=b)(d:Z4 (4*D a.m) (K6 a.w (ZH a.m))<=b): CO (Kq F a.m a.ε a.w) (U (4*D a.m))/\Z4 (4*D a.m) (Kq F a.m a.ε a.w)<=sqrt (13*b*(F.fb^2*(8*D a.m)^(9/2:O))):=by
 set f:=D a.m;have R:=Zd a.m;have u:0<4*f:=J;let g:Q:=(λy=>if ‖y‖<=a.ε\/4*f<=‖y‖ then 0 else ‖y‖^(-(3/2+ZH a.m))*RK a.w y);let n:Q:=(λy=>F.fb*‖y‖^(3/4:O))
 have p:Kq F a.m a.ε a.w=λy=>g y*n y:=funext λy=>by dsimp[Kq,g,n];split_ifs <;> ring
 have q:CO g (U (4*f)):=by
  have Z:Continuous g:=by
   rw[gu];intro y;by_cases M:‖y‖<a.ε
   . exact gD.congr (eS (mN (gX gE gq) M) λz G=>by dsimp[g];rw[hT (gx G.le)])
   . by_cases P:4*f<‖y‖
     . exact gD.congr (eS (mN (gX gq gE) P) λz G=>by dsimp[g];rw[hT (gy G.le)])
     . push Not at M P;have k:y≠0:=nQ (by linarith[a.fc]);have v:iL (λz=>‖z‖^(-(3/2+ZH a.m))*RK a.w z) y:=(Zw k _).continuousAt.mul (((cA a.fD.1.continuous).abs.add (gE.continuousAt.mul (VC λi=>(cA (a.fD.fg a.fc i).1.continuous).abs))).add ((cA cS).mul (VC λi=>VC λj=>(cA ((a.fD.fg a.fc j).fg a.fc i).1.continuous).abs)))
       exact v.congr (eS (mN gW k) λz _=>by
        dsimp[g,RK];split_ifs with h
        . dsimp only [VE.w,f]at h ⊢;simp[a.fD.2 z h,λi=>(a.fD.fg a.fc i).2 z h,λi j=>((a.fD.fg a.fc j).fg a.fc i).2 z h]
        . rfl)
  exact Z.continuousOn
 have l:CO n (U (4*f)):= gr.mul (gE.rpow_const (λ_=>gy Y)).continuousOn;refine ⟨p ▸ q.mul l,?_⟩;have r:Z4 (4*f) (λy=>(g y)^2)<=13*b:=by
  have x:∀y∈U (4*f),(g y)^2<=13*K6 a.w (ZH a.m) y:=λy _=>by
   dsimp[g];split_ifs with h
   . rw[cV e3];exact c9 Y (Kg a.w (ZH a.m) y)
   . push Not at h;have k:y≠0:=nQ (by linarith[a.fc])
     rw[cR,show (‖y‖^(-(3/2+ZH a.m)))^2=wt (ZH a.m) y by
      unfold wt;rw[hO k,<-ax _ 2,<-aD (d8 y)];congr 1;push_cast;ring]
     dsimp[K6];linarith[c2 (N2 a.w y) (Ko (ZH a.m) y)]
  have t:=Yg u.le (q.fun_pow 2) (gr.fun_mul (NP a.fc a.fD)) x;rw[Zc]at t;exact t.trans (c2 d Y)
 have s:Z4 (4*f) (λy=>(n y)^2)<=F.fb^2*(8*f)^(9/2:O):=(by have t:=(Yg u.le (l.fun_pow 2) (gr (c:=F.fb^2*(8*f)^(3/2:O))) λy K=>(by dsimp[n];rw[cR,<-ax (‖y‖^(3/4:O)) 2,<-aD (d8 y),show (3/4:O)*(2:ℕ)=3/2 by push_cast;ring];have A:‖y‖<=8*f:=(by have h0:‖y‖^2<=(8*f)^2:=(by rw[<-o,Zy];have:=aM (K 0);have:=aM (K 1);have:=aM (K 2);nlinarith);nlinarith[d8 y]);exact c2 (az (d8 y) A Y) sN));rw[VJ]at t;have B:(2*(4*f))^3*(F.fb^2*(8*f)^(3/2:O))=F.fb^2*(8*f)^(9/2:O):=(by rw[(rr:2*(4*f)=8*f),<-ax (8*f) 3,eO,ed ((8*f)^(3:O)),ee,<-aC (J:0<8*f)];congr 2;norm_num);linarith only[t,B]);rw[p];exact aH ((Pn u.le q l).trans (c8 r s (V0 u.le (l.fun_pow 2) λ_ _=>sN) J))
lemma MB {F:Zt}(a:VE F){d:O}(f:0<=d)(e:∀y:X,a.ε<=‖y‖->‖y‖<=2*a.ε->Z5 y*|Yx a.w y+E a.fn y| * |Yw a.m y|<=d):
 let c:=D a.m;let b:O:=2*F.fb*(1+36*a.C1)*(YW a.m*c^4)+UQ F a.fz a.C0*(2*c)^(-(3+ZI a.m))+d
 ∀y∈U (4*c),Z5 y*(Yx a.w y+E a.fn y)*Yw a.m y<=Kq F a.m a.ε a.w y+Z5 y*a.xX y+b:=by
 intro c b y _;set R:=YW a.m;set M:=ZI a.m;set p:=UQ F a.fz a.C0;have hg:=Zd a.m;have hn:=Yz a.m;have hp:=ZE a.m;have hq:=Vs a.m;have hh:0<M:=(by linarith only[hq.1,hp]);have h5:0<=(2*c)^(-(3+M)):= aw J _;have r:0<=Kq F a.m a.ε a.w y:=by
  dsimp[Kq];split_ifs
  . exact hJ
  . exact c9 (c9 F.fd.le (aw (d8 y) _)) (c9 (aw (d8 y) _) (MS a.w y))
 have h:0<=Z5 y*a.xX y:=c9 (Rf y) (by
  dsimp[VE.xX];split_ifs
  . exact hJ
  . have:=F.fd;have Z:0<=o y:=cv ‖y‖;have :0<=∑i:T,|W i (Y4 F.v) y|:=ev λ_ _=>aN;exact J)
 have q:0<=b:=(by dsimp[b,UQ];have:=F.fd;have:=a.FM;have:=a.x5;have:=a.Fb;exact J);by_cases x:‖y‖<=a.ε\/4*c<=‖y‖
 . have hr:Yx a.w y=0:=(a.fD.Fs a.fc).2 y x;have h7:E a.fn y=0:=(a.Fc.fh a.fc).2 y x;rw[hr,h7];simp only[e7,e5,e6];linarith only[r,h,q]
 . push Not at x;have n:y≠0:=nQ (by linarith only[x.1,a.fc]);have k:=Rf y;by_cases h4:‖y‖<=2*a.ε
   . have ha:Z5 y*(Yx a.w y+E a.fn y)*Yw a.m y<=Z5 y*|Yx a.w y+E a.fn y| * |Yw a.m y|:=(by have:=dc (Z5 y*(Yx a.w y+E a.fn y)*Yw a.m y);rwa[cl,cl,cg k]at this);have h2:d<=b:=(by dsimp[b,UQ];have:=F.fd;have:=a.FM;have:=a.x5;have:=a.Fb;linarith only[(J:0<=2*F.fb*(1+36*a.C1)*(R*c^4)+(20*F.fb*a.C0+1000*a.fz*a.C0)*(2*c)^(-(3+M)))]);linarith only[e y x.1.le h4,ha,h2,r,h]
   . push Not at h4;by_cases l:2*c<=‖y‖
     . have h7:a.fn =ᶠ[nh y] λ_=>(0:O):= (a.FI y l x.2.le).mono λz hz=>by dsimp[VE.fn,Sz];rw[hz,e7,aW,e5]
       have hi:=(VQ h7).2;have A:=VU (m:=a.m) J l;have ha:Z5 y*(Yx a.w y+E a.fn y)*Yw a.m y<=p*(2*c)^(-(3+M)):=(by rw[hi,e7];have h2:=dc (Z5 y*Yx a.w y*Yw a.m y);rw[cl,cl,cg k,(rr:Z5 y*|Yx a.w y| * |Yw a.m y|=|Yx a.w y| * (Z5 y*|Yw a.m y|))]at h2;exact h2.trans (c8 (Su a l x.2.le) A J (by dsimp[p,UQ];have:=F.fd;have:=a.x5;have:=a.Fb;exact J)));have h2:p*(2*c)^(-(3+M))<=b:=(by dsimp[b,p];have:=F.fd;have:=a.FM;linarith only[(J:0<=2*F.fb*(1+36*a.C1)*(R*c^4)+d)]);linarith only[ha,h2,r,h]
     . push Not at l;have t:=Q5 a.fc hg F.u h4 l;have h3:E a.fn y=(1+Y4 F.v y)⁻¹*E (Y4 F.v) y:=(by rw[Uk (Q5 a.fc hg (λz=>log (1+Y4 F.v z)) h4 l),Pr (by rw[gg,gk];linarith only[x.2,a.fx])]);have B:=F.F8 y (by linarith only[x.1,a.fc]) (by linarith only[x.2,a.fQ]);change |Yx F.u y+(1+Y4 F.v y)⁻¹*E (Y4 F.v) y|<=F.fb*o y*RK F.u y+F.fb*(‖y‖*|Y4 F.v y|+o y*∑i:T,|W i (Y4 F.v) y|) at B;rw[<-UC t,<-h3,<-P7 t]at B;set g:O:=F.fb*(‖y‖*|Y4 F.v y|+o y*∑i:T,|W i (Y4 F.v) y|);have hj:Z5 y*(Yx a.w y+E a.fn y)*Yw a.m y<=Z5 y*(F.fb*o y*RK a.w y)*|Yw a.m y|+Z5 y*g*|Yw a.m y|:=(by have P:=dc (Z5 y*(Yx a.w y+E a.fn y)*Yw a.m y);rw[cl,cl,cg k]at P;exact (P.trans (c3 (c2 B k) aN)).trans_eq rr);have G:Z5 y*(F.fb*o y*RK a.w y)*|Yw a.m y|<=Kq F a.m a.ε a.w y:=(by dsimp[Kq];rw[hO (eh.mpr ⟨eg.mpr x.1,eg.mpr x.2⟩)];have hk:Z5 y*o y*‖y‖^(-M)=‖y‖^(3/4:O)*‖y‖^(-(3/2+ZH a.m)):=(by unfold Z5 o;rw[hO n,<-ax ‖y‖ 2,<-aC (nP n),<-aC (nP n),<-aC (nP n)];congr 1;unfold ZH;ring);have P:=c2 (QB a.m n) (c9 (c9 k (cv ‖y‖)) (c9 F.fd.le (MS a.w y)));change Z5 y*o y*(F.fb*RK a.w y)*|Yw a.m y|<=Z5 y*o y*(F.fb*RK a.w y)*‖y‖^(-M) at P;rw[(rr:Z5 y*o y*(F.fb*RK a.w y)*|Yw a.m y|=Z5 y*(F.fb*o y*RK a.w y)*|Yw a.m y|),(rr:Z5 y*o y*(F.fb*RK a.w y)*‖y‖^(-M)=(Z5 y*o y*‖y‖^(-M))*(F.fb*RK a.w y)),hk]at P;exact P.trans_eq rr);have K:Z5 y*g*|Yw a.m y|<=Z5 y*a.xX y+b:=by
        by_cases s:c/2<‖y‖
        . dsimp[VE.xX,g];rw[hO (eh.mpr ⟨eg.mpr s,eg.mpr l⟩)];linarith only[q]
        . push Not at s;rcases a.Fl y (by linarith only[x.1,a.fc]) s with hm | ⟨j,hs,hd,he,hf⟩
          . obtain ⟨hl,_⟩:=VQ hm;dsimp[g];simp[hm.eq_of_nhds,hl];linarith only[h,q]
          . have hb:g<=2*F.fb*(1+36*a.C1)*(H j:O)*YW j:=by have P:=c2 ((QD a.fN (x.2.le.trans a.fx.le) he hf).trans (c4 (by have:=Yz j;have:=a.FM;exact J) ((Yd j).trans Y))) F.fd.le;dsimp[g];linarith only[P]
            have hc:0<=g:=by dsimp[g];have:=F.fd;have Z:0<=o y:=cv ‖y‖;have :0<=∑i:T,|W i (Y4 F.v) y|:=ev λ_ _=>aN;exact J
            have P:Z5 y*g*|Yw a.m y|<=2*F.fb*(1+36*a.C1)*(R*c^4):=(by rw[(rr:Z5 y*g*|Yw a.m y|=(Z5 y*|Yw a.m y|)*g)];exact ((c8 (Rr (m:=a.m) n hd) hb hc (aw (by have:=Zd j;exact J) _)).trans_eq rr).trans (c2 (Q9 hs) (by have:=F.fd;have:=a.FM;exact J)));have h2:2*F.fb*(1+36*a.C1)*(R*c^4)<=b:=(by dsimp[b,UQ];have:=F.fd;have:=a.x5;have:=a.Fb;linarith only[(J:0<=(20*F.fb*a.C0+1000*a.fz*a.C0)*(2*c)^(-(3+M))+d)]);linarith only[P,h2,h]
       linarith only[hj,G,K]
lemma Nd {F:Zt}(a:VE F){e c:O}(h:0<=e)(j:0<=c)(i:Z4 (4*D a.m) (K6 a.w (ZH a.m))<=e)(k:∀y:X,a.ε<=‖y‖->‖y‖<=2*a.ε->Z5 y*|Yx a.w y+E a.fn y| * |Yw a.m y|<=c):
 let b:=D a.m;let l:O:=(H a.m:O);let d:=YW a.m;let f:=ZI a.m
 f*VO (4*b) (Zk a.m) (Yw a.m)<=Pw F a.C1*(d*l*b*b^(-f))+Px*(d^2*b^(-f))+Mj F a.C1*(d*b*b^(-f))+sqrt (13*e*(F.fb^2*(8*b)^(9/2:O)))+(8*b)^3*(2*l+2*F.fb*(1+36*a.C1))*(d*b^4)+64*UQ F a.fz a.C0*((2:O)^(-f)*b^(-f))+(8*b)^3*c:=by
 intro b l d f;set q:=UQ F a.fz a.C0;have h3:=Zd a.m;have z:0<4*b:=J
 have n:A0 a.ε (4*b) (Zk a.m):= ⟨VN a.m,λx K=>by
  rcases K with h1 | h2
  . exact Za a.m (gx (by rw[o];nlinarith[d8 x,a.xw]))
  . exact Za a.m (gy (by rw[o];nlinarith[d8 x]))⟩
 have u:VO (4*b) (Yx a.w) (Yw a.m)=0:=by
  rw[MC a.fc z.le a.fD (λx K=>U5 a.m K)]
  unfold VO;rw[ZR z.le (g:=λ_=>(0:O)) λx _=>by
   by_cases K:x=0
   . subst K;rw[a.fD.2 0 (gx (by rw[db];exact a.fc.le)),e5,e6]
   . rw[(P4 a.m K).2,e5],QA]
 have P:VO (4*b) (E a.fn) (Yw a.m)=f*VO (4*b) a.fn (Yw a.m):=by
  rw[Pe a.fc z.le a.Fc (λx K=>U5 a.m K)];unfold VO;rw[(rr : -Z4 (4*b) (λx=>Z5 x*a.fn x*E (Yw a.m) x)=(-1:O)*Z4 (4*b) (λx=>Z5 x*a.fn x*E (Yw a.m) x)),<-Zc,<-Zc];refine ZR z.le λx _=>?_
  by_cases K:x=0
  . subst K;have h4:a.fn 0=0:=a.Fc.2 0 (gx (by rw[db];exact a.fc.le));rw[h4];ring
  . rw[(P4 a.m K).1];ring
 have R:f*VO (4*b) (Zk a.m) (Yw a.m)=f*VO (4*b) (λy=>Zk a.m y-a.fn y) (Yw a.m)+VO (4*b) (λy=>Yx a.w y+E a.fn y) (Yw a.m):=(by have Z:VO (4*b) (λy=>Zk a.m y-a.fn y) (Yw a.m)=VO (4*b) (Zk a.m) (Yw a.m)-VO (4*b) a.fn (Yw a.m):=(by unfold VO;rw[ZR z.le (g:=λy=>Z5 y*Zk a.m y*Yw a.m y-Z5 y*a.fn y*Yw a.m y) (λy _=>by ring),UT z.le (U6 a.fc a.m n) (U6 a.fc a.m a.Fc)]);have h0:VO (4*b) (λy=>Yx a.w y+E a.fn y) (Yw a.m)=VO (4*b) (Yx a.w) (Yw a.m)+VO (4*b) (E a.fn) (Yw a.m):=(by unfold VO;rw[ZR z.le (g:=λy=>Z5 y*Yx a.w y*Yw a.m y+Z5 y*E a.fn y*Yw a.m y) (λy _=>by ring),ZD z.le (U6 a.fc a.m (a.fD.Fs a.fc)) (U6 a.fc a.m (a.Fc.fh a.fc))]);rw[Z,h0,u,e8,P];ring);rw[R];have r:=NF a n;obtain ⟨s,v⟩:=NT a;obtain ⟨t,M⟩:=Nt a h i;set p:O:=2*F.fb*(1+36*a.C1)*(d*b^4)+q*(2*b)^(-(3+f))+c;have A:=t.fun_add s;have B:=Yg z.le (U6 a.fc a.m ((a.fD.Fs a.fc).add (a.Fc.fh a.fc))) (A.fun_add gr) (MB a j k);rw[ZD z.le A gr,ZD z.le t s,VJ]at B;have G:(2*(4*b))^3*p=(8*b)^3*(2*F.fb*(1+36*a.C1))*(d*b^4)+64*q*((2:O)^(-f)*b^(-f))+(8*b)^3*c:=(by rw[(rr:2*(4*b)=8*b)];dsimp[p];rw[eb,eb,(rr:(8*b)^3*(q*(2*b)^(-(3+f)))=q*((8*b)^3*(2*b)^(-(3+f)))),Pq h3 f];ring);unfold VO at r ⊢;linarith only[r,B,M,v,G,(rr:(8*b)^3*(2*l)*(d*b^4)+(8*b)^3*(2*F.fb*(1+36*a.C1))*(d*b^4)=(8*b)^3*(2*l+2*F.fb*(1+36*a.C1))*(d*b^4))]
lemma Nl:iR (λm:ℕ=>((H m:O))⁻¹) atTop (nh 0)/\iR D atTop (nh 0)/\iR (λm:ℕ=>1/sqrt (H m:O)) atTop (nh 0)/\iR (λm:ℕ=>YW m*sqrt (H m:O)) atTop (nh 0)/\iR (λm:ℕ=>sqrt (H m:O)*(2:O)^(-ZI m)/YW m) atTop (nh 0):=by
 have a:iR (λm:ℕ=>((H m:O))⁻¹) atTop (nh 0):=
  ie (λm=>dt.mpr (eM _)) (λm=>by
   unfold H;push_cast;rw[dz];exact dr J (cB Y (by unfold m0;nlinarith)))
   (eW (r:=(2:O)⁻¹) Y Y)
 have e:iR D atTop (nh 0):=
  ie (λm=>(Zd m).le) (λm=>by
   have l:D m=((H m:O))⁻¹^2:=(by rw[dz];field_simp[(by linarith[ZE m]:(H m:O)≠0)];linarith[Um m]);rw[l];exact (cy (dt.mpr (eM _)) (inv_le_one_of_one_le₀ (by linarith[ZE m])) (Y:1<=2)).trans_eq (cN _))
   a
 have b:iR (λm:ℕ=>1/sqrt (H m:O)) atTop (nh 0):=by
  have h:=(Real.continuous_sqrt.tendsto 0).comp a;rw[Real.sqrt_zero]at h
  exact h.congr λm=>by simp[Real.sqrt_inv,one_div]
 have c:iR (λm:ℕ=>YW m*sqrt (H m:O)) atTop (nh 0):=
  ie (λm=>c9 (Yz m).le (aI _)) (λm=>by
   have l:YW m*(H m:O)<=((H m:O))⁻¹:=by
    unfold YW H;have s:=Rq m
    have j:∀t:ℕ,23<=t->2*(t+2)<=2^t:=λt p=>by induction t,p using iu with | base=>norm_num | succ k _ ih=>rw[cK];omega
    have i:(2*((m0 m)^2:ℤ))<=((2^((m0 m)^2-2): ℕ): ℤ):=by exact_mod_cast (show 2*(m0 m)^2<=2^((m0 m)^2-2) by have:=j ((m0 m)^2-2) oo;rwa[(oo:(m0 m)^2-2+2=(m0 m)^2)]at this)
    push_cast;rw[<-d0 (2:O),<-d1,<-cZ n2];refine cY r2 ?_;push_cast at i ⊢;omega
   exact (c2 (Rx m) (Yz m).le).trans l) a
 have d:iR (λm:ℕ=>sqrt (H m:O)*(2:O)^(-ZI m)/YW m) atTop (nh 0):=
  ie (λm=>dM (c9 (aI _) (aw Y _)) (Yz m).le) (λm=>by
   have u:=Vs m;have hd:=ZE m;have v:(H m:O)*(2:O)^(-ZI m)/YW m<=((H m:O))⁻¹:=by
    have f:YW m=(2:O)^(-((H m:O)/4)):=(by unfold YW H;have s:=Rq m;rw[<-i5];congr 1;have n:(4:O)*((2^((m0 m)^2-2): ℕ): O)=((2^((m0 m)^2): ℕ): O):=(by exact_mod_cast (show 4*2^((m0 m)^2-2)=2^((m0 m)^2) by rw[(Y:4=2^2),<-cP,(oo:2+((m0 m)^2-2)=(m0 m)^2)]));push_cast at n ⊢;linarith)
    have g:(H m:O)=(2:O)^(((m0 m)^2:ℕ): O):=(by unfold H;rw[eQ,eO,<-ax]);rw[f,dE,<-aB q2,dX,g,<-aB q2,<-aC p2,<-aC p2];refine ar r2 ?_
    have w:∀t:ℕ,25<=t->8*t<=2^t:=λt p=>by induction t,p using iu with | base=>norm_num | succ k _ ih=>rw[cK];omega
    have q:(8*((m0 m)^2:ℕ): O)<=(H m:O):=(by unfold H;exact_mod_cast w _ (Rq m));rw[<-g];push_cast at q ⊢;linarith only[q,u.1]
   exact (dD (c3 (Rx m) (aw Y _)) (Yz m).le).trans v) a
 exact ⟨a,e,b,c,d⟩
lemma RP (F:Zt){fz k b:O}{m a:ℕ}{d:O}(Fb:1<=fz)(fW:∀t,|deriv sT t|<=fz /\ |deriv (deriv sT) t|<=fz)(p:0<=k)(x:∀y,0<‖y‖->‖y‖<=F.f8/4->|F.u y|<=k*‖y‖^a/\(∀i,|W i F.u y|<=k*‖y‖^a)/\(∀i j,|W i (W j F.u) y|<=k*‖y‖^a))(l:0<=b)(r:∀q:LF,q.length<=1->∀y:X,‖y‖<=F.f8/2->|Z0 q (Y4 F.v) y|<=b*‖y‖^a)(fQ:4*D m<=F.f8/4)(e:0<d)(g:2*d<D m/2)(h:2*d<=1){y:X}(w:d<=‖y‖)(n:‖y‖<=2*d): |Yx (Sz d (D m) F.u) y|<=((14*F.fb+1000*fz)*k+10*(1+F.fb)*b)*(2*d)^a /\ |E (Sz d (D m) (λz=>log (1+Y4 F.v z))) y|<=20*fz*b*(2*d)^a:=by
 set P:=D m;have hk:0<P:=Zd m;have hd:=F.fd;have f7:0<‖y‖:=(by linarith only[e,w]);have h7:y≠0:=nQ f7;have A:‖y‖<=F.f8/4:=(by linarith only[n,g,fQ,hk]);have G:‖y‖<=F.f8/2:=(by linarith only[A,F.f9]);have M:y∈gi (0:X) F.f8:=(by rw[gg,gk];linarith only[A,F.f9]);have R:‖y‖<=1:=n.trans h;have Z:o y<=1:=(by rw[o];nlinarith only[f7,R]);have K:∀f:Q,Sz d P f =ᶠ[nh y] λz=>sT ((1:O)*‖z‖/d+(-1))*f z:=(λf=>(by filter_upwards[mN (gX gE gq) (by linarith only[n,g,hk]:‖y‖<2*P)] with z hz;have he:‖z‖/(2*P)<=1:=(dK J).mpr hz.le;dsimp[Sz];rw[s1 (by linarith only[he]:1<=2-‖z‖/(2*P)),ea];congr 2;ring));have h0:=SA Fb (s:=d) (σ:=1) (c:=-1) e Y fW w n ((F.fT y M h7).of_le tL);have ha:|Y4 F.v y|<=b*‖y‖^a:=(by simpa[Zm] using r [] ss y G);have hb:∀i,|W i (Y4 F.v) y|<=b*‖y‖^a:=(λi=>by simpa[Zu,Zm] using r [i] ss y G);have Fw:|(1+Y4 F.v y)⁻¹*E (Y4 F.v) y|<=4*b*‖y‖^a:=(by rw[cl,ch (ds.mpr (ZF (L F.v y)))];have hf:∑i:T,|W i (Y4 F.v) y|<=3*b*‖y‖^a:=(eu λi _=>hb i).trans_eq (by simp[eJ];ring);exact (c8 (RO F.v y) (((P3 R).trans_eq (e9 _)).trans hf) aN Y).trans_eq rr);have hl:‖y‖^a<=(2*d)^a:=cz f7.le n a;have B:0<=‖y‖^a:=cE f7.le a;constructor
 . rw[UC (K F.u)];have h3:=x y f7 A;have hm:=F.F8 y f7 A;have hn:∑i:T,|W i F.u y|<=3*k*‖y‖^a:=(eu λi _=>h3.2.1 i).trans_eq (by simp[eJ];ring);have hp:∑i:T,∑j:T,|W i (W j F.u) y|<=9*k*‖y‖^a:=(eu λi _=>eu λj _=>h3.2.2 i j).trans_eq (by simp[eJ];ring);have hf:∑i:T,|W i (Y4 F.v) y|<=3*b*‖y‖^a:=(eu λi _=>hb i).trans_eq (by simp[eJ];ring);have fl:0<=∑i:T,|W i F.u y|:=(ev λ_ _=>aN);have hg:|Yx F.u y|<=(14*F.fb*k+10*(1+F.fb)*b)*‖y‖^a:=(by have hc:=cd (Yx F.u y) (-((1+Y4 F.v y)⁻¹*E (Y4 F.v) y));rw[dT,cn]at hc;have h1:RK F.u y<=13*k*‖y‖^a:=(by dsimp[RK];linarith only[h3.1,(c5 fl R).trans hn,(c5 (ev λ_ _=>ev λ_ _=>aN) Z).trans hp]);have h2:‖y‖*|Y4 F.v y|+o y*∑i:T,|W i (Y4 F.v) y|<=4*b*‖y‖^a:=(by linarith only[(c5 aN R).trans ha,(c5 (ev λ_ _=>aN) Z).trans hf]);have h4:=c2 (cc ((c5 (MS F.u y) Z).trans h1) h2) hd.le;linarith only[hc,hm,Fw,h4,c9 (c9 hd.le p) B,c9 l B,c9 (c9 hd.le l) B]);have h5:200*fz*(|F.u y|+‖y‖*∑i:T,|W i F.u y|)<=1000*fz*k*‖y‖^a:=(by have h1:|F.u y|+‖y‖*∑i:T,|W i F.u y|<=4*k*‖y‖^a:=(by linarith only[h3.1,(c5 fl R).trans hn]);linarith only[c2 h1 (by linarith only[Fb]:0<=200*fz),c9 (c9 (by linarith only[Fb]) p) B]);linarith only[h0.2,hg,h5,c2 hl (J:0<=(14*F.fb+1000*fz)*k+10*(1+F.fb)*b)]
 . rw[Uk (K _)];have hh:DA (λz=>sT ((1:O)*‖z‖/d+(-1))) y:=(dA (ap.contDiffAt.comp y (((gO.mul (Uv h7)).div_const d).add gO)));have h6:DA (λz=>log (1+Y4 F.v z)) y :=
    show DA (log ∘ λz=>1+Y4 F.v z) y from (Real.differentiableAt_log (ZF _).ne').comp y ((gJ (1:O)).fun_add (dA (Sl (dh (by rw[gg,gk]at M;exact M) F.fi))))
   rw[MK hh h6,Pr (gb F.fi M)];have hi:|E (λz=>sT ((1:O)*‖z‖/d+(-1))) y*log (1+Y4 F.v y)|<=(2*fz)*(2*b*‖y‖^a):=(by rw[cl];exact c8 h0.1 ((Sx F.v y).trans (by linarith only[ha])) aN J);have hj:|sT ((1:O)*‖y‖/d+(-1))*((1+Y4 F.v y)⁻¹*E (Y4 F.v) y)|<=1*(4*b*‖y‖^a):=(by rw[cl,cg (am _)];exact c8 (an _) Fw aN dY);have hr:4*b*‖y‖^a<=4*fz*b*‖y‖^a:=(by linarith only[c3 Fb (J:0<=4*b*‖y‖^a)]);linarith only[aT (cc hi hj),c2 hl (J:0<=20*fz*b),(J:0<=fz*b*‖y‖^a),hr]
lemma Mm (F:Zt){a fz d:O}(FM:1<=a)(Fb:1<=fz)(x5:0<=d): ∃m:ℕ,4*D m<=F.f8/4/\Kc F*(2*D m)<=1/(4*(H m:O))/\300*(ZH m)^2*26*F.fb^2*(4*D m)^4<=1/2/\Pw F a*(1/sqrt (H m:O))<=Mi/16/\Px*(YW m*sqrt (H m:O))<=Mi/16/\Mj F a*(1/sqrt (H m:O))<=Mi/16/\(64*UQ F fz d+1)*(sqrt (H m:O)*(2:O)^(-ZI m)/YW m)<=Mi/16/\(2*(8*D m)^3*(NH F a)^2)*(D m)^8<=Rl F a/\(64*(UQ F fz d)^2)*((2:O)^(-2*ZH m)/((YW m)^2*(H m:O)))<=Rl F a/\(13*(2400*Rl F a)*F.fb^2*(8:O)^(9/2:O))*(D m)^2<=(Mi/16)^2/\(8*D m)^3*(2*(H m:O)+2*F.fb*(1+36*a))*(D m)^4*sqrt (H m:O)<=Mi/16:=by
 set r:=Mi;set K:=Kc F;set p:=NH F a;set q:=UQ F fz d;set j:=Rl F a;set v:=Pw F a;set w:=Px;set M:=Mj F a;obtain ⟨l,g,h,n,i⟩:=Nl;have P:0<r:=(by dsimp[r,Mi];exact J);have R:0<p:=(by dsimp[p,NH];have:=F.fd;exact J);have k:0<j:=(by dsimp[j,Rl];exact J);have e:∀{f:ℕ->O} {c b:O},iR f atTop (nh 0)->0<b->∀ᶠ m in atTop,c*f m<=b:=(λhf hb=>(hf.const_mul _).eventually (Iic_mem_nhds (by rw[e5];exact hb)));have Z:∀ᶠ m in atTop,4*D m<=F.f8/4:=e g (by linarith[F.f9]);have h0:∀ᶠ m in atTop,K*(2*D m)<=1/(4*(H m:O)):=(by filter_upwards[e (c:=8*K) l e0] with m t;have s:0<(H m:O):=(by linarith[ZE m]);rw[dJ J];have u:K*(2*D m)*(4*(H m:O))*(H m:O)=8*K*((H m:O)^2*D m):= rr;rw[Um m,ea]at u;rw[show K*(2*D m)*(4*(H m:O))=8*K*((H m:O))⁻¹ by field_simp[s.ne'];linarith only[u]];linarith only[t]);have ha:∀ᶠ m in atTop,300*(ZH m)^2*26*F.fb^2*(4*D m)^4<=1/2:=(by filter_upwards[e (c:=300*26*256*F.fb^2) (b:=1/2) g Y] with m t;have x:=cz (by linarith[(VK m).2.2]) (VK m).2.1 2;have hc:(ZH m)^2*(4*D m)^4<=256*D m:=(by have hl:(H m:O)^2*(D m)^4=(D m)^3:=(by rw[(rr:(H m:O)^2*(D m)^4=((H m:O)^2*D m)*(D m)^3),Um m,e9]);linarith only[hl,Rz m (Y:1<=3),c3 x (cE (Zd m).le 4),(rr:(ZH m)^2*(4*D m)^4=256*((ZH m)^2*(D m)^4))]);linarith only[c2 hc (J:0<=300*26*F.fb^2),t]);have hd:=e (c:=v) h (J:0<r/16);have he:=e (c:=w) n (J:0<r/16);have hg:=e (c:=M) h (J:0<r/16);have hh:=e (c:=64*q+1) i (J:0<r/16);have y:∀ᶠ m in atTop,(2*(8*D m)^3*p^2)*(D m)^8<=j:=(by filter_upwards[e (c:=1024*p^2) g k] with m t;linarith only[(rr:2*(8*D m)^3*p^2*(D m)^8=1024*p^2*(D m)^11),c2 (Rz m (Y:1<=11)) (J:0<=1024*p^2),t]);have z:∀ᶠ m in atTop,(64*q^2)*((2:O)^(-2*ZH m)/((YW m)^2*(H m:O)))<=j:=(by filter_upwards[e (c:=64*q^2) (by simpa[cV e3] using i.pow 2) k] with m t;have x:(2:O)^(-2*ZH m)/((YW m)^2*(H m:O))<=(sqrt (H m:O)*(2:O)^(-ZI m)/YW m)^2:=(by rw[cT,cR,aK (eM _),<-ax ((2:O)^(-ZI m)) 2,<-aD q2];have h1:(2:O)^(-2*ZH m)<=(2:O)^(-ZI m*(2:ℕ)):= ar Y (by unfold ZH;push_cast;linarith);have ht:=Yz m;have hi:(1:O)<=(H m:O):=(by linarith[ZE m]);have h2:(2:O)^(-2*ZH m)/((YW m)^2*(H m:O))<=(2:O)^(-2*ZH m)/(YW m)^2:=(dB J J).mpr (by linarith only[c2 (c2 hi (cv (YW m))) (aw q2 (-2*ZH m))]);exact h2.trans (dD (h1.trans (le_mul_of_one_le_left (aw q2 _) hi)) sN));exact (c2 x J).trans t);have A:=e (c:=13*(2400*j)*F.fb^2*(8:O)^(9/2:O)) (by simpa[cV e3] using g.pow 2) (J:0<(r/16)^2);set B:O:=2+2*F.fb*(1+36*a);have G:∀ᶠ m in atTop,(8*D m)^3*(2*(H m:O)+2*F.fb*(1+36*a))*(D m)^4*sqrt (H m:O)<=r/16:=(by filter_upwards[e (c:=512*B) g (J:0<r/16)] with m t;have h2:2*(H m:O)+2*F.fb*(1+36*a)<=B*(H m:O):=(by dsimp[B];linarith only[c2 (by linarith[ZE m]:(1:O)<=(H m:O)) (by have:=F.fd;positivity:0<=2*F.fb*(1+36*a))]);have h4:=c8 (c3 (c2 h2 (cE (show (0:O)<=8*D m by linarith[Zd m]) 3)) (cE (Zd m).le 4)) (Rx m) (aI _) (by dsimp[B];have:=F.fd;have:=Zd m;exact J);rw[(rr:(8*D m)^3*(B*(H m:O))*(D m)^4*(H m:O)=512*B*((H m:O)^2*D m)*(D m)^6),Um m,ea]at h4;exact h4.trans ((c2 (Rz m (Y:1<=6)) (by dsimp[B];have:=F.fd;exact J)).trans t));obtain ⟨m,h1,h2,h3,h4,h5,h6,h7,hp,hq,hr,hs⟩:=(Z.and (h0.and (ha.and (hd.and (he.and (hg.and (hh.and (y.and (z.and (A.and G)))))))))).exists;exact ⟨m,h1,h2,h3,h4,h5,h6,h7,hp,hq,hr,hs⟩
lemma NJ {m:ℕ}(j fb e a d c f b g:O)(FM:1<=j)(v:0<fb)(p:0<e)(w:0<a)(x:0<=d)(y:0<=c)(q:0<=f)(z:0<=b)(r:d*(1/sqrt (H m:O))<=e/16)(s:c*(YW m*sqrt (H m:O))<=e/16)(t:f*(1/sqrt (H m:O))<=e/16)(u:(64*b+1)*(sqrt (H m:O)*(2:O)^(-ZI m)/YW m)<=e/16)(k:(13*(2400*a)*fb^2*(8:O)^(9/2:O))*(D m)^2<=(e/16)^2)(l:(8*D m)^3*(2*(H m:O)+2*fb*(1+36*j))*(D m)^4*sqrt (H m:O)<=e/16)(h:(8*D m)^3*g=(e/16)*(YW m*(D m)^(-ZI m)/sqrt (H m:O)))(i:ZI m*VO (4*D m) (Zk m) (Yw m)<=d*(YW m*(H m:O)*D m*(D m)^(-ZI m))+c*((YW m)^2*(D m)^(-ZI m))+f*(YW m*D m*(D m)^(-ZI m))+sqrt (13*((2400*a)*((YW m)^2*(H m:O)^3*(D m)^(-2*ZH m)))*(fb^2*(8*D m)^(9/2:O)))+(8*D m)^3*(2*(H m:O)+2*fb*(1+36*j))*(YW m*(D m)^4)+64*b*((2:O)^(-ZI m)*(D m)^(-ZI m))+(8*D m)^3*g)(n:e*(YW m*(D m)^(-ZI m)/sqrt (H m:O))<=ZI m*VO (4*D m) (Zk m) (Yw m)): False:=by
 set A:=D m;set B:O:=(H m:O);set K:=YW m;set R:=ZI m;set γ:=ZH m;set F:O:=K*A^(-R)/sqrt B;have h0:0<A:=Zd m;have ha:=ZE m;have P:0<B:=(by linarith only[ha]);have h2:0<K:=Yz m;have hj:=Vs m;have h4:0<R:=(by linarith only[hj.1,ha]);have h3:0<A^(-R):= av h0 _;have M:0<sqrt B:=aJ.mpr P;have G:0<F:=(by dsimp[F];exact J);have h5:B*A=1/(sqrt B*sqrt B):=(by rw[aR P.le];field_simp[P.ne'];linarith only[Um m]);have Z:K*B*A*A^(-R)=(1/sqrt B)*F:=(by dsimp[F];rw[(rr:K*B*A*A^(-R)=(B*A)*(K*A^(-R))),h5];field_simp[M.ne']);have hk:d*(K*B*A*A^(-R))<=(e/16)*F:=(by rw[Z,<-ee];exact c3 r G.le);have hl:c*(K^2*A^(-R))<=(e/16)*F:=(by rw[show c*(K^2*A^(-R))=(c*(K*sqrt B))*F by dsimp[F];field_simp[M.ne']];exact c3 s G.le);have hm:f*(K*A*A^(-R))<=(e/16)*F:=(by have h1:K*A*A^(-R)<=K*B*A*A^(-R):=(by have:=c2 (by nlinarith only[ha,h0]:A<=B*A) (c9 h2.le h3.le);linarith);exact ((c2 h1 q).trans_eq (by rw[Z,<-ee])).trans (c3 t G.le));have hn:sqrt (13*((2400*a)*(K^2*B^3*A^(-2*γ)))*(fb^2*(8*A)^(9/2:O)))<=(e/16)*F:=by
  rw[Real.sqrt_le_iff];refine ⟨ J,?_⟩;have hd:A^(-2*γ)*(8*A)^(9/2:O)=(8:O)^(9/2:O)*(A^(-2*R)*A^4):=(by rw[aE (Y:(0:O)<=8) h0.le,<-ee,ed (A^(-2*γ)),ee,<-aC h0,show -2*γ+9/2=-2*R+(4:ℕ) by dsimp[γ,R];unfold ZH;push_cast;ring,aC h0,ax]);have he:F^2=K^2*A^(-2*R)/B:=(by dsimp[F];rw[cT,cR,aK P.le,<-ax (A^(-R)) 2,<-aD h0.le,show -R*(2:ℕ)=-2*R by push_cast;ring]);have hf:B^3*A^4=A^2/B:=(by have :(B^2*A)^2=1:=(by rw[Um m,cX]);field_simp[P.ne'];nlinarith only[this,(rr:B^4*A^4=(B^2*A)^2*A^2)]);have hg:13*((2400*a)*(K^2*B^3*A^(-2*γ)))*(fb^2*(8*A)^(9/2:O))=(13*(2400*a)*fb^2*(8:O)^(9/2:O))*A^2*F^2:=by
   have h1:13*((2400*a)*(K^2*B^3*A^(-2*γ)))*(fb^2*(8*A)^(9/2:O))=13*(2400*a)*fb^2*K^2*B^3*(A^(-2*γ)*(8*A)^(9/2:O)):= rr
   rw[h1,hd,he];calc _=(13*(2400*a)*fb^2*(8:O)^(9/2:O))*(B^3*A^4)*(K^2*A^(-2*R)):=by ring
    _=_:=by rw[hf];ring
  rw[hg,cR];exact c3 k (cv F)
 have hp:(8*A)^3*(2*B+2*fb*(1+36*j))*(K*A^4)<=(e/16)*F:=(by have h6:(1:O)<=A^(-R):=(by rw[aB h0.le,one_le_inv₀ (av h0 _)];exact Real.rpow_le_one h0.le ((Yd m).trans Y) h4.le);have hb:K<=sqrt B*F:=(by dsimp[F];field_simp[M.ne'];nlinarith only[h2,h6]);set P5:O:=(8*A)^3*(2*B+2*fb*(1+36*j))*A^4;have h1:P5*K<=(P5*sqrt B)*F:=(c2 hb (by dsimp[P5];exact J)).trans_eq rr;exact (by dsimp[P5]at h1;linarith only[h1]:(8*A)^3*(2*B+2*fb*(1+36*j))*(K*A^4)<=(P5*sqrt B)*F).trans (c3 l G.le));have hq:64*b*((2:O)^(-R)*A^(-R))<=(e/16)*F:=(by rw[show 64*b*((2:O)^(-R)*A^(-R))=(64*b*(sqrt B*(2:O)^(-R)/K))*F by dsimp[F];field_simp[h2.ne',M.ne']];have hi:0<=sqrt B*(2:O)^(-R)/K:=J;exact c3 ((by nlinarith only[hi]:64*b*(sqrt B*(2:O)^(-R)/K)<=(64*b+1)*(sqrt B*(2:O)^(-R)/K)).trans u) G.le);linarith only[n,i,hk,hl,hm,hn,hp,hq,h,ca p G]
lemma NB (F:Zt){fz:O}{m:ℕ}(Fb:1<=fz)(fW:∀t,|deriv sT t|<=fz /\ |deriv (deriv sT) t|<=fz)(fQ:4*D m<=F.f8/4){b a:O}(e:0<b)(d:0<a): ∃c:O,0<c/\2*c<D m/2/\(∀y:X,c<=‖y‖->‖y‖<=2*c->wt (ZH m) y*(Yx (Sz c (D m) F.u) y)^2<=b)/\(∀y:X,c<=‖y‖->‖y‖<=2*c->Z5 y*|Yx (Sz c (D m) F.u) y+E (Sz c (D m) (λz=>log (1+Y4 F.v z))) y| * |Yw m y|<=a):=by
 set p:=D m;set α:=ZI m;set γ:=ZH m;have h5:=Zd m;have h6:=ZE m;have h7:=Vs m;have M:0<α:=(by linarith only[h7.1,h6]);have P:=VK m;set g:ℕ:=Nat.ceil γ+4;have q:γ+4<=(g:O):=(by dsimp[g];push_cast;linarith[Nat.le_ceil γ]);obtain ⟨CN,w,h1⟩:=F.xm g;obtain ⟨h2,r,x⟩:=Ym F.f9 ((YP.comp_contDiffOn (ZJ F.v)).mono (gb F.fi)) (YH F.v) 1 g;set h:O:=(14*F.fb+1000*fz)*CN+10*(1+F.fb)*h2;set j:O:=h+20*fz*h2;have G:0<=h:=(by dsimp[h];have:=F.fd;exact J);have K:0<=j:=(by dsimp[j];exact J);set c:O:=min (p/8) (min (1/2) (min (b/(h^2*2^(2*g)+1)) (a/(j*2^g+1))));have f:0<c:=dk J (dk Y (dk J J));have l:2*c<p/2:=(by have :c<=p/8:=dn _ _;linarith only[this,h5]);have i:2*c<=1:=(by have :c<=1/2:=(dp _ _).trans (dn _ _);linarith only[this]);refine ⟨c,f,l,λy s B=>?_,λy s B=>?_⟩
 . have R:=cz aN (RP F Fb fW w h1 r x fQ f l i s B).1 2;rw[cu,cR,cR]at R;have A:=R4 (γ:=γ) f (by linarith only[P.2.2]) s;have n:c^(-(3+2*γ))*(c^g)^2<=c:=(by rw[<-ax c g,<-ax _ 2,<-aD f.le,<-aC f];simpa using au f (by linarith only[i,f]) (by push_cast;linarith only[q,P.2.2]:(1:O)<=-(3+2*γ)+(g:O)*(2:ℕ)));have k:c<=b/(h^2*2^(2*g)+1):= ((dp _ _).trans (dp _ _)).trans (dn _ _);have h3:h^2*2^(2*g)*c<=b:=(by rw[dJ J]at k;nlinarith only[k,f]);have Z:(Yx (Sz c p F.u) y)^2<=h^2*(2^g*c^g)^2:=(by dsimp[h];exact R);exact ((c8 A Z sN (aw f.le _)).trans_eq (by rw[cR,<-cQ,ed g 2];ring)).trans ((c2 n J).trans h3)
 . have hb:=RP F Fb fW w h1 r x fQ f l i s B;have h0:|Yx (Sz c p F.u) y+E (Sz c p (λz=>log (1+Y4 F.v z))) y|<=j*(2*c)^g:=aT (by dsimp[j,h];linarith only[hb.1,hb.2]);have A:=VU (m:=m) f s;have n:c^(-(3+α))*c^g<=c:=(by rw[<-ax c g,<-aC f];simpa using au f (by linarith only[i,f]) (by dsimp[γ,α]at q ⊢;unfold ZH at q;linarith only[q]:(1:O)<=-(3+α)+(g:O)));have k:c<=a/(j*2^g+1):= ((dp _ _).trans (dp _ _)).trans (dp _ _);have ha:j*2^g*c<=a:=(by rw[dJ J]at k;nlinarith only[k,f]);rw[(rr:Z5 y*|Yx (Sz c p F.u) y+E (Sz c p (λz=>log (1+Y4 F.v z))) y| * |Yw m y|=(Z5 y*|Yw m y|)*|Yx (Sz c p F.u) y+E (Sz c p (λz=>log (1+Y4 F.v z))) y|)];exact ((c8 A h0 aN (aw f.le _)).trans_eq (by rw[cR];ring)).trans ((c2 n J).trans ha)
theorem SR (F:Zt): False:=by
 obtain ⟨C1,FM,fN⟩:=Q4;obtain ⟨fz,Fb,fW⟩:=S7;obtain ⟨C0,x5,x6⟩:=F.xm 0;have A:∀y,0<‖y‖->‖y‖<=F.f8/4->|F.u y|<=C0/\(∀i,|W i F.u y|<=C0)/\(∀i j,|W i (W j F.u) y|<=C0):=
  λy h1 h2=>by simpa[cM,ea] using x6 y h1 h2
 set c0:=Mi;set B:=NH F C1;set g:=UQ F fz C0;set d:=Rl F C1;set G:=Pw F C1;set K:=Px;set hb:=Mj F C1;have M:0<c0:=(by dsimp[c0,Mi];exact J);have hn:0<B:=(by dsimp[B,NH];have:=F.fd;exact J);have n:0<d:=(by dsimp[d,Rl];exact J);obtain ⟨m,fQ,F2,hq,hx,hy,hz,g2,hr,hd,hs,ht⟩:=Mm F FM Fb x5;set b:=D m;set f:O:=(H m:O);set e:=YW m;set α:=ZI m;set r:=ZH m;have l:0<b:=Zd m;have hp:=ZE m;have hf:=VK m;have fx:4*b<ZK F.v:=(by linarith[F.fi,F.f9]);obtain ⟨_,_,FI,Fo,fq,Fl⟩:=Nf F.v fx F2;set t:O:=e*b^(-α)/sqrt f;have hg:0<b^(-α):= av l _;have hc:0<b^(-2*r):= av l _;have h3:0<e:=Yz m;have P:0<f:=(by linarith only[hp]);have hh:0<t:=(by dsimp[t];exact J);set c:O:=d*(e^2*f*b^(-2*r))/(8*b)^3;set a:O:=(c0/16*t)/(8*b)^3;have p:0<c:=(by dsimp[c];exact J);have k:0<a:=(by dsimp[a];exact J);obtain ⟨ε,h,R,h7,Z⟩:=NB F Fb fW fQ p k
 let hi:VE F:={
  C1:=C1,fz:=fz,C0:=C0,m:=m,ε:=ε
  FM:=FM,fN:=fN,Fb:=Fb,fW:=fW,x5:=x5,x6:=A
  fQ:=fQ,fx:=fx,F2:=F2,fc:=h,xw:=R
  FI:=FI,Fo:=Fo,fq:=fq,Fl:=Fl
  fD:=PH h l λx h1 h2=>F.fT x (by rw[gg,gk];linarith[F.f9]) (nQ V)
  Fc:=PH h l λx _ h2=>show C9 (log ∘ λz=>1+Y4 F.v z) x from
   (Real.contDiffAt_log.mpr (ZF _).ne').comp x (gO.add (Sl V)) }
 have s:=PD hi hq p.le h7;have q:Z4 (4*b) (K6 hi.w r)<=(2400*d)*(e^2*f^3*b^(-2*r)):=(by set T0:O:=d*(e^2*f*b^(-2*r));have hj:(8*b)^3*c=T0:=(by dsimp[c,T0];field_simp[l.ne']);have h4:(2*(8*b)^3*B^2)*(e^2*b^8)<=T0:=(by have h5:(1:O)<=f*b^(-2*r):=(by have h1:(1:O)<=b^(-2*r):=(by rw[(rr : -2*r=-(2*r)),aB l.le,one_le_inv₀ (av l _)];exact Real.rpow_le_one l.le ((Yd m).trans Y) (by linarith only[hf.2.2]));nlinarith only[hp,h1]);have hv:(2*(8*b)^3*B^2)*(e^2*b^8)<=d*e^2:=(c3 hr (cv e)).trans_eq' rr;exact hv.trans (((c2 h5 (J:0<=d*e^2)).trans_eq' (ea _)).trans_eq (by dsimp[T0];ring)));have h6:(64*g^2)*((2:O)^(-2*r)*b^(-2*r))<=T0:=(by change (64*g^2)*((2:O)^(-2*r)/(e^2*f))<=d at hd;exact (c3 hd (J:0<=e^2*f*b^(-2*r))).trans_eq' (by field_simp[h3.ne',P.ne']));have hk:T0+(2*(8*b)^3*B^2)*(e^2*b^8)+(64*g^2)*((2:O)^(-2*r)*b^(-2*r))+(8*b)^3*c<=4*T0:=(by linarith only[hj,h4,h6]);exact (s.trans (c2 hk J)).trans (((c3 (cz (by linarith only[hf.2.2]) hf.2.1 2) (by dsimp[T0];positivity:0<=600*(4*T0))).trans_eq' rr).trans_eq (by dsimp[T0];ring)));have hl:=Nd hi J k.le q Z;have hm:c0*(e*b^(-α)/sqrt f)<=α*VO (4*b) (Zk m) (Yw m):=(by linarith only[N8 m,show c0*(e*b^(-α)/sqrt f)=exp (-8)/16*YW m*(D m)^(-ZI m)/sqrt (H m:O) by dsimp[c0,Mi,e,b,α,f];ring]);have hw:(8*b)^3*a=(c0/16)*(e*b^(-α)/sqrt f):=(by dsimp[a,t];field_simp[l.ne']);exact NJ C1 F.fb c0 d G K hb g a FM F.fd M n (by dsimp[G,Pw,Kc];exact J) (by dsimp[K,Px];exact J) (by dsimp[hb,Mj];have:=F.fd;exact J) (by dsimp[g,UQ];have:=F.fd;exact J) hx hy hz g2 hs ht hw hl hm
theorem OMA_disproof_local:¬(type_of% @OMA.S_mo_440115.main):= λa =>
 let ⟨b⟩:=Pj a;let ⟨F⟩:=Pk b
 SR F
end
end OMA.Mo440115

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_440115.main) :=
  OMA.Mo440115.OMA_disproof_local
