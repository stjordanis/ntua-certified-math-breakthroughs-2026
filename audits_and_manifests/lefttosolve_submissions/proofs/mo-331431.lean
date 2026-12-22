import OMAStatements.S_mo_331431
abbrev O:=Finset
abbrev U:=ℝ
open Finset(univ range Ico Icc)
open Fin(val_mk)
open Or(inl inr)
open Prod(fst snd)
open Function(Injective)
open Relation(ReflTransGen)
open Real(sqrt)
alias ⟨aU,_⟩:=Finset.mem_singleton
alias ⟨ac,_⟩:=Finset.ext_iff
alias ⟨aj,_⟩:=Fintype.linearIndependent_iff
alias ⟨ap,_⟩:=Nat.lt_succ_iff
alias ⟨_,az⟩:=Nat.cast_ne_zero
alias ⟨bD,_⟩:=List.mem_singleton
alias ⟨_,bE⟩:=Bool.eq_false_iff
alias bH:=Finset.mem_univ
alias bI:=Fin.ext
alias bN:=Bool.and_eq_true
alias bV:=Fin.val_rev
alias bX:=Finset.mem_singleton
alias ba:=Prod.ext
alias bb:=Nat.zero_le
alias bh:=Int.toNat_of_nonneg
alias bj:=Finset.card_univ
alias bk:=Fintype.card_fin
alias bn:=Fin.rev_rev
alias bp:=Subtype.ext
alias bq:=List.getD_eq_getElem?_getD
alias bt:=Fin.rev_injective
alias bu:=Nat.mod_eq_of_lt
alias bv:=List.getElem?_eq_getElem
alias c6:=Fin.val_ne_of_ne
alias c8:=Equiv.sum_comp
alias cC:=Finset.card_singleton
alias cH:=Nat.find_spec
alias cM:=Nat.choose_zero_right
alias cO:=Nat.strongRecOn
alias cS:=Finset.sdiff_sdiff_eq_self
alias cU:=Prod.exists
alias cV:=Option.some.inj
alias cc:=Fin.sum_univ_eight
alias cd:=List.getElem?_eq_none
alias ch:=Nat.cast_nonneg
alias ci:=Nat.sub_self
alias cj:=Nat.find_min
alias cn:=Nat.choose_succ_succ
alias co:=Nat.choose_symm
alias cp:=Nat.choose_eq_zero_of_lt
alias cq:=Nat.mod_self
alias cu:=Nat.cast_one
alias d8:=Int.cast_sub
alias d9:=Equiv.symm_apply_apply
alias dD:=List.head?_eq_getElem?
alias dE:=Finset.card_empty
alias dL:=List.getElem?_map
alias dN:=List.getElem?_range
alias dP:=AddSubmonoid.subset_closure
alias dZ:=List.getLast?_eq_getElem?
alias dd:=Nat.choose_one_right
alias df:=Nat.card_Icc
alias dj:=Nat.cast_smul_eq_nsmul
alias dk:=Int.cast_smul_eq_zsmul
alias dl:=Finset.Subset.antisymm
alias dp:=Int.cast_natCast
alias dr:=Finset.sum_neg_distrib
alias du:=Nat.cast_sum
alias dv:=Nat.mod_lt
alias dz:=Nat.exists_eq_succ_of_ne_zero
alias eB:=Nat.sub_zero
alias eC:=Nat.choose_zero_succ
alias eD:=Nat.choose_self
alias eL:=LinearMap.smul_apply
alias eP:=Finset.sum_const
alias eT:=List.getLast?_append_of_ne_nil
alias eU:=Nat.lt_trichotomy
alias eV:=Nat.cast_ofNat
alias eW:=Fin.sum_univ_succ
alias ed:=Subtype.exists
alias ee:=Fin.mk.inj
alias eh:=Nat.le_of_not_lt
alias ej:=Nat.card_Ico
alias en:=Fin.sum_univ_four
alias er:=Fin.sum_univ_seven
alias es:=Fin.sum_univ_six
alias eu:=Equiv.apply_symm_apply
alias ev:=Nat.ne_of_gt
alias ey:=List.head?_drop
alias f3:=Nat.lt_or_gt_of_ne
alias f6:=Nat.succ_ne_zero
alias f7:=Nat.add_sub_cancel
alias fB:=Nat.lt_of_not_ge
alias fF:=List.isEmpty_iff
alias fO:=Bool.eq_false_iff
alias fR:=Int.natCast_nonneg
alias fS:=AddSubmonoid.closure_mono
alias fT:=Set.mem_range_self
alias fU:=Fintype.card_coe
alias fV:=LinearMap.sum_apply
alias fZ:=decide_eq_true_eq
alias fa:=beq_iff_eq
alias fb:=beq_false_of_ne
alias fc:=true_and
alias fd:=false_iff
alias fe:=true_iff
alias ff:=iff_false
alias fg:=not_and
alias fh:=congr_arg
alias fi:=congr_fun
alias fj:=le_total
alias fk:=le_antisymm
alias fl:=le_of_eq
alias fm:=ne_of_lt
alias fo:=or_comm
alias fp:=add_zero
alias fq:=mul_one
alias fr:=mul_zero
alias fs:=mul_add
alias ft:=absurd
alias fu:=le_refl
alias fv:=smul_eq_mul
alias fw:=sub_smul
alias fx:=map_sum
alias fy:=map_smul
alias fz:=lt_trans
alias g0:=lt_irrefl
alias g1:=lt_of_le_of_ne
alias g2:=lt_of_lt_of_le
alias g3:=le_of_lt
alias g4:=nsmul_eq_mul
alias g5:=zero_smul
alias g6:=sub_eq_zero
alias g7:=mul_left_cancel₀
alias g8:=mul_nonpos_of_nonneg_of_nonpos
alias g9:=mul_nonpos_of_nonpos_of_nonneg
alias gA:=if_neg
alias gB:=if_pos
alias gC:=dif_pos
alias gD:=dif_neg
alias gE:=not_or
alias gF:=or_false
alias gG:=and_self
alias gH:=mul_self_nonneg
section
open Finset
alias ⟨a0,a3⟩:=mem_filter
alias ⟨a4,a5⟩:=mem_image
alias ⟨a6,a7⟩:=mem_map
alias ⟨a8,a9⟩:=mem_range
alias ⟨aA,aB⟩:=mem_erase
alias ⟨aC,_⟩:=mem_union
alias ⟨aD,aE⟩:=disjoint_left
alias ⟨aF,aG⟩:=card_pos
alias ⟨aH,aI⟩:=mem_powerset
alias ⟨aL,aN⟩:=mem_inter
alias ⟨aO,_⟩:=mem_insert
alias ⟨aP,aQ⟩:=mem_product
alias ⟨aR,aS⟩:=mem_sdiff
alias ⟨_,aT⟩:=inter_eq_left
alias ⟨aW,aX⟩:=nonempty_iff_ne_empty
alias ⟨_,aY⟩:=card_le_one
alias ⟨aZ,_⟩:=disjoint_iff_inter_eq_empty
alias ⟨_,aa⟩:=map_subset_map
alias ⟨ad,ae⟩:=card_eq_zero
alias ⟨af,_⟩:=sdiff_eq_empty_iff_subset
alias ⟨_,ag⟩:=mem_coe
alias ⟨ah,ai⟩:=disjoint_right
alias ⟨_,al⟩:=filter_eq_empty_iff
alias ⟨aq,ar⟩:=mem_Ico
alias ⟨au,_⟩:=subset_empty
alias ⟨_,aw⟩:=singleton_subset_iff
alias ⟨ax,_⟩:=card_eq_one
alias ⟨_,ay⟩:=disjoint_union_left
alias ⟨b9,_⟩:=image_eq_empty
alias ⟨bA,_⟩:=map_eq_empty
alias ⟨bB,bC⟩:=mem_biUnion
alias bG:=mem_filter
alias bJ:=sum_congr
alias bM:=mem_image
alias bO:=subset_univ
alias bP:=mem_powerset
alias bQ:=erase_subset
alias bR:=card_bij
alias bS:=mem_union
alias bT:=mem_powersetCard
alias bU:=filter_subset
alias bW:=mem_of_mem_erase
alias bY:=mem_product
alias bZ:=card_image_of_injOn
alias bc:=mem_image_of_mem
alias bd:=disjoint_left
alias be:=card_union_of_disjoint
alias bf:=notMem_empty
alias bg:=card_image_of_injective
alias bi:=sum_add_distrib
alias bm:=card_eq_zero
alias bo:=sum_eq_single
alias br:=sum_sub_distrib
alias bw:=card_erase_of_mem
alias bx:=mem_insert
alias bz:=mul_sum
alias c4:=card_insert_of_notMem
alias c5:=card_le_card
alias c7:=mem_Icc
alias c9:=sum_union
alias cD:=mem_union_left
alias cE:=range_orderEmbOfFin
alias cF:=insert_erase
alias cG:=sum_subset
alias cL:=sum_singleton
alias cN:=orderEmbOfFin_mem
alias cP:=sum_boole
alias cR:=subset_union_left
alias cT:=mem_range
alias cW:=mem_union_right
alias cX:=mem_biUnion
alias cY:=mem_insert_self
alias cZ:=mem_erase
alias ce:=inter_subset_right
alias cf:=mem_map
alias cg:=sum_image
alias ck:=mem_sdiff
alias cl:=card_sdiff
alias cm:=inter_univ
alias cw:=card_biUnion
alias cz:=mem_Ico
alias d3:=erase_insert
alias d4:=insert_subset
alias d5:=filter_eq_empty_iff
alias d7:=sum_eq_zero
alias dF:=sum_comm
alias dG:=card_range
alias dH:=image_subset_image
alias dO:=sum_coe_sort
alias dQ:=subset_union_right
alias dR:=card_erase_lt_of_mem
alias dT:=sum_nonpos
alias dU:=sum_le_sum
alias db:=card_product
alias dc:=sum_range_succ
alias de:=mem_inter
alias dg:=disjoint_right
alias dh:=filter_singleton
alias di:=eq_empty_iff_forall_notMem
alias dm:=union_comm
alias dn:=erase_right_comm
alias ds:=add_sum_erase
alias dw:=disjoint_sdiff
alias dx:=sum_pair
alias dy:=eq_of_subset_of_card_le
alias e8:=card_powersetCard
alias e9:=mem_insert_of_mem
alias eA:=sum_bij
alias eE:=filter_erase
alias eF:=inter_union_distrib_left
alias eG:=union_inter_distrib_right
alias eH:=union_empty
alias eK:=empty_union
alias eM:=notMem_erase
alias eO:=single_le_sum
alias eR:=union_sdiff_of_subset
alias eY:=card_le_univ
alias ec:=mem_attach
alias ef:=mem_sigma
alias eg:=sum_mul
alias ei:=disjoint_singleton
alias ek:=sum_empty
alias el:=filter_image
alias eo:=union_subset_union
alias ep:=mem_coe
alias et:=card_map
alias ew:=sum_filter_add_sum_filter_not
alias ex:=sum_le_sum_of_subset_of_nonneg
alias f4:=filter_true_of_mem
alias f5:=card_filter_le
alias f8:=sum_eq_sum_Ico_succ_bot
alias f9:=sum_sigma'
alias fA:=filter_false_of_mem
alias fC:=card_pair
alias fD:=card_union_le
alias fG:=powerset_empty
alias fH:=singleton_injective
alias fI:=mem_singleton_self
alias fK:=erase_eq_of_notMem
alias fP:=empty_subset
alias fQ:=sum_nonneg
alias fW:=map_union
alias fX:=not_nonempty_iff_eq_empty
alias fY:=card_filter_add_card_filter_not
end
section
open List
alias ⟨aJ,aK⟩:=mem_toFinset
alias ⟨aV,_⟩:=mem_iff_getElem
alias ⟨_,ak⟩:=nodup_cons
alias ⟨am,_⟩:=mem_map
alias ⟨an,_⟩:=mem_cons
alias ⟨ao,_⟩:=nodup_iff_injective_getElem
alias ⟨_,av⟩:=nodup_reverse
alias ⟨b4,_⟩:=all_eq_true
alias ⟨b5,_⟩:=mem_append
alias ⟨b6,b7⟩:=mem_range
alias ⟨_,bF⟩:=nodup_append
alias bK:=getElem_mem
alias bl:=mem_cons
alias cQ:=mem_filter
alias cr:=getElem_reverse
alias cs:=getElem_append_right
alias ct:=toFinset_card_of_nodup
alias cv:=getElem_cons_succ
alias d6:=mem_range
alias dA:=getElem_take
alias dJ:=all_eq_true
alias dV:=length_drop
alias dW:=getElem_drop
alias dX:=length_take
alias dY:=getElem_append_left
alias da:=not_mem_nil
alias e3:=mem_toFinset
alias e4:=mem_cons_self
alias e5:=nodup_cons
alias e6:=nodup_append
alias e7:=nodup_nil
alias eX:=nodup_singleton
alias eZ:=mem_cons_of_mem
alias ea:=mem_append
alias eb:=getElem_cons_zero
alias ez:=take_append_drop
alias f2:=length_pos_of_ne_nil
alias fE:=ext_getElem
alias fL:=any_eq_true
alias fM:=nodup_range
end
section
open Real
alias ⟨_,b8⟩:=sqrt_pos
alias dS:=sq_sqrt
alias dq:=sqrt_nonneg
alias dt:=mul_self_sqrt
alias eN:=sqrt_le_sqrt
alias eQ:=sqrt_one
end
noncomputable section
open OMA.S_mo_331431
variable {ι M N:Type*} [AddCommGroup M] [Module U M] [AddCommGroup N] [Module U N] (P:RootPairing ι U M N) [Fintype ι]
abbrev gI:=positiveRoots P
abbrev gJ:=lengthCount P
abbrev gK:=admissible P
abbrev gL:=positiveIndices P
abbrev gM:=positiveCone P
abbrev gN:=orthogonalSplit P
abbrev gO:=connectedBasis P
abbrev gP:=layer P
end
namespace K
inductive DT where
 | A (n:ℕ) (hn:1<=n)
 | B (n:ℕ) (hn:2<=n)
 | C (n:ℕ) (hn:2<=n)
 | D (n:ℕ) (hn:4<=n)
 | G2
 | F4
 | E6
 | E7
 | E8
def DT.rank:DT->ℕ
 | .A n _=>n
 | .B n _=>n
 | .C n _=>n
 | .D n _=>n
 | .G2=>2
 | .F4=>4
 | .E6=>6
 | .E7=>7
 | .E8=>8
lemma DT.rank_pos (T:DT):0< T.rank:=by
 cases T with
 | A n hn=>exact hn
 | B n hn=>exact g2 (by decide:0< 2) hn
 | C n hn=>exact g2 (by decide:0< 2) hn
 | D n hn=>exact g2 (by decide:0< 4) hn
 | G2=>decide
 | F4=>decide
 | E6=>decide
 | E7=>decide
 | E8=>decide
def DT.cartan:(T:DT)→ Matrix (Fin T.rank) (Fin T.rank) ℤ
 | .A _ _=>fun i j=>
   if i=j then 2 else if i.val+1=j.val\/j.val+1=i.val then -1 else 0
 | .B n _=>fun i j=>
   if i=j then 2
   else if i.val+1=j.val then if j.val+1=n then -2 else -1
   else if j.val+1=i.val then -1
   else 0
 | .C n _=>fun i j=>
   if i=j then 2
   else if i.val+1=j.val then -1
   else if j.val+1=i.val then if i.val+1=n then -2 else -1
   else 0
 | .D n _=>fun i j=>
   if i=j then 2
   else if (i.val+1=j.val/\j.val+1< n)\/(j.val+1=i.val/\i.val+1< n) then -1
   else if (i.val+3=n/\j.val+1=n)\/(j.val+3=n/\i.val+1=n) then -1
   else 0
 | .G2=>fun i j=>
   if i=j then 2 else if i.val=1/\j.val=0 then -3 else -1
 | .F4=>fun i j=>
   if i=j then 2
   else if i.val=1/\j.val=2 then -2
   else if i.val+1=j.val\/j.val+1=i.val then -1
   else 0
 | .E6=>fun i j=>
   if i=j then 2
   else if (i.val+1=j.val/\j.val< 5)\/(j.val+1=i.val/\i.val< 5) then -1
   else if (i.val=2/\j.val=5)\/(j.val=2/\i.val=5) then -1
   else 0
 | .E7=>fun i j=>
   if i=j then 2
   else if (i.val+1=j.val/\j.val< 6)\/(j.val+1=i.val/\i.val< 6) then -1
   else if (i.val=2/\j.val=6)\/(j.val=2/\i.val=6) then -1
   else 0
 | .E8=>fun i j=>
   if i=j then 2
   else if (i.val+1=j.val/\j.val< 7)\/(j.val+1=i.val/\i.val< 7) then -1
   else if (i.val=2/\j.val=7)\/(j.val=2/\i.val=7) then -1
   else 0
structure gd {n:ℕ} (C:Matrix (Fin n) (Fin n) ℤ):Prop where
 npos:0< n
 diag:∀i,C i i=2
 off_mem:∀i j,i≠j->C i j=0\/C i j=-1\/C i j=-2\/C i j=-3
 symm_zero:∀i j,C i j=0↔C j i=0
 posDef:∃d:Fin n->U,(∀i,0< d i) /\
  (∀i j,(C i j:U)*d j=(C j i:U)*d i) /\
  (∀x:Fin n->U,x≠0->0< ∑ i:Fin n,∑ j:Fin n,x i*((C i j:U)*d j)*x j)
 conn:∀S T:O (Fin n),S∪T=univ->Disjoint S T ->
  (∀i∈S,∀j∈T,C i j=0)->S=∅\/T=∅
section Classification
variable {n:ℕ} {C:Matrix (Fin n) (Fin n) ℤ}
def wt (C:Matrix (Fin n) (Fin n) ℤ) (i j:Fin n):ℕ:=if i=j then 0 else (C i j*C j i).toNat
def gh (C:Matrix (Fin n) (Fin n) ℤ) (i j:Fin n):Prop:=i≠j/\C i j≠0
instance (C:Matrix (Fin n) (Fin n) ℤ):DecidableRel (gh C):=fun _ _=>inferInstanceAs (Decidable (_/\_))
lemma gj (hC:gd C) {i j:Fin n} (h:gh C i j):gh C j i:=⟨h.1.symm,fun h0=>h.2 ((hC.symm_zero i j).mpr h0)⟩
lemma gi (i:Fin n):¬gh C i i:=fun h=>h.1 rfl
lemma pE (i j:Fin n):wt C i j=wt C j i:=by by_cases h:i=j;{subst h;rfl};{simp[wt,h,Ne.symm h,mul_comm]}
lemma nA (hC:gd C) {i j:Fin n} (pG:i≠j):C i j<=0:=by rcases hC.off_mem i j pG with h | h | h | h<;>omega
lemma p9 (hC:gd C) {i j:Fin n} (pG:i≠j): ((wt C i j:ℕ):U)=(C i j:U)*(C j i:U):=by have h1:C i j<=0:=nA hC pG;have h2:C j i<=0:=nA hC (Ne.symm pG);have rX:0<=C i j*C j i:=mul_nonneg_of_nonpos_of_nonpos h1 h2;simp only[wt,pG,↓reduceIte];rw[<-dp,bh rX];push_cast;rfl
lemma pD (hC:gd C) {i j:Fin n}:0< wt C i j↔gh C i j:=by by_cases pG:i=j;{subst pG;simp[wt,gh]};{simp only[wt,pG,↓reduceIte];have h1:=nA hC pG;have h2:=nA hC (Ne.symm pG);constructor;{intro hp;refine⟨pG,fun h0=>?_⟩;rw[h0,zero_mul] at hp;exact g0 0 hp};{intro⟨_,hne⟩;have rM:C j i≠0:=fun h0=>hne ((hC.symm_zero i j).mpr h0);have hpos:0< C i j*C j i:=mul_pos_of_neg_of_neg (g1 h1 hne) (g1 h2 rM);omega}}
noncomputable def ox (hC:gd C):Matrix (Fin n) (Fin n) U:=
 let d:=hC.posDef.choose
 Matrix.of fun i j=>(C i j:U)*sqrt (d j/d i)
lemma oy (hC:gd C) (i:Fin n):ox hC i i=2:=by have hd:=hC.posDef.choose_spec.1 i;simp[ox,hC.diag i,div_self hd.ne']
lemma oz (hC:gd C) {i j:Fin n} (pG:i≠j): ox hC i j=- sqrt ((wt C i j:ℕ):U):=by have zY:0< hC.posDef.choose i:=hC.posDef.choose_spec.1 i;have sI:0< hC.posDef.choose j:=hC.posDef.choose_spec.1 j;have rn:=hC.posDef.choose_spec.2.1 i j;have pH:(C i j:U)<=0:=(by exact_mod_cast nA hC pG);have Jv:(C i j:U)^2*(hC.posDef.choose j/hC.posDef.choose i)=((wt C i j:ℕ):U):=(by rw[p9 hC pG];field_simp[zY.ne'];have:(C i j:U)^2*hC.posDef.choose j=(C i j:U)*((C i j:U)*hC.posDef.choose j):=(by ring);rw[this,rn];ring);dsimp[ox];have rX:0<=-(C i j:U):=(by linarith);have ry:(-(C i j:U))*sqrt (hC.posDef.choose j/hC.posDef.choose i)=sqrt ((wt C i j:ℕ):U):=(by rw[<-Real.sqrt_sq rX,<-Real.sqrt_mul (sq_nonneg _)];congr 1;rw[neg_sq];exact Jv);linarith
lemma p2 (hC:gd C) {i j:Fin n} (pG:i≠j): ox hC i j<=0:=by rw[oz hC pG];linarith [dq ((wt C i j:ℕ):U)]
lemma p3 (hC:gd C) (x:Fin n->U) (hx:x≠0): 0< ∑ i:Fin n,∑ j:Fin n,x i*ox hC i j*x j:=by let d:=hC.posDef.choose;have hd:∀i,0< d i:=hC.posDef.choose_spec.1;let y:Fin n->U:=fun i=>x i/sqrt (d i);have hy:y≠0:=(by intro h0;apply hx;funext i;have hi:y i=0:=fi h0 i;have zZ:sqrt (d i)≠0:=(b8 (hd i)).ne';exact (div_eq_zero_iff.mp hi).resolve_right zZ);have hpos:=hC.posDef.choose_spec.2.2 y hy;have E0:∀i j:Fin n,x i*ox hC i j*x j=y i*((C i j:U)*d j)*y j:=(by intro i j;have zY:0< d i:=hd i;have sI:0< d j:=hd j;have zZ:0< sqrt (d i):=b8 zY;have Jw:0< sqrt (d j):=b8 sI;have Jx:sqrt (d j)^2=d j:=dS sI.le;change x i*((C i j:U)*sqrt (d j/d i))*x j=(x i/sqrt (d i))*((C i j:U)*d j)*(x j/sqrt (d j));rw[Real.sqrt_div sI.le];field_simp[zZ.ne',Jw.ne'];rw[Jx];ring);simp_rw[E0];exact hpos
lemma na (hC:gd C) (x:Fin n->U) (hx0:∀i,0<=x i) (hx:x≠0) (E:O (Fin n × Fin n)) (hE:∀p∈E,p.1≠p.2): 0< (∑ i:Fin n,2*(x i)^2)+∑ p∈E,x p.1*ox hC p.1 p.2*x p.2:=by have hpos:=p3 hC x hx;have rN:∑ i:Fin n,∑ j:Fin n,x i*ox hC i j*x j=(∑ i:Fin n,2*(x i)^2)+∑ p∈(univ:O (Fin n × Fin n)).filter (fun p=>p.1≠p.2),x p.1*ox hC p.1 p.2*x p.2:=(by rw[<-Fintype.sum_prod_type'];rw[<-ew (s:=(univ:O (Fin n × Fin n))) (p:=fun p=>p.1=p.2)];congr 1;{rw[Finset.sum_filter,Fintype.sum_prod_type];apply bJ rfl;intro i _;simp[oy hC i];ring});rw[rN] at hpos;have pK:E⊆(univ:O (Fin n × Fin n)).filter (fun p=>p.1≠p.2):=(by intro p hp;simp[hE p hp]);have pH:∑ p∈(univ:O (Fin n × Fin n)).filter (fun p=>p.1≠p.2),x p.1*ox hC p.1 p.2*x p.2<=∑ p∈E,x p.1*ox hC p.1 p.2*x p.2:=(by rw[<-Finset.sum_sdiff pK];have Yz:∑ p∈((univ:O (Fin n × Fin n)).filter (fun p=>p.1≠p.2))\E,x p.1*ox hC p.1 p.2*x p.2<=0:=(by apply dT;intro p hp;have hne:p.1≠p.2:=(a0 (aR hp).1).2;have h1:x p.1*ox hC p.1 p.2<=0:= g8 (hx0 p.1) (p2 hC hne);exact g9 h1 (hx0 p.2));linarith);linarith
lemma nb (hC:gd C) (x:Fin n->U) (hx0:∀i,0<=x i) (hx:x≠0) (pp:O (Fin n × Fin n)) (rz:∀p∈pp,p.1≠p.2) (tA:∀p∈pp,(p.2,p.1)∉pp): 0< (∑ i:Fin n,2*(x i)^2)-∑ p∈pp,2*x p.1*x p.2*sqrt ((wt C p.1 p.2:ℕ):U):=by
 let rev:=pp.image Prod.swap;have qU:Disjoint pp rev:=(by rw[bd];intro p hp uc;rcases a4 uc with⟨q,hq,za⟩;have:(q.2,q.1)=p:=za;subst this;exact tA q hq hp);have hE:∀p∈pp∪rev,p.1≠p.2:=(by intro p hp;rcases aC hp with hp | hp;{exact rz p hp};{rcases a4 hp with⟨q,hq,rfl⟩;exact (rz q hq).symm});have hq:=na hC x hx0 hx (pp∪rev) hE;rw[c9 qU] at hq;have Jy:∑ p∈rev,x p.1*ox hC p.1 p.2*x p.2=∑ p∈pp,x p.1*ox hC p.1 p.2*x p.2:=(by rw[cg (fun a _ b _ h=>by cases a;cases b;cases h;rfl)];apply bJ rfl;intro p hp;have hne:=rz p hp;change x p.2*ox hC p.2 p.1*x p.1=x p.1*ox hC p.1 p.2*x p.2;rw[oz hC hne,oz hC hne.symm,pE];ring);rw[Jy] at hq;have E0:∑ p∈pp,x p.1*ox hC p.1 p.2*x p.2+∑ p∈pp,x p.1*ox hC p.1 p.2*x p.2=-(∑ p∈pp,2*x p.1*x p.2*sqrt ((wt C p.1 p.2:ℕ):U)):=(by rw[<-bi,<-dr];apply bJ rfl;intro p hp;rw[oz hC (rz p hp)];ring);linarith
lemma lO (hC:gd C) {m:ℕ} (v:Fin m->Fin n) (hv:Injective v) (w:Fin m->U) (sJ:∀i,0<=w i) (zb:∃i,0< w i) (E:O (Fin m × Fin m)) (va:∀p∈E,p.1< p.2) (sK:Fin m × Fin m->ℕ) (sj:∀p∈E,sK p<=wt C (v p.1) (v p.2)) (pg:(∑ i:Fin m,2*(w i)^2)<=∑ p∈E,2*w p.1*w p.2*sqrt ((sK p:ℕ):U)):False:=by
 classical
 let x:Fin n->U:=fun u=> if h:∃i:Fin m,v i=u then w h.choose else 0
 have yI:∀i:Fin m,x (v i)=w i:=by
  intro i;have hex:∃j:Fin m,v j=v i:=⟨i,rfl⟩;simp only[x,hex,↓reduceDIte]
  have:=hv hex.choose_spec
  rw[this]
 have hx0:∀u,0<=x u:=(by intro u;dsimp[x];split_ifs with h;{exact sJ h.choose};{rfl})
 have hx:x≠0:=by
  intro h0;rcases zb with⟨i,hi⟩
  have:=fi h0 (v i)
  simp only[Pi.zero_apply,yI i] at this;linarith
 let pp:O (Fin n × Fin n):=E.image (fun p=>(v p.1,v p.2));have zc:Injective (fun p:Fin m × Fin m=>(v p.1,v p.2)):=(by intro a b h;exact ba (hv (fh fst h)) (hv (fh snd h)));have rz:∀q∈pp,q.1≠q.2:=(by intro q hq;rcases a4 hq with⟨p,hp,rfl⟩;exact fun pF=>(va p hp).ne (hv pF));have tA:∀q∈pp,(q.2,q.1)∉pp:=(by intro q hq zd;rcases a4 hq with⟨p,hp,rfl⟩;rcases a4 zd with⟨r,hr,E1⟩;have h1:r.1=p.2:=hv (fh fst E1);have h2:r.2=p.1:=hv (fh snd E1);have ud:=va p hp;have vb:=va r hr;rw[h1,h2] at vb;exact lt_asymm ud vb);have hq:=nb hC x hx0 hx pp rz tA;have sk:∑ u:Fin n,2*(x u)^2=∑ i:Fin m,2*(w i)^2:=(by have ue:∀u:Fin n,u∉univ.image v->2*(x u)^2=0:=(by intro u hu;have Jz:¬∃i:Fin m,v i=u:=(by rintro⟨i,rfl⟩;exact hu (bc v (bH i)));simp[x,Jz]);rw[<-cG (bO (univ.image v)) (fun u _ hu=>ue u hu)];rw[cg (fun a _ b _ h=>hv h)];apply bJ rfl;intro i _;rw[yI i]);have ze:∑ p∈E,2*w p.1*w p.2*sqrt ((sK p:ℕ):U)<=∑ q∈pp,2*x q.1*x q.2*sqrt ((wt C q.1 q.2:ℕ):U):=(by rw[cg (fun a _ b _ h=>zc h)];apply dU;intro p hp;rw[yI p.1,yI p.2];have h1:0<=2*w p.1*w p.2:=(by nlinarith [sJ p.1,sJ p.2]);have h2:sqrt ((sK p:ℕ):U)<=sqrt ((wt C (v p.1) (v p.2):ℕ):U):= eN (by exact_mod_cast sj p hp);exact mul_le_mul_of_nonneg_left h2 h1);linarith
lemma om (hC:gd C) (i:Fin n): ∑ j∈univ.erase i,wt C i j<=3:=by let x:Fin n->U:=fun j=>if j=i then 2 else sqrt ((wt C i j:ℕ):U);have hx0:∀j,0<=x j:=(by intro j;dsimp[x];split_ifs;{norm_num};{exact dq _});have hx:x≠0:=(by intro h0;have:=fi h0 i;simp[x] at this);let pp:O (Fin n × Fin n):=(univ.erase i).image (fun j=>(i,j));have rz:∀p∈pp,p.1≠p.2:=(by intro p hp;rcases a4 hp with⟨j,hj,rfl⟩;exact (aA hj).1.symm);have tA:∀p∈pp,(p.2,p.1)∉pp:=(by intro p hp uc;rcases a4 hp with⟨j,hj,rfl⟩;rcases a4 uc with⟨k,_,sl⟩;have:i=j:=fh fst sl;exact (aA hj).1 this.symm);have hq:=nb hC x hx0 hx pp rz tA;have sk:∑ j:Fin n,2*(x j)^2=8+2*∑ j∈univ.erase i,((wt C i j:ℕ):U):=(by rw[<-ds _ _ (bH i)];have h1:2*(x i)^2=8:=(by simp[x];norm_num);rw[h1,bz];congr 1;apply bJ rfl;intro j hj;have rY:j≠i:=(aA hj).1;simp[x,rY,dS (ch _)]);have ze:∑ p∈pp,2*x p.1*x p.2*sqrt ((wt C p.1 p.2:ℕ):U)=4*∑ j∈univ.erase i,((wt C i j:ℕ):U):=(by rw[cg (fun a _ b _ h=>fh snd h),bz];apply bJ rfl;intro j hj;have rY:j≠i:=(aA hj).1;simp only[x,↓reduceIte,rY];have ry:sqrt ((wt C i j:ℕ):U)*sqrt ((wt C i j:ℕ):U)=((wt C i j:ℕ):U):=dt (ch _);nlinarith [ry]);rw[sk,ze] at hq;have hlt:(∑ j∈univ.erase i,((wt C i j:ℕ):U))< 4:=(by linarith);have Z0:∑ j∈univ.erase i,wt C i j< 4:=(by exact_mod_cast (by simpa[du] using hlt:((∑ j∈univ.erase i,wt C i j:ℕ):U)< (4:ℕ)));omega
lemma pA (hC:gd C) (i j:Fin n):wt C i j<=3:=by
 by_cases pG:i=j;{subst pG;simp[wt]}
 ·
  calc wt C i j<=∑ k∈univ.erase i,wt C i k:=
     eO (fun _ _=>bb _) (aB ⟨Ne.symm pG,bH _⟩)
   _<=3:=om hC i
def mu (C:Matrix (Fin n) (Fin n) ℤ) (i:Fin n):O (Fin n):=univ.filter (gh C i)
lemma mU {i j:Fin n}:j∈mu C i↔gh C i j:=by simp[mu]
lemma ib (hC:gd C) (i:Fin n): (mu C i).card<=∑ j∈univ.erase i,wt C i j:=by
 calc (mu C i).card=∑ j∈mu C i,1:=by simp
  _<=∑ j∈mu C i,wt C i j:=dU fun j hj=> (pD hC).mpr (mU.mp hj)
  _<=∑ j∈univ.erase i,wt C i j:=(by apply ex;{intro j hj;exact aB ⟨(mU.mp hj).1.symm,bH _⟩};{intros;exact bb _})
lemma ic (hC:gd C) (i:Fin n):(mu C i).card<=3:=(ib hC i).trans (om hC i)
lemma n5 (hC:gd C) {i j k:Fin n} (hw:wt C i j=3) (hk:gh C i k):k=j:=by by_contra hkj;have pG:i≠j:=(by intro h;subst h;simp[wt] at hw);have h1:j∈univ.erase i:=aB ⟨pG.symm,bH _⟩;have h2:k∈(univ.erase i).erase j:= aB ⟨hkj,aB ⟨hk.1.symm,bH _⟩⟩;have pg:=om hC i;rw[<-ds _ _ h1] at pg;have K0:1<=wt C i k:=(pD hC).mpr hk;have pH:wt C i k<=∑ x∈(univ.erase i).erase j,wt C i x:= eO (fun _ _=>bb _) h2;omega
lemma ie (hC:gd C) {i j:Fin n} (hw:wt C i j=2): (mu C i).card<=2/\∀k,gh C i k->k≠j->wt C i k=1:=by
 have pG:i≠j:=(by intro h;subst h;simp[wt] at hw);have pg:=om hC i;have h1:j∈univ.erase i:=aB ⟨pG.symm,bH _⟩;rw[<-ds _ _ h1,hw] at pg;have K1:∑ x∈(univ.erase i).erase j,wt C i x<=1:=(by omega);have h2:∀k,gh C i k->k≠j->wt C i k=1:=(by intro k hk hkj;have K0:1<=wt C i k:=(pD hC).mpr hk;have K2:k∈(univ.erase i).erase j:= aB ⟨hkj,aB ⟨hk.1.symm,bH _⟩⟩;have pH:wt C i k<=∑ x∈(univ.erase i).erase j,wt C i x:= eO (fun _ _=>bb _) K2;omega);refine⟨?_,h2⟩
 have hcard:((mu C i).erase j).card<=1:=by
  calc ((mu C i).erase j).card=∑ k∈(mu C i).erase j,1:=by simp
   _<=∑ k∈(mu C i).erase j,wt C i k:=dU fun k hk=> (pD hC).mpr (mU.mp (bW hk))
   _<=∑ k∈(univ.erase i).erase j,wt C i k:=(by apply ex;{intro k hk;rcases aA hk with⟨hkj,hkn⟩;exact aB ⟨hkj,aB ⟨(mU.mp hkn).1.symm,bH _⟩⟩};{intros;exact bb _})
   _<=1:=K1
 have K3:j∈mu C i:=mU.mpr ((pD hC).mp (by omega))
 have:=Finset.card_erase_add_one K3
 omega
lemma n4 (hC:gd C) {k:ℕ} (hk:3<=k) (v:Fin k->Fin n) (pl:Injective v) (pm:∀t:Fin k,gh C (v t) (v ⟨(t.val+1)%k,dv _ (by omega)⟩)):False:=by
 let x:Fin n->U:=fun u=>if u∈univ.image v then 1 else 0;have hx0:∀u,0<=x u:=(by intro u;dsimp[x];split_ifs<;>norm_num);have hx:x≠0:=(by intro h0;have h:=fi h0 (v ⟨0,by omega⟩);simp[x] at h);let r3:Fin k->Fin k:=fun t=>⟨(t.val+1)%k,dv _ (by omega)⟩;let pp:O (Fin n × Fin n):=univ.image (fun t:Fin k=>(v t,v (r3 t)));have rz:∀p∈pp,p.1≠p.2:=(by intro p hp;rcases a4 hp with⟨t,_,rfl⟩;exact (pm t).1);have tA:∀p∈pp,(p.2,p.1)∉pp:=(by intro p hp uc;rcases a4 hp with⟨t,_,rfl⟩;rcases a4 uc with⟨s,_,hs⟩;have h1:s=r3 t:=pl (fh fst hs);have h2:r3 s=t:=pl (fh snd hs);rw[h1] at h2;have s2:((t.val+1)%k+1)%k=t.val:=fh Fin.val h2;have ht:=t.isLt;by_cases hlt:t.val+2< k;{have zf:(t.val+1)%k=t.val+1:=bu (by omega);rw[zf,bu hlt] at s2;omega};{by_cases heq1:t.val+2=k;{have zf:(t.val+1)%k=t.val+1:=bu (by omega);rw[zf,heq1,cq] at s2;omega};{have K4:t.val+1=k:=(by omega);rw[K4,cq,zero_add,bu (by omega)] at s2;omega}});have hq:=nb hC x hx0 hx pp rz tA;have sk:∑ u:Fin n,2*(x u)^2=2*(k:U):=(by have h1:∀u,2*(x u)^2=if u∈univ.image v then (2:U) else 0:=(by intro u;dsimp[x];split_ifs<;>norm_num);simp_rw[h1,Finset.sum_ite_mem,Finset.univ_inter,eP,g4];rw[bg _ pl,bj,bk];ring)
 have Z1:2*(k:U)<=∑ p∈pp,2*x p.1*x p.2*sqrt ((wt C p.1 p.2:ℕ):U):=by
  have zc:Injective (fun t:Fin k=>(v t,v (r3 t))):=fun a b h=> pl (fh fst h);rw[cg (fun a _ b _ h=>zc h)]
  calc 2*(k:U)=∑ _t:Fin k,(2:U):=by simp;ring
   _<=∑ t:Fin k,2*x (v t)*x (v (r3 t))*sqrt ((wt C (v t) (v (r3 t)):ℕ):U):=(by apply dU;intro t _;have hx1:x (v t)=1:=(by simp[x]);have hx2:x (v (r3 t))=1:=(by simp[x]);have hw:(1:U)<=((wt C (v t) (v (r3 t)):ℕ):U):=(by exact_mod_cast (pD hC).mpr (pm t));have ry:1<=sqrt ((wt C (v t) (v (r3 t)):ℕ):U):=(by rw[<-eQ];exact eN hw);rw[hx1,hx2];linarith)
 linarith
def ge (C:Matrix (Fin n) (Fin n) ℤ):List (Fin n)->Prop
 | []=>True
 | [_]=>True
 | a::b::t=>gh C a b/\ge C (b::t)
lemma mA {zg E2:List (Fin n)} {u v:Fin n} (h1:ge C (zg++[u])) (h2:ge C (v::E2)) (huv:gh C u v): ge C (zg++u::v::E2):=by
 induction zg with
 | nil=>exact⟨huv,h2⟩
 | cons a t ih=>
  cases t with
  | nil=>exact⟨h1.1,huv,h2⟩
  | cons b r=>exact⟨h1.1,ih h1.2⟩
lemma mB {L:List (Fin n)} {u v:Fin n} (h1:ge C L) (hlast:L.getLast?=some u) (huv:gh C u v): ge C (L++[v]):=by
 induction L with
 | nil=>simp at hlast
 | cons a t ih=>
  cases t with
  | nil=>
   simp at hlast;subst hlast;exact⟨huv,trivial⟩
  | cons b r=>
   have zh:(b::r).getLast?=some u:=(by simpa using hlast);exact⟨h1.1,ih h1.2 zh⟩
lemma mD {L:List (Fin n)} (hW:ge C L) (i:ℕ) (hi:i+1< L.length): gh C L[i] L[i+1]:=by
 induction L generalizing i with
 | nil=>simp at hi
 | cons a t ih=>
  cases t with
  | nil=>simp at hi
  | cons b r=>
   cases i with
   | zero=>exact hW.1
   | succ k=>exact ih hW.2 k (by simpa using hi)
lemma mE {L:List (Fin n)} (h:∀(i:ℕ) (hi:i+1< L.length),gh C L[i] L[i+1]):ge C L:=by
 induction L with
 | nil=>trivial
 | cons a t ih=>
  cases t with
  | nil=>trivial
  | cons b r=>
   refine⟨h 0 (by simp),ih (fun i hi=>h (i+1) (by simpa using hi))⟩
lemma mG {L:List (Fin n)} (hW:ge C L) (k:ℕ):ge C (L.take k):=by
 apply mE;intro i hi
 have hk:i+1< L.length:=by
  have:=List.length_take_le' k L;omega
 have h1:(L.take k)[i]=L[i]:=dA;have h2:(L.take k)[i+1]=L[i+1]:=dA;rw[h1,h2];exact mD hW i hk
lemma mC {L:List (Fin n)} (hW:ge C L) (k:ℕ):ge C (L.drop k):=by apply mE;intro i hi;have hk:k+i+1< L.length:=(by rw[dV] at hi;omega);have h1:(L.drop k)[i]=L[k+i]:=dW;have h2:(L.drop k)[i+1]=L[k+i+1]:=(by simp[Nat.add_assoc,dW]);rw[h1,h2];exact mD hW (k+i) hk
lemma mF (hC:gd C) {L:List (Fin n)} (hW:ge C L): ge C L.reverse:=by apply mE;intro i hi;have ph:L.reverse.length=L.length:=List.length_reverse;have uf:i+1< L.length:=(by omega);rw[cr,cr];have pj:L.length-1-(i+1)+1=L.length-1-i:=(by omega);have pm:=mD hW (L.length-1-(i+1)) (by omega);have K5:gh C L[L.length-1-(i+1)] L[L.length-1-i]:=(by simpa[pj] using pm);exact gj hC K5
lemma ke (hC:gd C) (u v:Fin n): ∃L:List (Fin n),L.head?=some u/\L.getLast?=some v/\L.Nodup/\ge C L:=by
 classical
 have zi:∀w:Fin n,∃L:List (Fin n),L.head?=some u/\L.getLast?=some w/\ge C L:=by
  let S:O (Fin n):=univ.filter fun w=> ∃L:List (Fin n),L.head?=some u/\L.getLast?=some w/\ge C L;let T:O (Fin n):=univ\S;have qu:S∪T=univ:=eR (bO S);have qU:Disjoint S T:=dw
  have hno:∀i∈S,∀j∈T,C i j=0:=by
   intro i hi j hj;by_contra hne;have pG:i≠j:=fun pF=>(by subst pF;exact (aR hj).2 hi);rcases (a0 hi).2 with⟨L,qW,hlast,hW⟩
   have qx:j∈S:=by
    rw[bG];refine⟨bH j,L++[j],?_,?_,mB hW hlast ⟨pG,hne⟩⟩
    ·
     cases L with
     | nil=>simp at qW
     | cons a t=>simpa using qW
    {simp}
   exact (aR hj).2 qx
  rcases hC.conn S T qu qU hno with hS | hT;{exfalso;have hu:u∈S:=a3 ⟨bH u,[u],rfl,rfl,trivial⟩;rw[hS] at hu;simp at hu};{intro w;have hw:w∈S:=(by by_contra hnot;have:w∈T:=aS ⟨bH w,hnot⟩;rw[hT] at this;simp at this);exact (a0 hw).2}
 have zj:∃k:ℕ,∃L:List (Fin n),L.length=k/\L.head?=some u/\L.getLast?=some v/\ge C L:=(by rcases zi v with⟨L,h1,h2,h3⟩;exact⟨L.length,L,rfl,h1,h2,h3⟩);let k:=Nat.find zj;rcases cH zj with⟨L,ph,qW,hlast,hW⟩;refine⟨L,qW,hlast,?_,hW⟩;rw[List.nodup_iff_injective_getElem];intro⟨i,hi⟩ ⟨j,hj⟩ pF;dsimp only at pF;apply bI;by_contra hne;have qk:i≠j:=hne;wlog hlt:i< j generalizing i j;{exact this j hj i hi pF.symm qk.symm qk.symm (by omega)};let L':=L.take i++L.drop j;have K6:L'.length< L.length:=(by simp[L',dX,dV];omega)
 have K7:L'.head?=some u:=by
  cases i with
  | zero=>
   simp only[L',List.take_zero,List.nil_append];have h0:L[0]'(by omega)=L[j]:=pF
   cases hL:L with
   | nil=>simp[hL] at hi
   | cons a t=>
    simp[hL] at qW;have K8:a=u:=qW;have s3:j< (a::t).length:=(by simpa[hL] using hj);rw[ey,bv s3];simpa[hL,K8] using h0.symm
  | succ i'=>
   cases hL:L with
   | nil=>simp[hL] at hi
   | cons a t=>
    simp[hL] at qW;simp[L',hL,qW]
 have zh:L'.getLast?=some v:=by
  have E3:L.drop j≠[]:=by
   intro h0
   have:=fh List.length h0
   simp[dV] at this;omega
  rw[eT _ E3];rw[<-ez j L] at hlast;rw[eT _ E3] at hlast;exact hlast
 have K9:ge C L':=(by apply mE;intro t ht;have Z2:L'.length=i+(L.length-j):=(by simp[L',dX,dV];omega);have zk:(L.take i).length=i:=(by simp;omega);by_cases ht1:t+1< i;{have h1:L'[t]=L[t]:=(by rw[dY (by omega),dA]);have h2:L'[t+1]=L[t+1]:=(by rw[dY (by omega),dA]);rw[h1,h2];exact mD hW t (by omega)};{by_cases ht2:t+1=i;{have h1:L'[t]=L[t]:=(by rw[dY (by omega),dA]);have h2:L'[t+1]=L[j]:=(by rw[cs (by omega)];simp only[dW,zk,ht2,ci,fp]);rw[h1,h2,<-pF];have pN:=mD hW t (by omega);have pj:L[t+1]'(by omega)=L[i]:=(by congr 1);rwa[pj] at pN};{have hge:i<=t:=(by omega);have h1:L'[t]=L[j+(t-i)]:=(by rw[cs (by omega)];simp only[dW,zk]);have h2:L'[t+1]=L[j+(t-i)+1]:=(by rw[cs (by omega)];simp only[dW,zk];congr 1;omega);rw[h1,h2];exact mD hW (j+(t-i)) (by omega)}});have tB:=cj zj (m:=L'.length) (by omega);exact tB ⟨L',rfl,K7,zh,K9⟩
lemma n7 {α:Type*} {L:List α} (h:L.Nodup) {i j:ℕ} (hi:i< L.length) (hj:j< L.length) (pF:L[i]=L[j]):i=j:=by have Ka:(⟨i,hi⟩:Fin L.length)=⟨j,hj⟩:= (ao h) pF;exact fh Fin.val Ka
lemma nE (hC:gd C) {L:List (Fin n)} (pa:L.Nodup) (hW:ge C L) {i j:ℕ} (hi:i< L.length) (hj:j< L.length) (pG:i+1< j) (pm:gh C L[i] L[j]):False:=by let m:=j-i+1;have hm:3<=m:=(by omega);let v:Fin m->Fin n:=fun t=>L[i+t.val]'(by omega);have pl:Injective v:=(by intro a b hab;have h:=(ao pa) (a₁:=⟨i+a.val,by omega⟩) (a₂:=⟨i+b.val,by omega⟩) hab;have sL:i+a.val=i+b.val:=fh Fin.val h;exact bI (by omega));apply n4 hC hm v pl;intro t;by_cases hlast:t.val+1< m;{have s2:(t.val+1)%m=t.val+1:=bu hlast;change gh C L[i+t.val] L[i+(t.val+1)%m];simp only[s2];simpa[Nat.add_assoc] using mD hW (i+t.val) (by omega)};{have ht:t.val+1=m:=(by omega);have s2:(t.val+1)%m=0:=(by rw[ht,cq]);change gh C L[i+t.val] L[i+(t.val+1)%m];simp only[s2,fp];have pj:i+t.val=j:=(by omega);simpa[pj] using gj hC pm}
lemma ms (hC:gd C) {L:List (Fin n)} (pa:L.Nodup) (hW:ge C L) (ph:2<=L.length) {p:Fin n} (pm:gh C (L[0]'(by omega)) p) (sM:p≠L[1]'(by omega)):p∉L:=by intro hp;rcases aV hp with⟨pP,pj,ug⟩;rcases eU pP 1 with h0 | h1 | hgt;{have uh:pP=0:=(by omega);subst uh;rw[ug] at pm;exact gi p pm};{subst h1;exact sM ug.symm};{exact nE hC pa hW (by omega) pj (by omega) (ug.symm▸pm)}
lemma mt (hC:gd C) {L:List (Fin n)} (pa:L.Nodup) (hW:ge C L) (ph:2<=L.length) {p:Fin n} (pm:gh C (L[L.length-1]'(by omega)) p) (rM:p≠L[L.length-2]'(by omega)):p∉L:=by intro hp;rcases aV hp with⟨pP,pj,ug⟩;by_cases hlast:pP=L.length-1;{subst hlast;rw[ug] at pm;exact gi p pm};{by_cases hprev:pP=L.length-2;{subst hprev;exact rM ug.symm};{exact nE hC pa hW pj (by omega) (by omega) (gj hC (ug.symm▸pm))}}
lemma n8 (hC:gd C) {L:List (Fin n)} (pa:L.Nodup) (hW:ge C L) (ph:2<=L.length) {p:Fin n} (hnot:p∉L) (h1:gh C (L[0]'(by omega)) p) (h2:gh C (L[L.length-1]'(by omega)) p):False:=by let m:=L.length+1;have hm:3<=m:=(by omega);let qD:Fin m->Fin n:=fun t=>if ht:t.val< L.length then L[t.val] else p;have pl:Injective qD:=(by intro a b hab;dsimp only[qD] at hab;split_ifs at hab with ha hb hb;{exact bI (n7 pa ha hb hab)};{exact ft (hab▸bK ha) hnot};{exact ft (hab.symm▸bK hb) hnot};{exact bI (by omega)});apply n4 hC hm qD pl;intro t;dsimp only[qD];have ht:=t.isLt;by_cases ha:t.val+1< L.length;{have s2:(t.val+1)%m=t.val+1:=bu (by omega);simp only[show t.val< L.length by omega,s2,ha,↓reduceDIte];exact mD hW t.val ha};{by_cases hb:t.val+1=L.length;{have s2:(t.val+1)%m=L.length:=(by rw[hb];exact bu (by omega));simp only[show t.val< L.length by omega,s2,g0,↓reduceDIte];have pj:L[t.val]'(by omega)=L[L.length-1]'(by omega):=(by congr 1;omega);rw[pj];exact h2};{have Z3:t.val=L.length:=(by omega);have s2:(t.val+1)%m=0:=(by have:t.val+1=m:=(by omega);rw[this,cq]);have tc:(if h:t.val< L.length then L[t.val] else p)=p:=gD (by omega);have wX:(if h:(t.val+1)%m< L.length then L[(t.val+1)%m] else p)=L[0]'(by omega):=(by rw[gC (by omega)];congr 1);rw[tc,wX];exact gj hC h1}}
lemma lN (hC:gd C) {L:List (Fin n)} (pa:L.Nodup) (hW:ge C L) (ph:2<=L.length) (A B:O (Fin n)) (yJ:∀a∈A,a∉L) (yK:∀b∈B,b∉L) (vc:Disjoint A B) (ui:2<=∑ a∈A,wt C (L[0]'(by omega)) a) (Kb:2<=∑ b∈B,wt C (L[L.length-1]'(by omega)) b):False:=by
 let v0:Fin n:=L[0]'(by omega);let v1:Fin n:=L[L.length-1]'(by omega);let S:O (Fin n):=L.toFinset;have Kc:S.card=L.length:=ct pa;have Kd:Disjoint S A:=ai fun a ha hS=>yJ a ha (aJ hS);have Ke:Disjoint S B:=ai fun b hb hS=>yK b hb (aJ hS)
 let x:Fin n->U:=fun u=> if u∈S then 2
  else if u∈A then sqrt ((wt C v0 u:ℕ):U)
  else if u∈B then sqrt ((wt C v1 u:ℕ):U)
  else 0
 have hx0:∀u,0<=x u:=(by intro u;dsimp[x];split_ifs;{norm_num};{exact dq _};{exact dq _};{rfl})
 have hx:x≠0:=by
  intro h0;have vd:v0∈S:=aK (bK (by omega))
  have:=fi h0 v0
  simp[x,vd] at this
 let td:Fin (L.length-1)->Fin n × Fin n:=fun t=>(L[t.val]'(by omega),L[t.val+1]'(by omega));let wY:O (Fin n × Fin n):=univ.image td;let wZ:O (Fin n × Fin n):=A.image (fun a=>(v0,a));let wa:O (Fin n × Fin n):=B.image (fun b=>(v1,b));let pp:O (Fin n × Fin n):=wY∪wZ∪wa;have ve:∀p∈wY,p.1∈S/\p.2∈S:=(by intro p hp;rcases a4 hp with⟨t,_,rfl⟩;exact⟨aK (bK _),aK (bK _)⟩);have uj:∀p∈wZ,p.1=v0/\p.2∈A/\p.2∉S:=(by intro p hp;rcases a4 hp with⟨a,ha,rfl⟩;exact⟨rfl,ha,fun hS=>yJ a ha (aJ hS)⟩);have uk:∀p∈wa,p.1=v1/\p.2∈B/\p.2∉S:=(by intro p hp;rcases a4 hp with⟨b,hb,rfl⟩;exact⟨rfl,hb,fun hS=>yK b hb (aJ hS)⟩);have rz:∀p∈pp,p.1≠p.2:=(by intro p hp;rcases aC hp with zl | hB;{rcases aC zl with hL | hA;{rcases a4 hL with⟨t,_,rfl⟩;exact (mD hW t.val (by omega)).1};{rcases uj p hA with⟨h1,_,h2⟩;intro pF;rw[<-pF,h1] at h2;exact h2 (aK (bK (by omega)))}};{rcases uk p hB with⟨h1,_,h2⟩;intro pF;rw[<-pF,h1] at h2;exact h2 (aK (bK (by omega)))})
 have tA:∀p∈pp,(p.2,p.1)∉pp:=(by intro p hp tC;have vd:v0∈S:=aK (bK (by omega));have yL:v1∈S:=aK (bK (by omega));rcases aC hp with zl | hB;{rcases aC zl with hL | hA;{rcases aC tC with wb | te;{rcases aC wb with wc | ro;{rcases a4 hL with⟨t,_,rfl⟩;rcases a4 wc with⟨s,_,hs⟩;have h1:=n7 pa (by omega) (by omega) (fh fst hs);have h2:=n7 pa (by omega) (by omega) (fh snd hs);omega};{exact (uj _ ro).2.2 (ve p hL).1}};{exact (uk _ te).2.2 (ve p hL).1}};{have hp2:=(uj p hA).2.2;rcases aC tC with wb | te;{rcases aC wb with wc | ro;{exact hp2 (ve _ wc).1};{exact hp2 (by have h:=(uj (p.2,p.1) ro).1;dsimp at h;rw[h];exact vd)}};{exact hp2 (by have h:=(uk (p.2,p.1) te).1;dsimp at h;rw[h];exact yL)}}};{have hp2:=(uk p hB).2.2;rcases aC tC with wb | te;{rcases aC wb with wc | ro;{exact hp2 (ve _ wc).1};{exact hp2 (by have h:=(uj (p.2,p.1) ro).1;dsimp at h;rw[h];exact vd)}};{exact hp2 (by have h:=(uk (p.2,p.1) te).1;dsimp at h;rw[h];exact yL)}});have hq:=nb hC x hx0 hx pp rz tA;have sk:∑ u:Fin n,2*(x u)^2=8*(L.length:U)+2*(∑ a∈A,((wt C v0 a:ℕ):U))+2*(∑ b∈B,((wt C v1 b:ℕ):U)):=(by have ue:∀u:Fin n,u∉S∪A∪B->2*(x u)^2=0:=(by intro u hu;simp only[bS,gE] at hu;simp[x,hu.1.1,hu.1.2,hu.2]);rw[<-cG (bO (S∪A∪B)) (fun u _ hu=>ue u hu)];rw[c9 (ay ⟨Ke,vc⟩),c9 Kd];have h1:∑ u∈S,2*(x u)^2=8*(L.length:U):=(by have:∀u∈S,2*(x u)^2=(8:U):=fun u hu=>(by simp[x,hu];norm_num);rw[bJ rfl this,eP,Kc,g4];ring);have h2:∑ a∈A,2*(x a)^2=2*∑ a∈A,((wt C v0 a:ℕ):U):=(by rw[bz];apply bJ rfl;intro a ha;have qI:a∉S:=fun h=>yJ a ha (aJ h);simp[x,qI,ha,dS (ch _)]);have h3:∑ b∈B,2*(x b)^2=2*∑ b∈B,((wt C v1 b:ℕ):U):=(by rw[bz];apply bJ rfl;intro b hb;have zm:b∉S:=fun h=>yK b hb (aJ h);have wd:b∉A:=ah vc hb;simp[x,zm,wd,hb,dS (ch _)]);rw[h1,h2,h3]);have Kf:Disjoint wY wZ:=aE fun p hL hA=>(uj p hA).2.2 (ve p hL).2;have Kg:Disjoint wY wa:=aE fun p hL hB=>(uk p hB).2.2 (ve p hL).2;have Kh:Disjoint wZ wa:=aE fun p hA hB=> aD vc (uj p hA).2.1 (uk p hB).2.1;have ze:8*((L.length:U)-1)+4*(∑ a∈A,((wt C v0 a:ℕ):U))+4*(∑ b∈B,((wt C v1 b:ℕ):U))<=∑ p∈pp,2*x p.1*x p.2*sqrt ((wt C p.1 p.2:ℕ):U):=(by dsimp only[pp];rw[c9 (ay ⟨Kg,Kh⟩),c9 Kf];have hEL:8*((L.length:U)-1)<=∑ p∈wY,2*x p.1*x p.2*sqrt ((wt C p.1 p.2:ℕ):U):=(by have Ki:Injective td:=fun a b h=> bI (n7 pa (by omega) (by omega) (fh fst h));rw[cg (fun a _ b _ h=>Ki h)];have Kj:(8:U)*((L.length:U)-1)=∑ _t:Fin (L.length-1),(8:U):=(by rw[eP,bj,bk,g4,Nat.cast_sub (by omega),cu];ring);rw[Kj];apply dU;intro t _;have hm1:(td t).1∈S:=aK (bK _);have yM:(td t).2∈S:=aK (bK _);have hw:(1:U)<=((wt C (td t).1 (td t).2:ℕ):U):=(by exact_mod_cast (pD hC).mpr (mD hW t.val (by omega)));have ry:1<=sqrt ((wt C (td t).1 (td t).2:ℕ):U):=(by rw[<-eQ];exact eN hw);simp only[x,hm1,yM,↓reduceIte];linarith);have hEA:∑ p∈wZ,2*x p.1*x p.2*sqrt ((wt C p.1 p.2:ℕ):U)=4*∑ a∈A,((wt C v0 a:ℕ):U):=(by rw[cg (fun a _ b _ h=>fh snd h),bz];apply bJ rfl;intro a ha;have vd:v0∈S:=aK (bK (by omega));have qI:a∉S:=fun h=>yJ a ha (aJ h);simp only[x,vd,qI,ha,↓reduceIte];have ry:=dt (ch (wt C v0 a));nlinarith [ry]);have hEB:∑ p∈wa,2*x p.1*x p.2*sqrt ((wt C p.1 p.2:ℕ):U)=4*∑ b∈B,((wt C v1 b:ℕ):U):=(by rw[cg (fun a _ b _ h=>fh snd h),bz];apply bJ rfl;intro b hb;have yL:v1∈S:=aK (bK (by omega));have zm:b∉S:=fun h=>yK b hb (aJ h);have wd:b∉A:=ah vc hb;simp only[x,yL,zm,wd,hb,↓reduceIte];have ry:=dt (ch (wt C v1 b));nlinarith [ry]);linarith);have Z4:(2:U)<=∑ a∈A,((wt C v0 a:ℕ):U):=(by exact_mod_cast (by simpa[du] using ui));have Z5:(2:U)<=∑ b∈B,((wt C v1 b:ℕ):U):=(by exact_mod_cast (by simpa[du] using Kb));linarith
lemma kg {α:Type*} [DecidableEq α] {s:O α} (hs:2<=s.card): ∃a b:α,a∈s/\b∈s/\a≠b:=by rcases aF (by omega:0< s.card) with⟨a,ha⟩;have h2:0< (s.erase a).card:=(by rw[bw ha];omega);rcases aF h2 with⟨b,hb⟩;exact⟨a,b,ha,bW hb,(aA hb).1.symm⟩
lemma kd (hC:gd C) (S1 V:O (Fin n)) (hU:S1.Nonempty) (hV:V.Nonempty): ∃L:List (Fin n),L.Nodup/\ge C L/\1<=L.length/\(∃u∈S1,L.head?=some u)/\(∃v∈V,L.getLast?=some v)/\(∀i:ℕ,(hi:i< L.length)→ 0< i->L[i]∉S1)/\(∀i:ℕ,(hi:i< L.length)→ i+1< L.length->L[i]∉V):=by
 classical
 have hex:∃k:ℕ,∃L:List (Fin n),L.length=k/\L.Nodup/\ge C L/\(∃u∈S1,L.head?=some u)/\(∃v∈V,L.getLast?=some v):=(by rcases hU with⟨u,hu⟩;rcases hV with⟨v,hv⟩;rcases ke hC u v with⟨L,h1,h2,h3,h4⟩;exact⟨L.length,L,rfl,h3,h4,⟨u,hu,h1⟩,⟨v,hv,h2⟩⟩);rcases cH hex with⟨L,ph,pa,hW,⟨u,hu,qW⟩,⟨v,hv,hlast⟩⟩;have hpos:1<=L.length:=(by cases L<;>simp_all);refine⟨L,pa,hW,hpos,⟨u,hu,qW⟩,⟨v,hv,hlast⟩,?_,?_⟩
 ·
  intro i hi hi0 pM;let L':=L.drop i;have hlt:L'.length< L.length:=(by simp[L',dV];omega);have we:L'.head?=some L[i]:=(by rw[ey,bv hi]);have qk:L'≠[]:=by intro h0;rw[h0] at we;simp at we
  have zn:L'.getLast?=some v:=by
   have:=eT (L.take i) qk
   rw[ez] at this;simpa[L',this] using hlast
  exact cj hex (m:=L'.length) (by omega) ⟨L',rfl,pa.sublist (List.drop_sublist _ _),mC hW _,⟨L[i],pM,we⟩,⟨v,hv,zn⟩⟩
 ·
  intro i hi wf pM;let L':=L.take (i+1);have hlt:L'.length< L.length:=by simp[L',dX];omega
  have we:L'.head?=some u:=by
   cases hL:L with
   | nil=>simp[hL] at hi
   | cons a t=>simpa[L',hL] using qW
  have zn:L'.getLast?=some L[i]:=(by rw[dZ,bv (by simp[L',dX];omega)];congr 1;have K6:L'.length-1=i:=(by simp[L',dX];omega);simp only[L',dA];congr 1);exact cj hex (m:=L'.length) (by omega) ⟨L',rfl,pa.sublist (List.take_sublist _ _),mG hW _,⟨u,hu,we⟩,⟨L[i],pM,zn⟩⟩
lemma n6 (hC:gd C) {u v a b:Fin n} (rO:wt C u v=2) (ul:wt C a b=2) (hne:¬((u=a/\v=b)\/(u=b/\v=a))):False:=by
 have huv:u≠v:=(by intro h;subst h;simp[wt] at rO);have hab:a≠b:=by intro h;subst h;simp[wt] at ul
 rcases kd hC {u,v} {a,b} (by simp) (by simp) with
  ⟨L,pa,hW,hpos,⟨v0,yN,qW⟩,⟨v1,um,hlast⟩,Kk,zo⟩
 have qX:L[0]'(by omega)=v0:=(by rw[dD,bv (by omega)] at qW;exact cV qW);have qy:L[L.length-1]'(by omega)=v1:=(by rw[dZ,bv (by omega)] at hlast;exact cV hlast);have h1:∃u0,u0∈({u,v}:O (Fin n))/\u0≠v0/\wt C v0 u0=2/\((v0=u/\u0=v)\/(v0=v/\u0=u)):=(by simp only[bx,bX] at yN;rcases yN with rfl | rfl;{exact⟨v,by simp,huv.symm,rO,inl ⟨rfl,rfl⟩⟩};{exact⟨u,by simp,huv,by rw[pE];exact rO,inr ⟨rfl,rfl⟩⟩});have h2:∃w0,w0∈({a,b}:O (Fin n))/\w0≠v1/\wt C v1 w0=2/\((v1=a/\w0=b)\/(v1=b/\w0=a)):=(by simp only[bx,bX] at um;rcases um with rfl | rfl;{exact⟨b,by simp,hab.symm,ul,inl ⟨rfl,rfl⟩⟩};{exact⟨a,by simp,hab,by rw[pE];exact ul,inr ⟨rfl,rfl⟩⟩});rcases h1 with⟨u0,Kl,Km,E4,hp1⟩;rcases h2 with⟨w0,zp,zq,zr,hp2⟩
 have E5:u0∉L:=by
  intro hm;rcases aV hm with⟨i,hi,pF⟩
  cases i with
  | zero=>exact Km (pF.symm.trans qX)
  | succ k=>exact Kk (k+1) hi (by omega) (pF▸Kl)
 have wg:w0∉L:=(by intro hm;rcases aV hm with⟨i,hi,pF⟩;by_cases hlast_i:i+1=L.length;{have:i=L.length-1:=(by omega);subst this;exact zq (pF.symm.trans qy)};{exact zo i hi (by omega) (pF▸zp)});by_cases hlen1:L.length=1
 ·
  have Kn:v0=v1:=(by rw[<-qX,<-qy];congr 1;omega);subst Kn;have huw:u0≠w0:=(by intro pF;subst pF;apply hne;rcases hp1 with⟨rfl,rfl⟩ |⟨rfl,rfl⟩<;>rcases hp2 with⟨h1,h2⟩ |⟨h1,h2⟩;{exact inl ⟨h1,h2⟩};{exact inr ⟨h1,h2⟩};{exact inr ⟨h2,h1⟩};{exact inl ⟨h2,h1⟩})
  have:=(ie hC E4).2 w0 ((pD hC).mp (by omega)) huw.symm
  omega
 {have qP:2<=L.length:=(by omega);have huw:u0≠w0:=fun pF=> n8 hC pa hW qP E5 (qX.symm▸(pD hC).mp (by omega)) (qy.symm▸pF▸(pD hC).mp (by omega));exact lN hC pa hW qP {u0} {w0} (by simp[E5]) (by simp[wg]) (by simp[huw]) (by simp[qX,E4]) (by simp[qy,zr])}
lemma mz (hC:gd C) {c a b:Fin n} (hc:(mu C c).card=3) (hw:wt C a b=2):False:=by
 have hab:a≠b:=by intro h;subst h;simp[wt] at hw
 rcases kd hC {c} {a,b} (by simp) (by simp) with
  ⟨L,pa,hW,hpos,⟨v0,yN,qW⟩,⟨v1,um,hlast⟩,_,zo⟩
 have Z6:v0=c:=aU yN;subst v0;have qX:L[0]'(by omega)=c:=(by rw[dD,bv (by omega)] at qW;exact cV qW);have qy:L[L.length-1]'(by omega)=v1:=(by rw[dZ,bv (by omega)] at hlast;exact cV hlast)
 have Ko:c≠v1:=by
  intro pF;subst pF;simp only[bx,bX] at um;rcases um with rfl | rfl
  ·
   have:=(ie hC hw).1;omega
  ·
   have:=(ie hC (by rw[pE];exact hw)).1;omega
 have qP:2<=L.length:=(by by_contra hlt;have h1:L.length=1:=(by omega);have:c=v1:=(by rw[<-qX,<-qy];congr 1;omega);exact Ko this);have h2:∃w0,w0∈({a,b}:O (Fin n))/\w0≠v1/\wt C v1 w0=2:=(by simp only[bx,bX] at um;rcases um with rfl | rfl;{exact⟨b,by simp,hab.symm,hw⟩};{exact⟨a,by simp,hab,by rw[pE];exact hw⟩});rcases h2 with⟨w0,zp,zq,zr⟩;have wg:w0∉L:=(by intro hm;rcases aV hm with⟨i,hi,pF⟩;by_cases hlast_i:i+1=L.length;{have:i=L.length-1:=(by omega);subst this;exact zq (pF.symm.trans qy)};{exact zo i hi (by omega) (pF▸zp)});have zt:L[1]'(by omega)∈mu C c:=(by rw[mU,<-qX];exact mD hW 0 (by omega))
 rcases kg (by rw[bw zt,hc]:2<=((mu C c).erase (L[1]'(by omega))).card) with
  ⟨p,q,hp,hq,pJ⟩
 have tf:gh C c p:=mU.mp (bW hp);have tg:gh C c q:=mU.mp (bW hq);have wh:p∉L:=ms hC pa hW qP (qX.symm▸tf) (aA hp).1;have wi:q∉L:=ms hC pa hW qP (qX.symm▸tg) (aA hq).1;have hpw:p≠w0:=fun h=>n8 hC pa hW qP wg (qX.symm▸h▸tf) (qy.symm▸(pD hC).mp (by omega));have Kp:q≠w0:=fun h=>n8 hC pa hW qP wg (qX.symm▸h▸tg) (qy.symm▸(pD hC).mp (by omega));have Kq:1<=wt C c p:=(pD hC).mpr tf;have Kr:1<=wt C c q:=(pD hC).mpr tg;exact lN hC pa hW qP {p,q} {w0} (by simp[wh,wi]) (by simp[wg]) (by simp[bd,hpw,Kp]) (by rw[qX,dx pJ];omega) (by simp[qy,zr])
lemma gl (hC:gd C) {u v:Fin n} (hu:(mu C u).card=3) (hv:(mu C v).card=3):u=v:=by
 by_contra huv;rcases ke hC u v with⟨L,qW,hlast,pa,hW⟩
 have qP:2<=L.length:=by
  cases L with
  | nil=>simp at qW
  | cons x t=>
   cases t with
   | nil=>simp at qW hlast;exact ft (qW.symm.trans hlast) huv
   | cons _ _=>simp
 have qX:L[0]'(by omega)=u:=(by rw[dD,bv (by omega)] at qW;exact cV qW);have qy:L[L.length-1]'(by omega)=v:=(by rw[dZ,bv (by omega)] at hlast;exact cV hlast);have zt:L[1]'(by omega)∈mu C u:=(by rw[mU,<-qX];exact mD hW 0 (by omega));have Ks:L[L.length-2]'(by omega)∈mu C v:=(by rw[mU,<-qy];have pN:=mD hW (L.length-2) (by omega);have pj:L[L.length-2+1]'(by omega)=L[L.length-1]'(by omega):=(by congr 1;omega);exact gj hC (pj▸pN))
 rcases kg (by rw[bw zt,hu]:2<=((mu C u).erase (L[1]'(by omega))).card) with
  ⟨p,q,hp,hq,pJ⟩
 rcases kg (by rw[bw Ks,hv]:2<=((mu C v).erase (L[L.length-2]'(by omega))).card) with
  ⟨r,s,hr,hs,Kt⟩
 have tf:gh C u p:=mU.mp (bW hp);have tg:gh C u q:=mU.mp (bW hq);have yO:gh C v r:=mU.mp (bW hr);have yP:gh C v s:=mU.mp (bW hs);have wh:p∉L:=ms hC pa hW qP (qX.symm▸tf) (aA hp).1;have wi:q∉L:=ms hC pa hW qP (qX.symm▸tg) (aA hq).1;have Ku:r∉L:=mt hC pa hW qP (qy.symm▸yO) (aA hr).1;have Kv:s∉L:=mt hC pa hW qP (qy.symm▸yP) (aA hs).1;have uc:p≠r:=fun h=>n8 hC pa hW qP wh (qX.symm▸tf) (qy.symm▸h▸yO);have Kw:p≠s:=fun h=>n8 hC pa hW qP wh (qX.symm▸tf) (qy.symm▸h▸yP);have zd:q≠r:=fun h=>n8 hC pa hW qP wi (qX.symm▸tg) (qy.symm▸h▸yO);have Kx:q≠s:=fun h=>n8 hC pa hW qP wi (qX.symm▸tg) (qy.symm▸h▸yP);have Kq:1<=wt C u p:=(pD hC).mpr tf;have Kr:1<=wt C u q:=(pD hC).mpr tg;have hwr:1<=wt C v r:=(pD hC).mpr yO;have Ky:1<=wt C v s:=(pD hC).mpr yP;exact lN hC pa hW qP {p,q} {r,s} (by simp[wh,wi]) (by simp[Ku,Kv]) (by simp[bd,uc,Kw,zd,Kx]) (by rw[qX,dx pJ];omega) (by rw[qy,dx Kt];omega)
lemma my (hC:gd C) (v:Fin 5->Fin n) (hv:Injective v) (h01:gh C (v 0) (v 1)) (s4:wt C (v 1) (v 2)=2) (h23:gh C (v 2) (v 3)) (zu:gh C (v 3) (v 4)):False:=by
 let w:Fin 5->U:=![sqrt 2,2*sqrt 2,3,2,1];have sJ:∀i:Fin 5,0<=w i:=(by intro i;fin_cases i<;>dsimp[w]<;>positivity);let E:O (Fin 5 × Fin 5):={(0,1),(1,2),(2,3),(3,4)};let sK:Fin 5 × Fin 5->ℕ:=fun p=>if p=(1,2) then 2 else 1;apply lO hC v hv w sJ ⟨4,by simp[w]⟩ E (by decide) sK;{intro p hp;simp only[E,bx,bX] at hp;rcases hp with rfl | rfl | rfl | rfl;{simp[sK];exact (pD hC).mpr h01};{simp[sK,s4]};{simp[sK];exact (pD hC).mpr h23};{simp[sK];exact (pD hC).mpr zu}};{have Kz:sqrt 2^2=2:=dS (by norm_num);have L0:sqrt 2*sqrt 2=2:=dt (by norm_num);simp only[Fin.sum_univ_five,E,Finset.sum_insert,bx,bX,Prod.mk.injEq,Fin.reduceEq,and_false,or_self,not_false_eq_true,cL,w,sK,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,↓reduceIte,cu,eQ,eV];nlinarith [Kz,L0]}
lemma mv (hC:gd C) (v:Fin 7->Fin n) (hv:Injective v) (h01:gh C (v 0) (v 1)) (s4:gh C (v 1) (v 2)) (h03:gh C (v 0) (v 3)) (zu:gh C (v 3) (v 4)) (L4:gh C (v 0) (v 5)) (E9:gh C (v 5) (v 6)):False:=by
 let w:Fin 7->U:=![3,2,1,2,1,2,1];have sJ:∀i:Fin 7,0<=w i:=(by intro i;fin_cases i<;>simp[w]);let E:O (Fin 7 × Fin 7):={(0,1),(1,2),(0,3),(3,4),(0,5),(5,6)};apply lO hC v hv w sJ ⟨0,by simp[w]⟩ E (by decide) (fun _=>1);{intro p hp;simp only[E,bx,bX] at hp;rcases hp with rfl | rfl | rfl | rfl | rfl | rfl<;> exact (pD hC).mpr (by assumption)};{simp[eW,E,w];norm_num}
lemma mw (hC:gd C) (v:Fin 8->Fin n) (hv:Injective v) (h01:gh C (v 0) (v 1)) (L5:gh C (v 0) (v 2)) (h23:gh C (v 2) (v 3)) (zu:gh C (v 3) (v 4)) (L4:gh C (v 0) (v 5)) (E9:gh C (v 5) (v 6)) (L6:gh C (v 6) (v 7)):False:=by
 let w:Fin 8->U:=![4,2,3,2,1,3,2,1];have sJ:∀i:Fin 8,0<=w i:=(by intro i;fin_cases i<;>simp[w]);let E:O (Fin 8 × Fin 8):={(0,1),(0,2),(2,3),(3,4),(0,5),(5,6),(6,7)};apply lO hC v hv w sJ ⟨0,by simp[w]⟩ E (by decide) (fun _=>1);{intro p hp;simp only[E,bx,bX] at hp;rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl<;> exact (pD hC).mpr (by assumption)};{simp[eW,E,w];norm_num}
lemma mx (hC:gd C) (v:Fin 9->Fin n) (hv:Injective v) (h01:gh C (v 0) (v 1)) (L5:gh C (v 0) (v 2)) (h23:gh C (v 2) (v 3)) (h04:gh C (v 0) (v 4)) (h45:gh C (v 4) (v 5)) (E9:gh C (v 5) (v 6)) (L6:gh C (v 6) (v 7)) (h78:gh C (v 7) (v 8)):False:=by
 let w:Fin 9->U:=![6,3,4,2,5,4,3,2,1];have sJ:∀i:Fin 9,0<=w i:=(by intro i;fin_cases i<;>simp[w]);let E:O (Fin 9 × Fin 9):={(0,1),(0,2),(2,3),(0,4),(4,5),(5,6),(6,7),(7,8)};apply lO hC v hv w sJ ⟨0,by simp[w]⟩ E (by decide) (fun _=>1);{intro p hp;simp only[E,bx,bX] at hp;rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl<;> exact (pD hC).mpr (by assumption)};{simp[eW,E,w];norm_num}
noncomputable def p8 (C:Matrix (Fin n) (Fin n) ℤ):Fin n->Fin n->ℕ->List (Fin n)
 | _,vf,0=>[vf]
 | prev,vf,fuel+1=>
  let L7:=(mu C vf).erase prev
  if h:L7.card=1 then
   let r3:=(ax h).choose
   vf::p8 C vf r3 fuel
  else
   [vf]
lemma kc (hC:gd C) {u v:Fin n} (huv:gh C u v) (th:∀w:Fin n,w≠u->(mu C w).card<=2): ∃L:List (Fin n),L.Nodup/\ge C (u::L)/\L.head?=some v/\u∉L/\(∀w∈L,∀z:Fin n,gh C w z->z=u\/z∈L):=by
 classical
 let valid (L:List (Fin n)):Prop:=L.Nodup/\ge C L/\L.head?=some v/\u∉L;have L8:valid [v]:=⟨eX v,trivial,rfl,by simp[huv.1]⟩
 have L9:∀L,valid L->L.length<=n:=by
  intro L hL
  have:=ct hL.1
  have pH:=eY L.toFinset;simp only[bj,bk] at pH;omega
 let S:O ℕ:=(range (n+1)).filter fun k=>∃L,valid L/\L.length=k;have yQ:S.Nonempty:=⟨1,a3 ⟨a9 (by have:=hC.npos;omega),[v],L8,rfl⟩⟩;let m:=S.max' yQ;have La:m∈S:=Finset.max'_mem S yQ;rcases (a0 La).2 with⟨L,hL,qv⟩;have zv:L≠[]:=(by intro h0;have:=hL.2.2.1;rw[h0] at this;simp at this);have Ea:0< L.length:=f2 zv;have qX:L[0]'Ea=v:=(by have hh:=hL.2.2.1;rw[dD,bv Ea] at hh;exact cV hh)
 have Lb:ge C (u::L):=by
  cases vg:L with
  | nil=>exact ft vg zv
  | cons a t=>
   have Lc:a=v:=(by simpa[vg] using hL.2.2.1);subst Lc;exact⟨huv,vg▸hL.2.1⟩
 have Z7:(u::L).Nodup:=ak ⟨hL.2.2.2,hL.1⟩;refine⟨L,hL.1,Lb,hL.2.2.1,hL.2.2.2,?_⟩;intro w hw z pm;by_cases hzu:z=u;{exact inl hzu}
 ·
  right;by_contra zw;rcases aV hw with⟨pP,pj,yR⟩;have Eb:w≠u:=fun h=>hL.2.2.2 (h▸hw);have Z8:(mu C w).card<=2:=th w Eb;by_cases hlast:pP+1=L.length
  ·
   let L':=L++[z];have Ld:L.getLast?=some w:=(by rw[dZ,bv (by omega)];congr 1;have:L[L.length-1]'(by omega)=L[pP]:=(by congr 1;omega);rw[this,yR])
   have Ec:valid L':=by
    refine⟨bF ⟨hL.1,eX z,fun a ha b hb=>by rw[bD hb];intro pF;exact zw (pF▸ha)⟩,mB hL.2.1 Ld pm,?_,by simp[L',hL.2.2.2,Ne.symm hzu]⟩;have Ed:=hL.2.2.1
    cases vg:L with
    | nil=>exact ft vg zv
    | cons a t=>
     dsimp only[L'];rw[vg] at Ed ⊢;exact Ed
   have Z9:L'.length<=m:=Finset.le_max' S L'.length (a3 ⟨a9 (Nat.lt_succ_of_le (L9 L' Ec)),L',Ec,rfl⟩);have:L'.length=L.length+1:=(by simp[L']);omega
  ·
   let prev:Fin n:=if h0:pP=0 then u else L[pP-1]'(by omega);let r3:Fin n:=L[pP+1]'(by omega);have Za:gh C w prev:=(by dsimp only[prev];split_ifs with h0;{subst h0;rw[<-yR,qX];exact gj hC huv};{rw[<-yR];have pN:=mD hL.2.1 (pP-1) (by omega);have Lf:L[pP-1+1]'(by omega)=L[pP]:=(by congr 1;omega);exact gj hC (Lf▸pN)});have Zb:gh C w r3:=(by rw[<-yR];exact mD hL.2.1 pP (by omega));have Lg:prev≠r3:=(by dsimp only[prev,r3];split_ifs with h0;{intro pF;exact hL.2.2.2 (pF▸bK (by omega))};{intro pF;have hv:=n7 hL.1 (by omega) (by omega) pF;omega});have Lh:z≠prev:=(by dsimp only[prev];split_ifs with h0;{exact hzu};{intro pF;exact zw (pF▸bK (by omega))});have Li:z≠r3:=fun pF=>zw (pF▸bK (by omega));have pK:({prev,r3,z}:O (Fin n))⊆mu C w:=(by intro t ht;simp only[bx,bX] at ht;rcases ht with rfl | rfl | rfl<;>exact mU.mpr (by assumption));have Zc:({prev,r3,z}:O (Fin n)).card=3:=(by rw[c4 (by simp[Lg,Lh.symm]),c4 (by simp[Li.symm]),cC])
   have:=c5 pK
   omega
lemma i4 (hC:gd C) {i j:Fin n} (hw:wt C i j=1): C i j=-1/\C j i=-1:=by
 have pG:i≠j:=(by intro h;subst h;simp[wt] at hw);simp only[wt,pG,↓reduceIte] at hw
 rcases hC.off_mem i j pG with h1 | h1 | h1 | h1<;>
 rcases hC.off_mem j i pG.symm with h2 | h2 | h2 | h2<;>
 simp_all
lemma i6 (hC:gd C) {i j:Fin n} (hw:wt C i j=2): (C i j=-2/\C j i=-1)\/(C i j=-1/\C j i=-2):=by
 have pG:i≠j:=(by intro h;subst h;simp[wt] at hw);simp only[wt,pG,↓reduceIte] at hw
 rcases hC.off_mem i j pG with h1 | h1 | h1 | h1<;>
 rcases hC.off_mem j i pG.symm with h2 | h2 | h2 | h2<;>
 simp_all
lemma i5 (hC:gd C) {i j:Fin n} (hw:wt C i j=3): (C i j=-3/\C j i=-1)\/(C i j=-1/\C j i=-3):=by
 have pG:i≠j:=(by intro h;subst h;simp[wt] at hw);simp only[wt,pG,↓reduceIte] at hw
 rcases hC.off_mem i j pG with h1 | h1 | h1 | h1<;>
 rcases hC.off_mem j i pG.symm with h2 | h2 | h2 | h2<;>
 simp_all
lemma kf {α:Type*} [DecidableEq α] {s:O α} (hs:s.card=3): ∃a b c:α,a≠b/\a≠c/\b≠c/\s={a,b,c}:=by rcases aF (by omega:0< s.card) with⟨a,ha⟩;have h1:(s.erase a).card=2:=(by rw[bw ha,hs]);rcases kg (by omega:2<=(s.erase a).card) with⟨b,c,hb,hc,zx⟩;have hab:a≠b:=(aA hb).1.symm;have r4:a≠c:=(aA hc).1.symm;refine⟨a,b,c,hab,r4,zx,?_⟩;apply dy;{intro x hx;by_contra hnot;have pK:({a,b,c}:O α)⊆s:=(by intro y hy;simp only[bx,bX] at hy;rcases hy with rfl | rfl | rfl;{exact ha};{exact bW hb};{exact bW hc});have Zd:(insert x {a,b,c}:O α).card=4:=(by rw[c4 hnot,c4 (by simp[hab,r4]),c4 (by simp[zx]),cC]);have pH:=c5 (Finset.insert_subset_iff.mpr ⟨hx,pK⟩);omega};{rw[hs,c4 (by simp[hab,r4]),c4 (by simp[zx]),cC]}
lemma iG (hC:gd C) (S:O (Fin n)) (hne:S.Nonempty) (wj:∀u∈S,∀v:Fin n,gh C u v->v∈S):S=univ:=by
 let T:=univ\S;have qu:S∪T=univ:=eR (bO S);have qU:Disjoint S T:=dw;have hno:∀i∈S,∀j∈T,C i j=0:=(by intro i hi j hj;by_contra h0;have pG:i≠j:=fun h=>(aR hj).2 (h▸hi);exact (aR hj).2 (wj i hi j ⟨pG,h0⟩));rcases hC.conn S T qu qU hno with hS | hT;{exact ft hS hne.ne_empty};{ext u;simp only[bH,iff_true];by_contra hnot;have:u∈T:=aS ⟨bH u,hnot⟩;rw[hT] at this;simp at this}
noncomputable def kY (L:List (Fin n)) (pa:L.Nodup) (ph:L.length=n):Fin n ≃ Fin n:=
 Equiv.symm <| Equiv.ofBijective (fun k:Fin n=>L[k.val]'(by omega))
  ((Fintype.bijective_iff_injective_and_card _).mpr
   ⟨fun a b hab=>bI (n7 pa (by omega) (by omega) hab),rfl⟩)
lemma kZ (L:List (Fin n)) (pa:L.Nodup) (ph:L.length=n) (k:Fin n): (kY L pa ph).symm k=L[k.val]'(by omega):=rfl
lemma nD (hC:gd C) (L:List (Fin n)) (pa:L.Nodup) (hW:ge C L) (ph:L.length=n) (a b:Fin n): gh C (L[a.val]'(by omega)) (L[b.val]'(by omega))↔a.val+1=b.val\/b.val+1=a.val:=by constructor;{intro pm;by_cases hab:a.val=b.val;{have:L[a.val]'(by omega)=L[b.val]'(by omega):=(by congr 1);exact ft (this▸pm) (gi _)};{rcases f3 hab with hlt | hgt;{by_cases h1:a.val+1=b.val;{exact inl h1};{exact False.elim (nE hC pa hW (by omega) (by omega) (by omega) pm)}};{by_cases h1:b.val+1=a.val;{exact inr h1};{exact False.elim (nE hC pa hW (by omega) (by omega) (by omega) (gj hC pm))}}}};{rintro (h|h);{have pN:=mD hW a.val (by omega);have pj:L[a.val+1]'(by omega)=L[b.val]'(by omega):=(by congr 1);rwa[pj] at pN};{have pN:=mD hW b.val (by omega);have pj:L[b.val+1]'(by omega)=L[a.val]'(by omega):=(by congr 1);exact gj hC (pj▸pN)}}
lemma iC (hC:gd C) (th:∀u:Fin n,(mu C u).card<=2): ∃(T:DT) (e:Fin n ≃ Fin T.rank),∀i j,C i j=T.cartan (e i) (e j):=by
 by_cases hn1:n=1;{subst hn1;refine⟨.A 1 le_rfl,Equiv.refl _,fun i j=>?_⟩;fin_cases i;fin_cases j;simp[DT.cartan,hC.diag]};have vh:2<=n:=(by have:=hC.npos;omega);let u0:Fin n:=⟨0,by omega⟩
 have Lj:∃v0:Fin n,gh C u0 v0:=by
  by_contra hno;push Not at hno
  have wj:=iG hC {u0} (by simp) (fun u hu v hv=>by
   rw[aU hu] at hv;exact ft hv (hno v))
  have hcard:=fh Finset.card wj;simp at hcard;omega
 rcases Lj with⟨v0,qQ⟩;rcases kc hC qQ (fun w _=>th w) with⟨R,Lk,Ll,Ee,Lm,Ln⟩;have Lo:R≠[]:=(by intro h;rw[h] at Ee;simp at Ee);have Ze:0< R.length:=f2 Lo;let tD:=R[R.length-1]'(by omega);have Lp:∃w1:Fin n,gh C tD w1/\∀z,gh C tD z->z=w1:=(by let P:=u0::R;have Lq:P.Nodup:=ak ⟨Lm,Lk⟩;have Ef:ge C P:=Ll;have Zf:P.length=R.length+1:=rfl;have Eg:P[P.length-1]'(by omega)=tD:=(by rcases dz (by omega:R.length≠0) with⟨k,hk⟩;have h1:P[P.length-1]'(by omega)=(u0::R)[k+1]'(by simp[hk]):=(by dsimp only[P];have pj:(u0::R).length-1=k+1:=(by simp[hk]);congr 1);have h2:tD=R[k]'(by omega):=(by dsimp only[tD];congr 1;omega);rw[h1,h2];rfl);let w1:=P[P.length-2]'(by omega);have rO:gh C tD w1:=(by have pN:=mD Ef (P.length-2) (by omega);have h1:P[P.length-2+1]'(by omega)=tD:=(by rw[<-Eg];congr 1;omega);exact gj hC (h1▸pN));refine⟨w1,rO,fun z hz=>?_⟩;by_contra hzw;have Lr:z∈P:=(by have pM:z=u0\/z∈R:=Ln tD (bK _) z hz;simpa[P] using pM);have Ls:z∉P:=mt hC Lq Ef (by omega) (Eg.symm▸hz) hzw;exact Ls Lr);rcases Lp with⟨w1,Lu,Lv⟩;rcases kc hC Lu (fun w _=>th w) with⟨M,Lw,Lx,zy,Ly,Lz⟩;let L:List (Fin n):=tD::M;have qY:L.Nodup:=ak ⟨Ly,Lw⟩;have rI:ge C L:=Lx
 have M0:∀u∈L.toFinset,∀z,gh C u z->z∈L.toFinset:=by
  intro u hu z hz;rw[e3] at hu ⊢;rcases an hu with rfl | M1
  ·
   have:z=w1:=Lv z hz;subst this;right
   cases Eh:M with
   | nil=>simp[Eh] at zy
   | cons a t=>simp[Eh] at zy;rw[zy];exact e4
  {rcases Lz u M1 z hz with rfl | M2;{exact e4};{exact eZ _ M2}}
 have M3:L.toFinset=univ:=iG hC L.toFinset (by simp[L]) M0
 have qv:L.length=n:=by
  have:=ct qY
  rw[M3,bj,bk] at this;exact this.symm
 by_cases h3:∃i:Fin (n-1),wt C (L[i.val]'(by omega)) (L[i.val+1]'(by omega))=3
 ·
  rcases h3 with⟨i,zz⟩;have M4:n=2:=(by by_contra rM;by_cases hi0:0< i.val;{have M5:=i.isLt;have pm:=mD rI (i.val-1) (by omega);have h1:L[i.val-1+1]'(by omega)=L[i.val]'(by omega):=(by congr 1;omega);have pF:=n5 hC zz (gj hC (h1▸pm));have hv:=n7 qY (by omega) (by omega) pF;omega};{have Zg:i.val=0:=(by omega);have M5:=i.isLt;have pm:=mD rI 1 (by omega);have h1:L[1]'(by omega)=L[i.val+1]'(by omega):=(by congr 1;omega);have pF:=n5 hC (by rw[pE];exact zz) (h1▸pm);have hv:=n7 qY (by omega) (by omega) pF;omega});subst M4;have hi0:i.val=0:=(by omega);have yS:wt C (L[0]'(by omega)) (L[1]'(by omega))=3:=(by simpa[hi0] using zz);rcases i5 hC yS with⟨vi,A0⟩ |⟨vi,A0⟩
  ·
   let e:Fin 2 ≃ Fin 2:=(kY L qY qv).trans (Equiv.swap 0 1);refine⟨.G2,e,fun a b=>?_⟩
   suffices h:∀x y:Fin 2,C (e.symm x) (e.symm y)=(DT.cartan .G2) x y by
    have h0:=h (e a) (e b);rw[e.symm_apply_apply,e.symm_apply_apply] at h0;exact h0
   intro x y;have un:e.symm 0=L[1]'(by omega):=(by simp[e,kZ]);have sN:e.symm 1=L[0]'(by omega):=(by simp[e,kZ]);fin_cases x<;>fin_cases y;{simp[DT.cartan,DT.rank,hC.diag]};{simp[DT.cartan,DT.rank,un,sN,A0]};{simp[DT.cartan,DT.rank,un,sN,vi]};{simp[DT.cartan,DT.rank,hC.diag]}
  ·
   let e:Fin 2 ≃ Fin 2:=kY L qY qv;refine⟨.G2,e,fun a b=>?_⟩
   suffices h:∀x y:Fin 2,C (e.symm x) (e.symm y)=(DT.cartan .G2) x y by
    have h0:=h (e a) (e b);rw[e.symm_apply_apply,e.symm_apply_apply] at h0;exact h0
   intro x y;have un:e.symm 0=L[0]'(by omega):=rfl;have sN:e.symm 1=L[1]'(by omega):=rfl;fin_cases x<;>fin_cases y;{simp[DT.cartan,DT.rank,hC.diag]};{simp[DT.cartan,DT.rank,un,sN,vi]};{simp[DT.cartan,DT.rank,un,sN,A0]};{simp[DT.cartan,DT.rank,hC.diag]}
 push Not at h3;by_cases h2:∃i:Fin (n-1),wt C (L[i.val]'(by omega)) (L[i.val+1]'(by omega))=2
 ·
  rcases h2 with⟨k,hk2⟩;have wk:∀j:Fin (n-1),j≠k->wt C (L[j.val]'(by omega)) (L[j.val+1]'(by omega))=1:=(by intro j sl;have Zh:=j.isLt;have Ei:=k.isLt;have A1:1<=wt C (L[j.val]'(by omega)) (L[j.val+1]'(by omega)):= (pD hC).mpr (mD rI j.val (by omega));have wl:wt C (L[j.val]'(by omega)) (L[j.val+1]'(by omega))<=3:=pA hC _ _;have ti:=h3 j;have rM:wt C (L[j.val]'(by omega)) (L[j.val+1]'(by omega))≠2:=(by intro hj2;apply n6 hC hk2 hj2;rintro (⟨h1,h2⟩ |⟨h1,h2⟩);{have hv:=n7 qY (by omega) (by omega) h1;exact sl (bI hv.symm)};{have pw:=n7 qY (by omega) (by omega) h1;have qZ:=n7 qY (by omega) (by omega) h2;omega});omega);by_cases hkend:k.val+1=n-1\/k.val=0
  ·
   let L':List (Fin n):=if k.val+1=n-1 then L else L.reverse;have sO:L'.Nodup:=(by dsimp[L'];split_ifs;exact qY;exact av qY);have wm:ge C L':=(by dsimp[L'];split_ifs;exact rI;exact mF hC rI);have wn:L'.length=n:=(by dsimp[L'];split_ifs;exact qv;simp[qv]);have Ei:=k.isLt;have Ej:wt C (L'[n-2]'(by omega)) (L'[n-1]'(by omega))=2:=(by dsimp only[L'];split_ifs with hlast;{have Zi:k.val=n-2:=(by omega);have h1:L[n-2]'(by omega)=L[k.val]'(by omega):=(by congr 1;omega);have h2:L[n-1]'(by omega)=L[k.val+1]'(by omega):=(by congr 1;omega);rw[h1,h2];exact hk2};{have hk0:k.val=0:=(by omega);simp only[cr];have h1:L[L.length-1-(n-2)]'(by omega)=L[k.val+1]'(by omega):=(by congr 1;omega);have h2:L[L.length-1-(n-1)]'(by omega)=L[k.val]'(by omega):=(by congr 1;omega);rw[h1,h2,pE];exact hk2});have Ek:∀j:ℕ,(hj:j+2< n)→ wt C (L'[j]'(by omega)) (L'[j+1]'(by omega))=1:=(by intro j hj;have A1:1<=wt C (L'[j]'(by omega)) (L'[j+1]'(by omega)):= (pD hC).mpr (mD wm j (by omega));have wl:wt C (L'[j]'(by omega)) (L'[j+1]'(by omega))<=3:=pA hC _ _;have ti:wt C (L'[j]'(by omega)) (L'[j+1]'(by omega))≠3:=(by intro M6;have pF:=n5 hC (by rw[pE];exact M6) (mD wm (j+1) (by omega));have hv:=n7 sO (by omega) (by omega) pF;omega);have rM:wt C (L'[j]'(by omega)) (L'[j+1]'(by omega))≠2:=(by intro ul;apply n6 hC Ej ul;rintro (⟨h1,_⟩ |⟨h1,h2⟩);{have hv:=n7 sO (by omega) (by omega) h1;omega};{have pw:=n7 sO (by omega) (by omega) h1;have qZ:=n7 sO (by omega) (by omega) h2;omega});omega);let e:Fin n ≃ Fin n:=kY L' sO wn
   have El:∀(c1 c2:ℤ),C (L'[n-2]'(by omega)) (L'[n-1]'(by omega))=c1->C (L'[n-1]'(by omega)) (L'[n-2]'(by omega))=c2->∀x y:Fin n,C (e.symm x) (e.symm y)=if x=y then 2 else if x.val+1=y.val then (if y.val+1=n then c1 else -1)
      else if y.val+1=x.val then (if x.val+1=n then c2 else -1) else 0:=by
    intro c1 c2 r5 qa x y;have yT:=x.isLt;have yU:=y.isLt;simp only[e,kZ];by_cases hxy:x=y;{subst hxy;simp only[↓reduceIte,hC.diag]}
    ·
     simp only[hxy,↓reduceIte];by_cases h1:x.val+1=y.val;{simp only[h1,↓reduceIte];by_cases hy:y.val+1=n;{simp only[hy,↓reduceIte];have qz:L'[x.val]'(by omega)=L'[n-2]'(by omega):=(by congr 1;omega);have ql:L'[y.val]'(by omega)=L'[n-1]'(by omega):=(by congr 1;omega);rw[qz,ql,r5]};{simp only[hy,↓reduceIte];have rO:=Ek x.val (by omega);have ql:L'[y.val]'(by omega)=L'[x.val+1]'(by omega):=(by congr 1;omega);rw[ql];exact (i4 hC rO).1}}
     ·
      by_cases h2':y.val+1=x.val;{simp only[h1,h2',↓reduceIte];by_cases hx:x.val+1=n;{simp only[hx,↓reduceIte];have qz:L'[x.val]'(by omega)=L'[n-1]'(by omega):=(by congr 1;omega);have ql:L'[y.val]'(by omega)=L'[n-2]'(by omega):=(by congr 1;omega);rw[qz,ql,qa]};{simp only[hx,↓reduceIte];have rO:=Ek y.val (by omega);have qz:L'[x.val]'(by omega)=L'[y.val+1]'(by omega):=(by congr 1;omega);rw[qz];exact (i4 hC rO).2}}
      ·
       simp only[h1,h2',↓reduceIte];by_contra qm;have pm:gh C (L'[x.val]'(by omega)) (L'[y.val]'(by omega)):= ⟨fun pF=>hxy (bI (n7 sO (by omega) (by omega) pF)),qm⟩;rcases (nD hC L' sO wm wn x y).mp pm with ha | hb;{exact h1 ha};{exact h2' hb}
   rcases i6 hC Ej with⟨r5,qa⟩ |⟨r5,qa⟩
   {refine⟨.B n vh,e,fun a b=>?_⟩;have h0:=El (-2) (-1) r5 qa (e a) (e b);rw[e.symm_apply_apply,e.symm_apply_apply] at h0;rw[h0];simp only[DT.cartan,DT.rank,Fin.ext_iff];split_ifs<;>first | rfl | omega}
   {refine⟨.C n vh,e,fun a b=>?_⟩;have h0:=El (-1) (-2) r5 qa (e a) (e b);rw[e.symm_apply_apply,e.symm_apply_apply] at h0;rw[h0];simp only[DT.cartan,DT.rank,Fin.ext_iff];split_ifs<;>first | rfl | omega}
  ·
   have Ei:=k.isLt;have hk1:1<=k.val:=(by omega);have hkn:k.val+2< n:=(by omega);by_cases hn5:5<=n
   ·
    exfalso;by_cases hright:k.val+3< n
    ·
     let v:Fin 5->Fin n:=fun t=>L[k.val-1+t.val]'(by omega)
     have hv:Injective v:=fun a b hab=>bI (by
      have:=n7 qY (by omega) (by omega) hab
      omega)
     apply my hC v hv;{simpa[v,show k.val-1+1=k.val by omega] using mD rI (k.val-1) (by omega)};{have h1:v 1=L[k.val]'(by omega):=(by dsimp[v];congr 1;omega);have h2:v 2=L[k.val+1]'(by omega):=(by dsimp[v];congr 1;omega);rw[h1,h2];exact hk2};{have h2:v 2=L[k.val+1]'(by omega):=(by dsimp[v];congr 1;omega);have h3:v 3=L[k.val+2]'(by omega):=(by dsimp[v];congr 1;omega);rw[h2,h3];exact mD rI (k.val+1) (by omega)};{have h3:v 3=L[k.val+2]'(by omega):=(by dsimp[v];congr 1;omega);have h4:v 4=L[k.val+3]'(by omega):=(by dsimp[v];congr 1;omega);rw[h3,h4];exact mD rI (k.val+2) (by omega)}
    ·
     have tE:2<=k.val:=(by omega);let v:Fin 5->Fin n:=fun t=>L[k.val+2-t.val]'(by omega)
     have hv:Injective v:=fun a b hab=>bI (by
      have:=n7 qY (by omega) (by omega) hab
      omega)
     apply my hC v hv;{have h0:v 0=L[k.val+2]'(by omega):=rfl;have h1:v 1=L[k.val+1]'(by omega):=rfl;rw[h0,h1];exact gj hC (mD rI (k.val+1) (by omega))};{have h1:v 1=L[k.val+1]'(by omega):=rfl;have h2:v 2=L[k.val]'(by omega):=rfl;rw[h1,h2,pE];exact hk2};{have h2:v 2=L[k.val]'(by omega):=rfl;have h3:v 3=L[k.val-1]'(by omega):=(by dsimp[v];congr 1);rw[h2,h3];have pN:=mD rI (k.val-1) (by omega);have pj:L[k.val-1+1]'(by omega)=L[k.val]'(by omega):=(by congr 1;omega);exact gj hC (pj▸pN)};{have h3:v 3=L[k.val-1]'(by omega):=(by dsimp[v];congr 1);have h4:v 4=L[k.val-2]'(by omega):=(by dsimp[v];congr 1);rw[h3,h4];have pN:=mD rI (k.val-2) (by omega);have pj:L[k.val-2+1]'(by omega)=L[k.val-1]'(by omega):=(by congr 1;omega);exact gj hC (pj▸pN)}
   ·
    have yV:n=4:=(by omega);subst yV;have M7:k=⟨1,by decide⟩:=bI (show k.val=1 by omega);subst M7;have yS:=wk ⟨0,by decide⟩ (by decide);have Em:=wk ⟨2,by decide⟩ (by decide);have s4:wt C (L[1]'(by omega)) (L[2]'(by omega))=2:=hk2;let L':List (Fin 4):=if C (L[1]'(by omega)) (L[2]'(by omega))=-2 then L else L.reverse;have sO:L'.Nodup:=(by dsimp[L'];split_ifs;exact qY;exact av qY);have wm:ge C L':=(by dsimp[L'];split_ifs;exact rI;exact mF hC rI);have wn:L'.length=4:=(by dsimp[L'];split_ifs;exact qv;simp[qv]);have En:C (L'[1]'(by omega)) (L'[2]'(by omega))=-2/\C (L'[2]'(by omega)) (L'[1]'(by omega))=-1:=(by dsimp only[L'];split_ifs with hc;{rcases i6 hC s4 with h | h;{exact h};{omega}};{rcases i6 hC s4 with h | h;{exact ft h.1 hc};{simp only[cr,qv];exact⟨h.2,h.1⟩}});have M8:wt C (L'[0]'(by omega)) (L'[1]'(by omega))=1:=(by dsimp only[L'];split_ifs;{exact yS};{simp only[cr,qv];rw[pE];exact Em});have M9:wt C (L'[2]'(by omega)) (L'[3]'(by omega))=1:=(by dsimp only[L'];split_ifs;{exact Em};{simp only[cr,qv];rw[pE];exact yS});let e:Fin 4 ≃ Fin 4:=kY L' sO wn;refine⟨.F4,e,fun a b=>?_⟩
    suffices h:∀x y:Fin 4,C (e.symm x) (e.symm y)=(DT.cartan .F4) x y by
     have h0:=h (e a) (e b);rw[e.symm_apply_apply,e.symm_apply_apply] at h0;exact h0
    intro x y;have vi:=i4 hC M8;have Eo:=i4 hC M9;have rp:∀i j:Fin 4,i≠j->¬(i.val+1=j.val\/j.val+1=i.val)->C (L'[i.val]'(by omega)) (L'[j.val]'(by omega))=0:=(by intro i j pG py;by_contra qm;have pm:gh C (L'[i.val]'(by omega)) (L'[j.val]'(by omega)):= ⟨fun pF=>pG (bI (n7 sO (by omega) (by omega) pF)),qm⟩;exact py ((nD hC L' sO wm wn i j).mp pm));simp only[DT.cartan,DT.rank,e,kZ];by_cases hxy:x=y;{subst hxy;simp only[↓reduceIte,hC.diag]};{simp only[hxy,↓reduceIte];by_cases h12c:x.val=1/\y.val=2;{simp only[h12c,gG,↓reduceIte];exact En.1};{simp only[h12c,↓reduceIte];by_cases hadj_i:x.val+1=y.val\/y.val+1=x.val;{simp only[hadj_i,↓reduceIte];have yT:=x.isLt;have yU:=y.isLt;by_cases h21:x.val=2/\y.val=1;{have qz:L'[x.val]'(by omega)=L'[2]'(by omega):=(by congr 1;omega);have ql:L'[y.val]'(by omega)=L'[1]'(by omega):=(by congr 1;omega);rw[qz,ql];exact En.2};{by_cases h01:x.val=0/\y.val=1;{have qz:L'[x.val]'(by omega)=L'[0]'(by omega):=(by congr 1;omega);have ql:L'[y.val]'(by omega)=L'[1]'(by omega):=(by congr 1;omega);rw[qz,ql];exact vi.1};{by_cases h10:x.val=1/\y.val=0;{have qz:L'[x.val]'(by omega)=L'[1]'(by omega):=(by congr 1;omega);have ql:L'[y.val]'(by omega)=L'[0]'(by omega):=(by congr 1;omega);rw[qz,ql];exact vi.2};{by_cases h23:x.val=2/\y.val=3;{have qz:L'[x.val]'(by omega)=L'[2]'(by omega):=(by congr 1;omega);have ql:L'[y.val]'(by omega)=L'[3]'(by omega):=(by congr 1;omega);rw[qz,ql];exact Eo.1};{have h32:x.val=3/\y.val=2:=(by omega);have qz:L'[x.val]'(by omega)=L'[3]'(by omega):=(by congr 1;omega);have ql:L'[y.val]'(by omega)=L'[2]'(by omega):=(by congr 1;omega);rw[qz,ql];exact Eo.2}}}}};{simp only[hadj_i,↓reduceIte];exact rp x y hxy hadj_i}}}
 ·
  push Not at h2;let e:Fin n ≃ Fin n:=kY L qY qv;refine⟨.A n hC.npos,e,fun a b=>?_⟩
  suffices h:∀x y:Fin n,C (e.symm x) (e.symm y)=(DT.cartan (.A n hC.npos)) x y by
   have h0:=h (e a) (e b);rw[e.symm_apply_apply,e.symm_apply_apply] at h0;exact h0
  intro x y;have yT:=x.isLt;have yU:=y.isLt;simp only[DT.cartan,DT.rank,e,kZ];by_cases hxy:x=y;{subst hxy;simp only[↓reduceIte,hC.diag]}
  ·
   simp only[hxy,↓reduceIte];by_cases h1:x.val+1=y.val;{simp only[h1,true_or,↓reduceIte];have A1:1<=wt C (L[x.val]'(by omega)) (L[x.val+1]'(by omega)):= (pD hC).mpr (mD rI x.val (by omega));have wl:=pA hC (L[x.val]'(by omega)) (L[x.val+1]'(by omega));have rM:=h2 ⟨x.val,by omega⟩;have ti:=h3 ⟨x.val,by omega⟩;dsimp only at rM ti;have rO:wt C (L[x.val]'(by omega)) (L[x.val+1]'(by omega))=1:=(by omega);have ql:L[y.val]'(by omega)=L[x.val+1]'(by omega):=(by congr 1;omega);rw[ql];exact (i4 hC rO).1}
   ·
    by_cases h2':y.val+1=x.val;{simp only[h1,h2',or_true,↓reduceIte];have A1:1<=wt C (L[y.val]'(by omega)) (L[y.val+1]'(by omega)):= (pD hC).mpr (mD rI y.val (by omega));have wl:=pA hC (L[y.val]'(by omega)) (L[y.val+1]'(by omega));have rM:=h2 ⟨y.val,by omega⟩;have ti:=h3 ⟨y.val,by omega⟩;dsimp only at rM ti;have rO:wt C (L[y.val]'(by omega)) (L[y.val+1]'(by omega))=1:=(by omega);have qz:L[x.val]'(by omega)=L[y.val+1]'(by omega):=(by congr 1;omega);rw[qz];exact (i4 hC rO).2}
    ·
     simp only[h1,h2',or_self,↓reduceIte];by_contra qm;have pm:gh C (L[x.val]'(by omega)) (L[y.val]'(by omega)):= ⟨fun pF=>hxy (bI (n7 qY (by omega) (by omega) pF)),qm⟩;rcases (nD hC L qY rI qv x y).mp pm with ha | hb;{exact h1 ha};{exact h2' hb}
lemma oc (hC:gd C) {c u v:Fin n} {A B:List (Fin n)} (yW:A.Nodup) (rZ:B.Nodup) (sP:ge C (c::A)) (vj:ge C (c::B)) (Ep:A.head?=some u) (Er:B.head?=some v) (rq:c∉A) (yX:c∉B) (huv:u≠v): (∀x∈A,x∉B)/\(∀x∈A,∀y∈B,¬gh C x y):=by
 have qU:∀x∈A,x∉B:=by
  intro x qM vk;rcases aV qM with⟨i,hi,rfl⟩;rcases aV vk with⟨j,hj,pF⟩;have hex:∃s:ℕ,∃i' j':ℕ,∃(uf:i'< A.length) (s3:j'< B.length),i'+j'=s/\A[i']'uf=B[j']'s3:=⟨i+j,i,j,hi,hj,rfl,pF.symm⟩
  classical
  rcases cH hex with⟨i',j',uf,s3,hs,sQ⟩;have Ma:3<=i'+j'+2:=(by by_contra hlt;have h00:i'=0/\j'=0:=(by omega);rcases h00 with⟨rfl,rfl⟩;have A2:A[0]'uf=u:=(by rw[dD,bv uf] at Ep;exact cV Ep);have Mb:B[0]'s3=v:=(by rw[dD,bv s3] at Er;exact cV Er);exact huv (A2.symm.trans (sQ.trans Mb)));let m:=i'+j'+2
  let qD:Fin m->Fin n:=fun t=> if h0:t.val=0 then c
   else if h1:t.val<=i'+1 then A[t.val-1]'(by omega)
   else B[i'+j'+1-t.val]'(by omega)
  have pl:Injective qD:=by
   intro p q pJ;dsimp only[qD] at pJ;split_ifs at pJ with Mc hq0 hq1 hp1 Md Me Mf Mg;{exact bI (by omega)};{exact ft (pJ▸bK _) rq};{exact ft (pJ▸bK _) yX};{exact ft (pJ.symm▸bK _) rq}
   ·
    have:=n7 yW (by omega) (by omega) pJ
    exact bI (by omega)
   {exfalso;have Mh:(p.val-1)+(i'+j'+1-q.val)< i'+j':=(by omega);exact cj hex (m:=(p.val-1)+(i'+j'+1-q.val)) (by omega) ⟨p.val-1,i'+j'+1-q.val,by omega,by omega,rfl,pJ⟩};{exact ft (pJ.symm▸bK _) yX};{exfalso;have Mh:(q.val-1)+(i'+j'+1-p.val)< i'+j':=(by omega);exact cj hex (m:=(q.val-1)+(i'+j'+1-p.val)) (by omega) ⟨q.val-1,i'+j'+1-p.val,by omega,by omega,rfl,pJ.symm⟩}
   ·
    have:=n7 rZ (by omega) (by omega) pJ
    exact bI (by omega)
  apply n4 hC Ma qD pl;intro t;have ht:=t.isLt;have qb:∀(u:Fin m),(u.val=0->qD u=c)/\(∀h1:0< u.val,∀h2:u.val<=i'+1,qD u=A[u.val-1]'(by omega))/\(∀h1:i'+1< u.val,qD u=B[i'+j'+1-u.val]'(by omega)):=(by intro u;refine⟨fun h=>by dsimp only[qD];rw[gC h],fun h1 h2=>by dsimp only[qD];rw[gD (by omega),gC h2],fun h1=>by dsimp only[qD];rw[gD (by omega),gD (by omega)]⟩);let t1:Fin m:=⟨(t.val+1)%m,dv _ (by omega)⟩;change gh C (qD t) (qD t1);by_cases ht0:t.val=0;{have rr:t1.val=1:=(by dsimp[t1];rw[ht0];exact bu (by omega));rw[(qb t).1 ht0,(qb t1).2.1 (by omega) (by omega)];have pj:A[t1.val-1]'(by omega)=A[0]'(by omega):=(by congr 1;omega);rw[pj];simpa using mD sP 0 (by simp;omega)};{by_cases ht1:t.val< i'+1;{have rr:t1.val=t.val+1:=bu (by omega);rw[(qb t).2.1 (by omega) (by omega),(qb t1).2.1 (by omega) (by omega)];have pN:=mD sP t.val (by simp;omega);have h1:(c::A)[t.val]'(by simp;omega)=A[t.val-1]'(by omega):=(by rcases dz ht0 with⟨k,hk⟩;simp[hk]);have h2:(c::A)[t.val+1]'(by simp;omega)=A[t1.val-1]'(by omega):=(by simp only[cv];congr 1;omega);rwa[h1,h2] at pN};{by_cases ht2:t.val=i'+1;{by_cases hj0:j'=0;{have rr:t1.val=0:=(by dsimp[t1];have wo:t.val+1=m:=(by omega);rw[wo,cq]);rw[(qb t).2.1 (by omega) (by omega),(qb t1).1 rr];have pj:A[t.val-1]'(by omega)=A[i']'uf:=(by congr 1;omega);rw[pj,sQ];have A3:B[j']'s3=B[0]'(by omega):=(by congr 1);rw[A3];exact gj hC (by simpa using mD vj 0 (by simp;omega))};{have rr:t1.val=i'+2:=(by dsimp[t1];rw[ht2];exact bu (by omega));rw[(qb t).2.1 (by omega) (by omega),(qb t1).2.2 (by omega)];have A4:A[t.val-1]'(by omega)=A[i']'uf:=(by congr 1;omega);rw[A4,sQ];have pN:=mD vj j' (by simp;omega);have h1:(c::B)[j']'(by simp;omega)=B[i'+j'+1-t1.val]'(by omega):=(by rcases dz hj0 with⟨k,hk⟩;simp only[hk,cv];congr 1;omega);have h2:(c::B)[j'+1]'(by simp;omega)=B[j']'s3:=rfl;rw[h1,h2] at pN;exact gj hC pN}};{by_cases ht3:t.val+1< m;{have rr:t1.val=t.val+1:=bu ht3;rw[(qb t).2.2 (by omega),(qb t1).2.2 (by omega)];let pP:=i'+j'+1-t1.val;have pN:=mD vj (pP+1) (by simp;omega);have h1:(c::B)[pP+1]'(by simp;omega)=B[pP]'(by omega):=rfl;have h2:(c::B)[pP+1+1]'(by simp;omega)=B[i'+j'+1-t.val]'(by omega):=(by simp only[cv];congr 1;omega);rw[h1,h2] at pN;exact gj hC pN};{have rr:t1.val=0:=(by dsimp[t1];have wo:t.val+1=m:=(by omega);rw[wo,cq]);rw[(qb t).2.2 (by omega),(qb t1).1 rr];have pj:B[i'+j'+1-t.val]'(by omega)=B[0]'(by omega):=(by congr 1;omega);rw[pj];exact gj hC (by simpa using mD vj 0 (by simp;omega))}}}}
 refine⟨qU,fun x qM y vl pm=>?_⟩;rcases aV qM with⟨i,hi,rfl⟩;rcases aV vl with⟨j,hj,rfl⟩;let m:=i+j+3
 let qD:Fin m->Fin n:=fun t=> if h0:t.val=0 then c
  else if h1:t.val<=i+1 then A[t.val-1]'(by omega)
  else B[i+j+2-t.val]'(by omega)
 have pl:Injective qD:=by
  intro p q pJ;dsimp only[qD] at pJ;split_ifs at pJ with Mc hq0 hq1 hp1 Md Me Mf Mg;{exact bI (by omega)};{exact ft (pJ▸bK _) rq};{exact ft (pJ▸bK _) yX};{exact ft (pJ.symm▸bK _) rq}
  ·
   have:=n7 yW (by omega) (by omega) pJ
   exact bI (by omega)
  {exact ft (pJ.symm▸bK _) (qU _ (bK _))};{exact ft (pJ.symm▸bK _) yX};{exact ft (pJ▸bK _) (qU _ (bK _))}
  ·
   have:=n7 rZ (by omega) (by omega) pJ
   exact bI (by omega)
 apply n4 hC (by omega:3<=m) qD pl;intro t;have ht:=t.isLt;have qb:∀(u:Fin m),(u.val=0->qD u=c)/\(∀h1:0< u.val,∀h2:u.val<=i+1,qD u=A[u.val-1]'(by omega))/\(∀h1:i+1< u.val,qD u=B[i+j+2-u.val]'(by omega)):=(by intro u;refine⟨fun h=>by dsimp only[qD];rw[gC h],fun h1 h2=>by dsimp only[qD];rw[gD (by omega),gC h2],fun h1=>by dsimp only[qD];rw[gD (by omega),gD (by omega)]⟩);let t1:Fin m:=⟨(t.val+1)%m,dv _ (by omega)⟩;change gh C (qD t) (qD t1);by_cases ht0:t.val=0;{have rr:t1.val=1:=(by dsimp[t1];rw[ht0];exact bu (by omega));rw[(qb t).1 ht0,(qb t1).2.1 (by omega) (by omega)];have pj:A[t1.val-1]'(by omega)=A[0]'(by omega):=(by congr 1;omega);rw[pj];simpa using mD sP 0 (by simp;omega)};{by_cases ht1:t.val< i+1;{have rr:t1.val=t.val+1:=bu (by omega);rw[(qb t).2.1 (by omega) (by omega),(qb t1).2.1 (by omega) (by omega)];have pN:=mD sP t.val (by simp;omega);have h1:(c::A)[t.val]'(by simp;omega)=A[t.val-1]'(by omega):=(by rcases dz ht0 with⟨k,hk⟩;simp[hk]);have h2:(c::A)[t.val+1]'(by simp;omega)=A[t1.val-1]'(by omega):=(by simp only[cv];congr 1;omega);rwa[h1,h2] at pN};{by_cases ht2:t.val=i+1;{have rr:t1.val=i+2:=(by dsimp[t1];rw[ht2];exact bu (by omega));rw[(qb t).2.1 (by omega) (by omega),(qb t1).2.2 (by omega)];have A4:A[t.val-1]'(by omega)=A[i]'hi:=(by congr 1;omega);have A3:B[i+j+2-t1.val]'(by omega)=B[j]'hj:=(by congr 1;omega);rw[A4,A3];exact pm};{by_cases ht3:t.val+1< m;{have rr:t1.val=t.val+1:=bu ht3;rw[(qb t).2.2 (by omega),(qb t1).2.2 (by omega)];let pP:=i+j+2-t1.val;have pN:=mD vj (pP+1) (by simp;omega);have h1:(c::B)[pP+1]'(by simp;omega)=B[pP]'(by omega):=rfl;have h2:(c::B)[pP+1+1]'(by simp;omega)=B[i+j+2-t.val]'(by omega):=(by simp only[cv];congr 1;omega);rw[h1,h2] at pN;exact gj hC pN};{have rr:t1.val=0:=(by dsimp[t1];have wo:t.val+1=m:=(by omega);rw[wo,cq]);rw[(qb t).2.2 (by omega),(qb t1).1 rr];have pj:B[i+j+2-t.val]'(by omega)=B[0]'(by omega):=(by congr 1;omega);rw[pj];exact gj hC (by simpa using mD vj 0 (by simp;omega))}}}}
lemma ob {α:Type*} (L1 L2 L3:List α): ∃(X Y Z:List α),X.length<=Y.length/\Y.length<=Z.length/\((X=L1/\Y=L2/\Z=L3)\/(X=L1/\Y=L3/\Z=L2)\/(X=L2/\Y=L1/\Z=L3)\/(X=L2/\Y=L3/\Z=L1)\/(X=L3/\Y=L1/\Z=L2)\/(X=L3/\Y=L2/\Z=L1)):=by by_cases s4:L1.length<=L2.length;{by_cases h23:L2.length<=L3.length;{exact⟨L1,L2,L3,s4,h23,inl ⟨rfl,rfl,rfl⟩⟩};{by_cases wp:L1.length<=L3.length;{exact⟨L1,L3,L2,wp,by omega,inr (inl ⟨rfl,rfl,rfl⟩)⟩};{exact⟨L3,L1,L2,by omega,s4,inr (inr (inr (inr (inl ⟨rfl,rfl,rfl⟩))))⟩}}};{by_cases wp:L1.length<=L3.length;{exact⟨L2,L1,L3,by omega,wp,inr (inr (inl ⟨rfl,rfl,rfl⟩))⟩};{by_cases h23:L2.length<=L3.length;{exact⟨L2,L3,L1,h23,by omega,inr (inr (inr (inl ⟨rfl,rfl,rfl⟩)))⟩};{exact⟨L3,L2,L1,by omega,by omega,inr (inr (inr (inr (inr ⟨rfl,rfl,rfl⟩))))⟩}}}
lemma iF (hC:gd C) (c:Fin n) (X Y Z:List (Fin n)) (tj:∀i j:Fin n,gh C i j->C i j=-1) (sR:X.Nodup) (qn:Y.Nodup) (pv:Z.Nodup) (sm:ge C (c::X)) (rP:ge C (c::Y)) (r0:ge C (c::Z)) (rJ:c∉X) (qR:c∉Y) (q3:c∉Z) (rK:∀x∈X,x∉Y) (r6:∀x∈X,x∉Z) (q6:∀y∈Y,y∉Z) (uo:∀x∈X,∀y∈Y,¬gh C x y) (up:∀x∈X,∀z∈Z,¬gh C x z) (tk:∀y∈Y,∀z∈Z,¬gh C y z) (yY:X.length=1) (Es:Y.length=2) (Mi:2<=Z.length) (Et:Z.length<=4) (yZ:1+X.length+Y.length+Z.length=n) (ps:∀(A:List (Fin n)),A.Nodup->ge C (c::A)→ c∉A->∀(i j:ℕ) (hi:i< A.length) (hj:j< A.length),(gh C c A[i]↔i=0)/\(gh C A[i] A[j]↔i+1=j\/j+1=i)): ∃(T:DT) (e:Fin n ≃ Fin T.rank),∀i j,C i j=T.cartan (e i) (e j):=by
 let L:List (Fin n):=Y[1]'(by omega)::Y[0]'(by omega)::c::(Z++[X[0]'(by omega)]);have qv:L.length=n:=by simp[L];omega
 have qY:L.Nodup:=by
  have A5:Y[1]'(by omega)≠Y[0]'(by omega):=fun h=>by
   have:=n7 qn (by omega) (by omega) h;omega
  have A6:Y[1]'(by omega)≠c:=fun h=>qR (h▸bK _);have wq:Y[0]'(by omega)≠c:=fun h=>qR (h▸bK _);have wr:c≠X[0]'(by omega):=fun h=>rJ (h▸bK _);have Mj:Y[1]'(by omega)≠X[0]'(by omega):=fun h=>rK _ (bK _) (h▸bK _);have Mk:Y[0]'(by omega)≠X[0]'(by omega):=fun h=>rK _ (bK _) (h▸bK _);simp only[L,e5,bl,ea,da,gF,gE]
  refine⟨⟨A5,A6,fun h=>q6 _ (bK _) h,Mj⟩,⟨wq,fun h=>q6 _ (bK _) h,Mk⟩,⟨q3,wr⟩,bF ⟨pv,eX _,fun a ha b hb h=>by
    rw[bD hb] at h;exact r6 _ (bK _) (h▸ha)⟩⟩
 have Eu:∀(k:ℕ) (hk:k+3< L.length),L[k+3]'hk=(Z++[X[0]'(by omega)])[k]'(by
    have uq:L.length=(Z++[X[0]'(by omega)]).length+3:=rfl
    omega):=fun _ _=>rfl
 have ws:∀(t:ℕ) (ht:t< n),(t=0->L[t]'(by omega)=Y[1]'(by omega))/\(t=1->L[t]'(by omega)=Y[0]'(by omega))/\(t=2->L[t]'(by omega)=c)/\(∀(h1:3<=t) (h2:t< n-1),L[t]'(by omega)=Z[t-3]'(by omega))/\(t=n-1->L[t]'(by omega)=X[0]'(by omega)):=(by intro t ht;refine⟨fun h=>by subst h;rfl,fun h=>by subst h;rfl,fun h=>by subst h;rfl,fun h1 h2=>?_,fun h=>?_⟩;{have pn:L[t]'(by omega)=L[(t-3)+3]'(by omega):=(by congr 1;omega);rw[pn,Eu,dY (by omega)]};{have pn:L[t]'(by omega)=L[Z.length+3]'(by omega):=(by congr 1;omega);rw[pn,Eu,cs le_rfl];simp only[ci];rfl});have wq:gh C c (Y[0]'(by omega)):=(ps Y qn rP qR 0 0 (by omega) (by omega)).1.mpr rfl;have A6:¬gh C c (Y[1]'(by omega)):=(by rw[(ps Y qn rP qR 1 0 (by omega) (by omega)).1];omega);have A5:gh C (Y[0]'(by omega)) (Y[1]'(by omega)):=(ps Y qn rP qR 0 1 (by omega) (by omega)).2.mpr (inl rfl);have wr:gh C c (X[0]'(by omega)):=(ps X sR sm rJ 0 0 (by omega) (by omega)).1.mpr rfl;have va:∀(x y:Fin n),x.val< y.val->(gh C (L[x.val]'(by omega)) (L[y.val]'(by omega)) ↔ ((x.val+1=y.val/\y.val< n-1)\/(y.val+1=x.val/\x.val< n-1))\/((x.val=2/\y.val=n-1)\/(y.val=2/\x.val=n-1))):=(by intro x y hlt;have gx:=ws x.val x.isLt;have gy:=ws y.val y.isLt;have yT:=x.isLt;have yU:=y.isLt;by_cases hx0:x.val=0;{rw[gx.1 hx0];by_cases hy1:y.val=1;{rw[gy.2.1 hy1];simp only[gj hC A5,fe];omega};{by_cases hy2:y.val=2;{rw[gy.2.2.1 hy2];have py:¬gh C (Y[1]'(by omega)) c:=fun h=>A6 (gj hC h);simp only[py,fd];omega};{by_cases hyZ:y.val< n-1;{rw[gy.2.2.2.1 (by omega) hyZ];have py:=tk _ (bK (by omega:1< Y.length)) _ (bK (by omega:y.val-3< Z.length));simp only[py,fd];omega};{rw[gy.2.2.2.2 (by omega)];have py:¬gh C (Y[1]'(by omega)) (X[0]'(by omega)):= fun h=>uo _ (bK _) _ (bK _) (gj hC h);simp only[py,fd];omega}}}};{by_cases hx1:x.val=1;{rw[gx.2.1 hx1];by_cases hy2:y.val=2;{rw[gy.2.2.1 hy2];simp only[gj hC wq,fe];omega};{by_cases hyZ:y.val< n-1;{rw[gy.2.2.2.1 (by omega) hyZ];have py:=tk _ (bK (by omega:0< Y.length)) _ (bK (by omega:y.val-3< Z.length));simp only[py,fd];omega};{rw[gy.2.2.2.2 (by omega)];have py:¬gh C (Y[0]'(by omega)) (X[0]'(by omega)):= fun h=>uo _ (bK _) _ (bK _) (gj hC h);simp only[py,fd];omega}}};{by_cases hx2:x.val=2;{rw[gx.2.2.1 hx2];by_cases hyZ:y.val< n-1;{rw[gy.2.2.2.1 (by omega) hyZ,(ps Z pv r0 q3 (y.val-3) 0 (by omega) (by omega)).1];omega};{rw[gy.2.2.2.2 (by omega)];simp only[wr,fe];omega}};{rw[gx.2.2.2.1 (by omega) (by omega)];by_cases hyZ:y.val< n-1;{rw[gy.2.2.2.1 (by omega) hyZ,(ps Z pv r0 q3 (x.val-3) (y.val-3) (by omega) (by omega)).2];omega};{rw[gy.2.2.2.2 (by omega)];have py:¬gh C (Z[x.val-3]'(by omega)) (X[0]'(by omega)):= fun h=>up _ (bK _) _ (bK _) (gj hC h);simp only[py,fd];omega}}}});have Ml:∀(x y:Fin n),x≠y->(gh C (L[x.val]'(by omega)) (L[y.val]'(by omega)) ↔ ((x.val+1=y.val/\y.val< n-1)\/(y.val+1=x.val/\x.val< n-1))\/((x.val=2/\y.val=n-1)\/(y.val=2/\x.val=n-1))):=(by intro x y hxy;rcases lt_or_gt_of_ne (c6 hxy) with hlt | hgt;{exact va x y hlt};{have rn:=va y x hgt;constructor;{intro h;rcases rn.mp (gj hC h) with (ha | hb) | (hc | hd);{exact inl (inr ha)};{exact inl (inl hb)};{exact inr (inr hc)};{exact inr (inl hd)}};{intro h;apply gj hC;apply rn.mpr;rcases h with (ha | hb) | (hc | hd);{exact inl (inr ha)};{exact inl (inl hb)};{exact inr (inr hc)};{exact inr (inl hd)}}});let e:Fin n ≃ Fin n:=kY L qY qv
 have A7:∀x y:Fin n,C (e.symm x) (e.symm y)=if x=y then 2
   else if (x.val+1=y.val/\y.val< n-1)\/(y.val+1=x.val/\x.val< n-1) then -1
   else if (x.val=2/\y.val=n-1)\/(y.val=2/\x.val=n-1) then -1
   else 0:=by
  intro x y;simp only[e,kZ];by_cases hxy:x=y;{subst hxy;simp[hC.diag]}
  ·
   simp only[hxy,↓reduceIte];have A8:L[x.val]'(by omega)≠L[y.val]'(by omega):=fun pF=> hxy (bI (n7 qY (by omega) (by omega) pF));have ha:=Ml x y hxy;split_ifs with h1 h2;{exact tj _ _ (ha.mpr (inl h1))};{exact tj _ _ (ha.mpr (inr h2))};{by_contra qm;rcases ha.mp ⟨A8,qm⟩ with h | h;{ exact h1 h };{ exact h2 h }}
 have Mm:Z.length=2\/Z.length=3\/Z.length=4:=(by omega);rcases Mm with Zj | Mn | hZ4;{have Mo:n=6:=(by omega);subst Mo;exact⟨.E6,e,fun a b=>by have h0:=A7 (e a) (e b);rw[e.symm_apply_apply,e.symm_apply_apply] at h0;exact h0⟩};{have Mp:n=7:=(by omega);subst Mp;exact⟨.E7,e,fun a b=>by have h0:=A7 (e a) (e b);rw[e.symm_apply_apply,e.symm_apply_apply] at h0;exact h0⟩};{have Mq:n=8:=(by omega);subst Mq;exact⟨.E8,e,fun a b=>by have h0:=A7 (e a) (e b);rw[e.symm_apply_apply,e.symm_apply_apply] at h0;exact h0⟩}
lemma iE (hC:gd C) (c:Fin n) (tj:∀i j:Fin n,gh C i j->C i j=-1) (X Y Z:List (Fin n)) (sR:X.Nodup) (qn:Y.Nodup) (pv:Z.Nodup) (sm:ge C (c::X)) (rP:ge C (c::Y)) (r0:ge C (c::Z)) (rJ:c∉X) (qR:c∉Y) (q3:c∉Z) (rK:∀x∈X,x∉Y) (r6:∀x∈X,x∉Z) (q6:∀y∈Y,y∉Z) (uo:∀x∈X,∀y∈Y,¬gh C x y) (up:∀x∈X,∀z∈Z,¬gh C x z) (tk:∀y∈Y,∀z∈Z,¬gh C y z) (yY:X.length=1) (hYeq1:Y.length=1) (Ev:1<=Z.length) (yZ:1+X.length+Y.length+Z.length=n) (ps:∀(A:List (Fin n)),A.Nodup->ge C (c::A)→ c∉A->∀(i j:ℕ) (hi:i< A.length) (hj:j< A.length),(gh C c A[i]↔i=0)/\(gh C A[i] A[j]↔i+1=j\/j+1=i)): ∃(T:DT) (e:Fin n ≃ Fin T.rank),∀i j,C i j=T.cartan (e i) (e j):=by
 have yV:4<=n:=(by omega);let L:List (Fin n):=Z.reverse++[c,X[0]'(by omega),Y[0]'(by omega)];have qv:L.length=n:=by simp[L];omega
 have qY:L.Nodup:=by
  rw[e6];refine⟨av pv,?_,?_⟩;{have Mr:X[0]'(by omega)≠Y[0]'(by omega):=fun h=>rK _ (bK _) (h.symm▸bK _);have wr:c≠X[0]'(by omega):=fun h=>rJ (h▸bK _);have wq:c≠Y[0]'(by omega):=fun h=>qR (h▸bK _);simp[wr,wq,Mr]}
  ·
   intro a ha b hb;simp only[List.mem_reverse] at ha;simp only[bl,da,gF] at hb;rcases hb with rfl | rfl | rfl;{exact fun h=>q3 (h▸ha)};{exact fun h=>r6 _ (bK _) (h▸ha)};{exact fun h=>q6 _ (bK _) (h▸ha)}
 let e:Fin n ≃ Fin n:=kY L qY qv;refine⟨.D n yV,e,fun a b=>?_⟩
 suffices h:∀x y:Fin n,C (e.symm x) (e.symm y)=(DT.cartan (.D n yV)) x y by
  have h0:=h (e a) (e b);rw[e.symm_apply_apply,e.symm_apply_apply] at h0;exact h0
 intro x y;have yT:=x.isLt;have yU:=y.isLt;simp only[DT.cartan,DT.rank,e,kZ];by_cases hxy:x=y;{subst hxy;simp only[↓reduceIte,hC.diag]}
 ·
  simp only[hxy,↓reduceIte];have A8:L[x.val]'(by omega)≠L[y.val]'(by omega):=fun pF=> hxy (bI (n7 qY (by omega) (by omega) pF));have ws:∀(t:ℕ) (ht:t< n),(∀h1:t< Z.length,L[t]'(by omega)=Z[Z.length-1-t]'(by omega))/\(t=n-3->L[t]'(by omega)=c)/\(t=n-2->L[t]'(by omega)=X[0]'(by omega))/\(t=n-1->L[t]'(by omega)=Y[0]'(by omega)):=(by intro t ht;refine⟨fun h1=>?_,fun h2=>?_,fun h3=>?_,fun h4=>?_⟩;{dsimp only[L];rw[dY (by simp;omega),cr]};{dsimp only[L];rw[cs (by simp;omega)];have pK:t-Z.reverse.length=0:=(by simp;omega);simp only[pK,eb]};{dsimp only[L];rw[cs (by simp;omega)];have pK:t-Z.reverse.length=1:=(by simp;omega);simp only[pK,cv,eb]};{dsimp only[L];rw[cs (by simp;omega)];have pK:t-Z.reverse.length=2:=(by simp;omega);simp only[pK,cv,eb]})
  have A9:gh C (L[x.val]'(by omega)) (L[y.val]'(by omega)) ↔ ((x.val+1=y.val/\y.val+1< n)\/(y.val+1=x.val/\x.val+1< n))\/((x.val+3=n/\y.val+1=n)\/(y.val+3=n/\x.val+1=n)):=by
   have sS:=ws x.val x.isLt;have sT:=ws y.val y.isLt;by_cases hxZ:x.val< Z.length<;>by_cases hyZ:y.val< Z.length;{rw[sS.1 hxZ,sT.1 hyZ,(ps Z pv r0 q3 _ _ (by omega) (by omega)).2];omega}
   ·
    rw[sS.1 hxZ];by_cases ya:y.val=n-3
    ·
     rw[sT.2.1 ya]
     have:=(ps Z pv r0 q3 (Z.length-1-x.val) 0 (by omega) (by omega)).1
     have rn:gh C (Z[Z.length-1-x.val]'(by omega)) c↔gh C c (Z[Z.length-1-x.val]'(by omega)):= ⟨gj hC,gj hC⟩;rw[rn,this];omega
    {by_cases hy2:y.val=n-2;{rw[sT.2.2.1 hy2];have py:¬gh C (Z[Z.length-1-x.val]'(by omega)) (X[0]'(by omega)):= fun h=>up _ (bK _) _ (bK _) (gj hC h);simp only[py,fd];omega};{have hy1:y.val=n-1:=(by omega);rw[sT.2.2.2 hy1];have py:¬gh C (Z[Z.length-1-x.val]'(by omega)) (Y[0]'(by omega)):= fun h=>tk _ (bK _) _ (bK _) (gj hC h);simp only[py,fd];omega}}
   {rw[sT.1 hyZ];by_cases tF:x.val=n-3;{rw[sS.2.1 tF];rw[(ps Z pv r0 q3 (Z.length-1-y.val) 0 (by omega) (by omega)).1];omega};{by_cases hx2:x.val=n-2;{rw[sS.2.2.1 hx2];have py:=up _ (bK (by omega:0< X.length)) _ (bK (by omega:Z.length-1-y.val< Z.length));simp only[py,fd];omega};{have hx1:x.val=n-1:=(by omega);rw[sS.2.2.2 hx1];have py:=tk _ (bK (by omega:0< Y.length)) _ (bK (by omega:Z.length-1-y.val< Z.length));simp only[py,fd];omega}}}
   ·
    have Ms:x.val=n-3\/x.val=n-2\/x.val=n-1:=(by omega);have Mt:y.val=n-3\/y.val=n-2\/y.val=n-1:=(by omega);have rs:gh C c (X[0]'(by omega)):=(ps X sR sm rJ 0 0 (by omega) (by omega)).1.mpr rfl;have vn:gh C c (Y[0]'(by omega)):=(ps Y qn rP qR 0 0 (by omega) (by omega)).1.mpr rfl;have Ew:¬gh C (X[0]'(by omega)) (Y[0]'(by omega)):=uo _ (bK _) _ (bK _);rcases Ms with tF | hx2 | hx1<;>rcases Mt with ya | hy2 | hy1;{exact ft (bI (by omega)) hxy};{rw[sS.2.1 tF,sT.2.2.1 hy2];simp only[rs,fe];omega};{rw[sS.2.1 tF,sT.2.2.2 hy1];simp only[vn,fe];omega};{rw[sS.2.2.1 hx2,sT.2.1 ya];simp only[gj hC rs,fe];omega};{exact ft (bI (by omega)) hxy};{rw[sS.2.2.1 hx2,sT.2.2.2 hy1];simp only[Ew,fd];omega};{rw[sS.2.2.2 hx1,sT.2.1 ya];simp only[gj hC vn,fe];omega};{rw[sS.2.2.2 hx1,sT.2.2.1 hy2];simp only[show ¬gh C (Y[0]'(by omega)) (X[0]'(by omega)) from fun h=>Ew (gj hC h),fd];omega};{exact ft (bI (by omega)) hxy}
  split_ifs with h1 h2;{exact tj _ _ (A9.mpr (inl h1))};{exact tj _ _ (A9.mpr (inr h2))};{by_contra qm;have pm:gh C (L[x.val]'(by omega)) (L[y.val]'(by omega)):=⟨A8,qm⟩;rcases A9.mp pm with ha | hb;{exact h1 ha};{exact h2 hb}}
lemma iD (hC:gd C) (c:Fin n) (hc:(mu C c).card=3): ∃(T:DT) (e:Fin n ≃ Fin T.rank),∀i j,C i j=T.cartan (e i) (e j):=by
 have th:∀w:Fin n,w≠c->(mu C w).card<=2:=(by intro w Mu;have pH:=ic hC w;have hne:(mu C w).card≠3:=fun h3=>Mu (gl hC h3 hc);omega)
 have tj:∀i j:Fin n,gh C i j->C i j=-1:=by
  intro i j pm;have hpos:1<=wt C i j:=(pD hC).mpr pm;have wl:wt C i j<=3:=pA hC i j;have rM:wt C i j≠2:=fun h2=>mz hC hc h2
  have ti:wt C i j≠3:=by
   intro h3
   have wj:=iG hC {i,j} (by simp) fun u hu v huv=>(by simp only[bx,bX] at hu ⊢;rcases hu with rfl | rfl;{exact inr (n5 hC h3 huv)};{exact inl (n5 hC (by rw[pE];exact h3) huv)})
   have hcard:=fh Finset.card wj;have Mv:({i,j}:O (Fin n)).card<=2:=Finset.card_le_two
   have ur:(mu C c).card< n:=by
    have pK:mu C c⊆univ.erase c:=fun x hx=> aB ⟨(mU.mp hx).1.symm,bH _⟩
    have:=c5 pK
    simp[bw] at this;omega
   simp at hcard;omega
  exact (i4 hC (by omega)).1
 rcases kf hc with⟨u1,u2,u3,s4,wp,h23,yb⟩;have qe:gh C c u1:=mU.mp (by rw[yb];simp);have rA:gh C c u2:=mU.mp (by rw[yb];simp);have wu:gh C c u3:=mU.mp (by rw[yb];simp);rcases kc hC qe th with⟨L1,sU,tl,hh1,r5,Mw⟩;rcases kc hC rA th with⟨L2,pV,tm,Ex,qa,Mx⟩;rcases kc hC wu th with⟨L3,sV,tn,Ey,sW,My⟩;rcases ob L1 L2 L3 with⟨X,Y,Z,hXY,hYZ,Mz⟩
 have N0:X.Nodup/\Y.Nodup/\Z.Nodup/\ge C (c::X)/\ge C (c::Y)/\ge C (c::Z)/\1<=X.length/\1<=Y.length/\1<=Z.length/\c∉X/\c∉Y/\c∉Z/\(∀x∈X,x∉Y)/\(∀x∈X,x∉Z)/\(∀y∈Y,y∉Z)/\(∀x∈X,∀y∈Y,¬gh C x y)/\(∀x∈X,∀z∈Z,¬gh C x z)/\(∀y∈Y,∀z∈Z,¬gh C y z)/\1+X.length+Y.length+Z.length=n:=by
  have sn:=oc hC sU pV tl tm hh1 Ex r5 qa s4;have tp:=oc hC sU sV tl tn hh1 Ey r5 sW wp;have tq:=oc hC pV sV tm tn Ex Ey qa sW h23;have hlen1:1<=L1.length:=(by cases L1<;>simp_all);have qP:1<=L2.length:=(by cases L2<;>simp_all);have uq:1<=L3.length:=(by cases L3<;>simp_all);have N1:({c}∪L1.toFinset∪L2.toFinset∪L3.toFinset:O (Fin n))=univ:=(by apply iG hC _ (by simp);intro u hu z hz;simp only[bS,bX,e3] at hu ⊢;rcases hu with ((rfl | h1) | h2) | h3;{have Ez:z∈({u1,u2,u3}:O (Fin n)):=(by rw[<-yb];exact mU.mpr hz);simp only[bx,bX] at Ez;rcases Ez with rfl | rfl | rfl;{left;left;right;cases L1<;>simp_all};{left;right;cases L2<;>simp_all};{right;cases L3<;>simp_all}};{rcases Mw u h1 z hz with rfl | hz1<;>tauto};{rcases Mx u h2 z hz with rfl | N2<;>tauto};{rcases My u h3 z hz with rfl | hz3<;>tauto});have Zk:1+L1.length+L2.length+L3.length=n:=(by have F2:=fh Finset.card N1;have N3:Disjoint ({c}:O (Fin n)) L1.toFinset:=(by simp[r5]);have N4:Disjoint ({c}∪L1.toFinset) L2.toFinset:=(by rw[bd];intro x hx1 hx2;rw[e3] at hx2;rcases aC hx1 with Aa | Ab;{exact qa (aU Aa▸hx2)};{exact sn.1 x (aJ Ab) hx2});have N5:Disjoint ({c}∪L1.toFinset∪L2.toFinset) L3.toFinset:=(by rw[bd];intro x hx1 tF;rw[e3] at tF;rcases aC hx1 with N6 | N7;{rcases aC N6 with Aa | Ab;{exact sW (aU Aa▸tF)};{exact tp.1 x (aJ Ab) tF}};{exact tq.1 x (aJ N7) tF});rw[be N5,be N4,be N3,cC,ct sU,ct pV,ct sV,bj,bk] at F2;exact F2)
  have tC:∀{A B:List (Fin n)},((∀x∈A,x∉B)/\(∀x∈A,∀y∈B,¬gh C x y))->(∀y∈B,y∉A)/\(∀y∈B,∀x∈A,¬gh C y x):=fun h=> ⟨fun y hy hx=>h.1 y hx hy,fun y hy x hx ha=>h.2 x hx y hy (gj hC ha)⟩;have vo:=tC sn;have vp:=tC tp;have vq:=tC tq;rcases Mz with⟨rfl,rfl,rfl⟩ |⟨rfl,rfl,rfl⟩ |⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |⟨rfl,rfl,rfl⟩ |⟨rfl,rfl,rfl⟩;{exact⟨sU,pV,sV,tl,tm,tn,hlen1,qP,uq,r5,qa,sW,sn.1,tp.1,tq.1,sn.2,tp.2,tq.2,by omega⟩};{exact⟨sU,sV,pV,tl,tn,tm,hlen1,uq,qP,r5,sW,qa,tp.1,sn.1,vq.1,tp.2,sn.2,vq.2,by omega⟩};{exact⟨pV,sU,sV,tm,tl,tn,qP,hlen1,uq,qa,r5,sW,vo.1,tq.1,tp.1,vo.2,tq.2,tp.2,by omega⟩};{exact⟨pV,sV,sU,tm,tn,tl,qP,uq,hlen1,qa,sW,r5,tq.1,vo.1,vp.1,tq.2,vo.2,vp.2,by omega⟩};{exact⟨sV,sU,pV,tn,tl,tm,uq,hlen1,qP,sW,r5,qa,vp.1,vq.1,sn.1,vp.2,vq.2,sn.2,by omega⟩};{exact⟨sV,pV,sU,tn,tm,tl,uq,qP,hlen1,sW,qa,r5,vq.1,vp.1,vo.1,vq.2,vp.2,vo.2,by omega⟩}
 rcases N0 with⟨sR,qn,pv,sm,rP,r0,hX1,hY1,Ev,rJ,qR,q3,rK,r6,q6,uo,up,tk,yZ⟩
 have ps:∀(A:List (Fin n)),A.Nodup->ge C (c::A)→ c∉A->∀(i j:ℕ) (hi:i< A.length) (hj:j< A.length),(gh C c A[i]↔i=0)/\(gh C A[i] A[j]↔i+1=j\/j+1=i):=by
  intro A yW sP rq i j hi hj;have Ac:(c::A).Nodup:=ak ⟨rq,yW⟩;constructor
  ·
   constructor
   ·
    intro h;by_contra hi0
    have:=nE hC Ac sP (i:=0) (j:=i+1) (by simp) (by simp;omega) (by omega) (by simpa using h)
    exact this
   {rintro rfl;simpa using mD sP 0 (by simp;omega)}
  {constructor;{intro h;by_cases pG:i=j;{subst pG;exact ft h (gi _)};{rcases f3 pG with hlt | hgt;{by_cases h1:i+1=j;{exact inl h1};{exact False.elim (nE hC Ac sP (i:=i+1) (j:=j+1) (by simp;omega) (by simp;omega) (by omega) (by simpa using h))}};{by_cases h1:j+1=i;{exact inr h1};{exact False.elim (nE hC Ac sP (i:=j+1) (j:=i+1) (by simp;omega) (by simp;omega) (by omega) (by simpa using gj hC h))}}}};{rintro (rfl|rfl);{have pN:=mD sP (i+1) (by simp;omega);have h1:(c::A)[i+1]'(by simp;omega)=A[i]:=rfl;have h2:(c::A)[i+1+1]'(by simp;omega)=A[i+1]:=rfl;rwa[h1,h2] at pN};{have pN:=mD sP (j+1) (by simp;omega);have h1:(c::A)[j+1]'(by simp;omega)=A[j]:=rfl;have h2:(c::A)[j+1+1]'(by simp;omega)=A[j+1]:=rfl;exact gj hC (by rwa[h1,h2] at pN)}}}
 have yY:X.length=1:=(by by_contra hne;have hX2:2<=X.length:=(by omega);have N8:2<=Y.length:=(by omega);have Mi:2<=Z.length:=(by omega);let W:List (Fin n):=[c,X[0]'(by omega),X[1]'(by omega),Y[0]'(by omega),Y[1]'(by omega),Z[0]'(by omega),Z[1]'(by omega)];have F3:W.length=7:=rfl;have wv:W.Nodup:=(by have qf:∀{A:List (Fin n)} (_:A.Nodup) {i j:ℕ} (hi:i< A.length) (hj:j< A.length),i≠j->A[i]'hi≠A[j]'hj:=(by intro A pa i j hi hj pG h;exact pG (n7 pa hi hj h));have q7:∀{A:List (Fin n)} (_:c∉A) {i:ℕ} (hi:i< A.length),c≠A[i]'hi:=(by intro A hc i hi h;exact hc (h▸bK hi));have pV:∀{A B:List (Fin n)} (_:∀a∈A,a∉B) {i j:ℕ} (hi:i< A.length) (hj:j< B.length),A[i]'hi≠B[j]'hj:=(by intro A B hd i j hi hj h;exact hd _ (bK hi) (h▸bK hj));simp only[W,e5,bl,da,gF,gE,not_false_eq_true,e7,and_true];refine⟨⟨q7 rJ _,q7 rJ _,q7 qR _,q7 qR _,q7 q3 _,q7 q3 _⟩,⟨qf sR _ _ (by omega),pV rK _ _,pV rK _ _,pV r6 _ _,pV r6 _ _⟩,⟨pV rK _ _,pV rK _ _,pV r6 _ _,pV r6 _ _⟩,⟨qf qn _ _ (by omega),pV q6 _ _,pV q6 _ _⟩,⟨pV q6 _ _,pV q6 _ _⟩,qf pv _ _ (by omega)⟩);let v:Fin 7->Fin n:=fun t=>W[t.val]'(by omega);have hv:Injective v:=fun a b hab=>bI (n7 wv (by omega) (by omega) hab);have qQ:v 0=c:=rfl;have pw:v 1=X[0]'(by omega):=rfl;have qZ:v 2=X[1]'(by omega):=rfl;have tG:v 3=Y[0]'(by omega):=rfl;have vr:v 4=Y[1]'(by omega):=rfl;have so:v 5=Z[0]'(by omega):=rfl;have sY:v 6=Z[1]'(by omega):=rfl;exact mv hC v hv (by rw[qQ,pw];exact (ps X sR sm rJ 0 0 (by omega) (by omega)).1.mpr rfl) (by rw[pw,qZ];exact (ps X sR sm rJ 0 1 (by omega) (by omega)).2.mpr (inl rfl)) (by rw[qQ,tG];exact (ps Y qn rP qR 0 0 (by omega) (by omega)).1.mpr rfl) (by rw[tG,vr];exact (ps Y qn rP qR 0 1 (by omega) (by omega)).2.mpr (inl rfl)) (by rw[qQ,so];exact (ps Z pv r0 q3 0 0 (by omega) (by omega)).1.mpr rfl) (by rw[so,sY];exact (ps Z pv r0 q3 0 1 (by omega) (by omega)).2.mpr (inl rfl)));by_cases hYeq1:Y.length=1
 ·
  exact iE hC c tj X Y Z sR qn pv sm rP r0 rJ qR q3
   rK r6 q6 uo up tk yY hYeq1 Ev yZ ps
 ·
  have Es:Y.length=2:=(by by_contra hne;have hY3:3<=Y.length:=(by omega);have Mn:3<=Z.length:=(by omega);let W:List (Fin n):=[c,X[0]'(by omega),Y[0]'(by omega),Y[1]'(by omega),Y[2]'(by omega),Z[0]'(by omega),Z[1]'(by omega),Z[2]'(by omega)];have F3:W.length=8:=rfl;have wv:W.Nodup:=(by have qf:∀{A:List (Fin n)} (_:A.Nodup) {i j:ℕ} (hi:i< A.length) (hj:j< A.length),i≠j->A[i]'hi≠A[j]'hj:=(by intro A pa i j hi hj pG h;exact pG (n7 pa hi hj h));have q7:∀{A:List (Fin n)} (_:c∉A) {i:ℕ} (hi:i< A.length),c≠A[i]'hi:=(by intro A hc i hi h;exact hc (h▸bK hi));have pV:∀{A B:List (Fin n)} (_:∀a∈A,a∉B) {i j:ℕ} (hi:i< A.length) (hj:j< B.length),A[i]'hi≠B[j]'hj:=(by intro A B hd i j hi hj h;exact hd _ (bK hi) (h▸bK hj));simp only[W,e5,bl,da,gF,gE,not_false_eq_true,e7,and_true];refine⟨⟨q7 rJ _,q7 qR _,q7 qR _,q7 qR _,q7 q3 _,q7 q3 _,q7 q3 _⟩,⟨pV rK _ _,pV rK _ _,pV rK _ _,pV r6 _ _,pV r6 _ _,pV r6 _ _⟩,⟨qf qn _ _ (by omega),qf qn _ _ (by omega),pV q6 _ _,pV q6 _ _,pV q6 _ _⟩,⟨qf qn _ _ (by omega),pV q6 _ _,pV q6 _ _,pV q6 _ _⟩,⟨pV q6 _ _,pV q6 _ _,pV q6 _ _⟩,⟨qf pv _ _ (by omega),qf pv _ _ (by omega)⟩,qf pv _ _ (by omega)⟩);let v:Fin 8->Fin n:=fun t=>W[t.val]'(by omega);have hv:Injective v:=fun a b hab=>bI (n7 wv (by omega) (by omega) hab);have qQ:v 0=c:=rfl;have pw:v 1=X[0]'(by omega):=rfl;have qZ:v 2=Y[0]'(by omega):=rfl;have tG:v 3=Y[1]'(by omega):=rfl;have vr:v 4=Y[2]'(by omega):=rfl;have so:v 5=Z[0]'(by omega):=rfl;have sY:v 6=Z[1]'(by omega):=rfl;have yc:v 7=Z[2]'(by omega):=rfl;exact mw hC v hv (by rw[qQ,pw];exact (ps X sR sm rJ 0 0 (by omega) (by omega)).1.mpr rfl) (by rw[qQ,qZ];exact (ps Y qn rP qR 0 0 (by omega) (by omega)).1.mpr rfl) (by rw[qZ,tG];exact (ps Y qn rP qR 0 1 (by omega) (by omega)).2.mpr (inl rfl)) (by rw[tG,vr];exact (ps Y qn rP qR 1 2 (by omega) (by omega)).2.mpr (inl rfl)) (by rw[qQ,so];exact (ps Z pv r0 q3 0 0 (by omega) (by omega)).1.mpr rfl) (by rw[so,sY];exact (ps Z pv r0 q3 0 1 (by omega) (by omega)).2.mpr (inl rfl)) (by rw[sY,yc];exact (ps Z pv r0 q3 1 2 (by omega) (by omega)).2.mpr (inl rfl)));have Et:Z.length<=4:=(by by_contra hgt;have hZ5:5<=Z.length:=(by omega);let W:List (Fin n):=[c,X[0]'(by omega),Y[0]'(by omega),Y[1]'(by omega),Z[0]'(by omega),Z[1]'(by omega),Z[2]'(by omega),Z[3]'(by omega),Z[4]'(by omega)];have F3:W.length=9:=rfl;have N8:2<=Y.length:=(by omega);have wv:W.Nodup:=(by have qf:∀{A:List (Fin n)} (_:A.Nodup) {i j:ℕ} (hi:i< A.length) (hj:j< A.length),i≠j->A[i]'hi≠A[j]'hj:=(by intro A pa i j hi hj pG h;exact pG (n7 pa hi hj h));have q7:∀{A:List (Fin n)} (_:c∉A) {i:ℕ} (hi:i< A.length),c≠A[i]'hi:=(by intro A hc i hi h;exact hc (h▸bK hi));have pV:∀{A B:List (Fin n)} (_:∀a∈A,a∉B) {i j:ℕ} (hi:i< A.length) (hj:j< B.length),A[i]'hi≠B[j]'hj:=(by intro A B hd i j hi hj h;exact hd _ (bK hi) (h▸bK hj));simp only[W,e5,bl,da,gF,gE,not_false_eq_true,e7,and_true];refine⟨⟨q7 rJ _,q7 qR _,q7 qR _,q7 q3 _,q7 q3 _,q7 q3 _,q7 q3 _,q7 q3 _⟩,⟨pV rK _ _,pV rK _ _,pV r6 _ _,pV r6 _ _,pV r6 _ _,pV r6 _ _,pV r6 _ _⟩,⟨qf qn _ _ (by omega),pV q6 _ _,pV q6 _ _,pV q6 _ _,pV q6 _ _,pV q6 _ _⟩,⟨pV q6 _ _,pV q6 _ _,pV q6 _ _,pV q6 _ _,pV q6 _ _⟩,⟨qf pv _ _ (by omega),qf pv _ _ (by omega),qf pv _ _ (by omega),qf pv _ _ (by omega)⟩,⟨qf pv _ _ (by omega),qf pv _ _ (by omega),qf pv _ _ (by omega)⟩,⟨qf pv _ _ (by omega),qf pv _ _ (by omega)⟩,qf pv _ _ (by omega)⟩);let v:Fin 9->Fin n:=fun t=>W[t.val]'(by omega);have hv:Injective v:=fun a b hab=>bI (n7 wv (by omega) (by omega) hab);have qQ:v 0=c:=rfl;have pw:v 1=X[0]'(by omega):=rfl;have qZ:v 2=Y[0]'(by omega):=rfl;have tG:v 3=Y[1]'(by omega):=rfl;have vr:v 4=Z[0]'(by omega):=rfl;have so:v 5=Z[1]'(by omega):=rfl;have sY:v 6=Z[2]'(by omega):=rfl;have yc:v 7=Z[3]'(by omega):=rfl;have N9:v 8=Z[4]'(by omega):=rfl;exact mx hC v hv (by rw[qQ,pw];exact (ps X sR sm rJ 0 0 (by omega) (by omega)).1.mpr rfl) (by rw[qQ,qZ];exact (ps Y qn rP qR 0 0 (by omega) (by omega)).1.mpr rfl) (by rw[qZ,tG];exact (ps Y qn rP qR 0 1 (by omega) (by omega)).2.mpr (inl rfl)) (by rw[qQ,vr];exact (ps Z pv r0 q3 0 0 (by omega) (by omega)).1.mpr rfl) (by rw[vr,so];exact (ps Z pv r0 q3 0 1 (by omega) (by omega)).2.mpr (inl rfl)) (by rw[so,sY];exact (ps Z pv r0 q3 1 2 (by omega) (by omega)).2.mpr (inl rfl)) (by rw[sY,yc];exact (ps Z pv r0 q3 2 3 (by omega) (by omega)).2.mpr (inl rfl)) (by rw[yc,N9];exact (ps Z pv r0 q3 3 4 (by omega) (by omega)).2.mpr (inl rfl)))
  exact iF hC c X Y Z tj sR qn pv sm rP r0 rJ qR q3
   rK r6 q6 uo up tk yY Es (by omega) Et yZ ps
theorem iB (hC:gd C): ∃(T:DT) (e:Fin n ≃ Fin T.rank),∀i j,C i j=T.cartan (e i) (e j):=by by_cases h3:∃c:Fin n,(mu C c).card=3;{rcases h3 with⟨c,hc⟩;exact iD hC c hc};{push Not at h3;apply iC hC;intro u;have pH:=ic hC u;have hne:=h3 u;omega}
end Classification
end K
namespace D
def iH {a:ℕ} (I:O (Fin a)) (x:ℕ):ℕ:=(I.filter (fun i=>i.val<=x)).card
def ig (a b p q:ℕ):O (O (Fin a) × O (Fin b)):=
 ((univ:O (Fin a)).powersetCard p ×ˢ
  (univ:O (Fin b)).powersetCard q).filter
   (fun IJ=>∀x< a,iH IJ.2 x<=iH IJ.1 x)
lemma iK {a:ℕ} (I:O (Fin a)):iH I 0<=1:=by have pK:I.filter (fun i=>i.val<=0)⊆univ.filter (fun i:Fin a=>i.val=0):=(by intro i hi;simp only[bG,bH,fc] at hi ⊢;omega);have hcard:(univ.filter (fun i:Fin a=>i.val=0)).card<=1:=(by apply aY;intro x hx y hy;simp only[bG,bH,fc] at hx hy;exact bI (hx.trans hy.symm));exact (c5 pK).trans hcard
lemma i1 {α:Type*} [DecidableEq α] (s:O α) (p:α->Prop) [DecidablePred p]: (s.filter p).card+(s.filter (fun x=>¬p x)).card=s.card:=by rw[<-be];{congr 1;ext x;simp only[bS,bG];tauto};{rw[bd];intro x h1 h2;exact (a0 h2).2 (a0 h1).2}
lemma iJ {a:ℕ} (I:O (Fin a)) (x:ℕ): iH I x<=iH I (x+1)/\iH I (x+1)<=iH I x+1:=by
 have pK:I.filter (fun i=>i.val<=x)⊆I.filter (fun i=>i.val<=x+1):=(by intro i hi;simp only[bG] at hi ⊢;exact⟨hi.1,by omega⟩);refine⟨c5 pK,?_⟩;have Ad:(I.filter (fun i=>i.val<=x+1))\(I.filter (fun i=>i.val<=x)) ⊆ univ.filter (fun i:Fin a=>i.val=x+1):=(by intro i hi;simp only[ck,bG,bH,fc] at hi ⊢;rcases hi with⟨⟨sZ,pH⟩,hnot⟩;have hgt:¬(i.val<=x):=fun h=>hnot ⟨sZ,h⟩;omega);have h1:(univ.filter (fun i:Fin a=>i.val=x+1)).card<=1:=(by apply aY;intro u hu v hv;simp only[bG,bH,fc] at hu hv;exact bI (hu.trans hv.symm));have hsd:=Finset.card_sdiff_add_card_eq_card pK
 have:=(c5 Ad).trans h1
 dsimp only[iH];omega
lemma iI {a:ℕ} (I:O (Fin a)) {x:ℕ} (hx:a<=x+1): iH I x=I.card:=by dsimp only[iH];congr 1;apply f4;intro i _;have:=i.isLt;omega
def i7 {m n:ℕ} (S:O (Fin m)) (hS:∀i∈S,i.val< n):O (Fin n):=S.attach.image (fun i=>⟨i.1.val,hS i.1 i.2⟩)
lemma mT {m n:ℕ} (S:O (Fin m)) (hS:∀i∈S,i.val< n) (j:Fin n): j∈i7 S hS↔∃i∈S,i.val=j.val:=by simp only[i7,bM,ec,fc,ed];constructor;{rintro⟨i,hi,pF⟩;exact⟨i,hi,fh Fin.val pF⟩};{rintro⟨i,hi,pF⟩;exact⟨i,hi,bI pF⟩}
lemma ho {m n:ℕ} (S:O (Fin m)) (hS:∀i∈S,i.val< n): (i7 S hS).card=S.card:=by rw[i7,bg];{exact Finset.card_attach};{intro a b hab;dsimp only at hab;exact bp (bI (ee hab))}
def oo {a b:ℕ} (hab:a<=b) (x0:ℕ) (hx0:x0< a) (I:O (Fin a)) (J:O (Fin b)):O (Fin a) × O (Fin b):=
 let Na:=I.filter (fun i=>i.val<=x0)
 let Nb:=I.filter (fun i=>x0< i.val)
 let Nc:=J.filter (fun j=>j.val<=x0)
 let Nd:=J.filter (fun j=>x0< j.val)
 let Nf:O (Fin a):=i7 Nc (fun j hj=>by
  have:=(a0 hj).2;omega)
 let Ng:O (Fin b):=i7 Na (fun i _=>by
  have:=i.isLt;omega)
 (Nf∪Nb,Ng∪Nd)
lemma os {a b:ℕ} (hab:a<=b) (x0:ℕ) (hx0:x0< a) (I:O (Fin a)) (J:O (Fin b)): let p:=oo hab x0 hx0 I J
  oo hab x0 hx0 p.1 p.2=(I,J):=by
 dsimp only[oo];ext k;{simp only[bS,bG,mT];constructor;{rintro (⟨j,⟨(⟨i,⟨hi,yd⟩,pG⟩ |⟨hj,vs⟩),Zl⟩,sl⟩ |⟨(⟨j,⟨hj,vs⟩,sl⟩ |⟨hk,us⟩),Nh⟩);{have:i=k:=bI (pG.trans sl);rwa[<-this]};{omega};{omega};{exact hk}};{intro hk;by_cases us:k.val<=x0;{left;exact⟨⟨k.val,by have:=k.isLt;omega⟩,⟨inl ⟨k,⟨hk,us⟩,rfl⟩,us⟩,rfl⟩};{right;exact⟨inr ⟨hk,by omega⟩,by omega⟩}}};{simp only[bS,bG,mT];constructor;{rintro (⟨i,⟨(⟨j,⟨hj,vs⟩,rY⟩ |⟨hi,yd⟩),Zm⟩,r1⟩ |⟨(⟨i,⟨hi,yd⟩,r1⟩ |⟨hk,us⟩),Nh⟩);{have:j=k:=bI (rY.trans r1);rwa[<-this]};{omega};{omega};{exact hk}};{intro hk;by_cases us:k.val<=x0;{left;exact⟨⟨k.val,by omega⟩,⟨inl ⟨k,⟨hk,us⟩,rfl⟩,us⟩,rfl⟩};{right;exact⟨inr ⟨hk,by omega⟩,by omega⟩}}}
lemma oq {a b:ℕ} (hab:a<=b) (x0:ℕ) (hx0:x0< a) (I:O (Fin a)) (J:O (Fin b)) {x:ℕ} (hx:x<=x0): iH (oo hab x0 hx0 I J).1 x=iH J x/\iH (oo hab x0 hx0 I J).2 x=iH I x:=by
 dsimp only[oo,iH];constructor
 ·
  have h1:(i7 (J.filter (fun j=>j.val<=x0)) (fun j hj=>by have:=(a0 hj).2;omega)∪I.filter (fun i=>x0< i.val)).filter (fun i=>i.val<=x)=i7 (J.filter (fun j=>j.val<=x)) (fun j hj=>by
     have:=(a0 hj).2;omega):=by
   ext i;simp only[bG,bS,mT];constructor;{rintro⟨(⟨j,⟨hj,_⟩,rY⟩ |⟨_,hgt⟩),pH⟩;{exact⟨j,⟨hj,by omega⟩,rY⟩};{omega}};{rintro⟨j,⟨hj,pH⟩,rY⟩;exact⟨inl ⟨j,⟨hj,by omega⟩,rY⟩,by omega⟩}
  rw[h1,ho]
 ·
  have h2:(i7 (I.filter (fun i=>i.val<=x0)) (fun i _=>by have:=i.isLt;omega)∪J.filter (fun j=>x0< j.val)).filter (fun j=>j.val<=x)=i7 (I.filter (fun i=>i.val<=x)) (fun i _=>by have:=i.isLt;omega):=(by ext j;simp only[bG,bS,mT];constructor;{rintro⟨(⟨i,⟨hi,_⟩,pG⟩ |⟨_,hgt⟩),pH⟩;{exact⟨i,⟨hi,by omega⟩,pG⟩};{omega}};{rintro⟨i,⟨hi,pH⟩,pG⟩;exact⟨inl ⟨i,⟨hi,by omega⟩,pG⟩,by omega⟩})
  rw[h2,ho]
lemma op {a b:ℕ} (hab:a<=b) (x0:ℕ) (hx0:x0< a) (I:O (Fin a)) (J:O (Fin b)): (oo hab x0 hx0 I J).1.card+iH I x0=I.card+iH J x0/\(oo hab x0 hx0 I J).2.card+iH J x0=J.card+iH I x0:=by
 dsimp only[oo,iH]
 have ww:Disjoint (i7 (J.filter (fun j=>j.val<=x0)) (fun j hj=>by have:=(a0 hj).2;omega)) (I.filter (fun i=>x0< i.val)):=by
  rw[bd];intro i vt hi2;rw[mT] at vt;rcases vt with⟨j,hj,rY⟩
  have:=(a0 hj).2
  have:=(a0 hi2).2
  omega
 have wx:Disjoint (i7 (I.filter (fun i=>i.val<=x0)) (fun i _=>by have:=i.isLt;omega)) (J.filter (fun j=>x0< j.val)):=by
  rw[bd];intro j hj1 hj2;rw[mT] at hj1;rcases hj1 with⟨i,hi,pG⟩
  have:=(a0 hi).2
  have:=(a0 hj2).2
  omega
 have hI:(I.filter (fun i=>i.val<=x0)).card+(I.filter (fun i=>x0< i.val)).card=I.card:=(by have hnot:I.filter (fun i=>x0< i.val)=I.filter (fun i=>¬(i.val<=x0)):=(by ext i;simp);rw[hnot];exact i1 I (fun i:Fin a=>i.val<=x0));have hJ:(J.filter (fun j=>j.val<=x0)).card+(J.filter (fun j=>x0< j.val)).card=J.card:=(by have hnot:J.filter (fun j=>x0< j.val)=J.filter (fun j=>¬(j.val<=x0)):=(by ext j;simp);rw[hnot];exact i1 J (fun j:Fin b=>j.val<=x0));rw[be ww,ho,be wx,ho];omega
lemma il (a b p:ℕ):(ig a b p 0).card=a.choose p:=by have pF:ig a b p 0=(univ:O (Fin a)).powersetCard p ×ˢ {(∅:O (Fin b))}:=(by ext ⟨I,J⟩;simp only[ig,bG,bY,bT,bO,fc,bX,bm];constructor;{rintro⟨⟨hI,rfl⟩,_⟩;exact⟨hI,rfl⟩};{rintro⟨hI,rfl⟩;refine⟨⟨hI,rfl⟩,fun x _=>by simp[iH]⟩});rw[pF,db,e8,bj,bk,cC,fq]
lemma ii {a b p q:ℕ} (hab:a<=b) (za:q+1<=p): (ig a b p (q+1)).card+a.choose (p+1)*b.choose q=a.choose p*b.choose (q+1):=by
 classical
 let tH:=(univ:O (Fin a)).powersetCard p ×ˢ (univ:O (Fin b)).powersetCard (q+1);let wy:=tH.filter (fun IJ=>∃x< a,iH IJ.1 x< iH IJ.2 x);let ut:=(univ:O (Fin a)).powersetCard (p+1) ×ˢ (univ:O (Fin b)).powersetCard q;have ye:(ig a b p (q+1)).card+wy.card=tH.card:=(by have h1:ig a b p (q+1)=tH.filter (fun IJ=>¬∃x< a,iH IJ.1 x< iH IJ.2 x):=(by ext IJ;simp[ig,tH]);rw[h1,add_comm];exact i1 tH _);have Zn:tH.card=a.choose p*b.choose (q+1):=(by simp[tH,db,e8]);have Zo:ut.card=a.choose (p+1)*b.choose q:=(by simp[ut,db,e8]);suffices hbij:wy.card=ut.card by omega
 have F5:∀{F6 F7:ℕ} (A:O (Fin F6)) (B:O (Fin F7)) (x:ℕ),iH A x< iH B x->(∀y< x,iH B y<=iH A y)->iH B x=iH A x+1:=by
  intro F6 F7 A B x hlt tB
  cases x with
  | zero=>
   have:=iK B;omega
  | succ k=>
   have hk:=tB k (Nat.lt_succ_self k);have hA:=iJ A k;have hB:=iJ B k;omega
 have Ni:∀tr∈ut,∃x< a,iH tr.2 x< iH tr.1 x:=(by intro⟨I',J'⟩ pM;simp only[ut,bY,bT,bO,fc] at pM;have F8:0< a:=(by by_contra h0;have ha0:a=0:=(by omega);have pH:I'.card<=a:=(by simpa using eY I');omega);refine⟨a-1,by omega,?_⟩;dsimp only;rw[iI I' (by omega),pM.1];have Zp:iH J' (a-1)<=J'.card:=f5 _ _;omega)
 let f:O (Fin a) × O (Fin b)->O (Fin a) × O (Fin b):=fun IJ=> if h:∃x< a,iH IJ.1 x< iH IJ.2 x then
   let x0:=Nat.find h;oo hab x0 (cH h).1 IJ.1 IJ.2
  else IJ
 let g:O (Fin a) × O (Fin b)->O (Fin a) × O (Fin b):=fun tr=> if h:∃x< a,iH tr.2 x< iH tr.1 x then
   let x0:=Nat.find h;oo hab x0 (cH h).1 tr.1 tr.2
  else tr
 refine bR (fun IJ _=>f IJ) ?_ ?_ ?_;{intro⟨I,J⟩ pM;simp only[wy,tH,bG,bY,bT,bO,fc] at pM;rcases pM with⟨⟨hI,hJ⟩,hex⟩;dsimp only[f];rw[gC hex];let x0:=Nat.find hex;have hx0:x0< a/\iH I x0< iH J x0:=cH hex;have tB:∀y< x0,iH J y<=iH I y:=fun y hy=>(by by_contra hlt;push Not at hlt;exact cj hex hy ⟨by omega,hlt⟩);have Zq:=F5 I J x0 hx0.2 tB;have Nj:=op hab x0 hx0.1 I J;simp only[ut,bY,bT,bO,fc];change (oo hab x0 hx0.1 I J).1.card=p+1/\(oo hab x0 hx0.1 I J).2.card=q;omega}
 ·
  intro⟨ra,yf⟩ h1 ⟨rb,yg⟩ h2 Nk
  have F9:∀IJ∈wy,g (f IJ)=IJ:=by
   intro⟨I,J⟩ pM;have hex:∃x< a,iH I x< iH J x:=(a0 pM).2;let x0:=Nat.find hex;have hx0:=cH hex;have tB:∀y< x0,iH J y<=iH I y:=fun y hy=>(by by_contra hlt;push Not at hlt;exact cj hex hy ⟨by omega,hlt⟩);let sw:=oo hab x0 hx0.1 I J;have rc:∀y ≤ x0,iH sw.1 y=iH J y/\iH sw.2 y=iH I y:= fun y hy=>oq hab x0 hx0.1 I J hy;have sp:∃x< a,iH sw.2 x< iH sw.1 x:= ⟨x0,hx0.1,by rw[(rc x0 le_rfl).1,(rc x0 le_rfl).2];exact hx0.2⟩
   have Ae:Nat.find sp=x0:=by
    apply fk;{exact Nat.find_min' sp ⟨hx0.1,by rw[(rc x0 le_rfl).1,(rc x0 le_rfl).2];exact hx0.2⟩}
    ·
     by_contra hlt;push Not at hlt;have wz:=cH sp;have hy:=rc (Nat.find sp) (g3 hlt);rw[hy.1,hy.2] at wz
     have:=tB (Nat.find sp) hlt
     omega
   dsimp only[f,g];rw[gC hex];change (if h:∃x< a,iH sw.2 x< iH sw.1 x then oo hab (Nat.find h) (cH h).1 sw.1 sw.2 else sw)=(I,J);rw[gC sp];simp only[Ae];exact os hab x0 hx0.1 I J
  rw[<-F9 _ h1,<-F9 _ h2,Nk]
 ·
  intro⟨I',J'⟩ pM;have sp:∃x< a,iH J' x< iH I' x:=Ni (I',J') pM;let x0:=Nat.find sp;have hx0:x0< a/\iH J' x0< iH I' x0:=cH sp;have Fa:∀y< x0,iH I' y<=iH J' y:=fun y hy=>(by by_contra hlt;push Not at hlt;exact cj sp hy ⟨by omega,hlt⟩);have Zr:=F5 J' I' x0 hx0.2 Fa;let sw:=oo hab x0 hx0.1 I' J';have rc:∀y ≤ x0,iH sw.1 y=iH J' y/\iH sw.2 y=iH I' y:= fun y hy=>oq hab x0 hx0.1 I' J' hy;have Nj:sw.1.card+iH I' x0=I'.card+iH J' x0/\sw.2.card+iH J' x0=J'.card+iH I' x0:=op hab x0 hx0.1 I' J';simp only[ut,bY,bT,bO,fc] at pM;have hex:∃x< a,iH sw.1 x< iH sw.2 x:= ⟨x0,hx0.1,by rw[(rc x0 le_rfl).1,(rc x0 le_rfl).2];exact hx0.2⟩
  have Ae:Nat.find hex=x0:=by
   apply fk;{exact Nat.find_min' hex ⟨hx0.1,by rw[(rc x0 le_rfl).1,(rc x0 le_rfl).2];exact hx0.2⟩}
   ·
    by_contra hlt;push Not at hlt;have wz:=cH hex;have hy:=rc (Nat.find hex) (g3 hlt);rw[hy.1,hy.2] at wz
    have:=Fa (Nat.find hex) hlt
    omega
  refine⟨sw,?_,?_⟩;{simp only[wy,tH,bG,bY,bT,bO,fc];exact⟨⟨by omega,by omega⟩,hex⟩};{dsimp only[f];rw[gC hex];simp only[Ae];exact os hab x0 hx0.1 I' J'}
lemma ip (n k:ℕ) (hk:k<=n): (ig n n k k).card=(ig n n (n-k) (n-k)).card:=by
 have x1:∀(I J:O (Fin n)),(∀x< n,iH J x<=iH I x)->∀x< n,iH (univ\I) x<=iH (univ\J) x:=by
  intro I J pk x hx;have rN:∀S:O (Fin n),iH (univ\S) x+iH S x=(univ.filter (fun i:Fin n=>i.val<=x)).card:=(by intro S;dsimp only[iH];rw[<-be];{congr 1;ext i;simp only[bS,bG,ck,bH,fc];tauto};{rw[bd];intro i h1 h2;exact (aR (a0 h1).1).2 (a0 h2).1});have h1:=rN I;have h2:=rN J
  have:=pk x hx
  omega
 refine bR (fun IJ _=>(univ\IJ.2,univ\IJ.1)) ?_ ?_ ?_;{intro⟨I,J⟩ pM;simp only[ig,bG,bY,bT,bO,fc] at pM ⊢;refine⟨⟨?_,?_⟩,x1 I J pM.2⟩;{rw[cl,cm,bj,bk,pM.1.2]};{rw[cl,cm,bj,bk,pM.1.1]}};{intro⟨ra,yf⟩ _ ⟨rb,yg⟩ _ pF;have h1:univ\yf=univ\yg:=fh fst pF;have h2:univ\ra=univ\rb:=fh snd pF;have hI:ra=rb:=(by rw[<-cS (bO ra),h2,cS (bO rb)]);have hJ:yf=yg:=(by rw[<-cS (bO yf),h1,cS (bO yg)]);exact ba hI hJ};{intro⟨I',J'⟩ pM;simp only[ig,bG,bY,bT,bO,fc] at pM;refine⟨(univ\J',univ\I'),?_,?_⟩;{simp only[ig,bG,bY,bT,bO,fc];refine⟨⟨?_,?_⟩,x1 I' J' pM.2⟩;{rw[cl,cm,bj,bk,pM.1.2];omega};{rw[cl,cm,bj,bk,pM.1.1];omega}};{exact ba (cS (bO I')) (cS (bO J'))}}
def ot (n m:ℕ):O (O (Fin (2*n-1))):=
 ((univ:O (Fin (2*n-1))).powersetCard m).filter fun I=>
  ∀x< 2*n-1,iH (I.image Fin.rev) x<=iH I x
lemma ow {n m:ℕ} (hn:1<=n) (hm:m<=2*n-1): (ot n m).card=(ot n (2*n-1-m)).card:=by
 have x2:∀I:O (Fin (2*n-1)),(univ\I.image Fin.rev).image Fin.rev=univ\I:=(by intro I;ext x;simp only[bM,ck,bH,fc];constructor;{rintro⟨y,hy,rfl⟩ hx;exact hy ⟨Fin.rev y,hx,bn y⟩};{intro hx;refine⟨Fin.rev x,fun h=>?_,bn x⟩;rcases h with⟨z,hz,Af⟩;have:z=x:=(by rw[<-bn z,Af,bn]);exact hx (this▸hz)})
 have x1:∀I:O (Fin (2*n-1)),(∀x< 2*n-1,iH (I.image Fin.rev) x<=iH I x)->∀x< 2*n-1,iH ((univ\I.image Fin.rev).image Fin.rev) x<=iH (univ\I.image Fin.rev) x:=by
  intro I hI x hx;rw[x2 I];have rN:∀S:O (Fin (2*n-1)),iH (univ\S) x+iH S x=(univ.filter (fun i:Fin (2*n-1)=>i.val<=x)).card:=(by intro S;dsimp only[iH];rw[<-be];{congr 1;ext i;simp only[bS,bG,ck,bH,fc];tauto};{rw[bd];intro i h1 h2;exact (aR (a0 h1).1).2 (a0 h2).1});have h1:=rN I;have h2:=rN (I.image Fin.rev)
  have:=hI x hx
  omega
 refine bR (fun I _=>univ\I.image Fin.rev) ?_ ?_ ?_;{intro I pM;simp only[ot,bG,bT,bO,fc] at pM ⊢;refine⟨?_,x1 I pM.2⟩;rw[cl,cm,bj,bk,bg _ bt,pM.1]};{intro ra _ rb _ pF;have h1:ra.image Fin.rev=rb.image Fin.rev:=(by rw[<-cS (bO (ra.image Fin.rev)),pF,cS (bO (rb.image Fin.rev))]);ext x;have hx:=ac h1 (Fin.rev x);simp only[bM] at hx;constructor;{intro h;rcases hx.mp ⟨x,h,rfl⟩ with⟨y,hy,uu⟩;exact (bt uu)▸hy};{intro h;rcases hx.mpr ⟨x,h,rfl⟩ with⟨y,hy,uu⟩;exact (bt uu)▸hy}};{intro I' pM;simp only[ot,bG,bT,bO,fc] at pM;refine⟨univ\I'.image Fin.rev,?_,?_⟩;{simp only[ot,bG,bT,bO,fc];refine⟨?_,x1 I' pM.2⟩;rw[cl,cm,bj,bk,bg _ bt,pM.1];omega};{rw[x2 I',cS (bO I')]}}
lemma ou {m k:ℕ} (hm:1<=m): (ot m (2*k)).card=(m-1).choose k*m.choose k:=by
 have Nl:m-1< 2*m-1:=(by omega);let pz:Fin (2*m-1):=⟨m-1,Nl⟩;have Zs:Fin.rev pz=pz:=(by ext;simp[pz,bV];omega);let rB (I:O (Fin (2*m-1))):O (Fin (m-1)):= i7 (I.filter (fun i=>i.val< m-1)) (fun i hi=>(a0 hi).2);let rQ (I:O (Fin (2*m-1))):O (Fin (m-1)):= i7 ((I.image Fin.rev).filter (fun i=>i.val< m-1)) (fun i hi=>(a0 hi).2)
 have Ag:∀I:O (Fin (2*m-1)),(rB I).card+(rQ I).card+(if pz∈I then 1 else 0)=I.card:=by
  intro I;have hL:(rB I).card=(I.filter (fun i=>i.val< m-1)).card:=ho _ _;have hR:(rQ I).card=(I.filter (fun i=>m-1< i.val)).card:=(by rw[ho];refine bR (fun j _=>Fin.rev j) ?_ ?_ ?_;{intro j hj;simp only[bG,bM] at hj ⊢;rcases hj with⟨⟨i,hi,rfl⟩,hlt⟩;rw[bn];refine⟨hi,?_⟩;rw[bV] at hlt;omega};{intro qB _ qE _ h;exact bt h};{intro i hi;simp only[bG] at hi;refine⟨Fin.rev i,?_,bn i⟩;simp only[bG,bM];exact⟨⟨i,hi.1,rfl⟩,by rw[bV];omega⟩});rw[hL,hR];let A:=I.filter (fun i=>i.val< m-1);let B:=I.filter (fun i=>m-1< i.val);let C:=I.filter (fun i=>i.val=m-1);have hC:C.card=if pz∈I then 1 else 0:=(by by_cases h:pz∈I;{have:C={pz}:=(by ext i;simp only[C,bG,bX,Fin.ext_iff,pz];exact⟨fun⟨_,hv⟩=>hv,fun hv=>⟨(bI hv:i=pz)▸h,hv⟩⟩);rw[this,cC,gB h]};{have:C=∅:=(by ext i;simp only[C,bG,bf,ff,fg];intro hi hv;exact h ((bI hv.symm:pz=i)▸hi));rw[this,dE,gA h]})
  have Nm:Disjoint A B:=aE fun i h1 h2=>by
   have:=(a0 h1).2;have:=(a0 h2).2;omega
  have Nn:Disjoint (A∪B) C:=aE fun i h1 h2=>by
   have:=(a0 h2).2
   rcases aC h1 with h1 | h1<;> (have:=(a0 h1).2;omega)
  have hu:A∪B∪C=I:=(by ext i;simp only[A,B,C,bS,bG];constructor;{rintro ((⟨hi,_⟩ |⟨hi,_⟩) |⟨hi,_⟩)<;>exact hi};{intro hi;rcases eU i.val (m-1) with h1 | h2 | h3;{exact inl (inl ⟨hi,h1⟩)};{exact inr ⟨hi,h2⟩};{exact inl (inr ⟨hi,h3⟩)}});rw[<-hC,<-be Nm,<-be Nn,hu]
 have vu:∀(I:O (Fin (2*m-1))) (x:ℕ),x< m-1->iH (rB I) x=iH I x/\iH (rQ I) x=iH (I.image Fin.rev) x:=(by intro I x hx;constructor;{dsimp only[iH,rB];refine bR (fun i _=>⟨i.val,by have:=i.isLt;omega⟩) ?_ ?_ ?_;{intro i hi;simp only[bG,mT] at hi ⊢;rcases hi with⟨⟨j,⟨hj,_⟩,rY⟩,pH⟩;have:j=⟨i.val,by have:=i.isLt;omega⟩:=bI rY;exact⟨this▸hj,pH⟩};{intro pc _ pd _ h;exact bI (ee h)};{intro j hj;simp only[bG] at hj;refine⟨⟨j.val,by omega⟩,?_,bI rfl⟩;simp only[bG,mT];exact⟨⟨j,⟨hj.1,by omega⟩,rfl⟩,hj.2⟩}};{dsimp only[iH,rQ];refine bR (fun i _=>⟨i.val,by have:=i.isLt;omega⟩) ?_ ?_ ?_;{intro i hi;simp only[bG,mT] at hi ⊢;rcases hi with⟨⟨j,⟨hj,_⟩,rY⟩,pH⟩;have:j=⟨i.val,by have:=i.isLt;omega⟩:=bI rY;exact⟨this▸hj,pH⟩};{intro pc _ pd _ h;exact bI (ee h)};{intro j hj;simp only[bG] at hj;refine⟨⟨j.val,by omega⟩,?_,bI rfl⟩;simp only[bG,mT];exact⟨⟨j,⟨hj.1,by omega⟩,rfl⟩,hj.2⟩}})
 have Ah:∀I:O (Fin (2*m-1)),(∀x< 2*m-1,iH (I.image Fin.rev) x<=iH I x) ↔ (∀x< m-1,iH (rQ I) x<=iH (rB I) x):=by
  intro I;constructor;{intro h x hx;rw[(vu I x hx).1,(vu I x hx).2];exact h x (by omega)}
  ·
   intro h x hx;by_cases hlt:x< m-1;{rw[<-(vu I x hlt).1,<-(vu I x hlt).2];exact h x hlt}
   ·
    by_cases htop:x=2*m-2;{rw[iI I (by omega),iI (I.image Fin.rev) (by omega),bg _ bt]}
    ·
     let y:=2*m-3-x;have Ai:y< m-1:=by omega
     have Fb:∀S:O (Fin (2*m-1)),iH S x+iH (S.image Fin.rev) y=S.card:=by
      intro S;dsimp only[iH]
      have hbij:(S.image Fin.rev |>.filter (fun j=>j.val<=y)).card=(S.filter (fun i=>¬(i.val<=x))).card:=(by refine bR (fun j _=>Fin.rev j) ?_ ?_ ?_;{intro j hj;simp only[bG,bM] at hj ⊢;rcases hj with⟨⟨i,hi,rfl⟩,pH⟩;rw[bn];refine⟨hi,?_⟩;rw[bV] at pH;omega};{intro qB _ qE _ pF;exact bt pF};{intro i hi;simp only[bG] at hi;refine⟨Fin.rev i,?_,bn i⟩;simp only[bG,bM];exact⟨⟨i,hi.1,rfl⟩,by rw[bV];omega⟩})
      rw[hbij];exact i1 S _
     have h1:=Fb I;have h2:=Fb (I.image Fin.rev);have Np:(I.image Fin.rev).image Fin.rev=I:=(by ext i;simp only[bM];constructor;{rintro⟨_,⟨j,hj,rfl⟩,rfl⟩;simpa using hj};{intro hi;exact⟨Fin.rev i,⟨i,hi,rfl⟩,bn i⟩});rw[Np,bg _ bt] at h2;have hy:=h y Ai;rw[(vu I y Ai).1,(vu I y Ai).2] at hy;omega
 let S0:=(ot m (2*k)).filter (fun I=>pz∉I);let S1:=(ot m (2*k)).filter (fun I=>pz∈I);have ye:(ot m (2*k)).card=S0.card+S1.card:=(by rw[add_comm];exact (i1 (ot m (2*k)) (fun I=>pz∈I)).symm)
 have Nq:∀(b:Bool) (p q:ℕ),q<=p->((ot m (p+q+if b then 1 else 0)).filter (fun I=>(decide (pz∈I)=b)/\(rB I).card=p)).card=(ig (m-1) (m-1) p q).card:=by
  intro b p q za;refine bR (fun I _=>(rB I,rQ I)) ?_ ?_ ?_
  ·
   intro I pM;simp only[bG,ot,bT,bO,fc] at pM;rcases pM with⟨⟨rC,yh⟩,hb,hp⟩;have qV:=Ag I
   have Zt:(if pz∈I then 1 else 0)=if b then 1 else 0:=by
    cases b<;>simp_all
   simp only[ig,bG,bY,bT,bO,fc];exact⟨⟨hp,by omega⟩,(Ah I).mp yh⟩
  ·
   intro ra h1 rb h2 pF;have hL:rB ra=rB rb:=fh fst pF;have hR:rQ ra=rQ rb:=fh snd pF;have rd:decide (pz∈ra)=b:=(a0 h1).2.1;have sa:decide (pz∈rb)=b:=(a0 h2).2.1;ext x;rcases eU x.val (m-1) with hlt | Nr | hgt;{have Fc:∀I,x∈I↔(⟨x.val,hlt⟩:Fin (m-1))∈rB I:=(by intro I;simp only[rB,mT,bG];exact⟨fun hx=>⟨x,⟨hx,hlt⟩,rfl⟩,fun⟨y,⟨hy,_⟩,uu⟩=>(bI uu)▸hy⟩);rw[Fc ra,Fc rb,hL]};{have Ns:x=pz:=bI Nr;rw[Ns];have:decide (pz∈ra)=decide (pz∈rb):=rd.trans sa.symm;exact decide_eq_decide.mp this};{have Fd:(Fin.rev x).val< m-1:=(by rw[bV];omega);have Fe:∀I,x∈I↔(⟨(Fin.rev x).val,Fd⟩:Fin (m-1))∈rQ I:=(by intro I;simp only[rQ,mT,bG,bM];constructor;{intro hx;exact⟨Fin.rev x,⟨⟨x,hx,rfl⟩,Fd⟩,rfl⟩};{rintro⟨y,⟨⟨z,hz,rfl⟩,_⟩,uu⟩;have:z=x:=bt (bI uu);rwa[<-this]});rw[Fe ra,Fe rb,hR]}
  ·
   intro⟨A,B⟩ pM;simp only[ig,bG,bY,bT,bO,fc] at pM;let A':O (Fin (2*m-1)):=i7 A (fun i _=>by have:=i.isLt;omega);let B':O (Fin (2*m-1)):=(i7 B (fun i _=>by have:=i.isLt;omega)).image Fin.rev;let I:O (Fin (2*m-1)):=if b then insert pz (A'∪B') else A'∪B';have Ff:∀x∈A',x.val< m-1:=(by intro x hx;rw[mT] at hx;rcases hx with⟨i,_,hi⟩;rw[<-hi];exact i.isLt);have Fg:∀x∈B',m-1< x.val:=(by intro x hx;rcases a4 hx with⟨y,hy,rfl⟩;rw[mT] at hy;rcases hy with⟨i,_,hi⟩;rw[bV,<-hi];have:=i.isLt;omega)
   have yi:rB I=A:=by
    ext i;simp only[rB,mT,bG];constructor
    ·
     rintro⟨x,⟨rf,Aj⟩,yj⟩;have Nt:x∈A'∪B':=(by dsimp only[I] at rf;split_ifs at rf;{rcases aO rf with rfl | h;{simp[pz] at Aj};{exact h}};{exact rf});rcases aC Nt with qM | vk;{rw[mT] at qM;rcases qM with⟨j,hj,vs⟩;have:j=i:=bI (vs.trans yj);rwa[<-this]}
     ·
      have:=Fg x vk;omega
    {intro hi;have qM:(⟨i.val,by have:=i.isLt;omega⟩:Fin (2*m-1))∈A':=(by rw[mT];exact⟨i,hi,rfl⟩);refine⟨⟨i.val,by have:=i.isLt;omega⟩,⟨?_,i.isLt⟩,rfl⟩;dsimp only[I];split_ifs;{exact e9 (cD _ qM)};{exact cD _ qM}}
   have Ak:rQ I=B:=by
    ext i;simp only[rQ,mT,bG,bM];constructor
    ·
     rintro⟨x,⟨⟨y,sq,rfl⟩,Aj⟩,yj⟩;have Nu:m-1< y.val:=(by rw[bV] at Aj;omega);have Nv:y∈A'∪B':=(by dsimp only[I] at sq;split_ifs at sq;{rcases aO sq with rfl | h;{simp[pz] at Nu};{exact h}};{exact sq});rcases aC Nv with Nw | vl
     ·
      have:=Ff y Nw;omega
     {rcases a4 vl with⟨z,hz,rfl⟩;rw[mT] at hz;rcases hz with⟨j,hj,Nx⟩;rw[bn] at yj;have:j=i:=bI (Nx.trans yj);rwa[<-this]}
    {intro hi;let z:Fin (2*m-1):=⟨i.val,by have:=i.isLt;omega⟩;have Fh:Fin.rev z∈B':=a5 ⟨z,(mT _ _ _).mpr ⟨i,hi,rfl⟩,rfl⟩;have Ny:Fin.rev z∈I:=(by dsimp only[I];split_ifs;{exact e9 (cW _ Fh)};{exact cW _ Fh});refine⟨z,⟨⟨Fin.rev z,Ny,bn z⟩,i.isLt⟩,rfl⟩}
   have Nz:decide (pz∈I)=b:=by
    have O0:pz∉A'∪B':=by
     intro h;rcases aC h with h | h
     ·
      have:=Ff pz h;simp[pz] at this
     ·
      have:=Fg pz h;simp[pz] at this
    cases b
    {simp[I,O0]};{simp[I]}
   have rC:I.card=p+q+if b then 1 else 0:=by
    have qV:=Ag I;rw[yi,Ak,pM.1.1,pM.1.2] at qV
    have O1:(if pz∈I then 1 else 0)=if b then 1 else 0:=by
     cases b<;>simp_all
    omega
   refine⟨I,?_,ba yi Ak⟩;simp only[bG,ot,bT,bO,fc];refine⟨⟨rC,(Ah I).mpr (by rw[yi,Ak];exact pM.2)⟩,Nz,by rw[yi,pM.1.1]⟩
 have Fi:∀(b:Bool) (c:ℕ) (S:O (O (Fin (2*m-1)))),(∀I,I∈S↔I∈ot m (2*c+if b then 2 else 0)/\decide (pz∈I)=b)->S.card=(m-1).choose (c+if b then 1 else 0)*(m-1).choose c:=by
  intro b c S uv;let p0:=c+if b then 1 else 0
  have pg:S.card=∑ j∈range (c+1),(ig (m-1) (m-1) (p0+j) (c-j)).card:=by
   have hbij:S.card=∑ p∈Icc p0 (p0+c),(S.filter (fun I=>(rB I).card=p)).card:=by
    rw[<-cw]
    ·
     congr 1;ext I;simp only[cX,c7,bG];constructor
     ·
      intro hI;have Fj:=(uv I).mp hI;simp only[ot,bG,bT,bO,fc] at Fj;have qV:=Ag I;have x3:=(Ah I).mp Fj.1.2
      have Zu:(rQ I).card<=(rB I).card:=by
       by_cases hm1:m-1=0;{have:(rQ I).card=0:=ae (by ext x;exact ft x.isLt (by omega));omega}
       ·
        have:=x3 (m-2) (by omega)
        rwa[iI (rB I) (by omega),iI (rQ I) (by omega)] at this
      have O1:(if pz∈I then 1 else 0)=if b then 1 else 0:=(by cases b<;>simp_all);refine⟨(rB I).card,⟨by dsimp[p0];cases b<;>simp_all<;>omega,by dsimp[p0];cases b<;>simp_all<;>omega⟩,hI,rfl⟩
     {rintro⟨_,_,hI,_⟩;exact hI}
    {intro qC _ qJ _ hne;change Disjoint _ _;rw[bd];intro I h1 h2;exact hne ((a0 h1).2.symm.trans (a0 h2).2)}
   rw[hbij];symm;refine eA (fun j _=>p0+j) (fun j hj=>by simp only[cT] at hj;simp only[c7];omega) (fun _ _ _ _ h=>by omega) (fun p hp=>by simp only[c7] at hp;exact⟨p-p0,a9 (by omega),by omega⟩) ?_;intro j hj;simp only[cT] at hj;have Fk:=Nq b (p0+j) (c-j) (by dsimp[p0];omega);have pF:(p0+j)+(c-j)+(if b then 1 else 0)=2*c+(if b then 2 else 0):=(by dsimp[p0];cases b<;>simp<;>omega);rw[pF] at Fk;rw[<-Fk];congr 1;ext I;simp only[bG,uv];tauto
  rw[pg]
  have Al:∀r:ℕ,r<=c->(∑ j∈range (r+1),(ig (m-1) (m-1) (p0+(c-j)) (c-(c-j))).card)=(m-1).choose (p0+(c-r))*(m-1).choose (c-(c-r)):=by
   intro r hr;induction r with
   | zero=>simp[il]
   | succ r' ih=>
    rw[dc,ih (by omega)];have pN:=ii (a:=m-1) (b:=m-1) (p:=p0+(c-(r'+1))) (q:=r') le_rfl (by dsimp[p0];omega);have h1:c-(c-(r'+1))=r'+1:=(by omega);have h2:p0+(c-r')=p0+(c-(r'+1))+1:=(by omega);have h3:c-(c-r')=r':=(by omega);rw[h1,h2,h3,add_comm];exact pN
  have tC:∑ j∈range (c+1),(ig (m-1) (m-1) (p0+j) (c-j)).card=∑ j∈range (c+1),(ig (m-1) (m-1) (p0+(c-j)) (c-(c-j))).card:= eA (fun j _=>c-j) (fun j hj=>a9 (by have:=a8 hj;omega)) (fun a ha b hb h=>by have:=a8 ha;have:=a8 hb;omega) (fun j hj=>⟨c-j,a9 (by have:=a8 hj;omega),by have:=a8 hj;omega⟩) (fun j hj=>by have:=a8 hj;congr 2<;>omega);rw[tC,Al c le_rfl];simp[p0]
 have x4:S0.card=(m-1).choose k*(m-1).choose k:=(by simpa using Fi false k S0 (fun I=>by simp[S0]))
 have sr:S1.card=if k=0 then 0 else (m-1).choose k*(m-1).choose (k-1):=by
  cases k with
  | zero=>
   simp only[↓reduceIte,bm];ext I;simp only[S1,ot,bG,bT,bO,fc,fr,bm,bf,ff];rintro⟨⟨rfl,_⟩,O2⟩;exact bf pz O2
  | succ k'=>
   simp only[f6,↓reduceIte,f7];have h1:2*k'+1=2*(k'+1)-1:=by omega
   simpa using Fi true k' S1 (fun I=>by
    simp only[S1,bG,fZ]
    rw[show 2*(k'+1)=2*k'+2 by omega];rfl)
 rw[ye,x4,sr]
 cases k with
 | zero=>simp
 | succ k'=>
  simp only[f6,↓reduceIte,f7];have O3:m=(m-1)+1:=(by omega);have O4:m.choose (k'+1)=(m-1).choose k'+(m-1).choose (k'+1):=(by conv_lhs=>rw[O3];exact cn (m-1) k');rw[O4];ring
lemma ov {m k:ℕ} (hm:1<=m) (hk:1<=k) (ts:k<=m): (ot m (2*k-1)).card=(m-1).choose (k-1)*m.choose k:=by have h1:2*m-1-(2*k-1)=2*(m-k):=(by omega);rw[ow hm (by omega),h1,ou hm];rw[co (show k<=m by omega)];have h2:m-1-(m-k)=k-1:=(by omega);rw[<-co (show m-k<=m-1 by omega),h2]
lemma oi (N a b:ℕ): ∑ u∈range (N+1),u.choose a*(N-u).choose b=(N+1).choose (a+b+1):=by
 induction N generalizing a b with
 | zero=>
  simp only[Nat.zero_add,Finset.range_one,cL,eB]
  cases a with
  | zero=>
   cases b with
   | zero=>simp
   | succ b'=>
    simp only[cM,eC,fr,Nat.zero_add];exact (cp (by omega)).symm
  | succ a'=>
   simp only[eC,zero_mul];exact (cp (by omega)).symm
 | succ N ih=>
  cases b with
  | zero=>
   simp only[cM,fq,fp];rw[dc,cn]
   have:=ih a 0
   simp only[cM,fq,fp] at this
   simp only[Nat.succ_eq_add_one] at *
   omega
  | succ b'=>
   rw[dc];simp only[ci,eC,fr,fp];have pN:∀u∈range (N+1),u.choose a*(N+1-u).choose (b'+1)=u.choose a*(N-u).choose b'+u.choose a*(N-u).choose (b'+1):=(by intro u hu;have pH:u<=N:=ap (a8 hu);have pK:N+1-u=(N-u)+1:=(by omega);rw[pK,cn,fs]);rw[bJ rfl pN,bi,ih a b',ih a (b'+1)];have pj:a+(b'+1)+1=(a+b'+1)+1:=(by omega);rw[pj];exact (cn (N+1) (a+b'+1)).symm
lemma oh (N r:ℕ): ∑ t∈range (N+1),t.choose r=(N+1).choose (r+1):=by
 have:=oi N r 0
 simpa[cM] using this
lemma ol {m:ℕ} (hm:1<=m) (f T:ℕ->ℕ) (h:∀r∈range m,f r+(if r+1< m then T (r+1) else 0)=T r): ∑ r∈range m,f r=T 0:=by
 have Al:∀j:ℕ,j< m->∑ r∈Ico j m,f r=T j:=by
  intro j hj;generalize hd:m-1-j=d
  induction d generalizing j with
  | zero=>
   have yk:j=m-1:=(by omega);subst yk;have O5:Ico (m-1) m={m-1}:=(by ext x;simp[cz];omega);rw[O5,cL];have hr:=h (m-1) (a9 (by omega));simpa[show ¬(m-1+1< m) by omega] using hr
  | succ d' ih=>
   rw[f8 hj f,ih (j+1) (by omega) (by omega)];have hr:=h j (a9 hj);simpa[show j+1< m by omega] using hr
 rw[show range m=Ico 0 m by ext x;simp];exact Al 0 (by omega)
lemma gT {n k:ℕ} (hn:4<=n) (hk2:2<=k) (hkn:k<=n): ∑ a∈range (n-1),∑ b∈range (n-1),∑ r∈range (k-1),(ig (min a b) (n-2) (k-2-r) (k-2-r)).card*(n-2-max a b).choose (2*r)=(n-2).choose (k-2)*(n.choose k+(n-1).choose k):=by
 have O6:∀(f g:ℕ->ℕ),∑ a∈range (n-1),∑ b∈range (n-1),f (min a b)*g (max a b)=∑ m∈range (n-1),f m*(2*(∑ M∈Ico m (n-1),g M)-g m):=by
  intro f g;have rN:∀a∈range (n-1),∑ b∈range (n-1),f (min a b)*g (max a b)=(∑ b∈Ico a (n-1),f a*g b)+(∑ b∈range a,f b*g a):=(by intro a ha;have Zv:a< n-1:=a8 ha;rw[<-ew (s:=range (n-1)) (p:=fun b=>a<=b)];congr 1;{have hf:(range (n-1)).filter (fun b=>a<=b)=Ico a (n-1):=(by ext b;simp[cz];omega);rw[hf];apply bJ rfl;intro b hb;have pH:a<=b:=(aq hb).1;rw[Nat.min_eq_left pH,Nat.max_eq_right pH]};{have hf:(range (n-1)).filter (fun b=>¬a<=b)=range a:=(by ext b;simp;omega);rw[hf];apply bJ rfl;intro b hb;have hlt:b< a:=a8 hb;rw[Nat.min_eq_right (g3 hlt),Nat.max_eq_left (g3 hlt)]});rw[bJ rfl rN,bi]
  have O7:∑ a∈range (n-1),∑ b∈range a,f b*g a=∑ m∈range (n-1),∑ M∈Ico (m+1) (n-1),f m*g M:=by
   rw[f9,f9];refine eA (fun p _=>⟨p.2,p.1⟩) ?_ ?_ ?_ ?_;{intro⟨a,b⟩ hp;simp only[ef,cT,cz] at hp ⊢;omega}
   ·
    intro⟨a₁,Zw⟩ _ ⟨a₂,Zx⟩ _ h
    cases h;rfl
   {intro⟨m,M⟩ hp;simp only[ef,cT,cz] at hp;exact⟨⟨M,m⟩,by simp only[ef,cT];omega,rfl⟩};{intro _ _;rfl}
  rw[O7,<-bi];apply bJ rfl;intro m hm;have Fl:m< n-1:=a8 hm;rw[<-bz,<-bz,<-fs];congr 1;have Zy:∑ M∈Ico m (n-1),g M=g m+∑ M∈Ico (m+1) (n-1),g M:= f8 Fl g;omega
 rw[dF];have O8:∀b∈range (n-1),∑ a∈range (n-1),∑ r∈range (k-1),(ig (min a b) (n-2) (k-2-r) (k-2-r)).card*(n-2-max a b).choose (2*r)=∑ r∈range (k-1),∑ a∈range (n-1),(ig (min a b) (n-2) (k-2-r) (k-2-r)).card*(n-2-max a b).choose (2*r):= fun _ _=>dF;rw[bJ rfl O8,dF];have Am:∀r∈range (k-1),∑ b∈range (n-1),∑ a∈range (n-1),(ig (min a b) (n-2) (k-2-r) (k-2-r)).card*(n-2-max a b).choose (2*r)=∑ m∈range (n-1),(ig m (n-2) (k-2-r) (k-2-r)).card*((n-1-m).choose (2*r+1)+(n-2-m).choose (2*r+1)):=(by intro r _;rw[dF,O6 (fun m=>(ig m (n-2) (k-2-r) (k-2-r)).card) (fun M=>(n-2-M).choose (2*r))];apply bJ rfl;intro m hm;have Fl:m< n-1:=a8 hm;congr 1;have O9:∑ M∈Ico m (n-1),(n-2-M).choose (2*r)=(n-1-m).choose (2*r+1):=(by have hbij:∑ M∈Ico m (n-1),(n-2-M).choose (2*r)=∑ t∈range (n-1-m),t.choose (2*r):=(by refine eA (fun M _=>n-2-M) ?_ ?_ ?_ ?_;{intro M hM;simp only[cz] at hM;simp only[cT];omega};{intro Zz uw aa0 x5 pF;simp only[cz] at uw x5;omega};{intro t ht;simp only[cT] at ht;exact⟨n-2-t,by simp only[cz];omega,by omega⟩};{intro _ _;rfl});rw[hbij];have ph:n-1-m=(n-2-m)+1:=(by omega);rw[ph,oh]);rw[O9];have aa1:(n-1-m).choose (2*r+1)=(n-2-m).choose (2*r)+(n-2-m).choose (2*r+1):=(by have ph:n-1-m=(n-2-m)+1:=(by omega);rw[ph,cn]);omega);rw[bJ rfl Am];let T:ℕ->ℕ:=fun r=>(n-2).choose (k-2-r)*(n.choose (k+r)+(n-1).choose (k+r))
 have An:∀r∈range (k-1),(∑ m∈range (n-1),(ig m (n-2) (k-2-r) (k-2-r)).card*((n-1-m).choose (2*r+1)+(n-2-m).choose (2*r+1)))+(if r+1< k-1 then T (r+1) else 0)=T r:=by
  intro r hr;have Oa:r< k-1:=a8 hr;let q:=k-2-r;have ux:k-2-r=q:=rfl;have Fm:∀a:ℕ,∑ m∈range (n-1),m.choose a*(n-1-m).choose (2*r+1)=n.choose (a+2*r+2):=(by intro a;have h1:=oi (n-1) a (2*r+1);rw[dc] at h1;simp only[ci,eC,fr,fp] at h1;have hn1:(n-1)+1=n:=(by omega);have x6:a+(2*r+1)+1=a+2*r+2:=(by omega);rw[hn1,x6] at h1;exact h1);have Fn:∀a:ℕ,∑ m∈range (n-1),m.choose a*(n-2-m).choose (2*r+1)=(n-1).choose (a+2*r+2):=(by intro a;have h1:=oi (n-2) a (2*r+1);have vh:(n-2)+1=n-1:=(by omega);have x6:a+(2*r+1)+1=a+2*r+2:=(by omega);rw[vh,x6] at h1;exact h1)
  cases hq0:q with
  | zero=>
   have hnot:¬(r+1< k-1):=(by omega);simp only[hnot,↓reduceIte,fp];have Ao:∀m∈range (n-1),(ig m (n-2) 0 0).card*((n-1-m).choose (2*r+1)+(n-2-m).choose (2*r+1))=m.choose 0*(n-1-m).choose (2*r+1)+m.choose 0*(n-2-m).choose (2*r+1):=(by intro m _;rw[il,fs]);simp only[ux,hq0];rw[bJ rfl Ao,bi,Fm 0,Fn 0];dsimp only[T];rw[ux,hq0,cM,one_mul];have Ob:0+2*r+2=k+r:=(by omega);rw[Ob]
  | succ q'=>
   have hlt:r+1< k-1:=(by omega);simp only[hlt,↓reduceIte];have Ap:∀m∈range (n-1),(ig m (n-2) (q'+1) (q'+1)).card*((n-1-m).choose (2*r+1)+(n-2-m).choose (2*r+1))+m.choose (q'+2)*(n-2).choose q'*((n-1-m).choose (2*r+1)+(n-2-m).choose (2*r+1))=m.choose (q'+1)*(n-2).choose (q'+1)*((n-1-m).choose (2*r+1)+(n-2-m).choose (2*r+1)):=(by intro m hm;have Oc:m<=n-2:=(by have:=a8 hm;omega);rw[<-add_mul,ii Oc le_rfl]);have ss:=bJ rfl Ap;rw[bi] at ss;have hV:∀a c:ℕ,∑ m∈range (n-1),m.choose a*(n-2).choose c*((n-1-m).choose (2*r+1)+(n-2-m).choose (2*r+1))=(n-2).choose c*(n.choose (a+2*r+2)+(n-1).choose (a+2*r+2)):=(by intro a c;have pN:∀m∈range (n-1),m.choose a*(n-2).choose c*((n-1-m).choose (2*r+1)+(n-2-m).choose (2*r+1))=(n-2).choose c*(m.choose a*(n-1-m).choose (2*r+1))+(n-2).choose c*(m.choose a*(n-2-m).choose (2*r+1)):=fun m _=>(by ring);rw[bJ rfl pN,bi,<-bz,<-bz,Fm a,Fn a,<-fs]);rw[hV (q'+2) q',hV (q'+1) (q'+1)] at ss;have h1:q'+2+2*r+2=k+(r+1):=(by omega);have h2:q'+1+2*r+2=k+r:=(by omega);have h3:k-2-(r+1)=q':=(by omega);dsimp only[T];rw[h3,<-h1,ux,hq0,<-h2];exact ss
 exact ol (by omega) (fun r=>∑ m∈range (n-1),(ig m (n-2) (k-2-r) (k-2-r)).card*((n-1-m).choose (2*r+1)+(n-2-m).choose (2*r+1))) T An
lemma gS {n k:ℕ} (hn:4<=n) (hk1:1<=k) (hkn:k<=n): ∑ a∈range (n-1),∑ r∈range k,(ig a (n-2) (k-1-r) (k-1-r)).card*(n-2-a).choose (2*r)=(n-2).choose (k-1)*(n-1).choose k:=by
 rw[dF];let T:ℕ->ℕ:=fun r=>(n-2).choose (k-1-r)*(n-1).choose (k+r)
 have An:∀r∈range k,(∑ a∈range (n-1),(ig a (n-2) (k-1-r) (k-1-r)).card*(n-2-a).choose (2*r))+(if r+1< k then T (r+1) else 0)=T r:=by
  intro r hr;have Oa:r< k:=a8 hr;let q:=k-1-r;have ux:k-1-r=q:=rfl;have Fo:∀c:ℕ,∑ a∈range (n-1),a.choose c*(n-2-a).choose (2*r)=(n-1).choose (c+2*r+1):=(by intro c;have h1:=oi (n-2) c (2*r);have vh:(n-2)+1=n-1:=(by omega);rw[vh] at h1;exact h1)
  cases hq0:q with
  | zero=>
   have hnot:¬(r+1< k):=(by omega);simp only[hnot,↓reduceIte,fp,ux,hq0];have Ao:∀a∈range (n-1),(ig a (n-2) 0 0).card*(n-2-a).choose (2*r)=a.choose 0*(n-2-a).choose (2*r):=fun a _=>(by rw[il]);rw[bJ rfl Ao,Fo 0];dsimp only[T];rw[ux,hq0,cM,one_mul];congr 1;omega
  | succ q'=>
   have hlt:r+1< k:=(by omega);simp only[hlt,↓reduceIte];have Ap:∀a∈range (n-1),(ig a (n-2) (q'+1) (q'+1)).card*(n-2-a).choose (2*r)+a.choose (q'+2)*(n-2).choose q'*(n-2-a).choose (2*r)=a.choose (q'+1)*(n-2).choose (q'+1)*(n-2-a).choose (2*r):=(by intro a ha;have Od:a<=n-2:=(by have:=a8 ha;omega);rw[<-add_mul,ii Od le_rfl]);have ss:=bJ rfl Ap;rw[bi] at ss;have hV:∀c d:ℕ,∑ a∈range (n-1),a.choose c*(n-2).choose d*(n-2-a).choose (2*r)=(n-2).choose d*(n-1).choose (c+2*r+1):=(by intro c d;have pN:∀a∈range (n-1),a.choose c*(n-2).choose d*(n-2-a).choose (2*r)=(n-2).choose d*(a.choose c*(n-2-a).choose (2*r)):=fun _ _=>(by ring);rw[bJ rfl pN,<-bz,Fo c]);rw[hV (q'+2) q',hV (q'+1) (q'+1)] at ss;have h1:q'+2+2*r+1=k+(r+1):=(by omega);have h2:q'+1+2*r+1=k+r:=(by omega);have h3:k-1-(r+1)=q':=(by omega);dsimp only[T];rw[h3,<-h1,ux,hq0,<-h2];exact ss
 exact ol hk1 (fun r=>∑ a∈range (n-1),(ig a (n-2) (k-1-r) (k-1-r)).card*(n-2-a).choose (2*r)) T An
lemma gX {n k:ℕ} (hn:4<=n) (hkn:k<=n): (n-2).choose k*(n-1).choose k+2*(if 1<=k then (n-2).choose (k-1)*(n-1).choose k else 0)+(if 2<=k then (n-2).choose (k-2)*(n.choose k+(n-1).choose k) else 0)=n.choose k*((n-2).choose k+(if 1<=k then (n-2).choose (k-1) else 0)+(if 2<=k then (n-2).choose (k-2) else 0)):=by
 have Oe:n=(n-1)+1:=(by omega);have Fp:n-1=(n-2)+1:=by omega
 cases k with
 | zero=>simp
 | succ k'=>
  cases k' with
  | zero=>
   simp only[Nat.reduceAdd,fu,↓reduceIte,ci,cM,show ¬(2<=1) by decide,fp,one_mul,dd];have:(n-2)+1=n-1:=(by omega);have:(n-1)+1=n:=(by omega);zify [show 2<=n by omega,show 1<=n by omega];ring
  | succ rD=>
   simp only[show 1<=rD+2 by omega,show 2<=rD+2 by omega,↓reduceIte,show rD+2-1=rD+1 by omega,show rD+2-2=rD by omega];have Og:n.choose (rD+2)=(n-1).choose (rD+1)+(n-1).choose (rD+2):=(by conv_lhs=>rw[Oe,cn]);have Oh:(n-1).choose (rD+1)=(n-2).choose rD+(n-2).choose (rD+1):=(by conv_lhs=>rw[Fp,cn]);have Oi:(n-1).choose (rD+2)=(n-2).choose (rD+1)+(n-2).choose (rD+2):=(by conv_lhs=>rw[Fp,cn]);rw[Og,Oh,Oi];ring
lemma gY {n k:ℕ} (hn:4<=n) (hkn:k<=n): n.choose k*((n-2).choose k+(if 1<=k then (n-2).choose (k-1) else 0)+(if 2<=k then (n-2).choose (k-2) else 0))=n.choose (n-k)*((n-2).choose (n-k)+(if 1<=n-k then (n-2).choose (n-k-1) else 0)+(if 2<=n-k then (n-2).choose (n-k-2) else 0)):=by rw[co hkn];congr 1;by_cases hk0:k=0;{subst hk0;simp only[cM,show ¬(1<=0) by decide,show ¬(2<=0) by decide,↓reduceIte,fp,eB,show 1<=n by omega,show 2<=n by omega];rw[cp (by omega),cp (by omega),eD]};{by_cases hk1:k=1;{subst hk1;simp only[fu,↓reduceIte,ci,cM,show ¬(2<=1) by decide,fp,show 1<=n-1 by omega,show 2<=n-1 by omega,dd];have h1:n-1-1=n-2:=(by omega);have h2:n-1-2=n-3:=(by omega);have rn:(n-2).choose (n-3)=n-2:=(by rw[<-co (show n-3<=n-2 by omega),show n-2-(n-3)=1 by omega,dd]);rw[cp (by omega),h1,h2,eD,rn];omega};{by_cases hkn0:k=n;{subst k;simp only[ci,cM,show ¬(1<=0) by decide,show ¬(2<=0) by decide,↓reduceIte,fp,show 1<=n by omega,show 2<=n by omega];rw[cp (by omega),cp (by omega),eD]};{by_cases hkn1:k=n-1;{subst k;have pK:n-(n-1)=1:=(by omega);simp only[pK,fu,↓reduceIte,ci,cM,show ¬(2<=1) by decide,fp,show 1<=n-1 by omega,show 2<=n-1 by omega,dd];have h1:n-1-1=n-2:=(by omega);have h2:n-1-2=n-3:=(by omega);have rn:(n-2).choose (n-3)=n-2:=(by rw[<-co (show n-3<=n-2 by omega),show n-2-(n-3)=1 by omega,dd]);rw[cp (by omega),h1,h2,eD,rn];omega};{have Oj:2<=k:=(by omega);have hkn2:k<=n-2:=(by omega);simp only[show 1<=k by omega,Oj,show 1<=n-k by omega,show 2<=n-k by omega,↓reduceIte];have h1:(n-2).choose k=(n-2).choose (n-k-2):=(by rw[<-co hkn2];congr 1;omega);have h2:(n-2).choose (k-1)=(n-2).choose (n-k-1):=(by rw[<-co (by omega:k-1<=n-2)];congr 1;omega);have h3:(n-2).choose (k-2)=(n-2).choose (n-k):=(by rw[<-co (by omega:k-2<=n-2)];congr 1;omega);rw[h1,h2,h3];ring}}}}
end D
namespace C
open K D
noncomputable abbrev gp (P:Prop):Bool:=@Decidable.decide P (Classical.propDecidable P)
def gq (n:ℕ) (_:1<=n):Matrix (Fin n) (Fin n) ℤ:=fun i j=>if i=j then 2 else if i.val+1=j.val\/j.val+1=i.val then -1 else 0
def gr (n:ℕ) (_:2<=n):Matrix (Fin n) (Fin n) ℤ:=fun i j=>if i=j then 2 else if i.val+1=j.val then if j.val+1=n then -2 else -1 else if j.val+1=i.val then -1 else 0
def gs (n:ℕ) (_:2<=n):Matrix (Fin n) (Fin n) ℤ:=fun i j=>if i=j then 2 else if i.val+1=j.val then -1 else if j.val+1=i.val then if i.val+1=n then -2 else -1 else 0
def gt (n:ℕ) (_:4<=n):Matrix (Fin n) (Fin n) ℤ:=fun i j=>if i=j then 2 else if (i.val+1=j.val/\j.val+1< n)\/(j.val+1=i.val/\i.val+1< n) then -1 else if (i.val+3=n/\j.val+1=n)\/(j.val+3=n/\i.val+1=n) then -1 else 0
def kU {r:ℕ} (k:Fin r):Fin r->ℤ:=fun i=>if i=k then 1 else 0
def p6 {r:ℕ} (v:Fin r->ℤ):ℤ:=∑ i:Fin r,v i
def oI {r:ℕ} (C:Matrix (Fin r) (Fin r) ℤ) (k:Fin r) (v:Fin r->ℤ):Fin r->ℤ:=fun i=>if i=k then v k-∑ j:Fin r,v j*C j k else v i
def nR {r:ℕ} (C:Matrix (Fin r) (Fin r) ℤ) (d:Fin r->ℕ) (v:Fin r->ℤ):ℤ:=∑ i:Fin r,∑ j:Fin r,v i*(C i j*(d j:ℤ))*v j
def m6 {r:ℕ} (pos:O (Fin r->ℤ)) (A:O (Fin r->ℤ)):Prop:=A⊆pos/\∀u∈A,∀v∈A,u≠v->¬(∀i:Fin r,u i<=v i)
def mS {r:ℕ} (pos:O (Fin r->ℤ)) (k:ℤ):O (Fin r->ℤ):=pos.filter (fun v=>p6 v=k)
def nX {r:ℕ} (C:Matrix (Fin r) (Fin r) ℤ) (d:Fin r->ℕ) (A:O (Fin r->ℤ)) (s:ℤ):ℕ:=(A.filter (fun v=>nR C d v=s)).card
def oW (r:ℕ):O (Fin r->ℤ):=univ.image kU
lemma kV {r:ℕ}:Injective (kU (r:=r)):=by intro i j h;have hi:=fi h i;simp only[kU,↓reduceIte] at hi;by_contra hne;rw[gA hne] at hi;omega
lemma i3 (r:ℕ):(oW r).card=r:=by rw[oW,bg _ kV,bj,bk]
lemma p7 {r:ℕ} (k:Fin r):p6 (kU k)=1:=by simp[p6,kU]
lemma nS {r:ℕ} (C:Matrix (Fin r) (Fin r) ℤ) (d:Fin r->ℕ) (k:Fin r): nR C d (kU k)=C k k*(d k:ℤ):=by dsimp only[nR,kU];rw[bo k];{simp};{intro i _ r1;simp[r1]};{intro hk;exact ft (bH k) hk}
lemma nW {r:ℕ} {C:Matrix (Fin r) (Fin r) ℤ} {d:Fin r->ℕ} (sk:∀k,C k k=2) (Aq:∀i j,C i j*(d j:ℤ)=C j i*(d i:ℤ)) (k:Fin r) (v:Fin r->ℤ): nR C d (oI C k v)=nR C d v:=by let c:ℤ:=∑ j:Fin r,v j*C j k;have Ol:∀i:Fin r,oI C k v i=v i-if i=k then c else 0:=(by intro i;dsimp only[oI,c];split_ifs with h;{subst h;ring};{ring});dsimp only[nR];have Om:∀i:Fin r,∑ j:Fin r,oI C k v i*(C i j*(d j:ℤ))*oI C k v j=(∑ j:Fin r,v i*(C i j*(d j:ℤ))*v j)-(∑ j:Fin r,(if i=k then c else 0)*(C i j*(d j:ℤ))*v j)-(∑ j:Fin r,v i*(C i j*(d j:ℤ))*(if j=k then c else 0))+(∑ j:Fin r,(if i=k then c else 0)*(C i j*(d j:ℤ))*(if j=k then c else 0)):=(by intro i;simp_rw[Ol];have Ar:∀j:Fin r,(v i-if i=k then c else 0)*(C i j*(d j:ℤ))*(v j-if j=k then c else 0)=v i*(C i j*(d j:ℤ))*v j-(if i=k then c else 0)*(C i j*(d j:ℤ))*v j-v i*(C i j*(d j:ℤ))*(if j=k then c else 0)+(if i=k then c else 0)*(C i j*(d j:ℤ))*(if j=k then c else 0):=fun _=>(by ring);simp_rw[Ar,bi,br]);simp_rw[Om,bi,br];have On:∑ i:Fin r,∑ j:Fin r,(if i=k then c else 0)*(C i j*(d j:ℤ))*v j=c*c*(d k:ℤ):=(by rw[bo k];{simp only[↓reduceIte];have uy:∀j:Fin r,c*(C k j*(d j:ℤ))*v j=(v j*C j k)*(c*(d k:ℤ)):=(by intro j;rw[Aq k j];ring);simp_rw[uy,<-eg];dsimp only[c];ring};{intro i _ r1;simp[r1]};{intro hk;exact ft (bH k) hk});have Oo:∑ i:Fin r,∑ j:Fin r,v i*(C i j*(d j:ℤ))*(if j=k then c else 0)=c*c*(d k:ℤ):=(by have Am:∀i:Fin r,∑ j:Fin r,v i*(C i j*(d j:ℤ))*(if j=k then c else 0)=(v i*C i k)*(c*(d k:ℤ)):=(by intro i;rw[bo k];{simp only[↓reduceIte];ring};{intro j _ sl;simp[sl]};{intro hk;exact ft (bH k) hk});simp_rw[Am,<-eg];dsimp only[c];ring);have Oq:∑ i:Fin r,∑ j:Fin r,(if i=k then c else 0)*(C i j*(d j:ℤ))*(if j=k then c else 0)=2*(c*c*(d k:ℤ)):=(by rw[bo k];{rw[bo k];{simp only[↓reduceIte,sk k];ring};{intro j _ sl;simp[sl]};{intro hk;exact ft (bH k) hk}};{intro i _ r1;simp[r1]};{intro hk;exact ft (bH k) hk});rw[On,Oo,Oq];ring
lemma nY {r:ℕ} (C:Matrix (Fin r) (Fin r) ℤ) (d:Fin r->ℕ) (A:O (Fin r->ℤ)) (c s:ℤ) (h:∀v∈A,nR C d v=c): nX C d A s=if s=c then A.card else 0:=by dsimp only[nX];split_ifs with Fq;{subst Fq;rw[f4 h]};{rw[fA (fun v hv=>by rw[h v hv];exact Ne.symm Fq),dE]}
lemma nZ {r:ℕ} (C:Matrix (Fin r) (Fin r) ℤ) (d:Fin r->ℕ) (A:O (Fin r->ℤ)) {rR rS:ℤ} (hne:rR≠rS) (h:∀v∈A,nR C d v=rR\/nR C d v=rS): nX C d A rR+nX C d A rS=A.card/\∀s:ℤ,s≠rR->s≠rS->nX C d A s=0:=by
 constructor;{dsimp only[nX];rw[<-be];{congr 1;ext v;simp only[bS,bG];exact⟨fun hv=>hv.elim And.left And.left,fun hv=>(h v hv).elim (fun h1=>inl ⟨hv,h1⟩) (fun h2=>inr ⟨hv,h2⟩)⟩};{rw[bd];intro v h1 h2;exact hne ((a0 h1).2.symm.trans (a0 h2).2)}}
 ·
  intro s h1 h2;dsimp only[nX]
  rw[fA (fun v hv=>by
    rcases h v hv with pw | qZ;{rw[pw];exact Ne.symm h1}
    ·
     rw[qZ];exact Ne.symm h2),
   dE]
structure gQ (r:ℕ) (C:Matrix (Fin r) (Fin r) ℤ) where
 pos:O (Fin r->ℤ)
 d:Fin r->ℕ
 d_pos:∀i,0< d i
 d_symm:∀i j,C i j*(d j:ℤ)=C j i*(d i:ℤ)
 nonneg:∀v∈pos,∀i,0<=v i
 ht_pos:∀v∈pos,1<=p6 v
 simple_mem:∀k:Fin r,kU k∈pos
 refl_closed:∀v∈pos,∀k:Fin r,v≠kU k->oI C k v∈pos
 hmax:ℕ
 hmax_pos:1<=hmax
 ht_le_hmax:∀v∈pos,p6 v<=hmax
 exists_hmax:∃v∈pos,p6 v=hmax
 layer_full_supp:∀k:ℕ,2<=k->k<=hmax->∀i:Fin r,∃v∈mS pos k,0< v i
 layer_len_symm:∀k:ℕ,2<=k->k<=hmax->∀s:ℤ,
  nX C d (mS pos k) s+nX C d (mS pos ((hmax+2-k:ℕ):ℤ)) s =
   nX C d (oW r) s
 antichain_sig_le:∀A,m6 pos A ->
  ∀s:ℤ,nX C d A s<=nX C d (oW r) s
 antichain_sig_symm:∀(pO:ℤ->ℕ),
  (∀s:ℤ,pO s<=nX C d (oW r) s) →
  (pos.powerset.filter (fun A=>gp
   (m6 pos A/\∀s:ℤ,nX C d A s=pO s))).card =
  (pos.powerset.filter (fun A=>gp
   (m6 pos A/\∀s:ℤ,nX C d A s=nX C d (oW r) s-pO s))).card
lemma od {n k:ℕ} {S:O (Fin n)} (hS:S.card=k) (f:Fin k->Fin n) (tt:StrictMono f) (tu:univ.image f=S): ∀t:Fin k,f t=S.orderEmbOfFin hS t:=by
 let e:=S.orderEmbOfFin hS;have Os:univ.image e=S:=(by ext x;simp only[bM,bH,fc];constructor;{rintro⟨t,rfl⟩;exact cN S hS t};{intro hx;have pM:x∈Set.range e:=(by rw[cE];exact hx);exact pM})
 have Ot:∀m:ℕ,(hm:m< k)→ f ⟨m,hm⟩=e ⟨m,hm⟩:=by
  intro m
  induction m using cO with
  | ind m ih=>
   intro hm;have Fr:f ⟨m,hm⟩∈S:=(by rw[<-tu];exact bc f (bH _));have Fs:e ⟨m,hm⟩∈S:=cN S hS ⟨m,hm⟩;rw[<-Os] at Fr;rcases a4 Fr with⟨u,_,hu⟩
   have Ou:m<=u.val:=by
    by_contra hlt;have pF:=ih u.val (by omega) u.isLt;have h1:f ⟨u.val,u.isLt⟩=f ⟨m,hm⟩:=pF.trans hu;have h2:=tt.injective h1
    have:=fh Fin.val h2;dsimp at this;omega
   rw[<-tu] at Fs;rcases a4 Fs with⟨v,_,hv⟩
   have Ov:m<=v.val:=by
    by_contra hlt;have pF:=ih v.val (by omega) v.isLt;have h1:e ⟨v.val,v.isLt⟩=e ⟨m,hm⟩:=pF.symm.trans hv;have h2:=e.injective h1
    have:=fh Fin.val h2;dsimp at this;omega
   apply fk;{rw[<-hv];exact tt.monotone (show (⟨m,hm⟩:Fin k)<=v from Ov)};{rw[<-hu];exact e.monotone (show (⟨m,hm⟩:Fin k)<=u from Ou)}
 intro t;exact Ot t.val t.isLt
def m3 (a b:ℕ):O (Fin a × Fin b):=(univ ×ˢ univ).filter (fun pq=>pq.1.val<=pq.2.val)
def m7 {a b:ℕ} (A:O (Fin a × Fin b)):Prop:=∀u∈A,∀v∈A,u≠v->¬(v.1.val<=u.1.val/\u.2.val<=v.2.val)
lemma m1 {a b k:ℕ} {A:O (Fin a × Fin b)} (pK:A⊆m3 a b) (hcard:A.card=k) (pS:m7 A): let I:=A.image fst
  let J:=A.image snd
  ∃(hI:I.card=k) (hJ:J.card=k),
   A=univ.image (fun t:Fin k=>(I.orderEmbOfFin hI t,J.orderEmbOfFin hJ t)):=by
 intro I J;have rT:Set.InjOn fst (A:Set (Fin a × Fin b)):=(by intro u hu v hv pF;by_contra hne;rcases fj u.2.val v.2.val with pH | pH;{exact pS u hu v hv hne ⟨by rw[pF],pH⟩};{exact pS v hv u hu (Ne.symm hne) ⟨by rw[pF],pH⟩});have uz:Set.InjOn snd (A:Set (Fin a × Fin b)):=(by intro u hu v hv pF;by_contra hne;rcases fj v.1.val u.1.val with pH | pH;{exact pS u hu v hv hne ⟨pH,by rw[pF]⟩};{exact pS v hv u hu (Ne.symm hne) ⟨pH,by rw[pF]⟩});have hI:I.card=k:=(by rw[bZ rT,hcard]);have hJ:J.card=k:=(by rw[bZ uz,hcard]);refine⟨hI,hJ,?_⟩;let eI:=I.orderEmbOfFin hI;let eJ:=J.orderEmbOfFin hJ;have hex:∀t:Fin k,∃u∈A,u.1=eI t:=fun t=>(by have hm:eI t∈I:=cN I hI t;rcases a4 hm with⟨u,hu,qe⟩;exact⟨u,hu,qe⟩)
 classical
 let f:Fin k->Fin b:=fun t=>(hex t).choose.2;have x7:∀t:Fin k,(eI t,f t)∈A:=fun t=>(by have qV:=(hex t).choose_spec;have pF:(eI t,f t)=(hex t).choose:=ba qV.2.symm rfl;rw[pF];exact qV.1);have tt:StrictMono f:=(by intro pW pX hlt;have qe:=x7 pW;have rA:=x7 pX;have hne:(eI pW,f pW)≠(eI pX,f pX):=fun h=> fm hlt (eI.injective (fh fst h));have h1lt:(eI pW).val< (eI pX).val:=eI.strictMono hlt;by_contra hge;have pH:(f pX).val<=(f pW).val:=(by exact Nat.not_lt.mp hge);exact pS (eI pX,f pX) rA (eI pW,f pW) qe (Ne.symm hne) ⟨g3 h1lt,pH⟩);have tu:univ.image f=J:=(by ext y;simp only[bM,bH,fc];constructor;{rintro⟨t,rfl⟩;exact a5 ⟨(eI t,f t),x7 t,rfl⟩};{intro hy;rcases a4 hy with⟨u,hu,rfl⟩;have As:u.1∈I:=bc fst hu;have:u.1∈Set.range eI:=(by rw[cE];exact As);rcases this with⟨t,ht⟩;have v8:(eI t,f t)=u:=rT (x7 t) hu ht;exact⟨t,by simpa using fh snd v8⟩});have yl:=od hJ f tt tu;apply dy;{intro u hu;have As:u.1∈I:=bc fst hu;have:u.1∈Set.range eI:=(by rw[cE];exact As);rcases this with⟨t,ht⟩;have v8:(eI t,f t)=u:=rT (x7 t) hu ht;rw[bM];exact⟨t,bH t,by rw[<-yl t,v8]⟩};{rw[bg _ (fun pW pX h=>eI.injective (fh fst h)),bj,bk,hcard]}
lemma m8 {a b:ℕ} {A:O (Fin a × Fin b)} (pK:A⊆m3 a b) (pS:m7 A) (x:ℕ): iH (A.image snd) x<=iH (A.image fst) x:=by
 dsimp only[iH];have uz:Set.InjOn snd (A:Set (Fin a × Fin b)):=(by intro u hu v hv pF;by_contra hne;rcases fj v.1.val u.1.val with pH | pH;{exact pS u hu v hv hne ⟨pH,by rw[pF]⟩};{exact pS v hv u hu (Ne.symm hne) ⟨pH,by rw[pF]⟩});have rT:Set.InjOn fst (A:Set (Fin a × Fin b)):=(by intro u hu v hv pF;by_contra hne;rcases fj u.2.val v.2.val with pH | pH;{exact pS u hu v hv hne ⟨by rw[pF],pH⟩};{exact pS v hv u hu (Ne.symm hne) ⟨by rw[pF],pH⟩});have Ow:((A.image snd).filter (fun j=>j.val<=x)).card=(A.filter (fun u=>u.2.val<=x)).card:=(by rw[<-bZ (uz.mono (bU _ A))];congr 1;ext j;simp only[bG,bM];exact⟨fun⟨⟨u,hu,x8⟩,vs⟩=>⟨u,⟨hu,x8.symm▸vs⟩,x8⟩,fun⟨u,⟨hu,Au⟩,x8⟩=>⟨⟨u,hu,x8⟩,x8▸Au⟩⟩);have Ox:((A.image fst).filter (fun i=>i.val<=x)).card=(A.filter (fun u=>u.1.val<=x)).card:=(by rw[<-bZ (rT.mono (bU _ A))];congr 1;ext i;simp only[bG,bM];exact⟨fun⟨⟨u,hu,x9⟩,yd⟩=>⟨u,⟨hu,x9.symm▸yd⟩,x9⟩,fun⟨u,⟨hu,Au⟩,x9⟩=>⟨⟨u,hu,x9⟩,x9▸Au⟩⟩);rw[Ow,Ox];exact c5 fun u hu=>(by simp only[bG] at hu ⊢;exact⟨hu.1,le_trans (a0 (pK hu.1)).2 hu.2⟩)
lemma io {a b k:ℕ} {I:O (Fin a)} {J:O (Fin b)} (hI:I.card=k) (hJ:J.card=k) (x3:∀x< a,iH J x<=iH I x) (t:Fin k): (I.orderEmbOfFin hI t).val<=(J.orderEmbOfFin hJ t).val:=by let eI:=I.orderEmbOfFin hI;let eJ:=J.orderEmbOfFin hJ;by_contra hlt;have hgt:(eJ t).val< (eI t).val:=fB hlt;let x:=(eJ t).val;have aa2:=x3 x (fz hgt (eI t).isLt);have aa3:t.val+1<=iH J x:=(by dsimp only[iH];have pK:(univ.filter (fun s:Fin k=>s.val<=t.val)).image eJ⊆J.filter (fun j=>j.val<=x):=(by intro j hj;rcases a4 hj with⟨s,hs,rfl⟩;exact a3 ⟨cN J hJ s,eJ.monotone (a0 hs).2⟩);have vv:((univ.filter (fun s:Fin k=>s.val<=t.val)).image eJ).card=t.val+1:=(by rw[bg _ eJ.injective];have pF:(univ.filter (fun s:Fin k=>s.val<=t.val)).card=(range (t.val+1)).card:= bR (fun s _=>s.val) (fun s hs=>a9 (by simp at hs;omega)) (fun _ _ _ _ h=>bI h) (fun m hm=>⟨⟨m,by simp at hm;have:=t.isLt;omega⟩,a3 ⟨bH _,by have:=a8 hm;dsimp;omega⟩,rfl⟩);rw[pF,dG]);exact vv▸c5 pK);have Ft:iH I x<=t.val:=(by dsimp only[iH];have pK:I.filter (fun i=>i.val<=x)⊆(univ.filter (fun s:Fin k=>s.val< t.val)).image eI:=(by intro i hi;simp only[bG] at hi;have:i∈Set.range eI:=(by rw[cE];exact hi.1);rcases this with⟨s,rfl⟩;refine a5 ⟨s,a3 ⟨bH _,?_⟩,rfl⟩;by_contra hsge;have:(eI t).val<=(eI s).val:=eI.monotone (eh hsge);omega);have Oy:((univ.filter (fun s:Fin k=>s.val< t.val)).image eI).card=t.val:=(by rw[bg _ eI.injective];have pF:(univ.filter (fun s:Fin k=>s.val< t.val)).card=(range t.val).card:= bR (fun s _=>s.val) (fun s hs=>a9 (by simp at hs;exact hs)) (fun _ _ _ _ h=>bI h) (fun m hm=>⟨⟨m,by simp at hm;have:=t.isLt;omega⟩,a3 ⟨bH _,a8 hm⟩,rfl⟩);rw[pF,dG]);exact (c5 pK).trans (fl Oy));omega
lemma m4 {a b k:ℕ} (hab:a<=b): (((m3 a b).powersetCard k).filter (fun A=>gp (m7 A))).card=(ig a b k k).card:=by
 classical
 refine bR (fun A _=>(A.image fst,A.image snd)) ?_ ?_ ?_;{intro A hA;simp only[bG,bT,fZ] at hA;rcases hA with⟨⟨pK,hcard⟩,pS⟩;rcases m1 pK hcard pS with⟨hI,hJ,_⟩;simp only[ig,bG,bY,bT,bO,fc];exact⟨⟨hI,hJ⟩,fun x _=>m8 pK pS x⟩};{intro px h1 q8 h2 pF;simp only[bG,bT,fZ] at h1 h2;rcases m1 h1.1.1 h1.1.2 h1.2 with⟨ym,yn,v9⟩;rcases m1 h2.1.1 h2.1.2 h2.2 with⟨hI2,hJ2,Oz⟩;have P0:px.image fst=q8.image fst:=fh fst pF;have tv:px.image snd=q8.image snd:=fh snd pF;rw[v9,Oz];congr 1;funext t;exact ba (by simp[P0]) (by simp[tv])}
 ·
  intro⟨I,J⟩ pM;simp only[ig,bG,bY,bT,bO,fc] at pM;rcases pM with⟨⟨hI,hJ⟩,x3⟩;let eI:=I.orderEmbOfFin hI;let eJ:=J.orderEmbOfFin hJ;have pH:∀t:Fin k,(eI t).val<=(eJ t).val:=io hI hJ x3;let A:O (Fin a × Fin b):=univ.image (fun t:Fin k=>(eI t,eJ t));refine⟨A,?_,?_⟩
  ·
   simp only[bG,bT,fZ];refine⟨⟨?_,?_⟩,?_⟩;{intro u hu;rcases a4 hu with⟨t,_,rfl⟩;exact a3 ⟨aQ ⟨bH _,bH _⟩,pH t⟩};{rw[bg _ (fun pW pX h=>eI.injective (fh fst h)),bj,bk]}
   ·
    intro u hu v hv hne ⟨h1,h2⟩;rcases a4 hu with⟨pW,_,rfl⟩;rcases a4 hv with⟨pX,_,rfl⟩;have xA:pW≠pX:=fun h=>hne (by subst h;rfl);dsimp only at h1 h2;rcases lt_or_gt_of_ne xA with hlt | hgt;{have:(eI pW).val< (eI pX).val:=eI.strictMono hlt;omega};{have:(eJ pX).val< (eJ pW).val:=eJ.strictMono hgt;omega}
  {apply ba;{ext i;simp only[A,bM,bH,fc];constructor;{rintro⟨_,⟨t,rfl⟩,rfl⟩;exact cN I hI t};{intro hi;have:i∈Set.range eI:=(by rw[cE];exact hi);rcases this with⟨t,rfl⟩;exact⟨(eI t,eJ t),⟨t,rfl⟩,rfl⟩}};{ext j;simp only[A,bM,bH,fc];constructor;{rintro⟨_,⟨t,rfl⟩,rfl⟩;exact cN J hJ t};{intro hj;have:j∈Set.range eJ:=(by rw[cE];exact hj);rcases this with⟨t,rfl⟩;exact⟨(eI t,eJ t),⟨t,rfl⟩,rfl⟩}}}
def gn (n:ℕ):O (Fin (2*n-1) × Fin (2*n-1)):=(univ ×ˢ univ).filter (fun pq=>pq.1.val<=pq.2.val/\pq.1.val+pq.2.val<=2*n-2)
lemma gm {n:ℕ} (hn:1<=n): ∃(pe:O (Fin (2*n-1) × Fin (2*n-1))->O (Fin (2*n-1))) (qN:O (Fin (2*n-1))->O (Fin (2*n-1) × Fin (2*n-1))),(∀A,A⊆gn n->m7 A->pe A∈ot n (pe A).card/\qN (pe A)=A/\(pe A).card=2*A.card-(if ∃pq∈A,pq.1.val+pq.2.val=2*n-2 then 1 else 0)/\((⟨n-1,by omega⟩:Fin (2*n-1))∈pe A↔∃pq∈A,pq.2.val=n-1)/\((pe A).card%2=1↔∃pq∈A,pq.1.val+pq.2.val=2*n-2))/\(∀m,∀I∈ot n m,qN I⊆gn n/\m7 (qN I)/\pe (qN I)=I):=by
 classical
 let pe:O (Fin (2*n-1) × Fin (2*n-1))->O (Fin (2*n-1)):= fun A=>A.image fst∪A.image (fun pq=>Fin.rev pq.2)
 let qN:O (Fin (2*n-1))->O (Fin (2*n-1) × Fin (2*n-1)):=fun I=> let m:=I.card
  let eI:=I.orderEmbOfFin rfl
  (univ.filter (fun t:Fin m=>2*t.val<=m-1)).image (fun t=>(eI t,Fin.rev (eI ⟨m-1-t.val,by have:=t.isLt;omega⟩)))
 have Fu:∀(I:O (Fin (2*n-1))) (hcard:(I.image Fin.rev).card=I.card) (t:Fin I.card),(I.image Fin.rev).orderEmbOfFin hcard t=Fin.rev (I.orderEmbOfFin rfl ⟨I.card-1-t.val,by have:=t.isLt;omega⟩):=by
  intro I hcard t;let f:Fin I.card->Fin (2*n-1):= fun s=>Fin.rev (I.orderEmbOfFin rfl ⟨I.card-1-s.val,by have:=s.isLt;omega⟩)
  have tt:StrictMono f:=by
   intro rE rF hlt;dsimp only[f];have hgt:(⟨I.card-1-rF.val,by have:=rF.isLt;omega⟩:Fin I.card)< ⟨I.card-1-rE.val,by have:=rE.isLt;omega⟩:=(by show I.card-1-rF.val< I.card-1-rE.val;have:=rF.isLt;omega);have he:=(I.orderEmbOfFin rfl).strictMono hgt;show (Fin.rev _).val< (Fin.rev _).val;rw[bV,bV]
   have:=(I.orderEmbOfFin rfl ⟨I.card-1-rE.val,by have:=rE.isLt;omega⟩).isLt
   have:(I.orderEmbOfFin rfl ⟨I.card-1-rF.val,by have:=rF.isLt;omega⟩).val< (I.orderEmbOfFin rfl ⟨I.card-1-rE.val,by have:=rE.isLt;omega⟩).val:=he;omega
  have tu:univ.image f=I.image Fin.rev:=(by ext y;simp only[bM,bH,fc];constructor;{rintro⟨s,rfl⟩;exact⟨I.orderEmbOfFin rfl ⟨I.card-1-s.val,by have:=s.isLt;omega⟩,cN I rfl _,rfl⟩};{rintro⟨x,hx,rfl⟩;have:x∈Set.range (I.orderEmbOfFin rfl):=(by rw[cE];exact hx);rcases this with⟨u,rfl⟩;refine⟨⟨I.card-1-u.val,by have:=u.isLt;omega⟩,?_⟩;dsimp only[f];congr 2;ext;have:=u.isLt;dsimp only;omega});exact (od hcard f tt tu t).symm
 have P1:∀A,A⊆gn n->m7 A->let A':=A∪A.image (fun pq=>(Fin.rev pq.2,Fin.rev pq.1))
   A'⊆m3 (2*n-1) (2*n-1)/\m7 A' /\
   A'.image fst=pe A/\A'.image snd=(pe A).image Fin.rev /\
   A'.card=(pe A).card /\
   (pe A).card=2*A.card-(if ∃pq∈A,pq.1.val+pq.2.val=2*n-2 then 1 else 0):=by
  intro A pK pS A';have pf:∀pq∈A,pq.1.val<=pq.2.val/\pq.1.val+pq.2.val<=2*n-2:= fun pq pJ=>(a0 (pK pJ)).2
  have P2:A'⊆m3 (2*n-1) (2*n-1):=by
   intro u hu;simp only[m3,bG,bY,bH,fc];rcases aC hu with hu | hu;{exact (pf u hu).1}
   ·
    rcases a4 hu with⟨v,hv,rfl⟩
    have:=(pf v hv).1
    rw[bV,bV];have:=v.2.isLt;omega
  have Av:m7 A':=by
   intro u hu v hv hne ⟨h1,h2⟩;rcases aC hu with rU | Fv<;>rcases aC hv with qF | Fw;{exact pS u rU v qF hne ⟨h1,h2⟩};{rcases a4 Fw with⟨w,ui,rfl⟩;dsimp only at h1 h2;simp only[bV] at h1 h2;have Eb:=pf u rU;have P3:=pf w ui;have:=u.1.isLt;have:=u.2.isLt;have:=w.1.isLt;have:=w.2.isLt;have P4:w.1.val<=u.1.val/\u.2.val<=w.2.val:=(by omega);by_cases huw:u=w;{subst huw;have heq1:u.1.val+u.2.val=2*n-2:=(by omega);exact hne (ba (bI (by rw[bV];omega)) (bI (by rw[bV];omega)))};{exact pS u rU w ui huw P4}};{rcases a4 Fv with⟨w,ui,rfl⟩;dsimp only at h1 h2;simp only[bV] at h1 h2;have Fx:=pf v qF;have P3:=pf w ui;have:=v.1.isLt;have:=v.2.isLt;have:=w.1.isLt;have:=w.2.isLt;have P5:v.1.val<=w.1.val/\w.2.val<=v.2.val:=(by omega);by_cases hvw:w=v;{subst hvw;have heq1:w.1.val+w.2.val=2*n-2:=(by omega);exact hne (ba (bI (by rw[bV];omega)) (bI (by rw[bV];omega)))};{exact pS w ui v qF hvw P5}};{rcases a4 Fv with⟨yo,rO,rfl⟩;rcases a4 Fw with⟨yp,ul,rfl⟩;dsimp only at h1 h2;simp only[bV] at h1 h2;have aa4:=yo.2.isLt;have aa5:=yp.2.isLt;have aa6:=yo.1.isLt;have aa7:=yp.1.isLt;have qk:yo≠yp:=fun h=>hne (by subst h;rfl);exact pS yo rO yp ul qk ⟨by omega,by omega⟩}
  have Fy:A'.image fst=pe A:=(by ext x;simp only[A',pe,bM,bS];constructor;{rintro⟨u,hu |⟨v,hv,rfl⟩,rfl⟩;{exact inl ⟨u,hu,rfl⟩};{exact inr ⟨v,hv,rfl⟩}};{rintro (⟨u,hu,rfl⟩ |⟨v,hv,rfl⟩);{exact⟨u,inl hu,rfl⟩};{exact⟨(Fin.rev v.2,Fin.rev v.1),inr ⟨v,hv,rfl⟩,rfl⟩}});have P6:A'.image snd=(pe A).image Fin.rev:=(by ext y;simp only[A',pe,bM,bS];constructor;{rintro⟨u,hu |⟨v,hv,rfl⟩,rfl⟩;{exact⟨Fin.rev u.2,inr ⟨u,hu,rfl⟩,bn u.2⟩};{exact⟨v.1,inl ⟨v,hv,rfl⟩,rfl⟩}};{rintro⟨x,(⟨u,hu,rfl⟩ |⟨v,hv,rfl⟩),rfl⟩;{exact⟨(Fin.rev u.2,Fin.rev u.1),inr ⟨u,hu,rfl⟩,rfl⟩};{exact⟨v,inl hv,(bn v.2).symm⟩}});have rT:Set.InjOn fst (A':Set (Fin (2*n-1) × Fin (2*n-1))):=(by intro u hu v hv pF;by_contra hne;rcases fj u.2.val v.2.val with pH | pH;{exact Av u hu v hv hne ⟨by rw[pF],pH⟩};{exact Av v hv u hu (Ne.symm hne) ⟨by rw[pF],pH⟩});have tw:A'.card=(pe A).card:=(by rw[<-Fy,bZ rT])
  have xB:(A∩A.image (fun pq=>(Fin.rev pq.2,Fin.rev pq.1))).card=if ∃pq∈A,pq.1.val+pq.2.val=2*n-2 then 1 else 0:=by
   let S:=A∩A.image (fun pq=>(Fin.rev pq.2,Fin.rev pq.1));have uv:∀pq,pq∈S↔pq∈A/\pq.1.val+pq.2.val=2*n-2:=(by intro pq;simp only[S,de,bM];constructor;{rintro⟨pJ,w,hw,pF⟩;have h1:(Fin.rev w.2).val=pq.1.val:=fh (fun z=>z.1.val) pF;have h2:(Fin.rev w.1).val=pq.2.val:=fh (fun z=>z.2.val) pF;rw[bV] at h1 h2;have Aw:=pf pq pJ;have yq:=pf w hw;by_cases hpw:pq=w;{subst hpw;exact⟨pJ,by omega⟩};{exfalso;exact pS pq pJ w hw hpw ⟨by omega,by omega⟩}};{rintro⟨pJ,pg⟩;refine⟨pJ,pq,pJ,ba (bI (by rw[bV];omega)) (bI (by rw[bV];omega))⟩});have aa8:S.card<=1:=(by apply aY;intro u hu v hv;rcases (uv u).mp hu with⟨rU,Fz⟩;rcases (uv v).mp hv with⟨qF,G0⟩;by_contra hne;rcases fj u.1.val v.1.val with pH | pH;{exact pS v qF u rU (Ne.symm hne) ⟨pH,by omega⟩};{exact pS u rU v qF hne ⟨pH,by omega⟩});by_cases hex:∃pq∈A,pq.1.val+pq.2.val=2*n-2;{rw[gB hex];rcases hex with⟨pq,pJ,hs⟩;have hpos:0< S.card:=aG ⟨pq,(uv pq).mpr ⟨pJ,hs⟩⟩;change S.card=1;omega};{rw[gA hex,bm];ext pq;simp only[bf,ff];intro h;exact hex ⟨pq,(uv pq).mp h⟩}
  have P7:Injective (fun pq:Fin (2*n-1) × Fin (2*n-1)=>(Fin.rev pq.2,Fin.rev pq.1)):= fun _ _ h=>ba (bt (fh snd h)) (bt (fh fst h));have G1:=Finset.card_union_add_card_inter A (A.image (fun pq=>(Fin.rev pq.2,Fin.rev pq.1)));rw[bg _ P7] at G1;refine⟨P2,Av,Fy,P6,tw,?_⟩;dsimp only[A'] at tw;rw[tw,xB] at G1;omega
 refine⟨pe,qN,?_,?_⟩
 ·
  intro A pK pS;rcases P1 A pK pS with⟨G3,yr,yt,yu,P8,rC⟩;let A':=A∪A.image (fun pq=>(Fin.rev pq.2,Fin.rev pq.1));have P9:pe A∈ot n (pe A).card:=(by simp only[ot,bG,bT,bO,fc];intro x _;rw[<-yu,<-yt];exact m8 G3 yr x)
  have Pa:qN (pe A)=A:=by
   rcases m1 G3 P8 yr with⟨ym,yn,Ax⟩
   have Pb:A=A'.filter (fun pq=>pq.1.val+pq.2.val<=2*n-2):=(by ext pq;simp only[bG,A',bS,bM];constructor;{intro pJ;exact⟨inl pJ,(a0 (pK pJ)).2.2⟩};{rintro⟨pJ |⟨w,hw,rfl⟩,pH⟩;{exact pJ};{simp only[bV] at pH;have Ky:=(a0 (pK hw)).2;have pg:w.1.val+w.2.val=2*n-2:=(by omega);have pF:(Fin.rev w.2,Fin.rev w.1)=w:= ba (bI (by rw[bV];omega)) (bI (by rw[bV];omega));rw[pF];exact hw}})
   nth_rw 2 [Pb];dsimp only[A'];rw[Ax];let m:=(pe A).card;let eI:=(pe A).orderEmbOfFin rfl;have xC:((pe A).image Fin.rev).card=m:=bg _ bt;have Pc:univ.image (fun t:Fin m=> ((A'.image fst).orderEmbOfFin ym t,(A'.image snd).orderEmbOfFin yn t))=univ.image (fun t:Fin m=> (eI t,Fin.rev (eI ⟨m-1-t.val,by have:=t.isLt;omega⟩))):=(by congr 1;funext t;have h1:(A'.image fst).orderEmbOfFin ym t=eI t:=(by clear Ax;dsimp only[eI];revert ym;rw[yt];intro _;rfl);have h2:(A'.image snd).orderEmbOfFin yn t=((pe A).image Fin.rev).orderEmbOfFin xC t:=(by clear Ax;revert yn;rw[yu];intro _;rfl);exact ba h1 (by rw[h2,Fu (pe A) xC t]));rw[Pc];ext pq;simp only[qN,bM,bG,bH,fc];constructor;{rintro⟨t,ht,rfl⟩;refine⟨⟨t,rfl⟩,?_⟩;let s:Fin m:=⟨m-1-t.val,by have:=t.isLt;omega⟩;change (eI t).val+(Fin.rev (eI s)).val<=2*n-2;rw[bV];have Pd:t<=s:=(by show t.val<=m-1-t.val;omega);have he:(eI t).val<=(eI s).val:=eI.monotone Pd;have hlt:=(eI s).isLt;omega};{rintro⟨⟨t,rfl⟩,pH⟩;refine⟨t,?_,rfl⟩;let s:Fin m:=⟨m-1-t.val,by have:=t.isLt;omega⟩;change (eI t).val+(Fin.rev (eI s)).val<=2*n-2 at pH;rw[bV] at pH;have hlt:=(eI s).isLt;have he:eI t<=eI s:=(by show (eI t).val<=(eI s).val;omega);have G4:t.val<=m-1-t.val:=eI.le_iff_le.mp he;omega}
  have Pe:(⟨n-1,by omega⟩:Fin (2*n-1))∈pe A↔∃pq∈A,pq.2.val=n-1:=(by simp only[pe,bS,bM];constructor;{rintro (⟨pq,pJ,h1⟩ |⟨pq,pJ,h2⟩);{have Aw:=(a0 (pK pJ)).2;have hp1:pq.1.val=n-1:=fh Fin.val h1;exact⟨pq,pJ,by omega⟩};{have hp2:(Fin.rev pq.2).val=n-1:=fh Fin.val h2;have h2lt:=pq.2.isLt;rw[bV] at hp2;exact⟨pq,pJ,by omega⟩}};{rintro⟨pq,pJ,h2⟩;exact inr ⟨pq,pJ,bI (by dsimp;have:=pq.2.isLt;omega)⟩});have Pf:(pe A).card%2=1↔∃pq∈A,pq.1.val+pq.2.val=2*n-2:=(by rw[rC];by_cases hex:∃pq∈A,pq.1.val+pq.2.val=2*n-2;{rw[gB hex];simp only[hex,iff_true];have aa9:1<=A.card:=aG (let ⟨pq,pJ,_⟩:=hex;⟨pq,pJ⟩);omega};{rw[gA hex];simp only[hex,ff];omega});exact⟨P9,Pa,rC,Pe,Pf⟩
 ·
  intro m I xD;simp only[ot,bG,bT,bO,fc] at xD;rcases xD with⟨G5,yh⟩;let J:=I.image Fin.rev;have Pg:J.card=m:=(by rw[bg _ bt,G5]);have pk:(I,J)∈ig (2*n-1) (2*n-1) m m:=(by simp only[ig,bG,bY,bT,bO,fc];exact⟨⟨G5,Pg⟩,yh⟩);let eI:=I.orderEmbOfFin rfl;have Ph:∀t:Fin I.card,(eI t).val<=(Fin.rev (eI ⟨I.card-1-t.val,by have:=t.isLt;omega⟩)).val:=fun t=>(by have xC:J.card=I.card:=bg _ bt;rw[<-Fu I xC t];exact io rfl xC yh t);refine⟨?_,?_,?_⟩;{intro pq pJ;simp only[qN,bM,bG,bH,fc] at pJ;rcases pJ with⟨t,ht,rfl⟩;simp only[gn,bG,bY,bH,fc];refine⟨Ph t,?_⟩;let s:Fin I.card:=⟨I.card-1-t.val,by have:=t.isLt;omega⟩;change (eI t).val+(Fin.rev (eI s)).val<=2*n-2;rw[bV];have ab0:=t.isLt;have G4:t<=s:=(by show t.val<=I.card-1-t.val;omega);have he:(eI t).val<=(eI s).val:=eI.monotone G4;have hlt:=(eI s).isLt;omega}
  ·
   intro u hu v hv hne ⟨h1,h2⟩;simp only[qN,bM,bG,bH,fc] at hu hv;rcases hu with⟨pW,_,rfl⟩;rcases hv with⟨pX,_,rfl⟩;have xA:pW≠pX:=fun h=>hne (by subst h;rfl);rcases lt_or_gt_of_ne xA with hlt | hgt;{have pn:(eI pX).val<=(eI pW).val:=h1;have:(eI pW).val< (eI pX).val:=eI.strictMono hlt;omega};{have ab1:=pW.isLt;have ab2:=pX.isLt;have Pj:pX.val< pW.val:=hgt;let rE:Fin I.card:=⟨I.card-1-pW.val,by omega⟩;let rF:Fin I.card:=⟨I.card-1-pX.val,by omega⟩;have h2':(Fin.rev (eI rE)).val<=(Fin.rev (eI rF)).val:=h2;rw[bV,bV] at h2';have vb:rE< rF:=(by show I.card-1-pW.val< I.card-1-pX.val;omega);have he:(eI rE).val< (eI rF).val:=eI.strictMono vb;have ud:=(eI rF).isLt;have ab3:=(eI rE).isLt;omega}
  {ext x;simp only[pe,qN,bS,bM,bG,bH,fc];constructor;{rintro (⟨_,⟨t,_,rfl⟩,rfl⟩ |⟨_,⟨t,_,rfl⟩,rfl⟩);{exact cN I rfl t};{rw[bn];exact cN I rfl _}};{intro hx;have:x∈Set.range eI:=(by rw[cE];exact hx);rcases this with⟨t,rfl⟩;by_cases ht:2*t.val<=I.card-1;{exact inl ⟨(eI t,Fin.rev (eI ⟨I.card-1-t.val,by have:=t.isLt;omega⟩)),⟨t,ht,rfl⟩,rfl⟩};{let s:Fin I.card:=⟨I.card-1-t.val,by have:=t.isLt;omega⟩;have hs:2*s.val<=I.card-1:=(by dsimp[s];have:=t.isLt;omega);refine inr ⟨(eI s,Fin.rev (eI ⟨I.card-1-s.val,by have:=s.isLt;omega⟩)),⟨s,hs,rfl⟩,?_⟩;rw[bn];congr 1;ext;dsimp[s];have:=t.isLt;omega}}}
def oe (m:ℕ):O (Fin m × Fin m):=(univ ×ˢ univ).filter (fun ij=>ij.1.val< ij.2.val)
def m9 {m:ℕ} (A:O (Fin m × Fin m)):Prop:=∀u∈A,∀v∈A,u≠v->¬(v.1.val<=u.1.val/\v.2.val<=u.2.val)
lemma og (m r:ℕ): (((oe m).powersetCard r).filter (fun A=>gp (m9 A))).card=m.choose (2*r):=by
 classical
 have Pk:((univ:O (Fin m)).powersetCard (2*r)).card=m.choose (2*r):=(by rw[e8,bj,bk]);rw[<-Pk];refine bR (fun A _=>A.image fst∪A.image snd) ?_ ?_ ?_
 ·
  intro A hA;simp only[bG,bT,fZ] at hA;rcases hA with⟨⟨pK,hcard⟩,pS⟩;have rT:Set.InjOn fst (A:Set (Fin m × Fin m)):=(by intro u hu v hv pF;by_contra hne;rcases fj u.2.val v.2.val with pH | pH;{exact pS v hv u hu (Ne.symm hne) ⟨by rw[pF],pH⟩};{exact pS u hu v hv hne ⟨by rw[pF],pH⟩});have uz:Set.InjOn snd (A:Set (Fin m × Fin m)):=(by intro u hu v hv pF;by_contra hne;rcases fj u.1.val v.1.val with pH | pH;{exact pS v hv u hu (Ne.symm hne) ⟨pH,by rw[pF]⟩};{exact pS u hu v hv hne ⟨pH,by rw[pF]⟩});have qU:Disjoint (A.image fst) (A.image snd):=(by rw[bd];intro x hx1 hx2;rcases a4 hx1 with⟨u,hu,rfl⟩;rcases a4 hx2 with⟨v,hv,G6⟩;have Pl:=(a0 (pK hu)).2;have Pm:=(a0 (pK hv)).2;have hne:u≠v:=fun h=>(by subst h;omega);exact pS u hu v hv hne ⟨by omega,by omega⟩);simp only[bT,bO,fc];rw[be qU,bZ rT,bZ uz,hcard];omega
 ·
  have wk:∀A∈((oe m).powersetCard r).filter (fun A=>gp (m9 A)),let S:=A.image fst∪A.image snd
    ∀hS:S.card=2*r,A=univ.image (fun t:Fin r=> (S.orderEmbOfFin hS ⟨t.val,by have:=t.isLt;omega⟩,S.orderEmbOfFin hS ⟨2*r-1-t.val,by have:=t.isLt;omega⟩)):=by
   intro A hA S hS;simp only[bG,bT,fZ] at hA;rcases hA with⟨⟨pK,hcard⟩,pS⟩;have rT:Set.InjOn fst (A:Set (Fin m × Fin m)):=(by intro u hu v hv pF;by_contra hne;rcases fj u.2.val v.2.val with pH | pH;{exact pS v hv u hu (Ne.symm hne) ⟨by rw[pF],pH⟩};{exact pS u hu v hv hne ⟨by rw[pF],pH⟩});have rC:(A.image fst).card=r:=(by rw[bZ rT,hcard]);let eI:=(A.image fst).orderEmbOfFin rC;have hex:∀t:Fin r,∃u∈A,u.1=eI t:=fun t=>(by rcases a4 (cN _ rC t) with⟨u,hu,qe⟩;exact⟨u,hu,qe⟩);let g:Fin r->Fin m:=fun t=>(hex t).choose.2;have tx:∀t:Fin r,(eI t,g t)∈A:=fun t=>(by have qV:=(hex t).choose_spec;have:(eI t,g t)=(hex t).choose:=ba qV.2.symm rfl;rw[this];exact qV.1);have G7:∀pW pX:Fin r,pW< pX->g pX< g pW:=(by intro pW pX hlt;have hne:(eI pW,g pW)≠(eI pX,g pX):=fun h=>fm hlt (eI.injective (fh fst h));have h1:(eI pW).val< (eI pX).val:=eI.strictMono hlt;by_contra hge;exact pS (eI pX,g pX) (tx pX) (eI pW,g pW) (tx pW) (Ne.symm hne) ⟨g3 h1,eh hge⟩);have Pn:∀pW pX:Fin r,eI pW< g pX:=(by intro pW pX;have ud:eI pW< g pW:=(a0 (pK (tx pW))).2;have vb:eI pX< g pX:=(a0 (pK (tx pX))).2;rcases lt_trichotomy pW pX with h | rfl | h;{exact fz (eI.strictMono h) vb};{exact ud};{exact fz ud (G7 pX pW h)});let f:Fin (2*r)->Fin m:=fun s=> if h:s.val< r then eI ⟨s.val,h⟩ else g ⟨2*r-1-s.val,by have:=s.isLt;omega⟩
   have tt:StrictMono f:=by
    intro rE rF hlt;dsimp only[f];split_ifs with h1 h2 h2';{exact eI.strictMono (show (⟨rE.val,h1⟩:Fin r)< ⟨rF.val,h2⟩ from hlt)};{exact Pn _ _};{omega}
    ·
     exact G7 _ _ (show (⟨2*r-1-rF.val,_⟩:Fin r)< ⟨2*r-1-rE.val,_⟩ by
      show 2*r-1-rF.val< 2*r-1-rE.val;have:=rF.isLt;omega)
   have tu:univ.image f=S:=(by ext x;simp only[S,bS,bM,bH,fc];constructor;{rintro⟨s,rfl⟩;dsimp only[f];split_ifs with hs;{exact inl ⟨(eI ⟨s.val,hs⟩,g ⟨s.val,hs⟩),tx _,rfl⟩};{exact inr ⟨(eI ⟨2*r-1-s.val,_⟩,g ⟨2*r-1-s.val,_⟩),tx _,rfl⟩}};{rintro (⟨u,hu,rfl⟩ |⟨u,hu,rfl⟩);{have:u.1∈Set.range eI:=(by rw[cE];exact bc fst hu);rcases this with⟨t,ht⟩;exact⟨⟨t.val,by have:=t.isLt;omega⟩,by simp[f,t.isLt,ht]⟩};{have:u.1∈Set.range eI:=(by rw[cE];exact bc fst hu);rcases this with⟨t,ht⟩;have v8:(eI t,g t)=u:=rT (tx t) hu ht;refine⟨⟨2*r-1-t.val,by have:=t.isLt;omega⟩,?_⟩;dsimp only[f];rw[gD (by have:=t.isLt;omega)];have pj:(⟨2*r-1-(2*r-1-t.val),by have:=t.isLt;omega⟩:Fin r)=t:=(by ext;dsimp only;have:=t.isLt;omega);have h2:(eI t,g t).2=u.2:=fh snd v8;dsimp only at h2;rw[pj,h2]}});have yl:=od hS f tt tu;apply dy;{intro u hu;have:u.1∈Set.range eI:=(by rw[cE];exact bc fst hu);rcases this with⟨t,ht⟩;have v8:(eI t,g t)=u:=rT (tx t) hu ht;rw[bM];refine⟨t,bH t,?_⟩;rw[<-yl ⟨t.val,by have:=t.isLt;omega⟩,<-yl ⟨2*r-1-t.val,by have:=t.isLt;omega⟩];dsimp only[f];rw[gC t.isLt,gD (by have:=t.isLt;omega)];have pj:(⟨2*r-1-(2*r-1-t.val),by have:=t.isLt;omega⟩:Fin r)=t:=(by ext;dsimp only;have:=t.isLt;omega);rw[pj];exact v8}
   ·
    rw[bg _ (fun pW pX h=>by
     have:=(S.orderEmbOfFin hS).injective (fh fst h)
     exact bI (by simpa using fh Fin.val this)),bj,bk,hcard]
  intro px h1 q8 h2 pF
  have sr:(px.image fst∪px.image snd).card=2*r:=by
   have pn:=h1;simp only[bG,bT,fZ] at pn;have rT:Set.InjOn fst (px:Set (Fin m × Fin m)):=(by intro u hu v hv h;by_contra hne;rcases fj u.2.val v.2.val with pH | pH;{exact pn.2 v hv u hu (Ne.symm hne) ⟨by rw[h],pH⟩};{exact pn.2 u hu v hv hne ⟨by rw[h],pH⟩});have uz:Set.InjOn snd (px:Set (Fin m × Fin m)):=(by intro u hu v hv h;by_contra hne;rcases fj u.1.val v.1.val with pH | pH;{exact pn.2 v hv u hu (Ne.symm hne) ⟨pH,by rw[h]⟩};{exact pn.2 u hu v hv hne ⟨pH,by rw[h]⟩});have qU:Disjoint (px.image fst) (px.image snd):=(by rw[bd];intro x hx1 hx2;rcases a4 hx1 with⟨u,hu,rfl⟩;rcases a4 hx2 with⟨v,hv,G6⟩;have Pl:=(a0 (by dsimp only[oe] at pn;exact pn.1.1 hu)).2;have Pm:=(a0 (by dsimp only[oe] at pn;exact pn.1.1 hv)).2;exact pn.2 u hu v hv (fun h=>by subst h;omega) ⟨by omega,by omega⟩);rw[be qU,bZ rT,bZ uz,pn.1.2];omega
  have Po:(q8.image fst∪q8.image snd).card=2*r:=pF▸sr;rw[wk px h1 sr,wk q8 h2 Po];congr 1;funext t;exact ba (by simp[pF]) (by simp[pF])
 ·
  intro S hS;simp only[bT,bO,fc] at hS;let eS:=S.orderEmbOfFin hS;let A:O (Fin m × Fin m):=univ.image (fun t:Fin r=> (eS ⟨t.val,by have:=t.isLt;omega⟩,eS ⟨2*r-1-t.val,by have:=t.isLt;omega⟩));refine⟨A,?_,?_⟩
  ·
   simp only[bG,bT,fZ];refine⟨⟨?_,?_⟩,?_⟩
   ·
    intro u hu;rcases a4 hu with⟨t,_,rfl⟩;dsimp only[oe]
    exact a3 ⟨aQ ⟨bH _,bH _⟩,eS.strictMono (show (⟨t.val,_⟩:Fin (2*r))< ⟨2*r-1-t.val,_⟩ by
      show t.val< 2*r-1-t.val;have:=t.isLt;omega)⟩
   {dsimp only[A];have pl:Injective (fun t:Fin r=> (eS ⟨t.val,by have:=t.isLt;omega⟩,eS ⟨2*r-1-t.val,by have:=t.isLt;omega⟩)):= fun pW pX h=>bI (by simpa using fh Fin.val (eS.injective (fh fst h)));rw[bg _ pl,bj,bk]}
   ·
    intro u hu v hv hne ⟨h1,h2⟩;rcases a4 hu with⟨pW,_,rfl⟩;rcases a4 hv with⟨pX,_,rfl⟩;dsimp only at h1 h2;have xA:pW≠pX:=fun h=>hne (by subst h;rfl);rcases lt_or_gt_of_ne xA with hlt | hgt;{have:(eS ⟨pW.val,by have:=pW.isLt;omega⟩).val< (eS ⟨pX.val,by have:=pX.isLt;omega⟩).val:= eS.strictMono (show (⟨pW.val,by have:=pW.isLt;omega⟩:Fin (2*r))< ⟨pX.val,by have:=pX.isLt;omega⟩ from hlt);omega}
    ·
     have Pj:pX.val< pW.val:=hgt
     have:(eS ⟨2*r-1-pW.val,by have:=pW.isLt;omega⟩).val< (eS ⟨2*r-1-pX.val,by have:=pX.isLt;omega⟩).val:= eS.strictMono (show (⟨2*r-1-pW.val,by have:=pW.isLt;omega⟩:Fin (2*r))< ⟨2*r-1-pX.val,by have:=pX.isLt;omega⟩ by
       show 2*r-1-pW.val< 2*r-1-pX.val;have:=pW.isLt;omega)
     omega
  {ext x;simp only[A,bS,bM,bH,fc];constructor;{rintro (⟨_,⟨t,rfl⟩,rfl⟩ |⟨_,⟨t,rfl⟩,rfl⟩)<;>exact cN S hS _};{intro hx;have:x∈Set.range eS:=(by rw[cE];exact hx);rcases this with⟨s,rfl⟩;by_cases hs:s.val< r;{exact inl ⟨(eS ⟨s.val,by omega⟩,eS ⟨2*r-1-s.val,by have:=s.isLt;omega⟩),⟨⟨s.val,hs⟩,rfl⟩,rfl⟩};{refine inr ⟨(eS ⟨2*r-1-s.val,by have:=s.isLt;omega⟩,eS s),⟨⟨2*r-1-s.val,by have:=s.isLt;omega⟩,?_⟩,rfl⟩;congr 1;congr 1;ext;dsimp only;have:=s.isLt;omega}}}
def nk {n:ℕ} (i j:Fin n):Fin n->ℤ:=fun k=>if i.val<=k.val/\k.val<=j.val then 1 else 0
lemma no {n:ℕ} {pc qB pd qE:Fin n} (uw:pc.val<=qB.val) (x5:pd.val<=qE.val) (pF:nk pc qB=nk pd qE):pc=pd/\qB=qE:=by
 have vt:pd.val<=pc.val:=by
  have:=fi pF pc;simp only[nk,fu,uw,gG,↓reduceIte] at this
  split_ifs at this with h;{exact h.1};{omega}
 have hi2:pc.val<=pd.val:=by
  have:=fi pF pd;simp only[nk,fu,x5,gG,↓reduceIte] at this
  split_ifs at this with h;{exact h.1};{omega}
 have hj1:qB.val<=qE.val:=by
  have:=fi pF qB;simp only[nk,fu,uw,gG,↓reduceIte] at this
  split_ifs at this with h;{exact h.2};{omega}
 have hj2:qE.val<=qB.val:=by
  have:=fi pF qE;simp only[nk,fu,x5,gG,↓reduceIte] at this
  split_ifs at this with h;{exact h.2};{omega}
 exact⟨bI (fk hi2 vt),bI (fk hj1 hj2)⟩
lemma np {n:ℕ} {pc qB pd qE:Fin n} (uw:pc.val<=qB.val) (x5:pd.val<=qE.val): (∀k:Fin n,nk pc qB k<=nk pd qE k)↔pd.val<=pc.val/\qB.val<=qE.val:=by constructor;{intro h;have hi:=h pc;simp only[nk,fu,uw,gG,↓reduceIte] at hi;have hj:=h qB;simp only[nk,fu,uw,gG,↓reduceIte] at hj;split_ifs at hi with h1;{split_ifs at hj with h2;{exact⟨h1.1,h2.2⟩};{omega}};{omega}};{rintro⟨hi,hj⟩ k;dsimp only[nk];split_ifs<;>omega}
lemma nn {n:ℕ} {i j:Fin n} (pG:i.val<=j.val): p6 (nk i j)=(j.val-i.val+1:ℕ):=by dsimp only[p6,nk];rw[cP];have hcard:(univ.filter (fun k:Fin n=>i.val<=k.val/\k.val<=j.val)).card=j.val-i.val+1:=(by have:(univ.filter (fun k:Fin n=>i.val<=k.val/\k.val<=j.val)).card=(Icc i.val j.val).card:=(by refine bR (fun k _=>k.val) ?_ ?_ ?_;{intro k hk;simp only[bG,bH,fc] at hk;exact c7.mpr hk};{intro a _ b _ h;exact bI h};{intro m hm;simp only[c7] at hm;exact⟨⟨m,by have:=j.isLt;omega⟩,a3 ⟨bH _,hm⟩,rfl⟩});rw[this,df];omega);rw[hcard]
lemma iP {n:ℕ} (C:Matrix (Fin n) (Fin n) ℤ) (hz:∀j k:Fin n,j≠k->j.val+1≠k.val->k.val+1≠j.val->C j k=0) (v:Fin n->ℤ) (k:Fin n): ∑ j:Fin n,v j*C j k=v k*C k k+(if h0:0< k.val then v ⟨k.val-1,by omega⟩*C ⟨k.val-1,by omega⟩ k else 0)+(if h1:k.val+1< n then v ⟨k.val+1,h1⟩*C ⟨k.val+1,h1⟩ k else 0):=by
 let S:O (Fin n):={k}∪(if h:0< k.val then {⟨k.val-1,by omega⟩} else ∅) ∪ (if h:k.val+1< n then {⟨k.val+1,h⟩} else ∅);rw[<-cG (bO S)]
 ·
  have Pp:Disjoint ({k}:O (Fin n)) (if h:0< k.val then {⟨k.val-1,by omega⟩} else ∅):=(by split_ifs with h;{rw[ei];intro pF;have:=fh Fin.val pF;dsimp at this;omega};{simp})
  have Pq:Disjoint (({k}:O (Fin n))∪if h:0< k.val then {⟨k.val-1,by omega⟩} else ∅) (if h:k.val+1< n then {⟨k.val+1,h⟩} else ∅):=by
   split_ifs with pn h2';{rw[dg];intro x hx hx2;rw[aU hx] at hx2;simp only[bS,bX] at hx2;rcases hx2 with pF | pF<;>(have:=fh Fin.val pF;dsimp at this;omega)};{simp}
   ·
    rw[dg];intro x hx hx2;rw[aU hx] at hx2;simp only[bS,bX,bf,gF] at hx2
    have:=fh Fin.val hx2;dsimp at this;omega
   {simp}
  dsimp only[S];rw[c9 Pq,c9 Pp,cL];split_ifs<;>simp
 ·
  intro j _ qx;have hne:j≠k:=fun h=>qx (by subst h;simp[S])
  have sM:j.val+1≠k.val:=fun h=>qx (by
   have h0:0< k.val:=(by omega);have xE:j=⟨k.val-1,by omega⟩:=bI (by dsimp;omega)
   simp[S,h0,xE])
  have rM:k.val+1≠j.val:=fun h=>qx (by
   have hlt:k.val+1< n:=(by have:=j.isLt;omega);have xE:j=⟨k.val+1,hlt⟩:=bI (by dsimp;omega)
   simp[S,hlt,xE])
  rw[hz j k hne sM rM,fr]
lemma oJ {n:ℕ} {C:Matrix (Fin n) (Fin n) ℤ} {k:Fin n} {v w:Fin n->ℤ} (h1:oI C k v k=w k) (h2:∀t:Fin n,t.val≠k.val->v t=w t): oI C k v=w:=by ext t;by_cases h:t=k;{ subst h;exact h1 };{ dsimp only[oI];rw[gA h];exact h2 t (c6 h) }
lemma iL {n:ℕ} (hn:1<=n) (v:Fin n->ℤ) (k:Fin n): ∑ j:Fin n,v j*(gq n hn) j k=2*v k-(if h:0< k.val then v ⟨k.val-1,by omega⟩ else 0)-(if h:k.val+1< n then v ⟨k.val+1,h⟩ else 0):=by rw[iP _ (fun j k h1 h2 h3=>by simp[gq,h1,h2,h3])];have xF:(gq n hn) k k=2:=(by simp[gq]);have qo:∀vA:0< k.val,(gq n hn) ⟨k.val-1,by omega⟩ k=-1:=fun vA=>(by dsimp only[gq];rw[gA (fun h=>by have:=fh Fin.val h;dsimp at this;omega),gB (inl (by omega))]);have ty:∀tz:k.val+1< n,(gq n hn) ⟨k.val+1,tz⟩ k=-1:=fun tz=>(by dsimp only[gq];rw[gA (fun h=>by have:=fh Fin.val h;dsimp at this;omega),gB (inr rfl)]);rw[xF];by_cases vA:0< k.val<;>by_cases tz:k.val+1< n<;>simp only[vA,tz,↓reduceDIte];{rw[qo vA,ty tz];ring};{rw[qo vA];ring};{rw[ty tz];ring};{ring}
def mf (n:ℕ) (hn:1<=n):gQ n (DT.cartan (.A n hn)):=by
 show gQ n (gq n hn);let pos:O (Fin n->ℤ):=(m3 n n).image (fun ij=>nk ij.1 ij.2);have q4:∀v,v∈pos↔∃i j:Fin n,i.val<=j.val/\v=nk i j:=(by intro v;simp only[pos,m3,bM,bG,bY,bH,fc,cU];exact⟨fun⟨i,j,pG,hv⟩=>⟨i,j,pG,hv.symm⟩,fun⟨i,j,pG,hv⟩=>⟨i,j,pG,hv.symm⟩⟩);have Ay:∀k:Fin n,(gq n hn) k k=2:=fun k=>(by simp[gq,gr,gs,gt]);have G8:∀i j:Fin n,(gq n hn) i j*((fun _:Fin n=>(1:ℕ)) j:ℤ)=(gq n hn) j i*((fun _:Fin n=>(1:ℕ)) i:ℤ):=fun i j=>(by simp only[cu,fq,gq,gt];by_cases h:i=j;{subst h;simp};{simp only[h,Ne.symm h,↓reduceIte,fo]});have Pr:∀(i j:Fin n),i.val<=j.val->∀k:Fin n,nk i j≠kU k->oI (gq n hn) k (nk i j)∈pos:=(by intro i j pG k hne;have pU:oI (gq n hn) k (nk i j) k=(if h:0< k.val then nk i j ⟨k.val-1,by omega⟩ else 0)+(if h:k.val+1< n then nk i j ⟨k.val+1,h⟩ else 0)-nk i j k:=(by dsimp only[oI];rw[gB rfl,iL hn];split_ifs<;>ring);have pt:∀(i' j':Fin n),i'.val<=j'.val->oI (gq n hn) k (nk i j) k=nk i' j' k->(∀t:Fin n,t.val≠k.val->nk i j t=nk i' j' t)→ oI (gq n hn) k (nk i j)∈pos:= fun i' j' h1 hk ht=>(q4 _).mpr ⟨i',j',h1,oJ hk ht⟩;have Ps:¬(k=i/\k=j):=(by rintro⟨rfl,rfl⟩;apply hne;ext t;dsimp[nk,kU];split_ifs<;>simp_all [Fin.ext_iff]<;>omega);by_cases hki:k=i;{subst k;have:i.val< j.val:=(by by_contra hge;exact Ps ⟨rfl,bI (by omega)⟩);exact pt ⟨i.val+1,by have:=j.isLt;omega⟩ j (by dsimp;omega) (by rw[pU];simp only[nk,val_mk];grind) (fun t htk=>by simp only[nk,val_mk];split_ifs<;>omega)};{by_cases hkj:k=j;{subst k;have:i.val< j.val:=(by by_contra hge;exact hki (bI (by omega)));exact pt i ⟨j.val-1,by omega⟩ (by dsimp;omega) (by rw[pU];simp only[nk,val_mk];grind) (fun t htk=>by simp only[nk,val_mk];split_ifs<;>omega)};{by_cases hk1:k.val+1=i.val;{exact pt k j (by omega) (by rw[pU];simp only[nk,val_mk];grind) (fun t htk=>by simp only[nk,val_mk];split_ifs<;>omega)};{by_cases hk2:k.val=j.val+1;{exact pt i k (by omega) (by rw[pU];simp only[nk,val_mk];grind) (fun t htk=>by simp only[nk,val_mk];split_ifs<;>omega)};{have ab4:k.val≠i.val:=c6 hki;have ab5:k.val≠j.val:=c6 hkj;exact pt i j pG (by rw[pU];simp only[nk,val_mk];split_ifs<;>omega) (fun _ _=>rfl)}}}})
 have Pt:∀i j:Fin n,i.val<=j.val->nR (gq n hn) (fun _=>1) (nk i j)=2:=by
  intro i j pG;generalize hd:j.val-i.val=diff
  induction diff generalizing i j with
  | zero=>
   have pF:i=j:=bI (by omega);subst pF;have xG:nk i i=kU i:=(by ext t;simp only[nk,kU];split_ifs<;>simp_all [Fin.ext_iff]<;>omega);rw[xG,nS,Ay];simp
  | succ d' ih=>
   have pN:oI (gq n hn) j (nk i j)=nk i ⟨j.val-1,by omega⟩:=(by ext t;dsimp only[oI];rw[iL hn];dsimp only[nk];by_cases htj:t=j;{subst t;grind};{have:t.val≠j.val:=fun h=>htj (bI h);simp only[htj,↓reduceIte];split_ifs<;>omega});rw[<-nW Ay (by simpa using G8) j (nk i j),pN];exact ih i ⟨j.val-1,by omega⟩ (by dsimp;omega) (by dsimp;omega)
 have xH:∀v∈pos,nR (gq n hn) (fun _=>1) v=2:=(by intro v hv;rcases (q4 v).mp hv with⟨i,j,pG,rfl⟩;exact Pt i j pG);have vw:∀v∈oW n,nR (gq n hn) (fun _=>1) v=2:=(by intro v hv;rcases a4 hv with⟨k,_,rfl⟩;rw[nS,Ay];simp);have G9:∀k:ℕ,1<=k->k<=n->(mS pos k).card=n+1-k:=(by intro k hk1 hkn;have hbij:(range (n+1-k)).card=(mS pos k).card:=(by refine bR (fun i hi=> nk ⟨i,by have:=a8 hi;omega⟩ ⟨i+k-1,by have:=a8 hi;omega⟩) ?_ ?_ ?_;{intro i hi;have wf:i< n+1-k:=a8 hi;simp only[mS,bG];refine⟨(q4 _).mpr ⟨⟨i,by omega⟩,⟨i+k-1,by omega⟩,by dsimp;omega,rfl⟩,?_⟩;rw[nn (by dsimp;omega)];dsimp;omega};{intro a ha b hb pF;have ha':=a8 ha;have tI:=a8 hb;rcases no (by dsimp;omega) (by dsimp;omega) pF with⟨h1,_⟩;exact fh Fin.val h1};{intro v hv;simp only[mS,bG] at hv;rcases (q4 v).mp hv.1 with⟨i,j,pG,rfl⟩;rw[nn pG] at hv;have rg:=j.isLt;have yk:j.val=i.val+k-1:=(by omega);refine⟨i.val,a9 (by omega),?_⟩;congr 1<;>exact bI (by dsimp;omega)});rw[<-hbij,dG])
 exact
  {
   pos:=pos
   d:=fun _=>1
   d_pos:=fun _=>Nat.one_pos
   d_symm:=by simpa using G8
   nonneg:=fun v hv t=>by rcases (q4 v).mp hv with⟨i,j,_,rfl⟩;dsimp[nk];split_ifs<;>omega
   ht_pos:=fun v hv=>by rcases (q4 v).mp hv with⟨i,j,pG,rfl⟩;rw[nn pG];omega
   simple_mem:=fun k=>(q4 _).mpr ⟨k,k,le_rfl,by ext t;simp only[nk,kU];split_ifs<;>simp_all [Fin.ext_iff]<;>omega⟩
   refl_closed:=fun v hv k hne=>by rcases (q4 v).mp hv with⟨i,j,pG,rfl⟩;exact Pr i j pG k hne
   hmax:=n
   hmax_pos:=hn
   ht_le_hmax:=fun v hv=>(by rcases (q4 v).mp hv with⟨i,j,pG,rfl⟩;rw[nn pG];have:=j.isLt;omega)
   exists_hmax:=⟨nk ⟨0,by omega⟩ ⟨n-1,by omega⟩,(q4 _).mpr ⟨⟨0,by omega⟩,⟨n-1,by omega⟩,by dsimp;omega,rfl⟩,by rw[nn (by dsimp;omega)];dsimp;omega⟩
   layer_full_supp:=fun k hk2 hkn m=>(by let tJ:=min m.val (n-k);let i:Fin n:=⟨tJ,by omega⟩;let j:Fin n:=⟨tJ+k-1,by omega⟩;refine⟨nk i j,a3 ⟨(q4 _).mpr ⟨i,j,by dsimp[i,j];omega,rfl⟩,?_⟩,?_⟩;{rw[nn (by dsimp[i,j];omega)];dsimp[i,j];omega};{dsimp only[nk,i,j,tJ];rw[gB (by have:=m.isLt;omega)];omega})
   layer_len_symm:=fun k hk2 hkn s=>(by dsimp only[mS];rw[nY _ _ _ 2 s (fun v hv=>xH v (bU _ _ hv)),nY _ _ _ 2 s (fun v hv=>xH v (bU _ _ hv)),nY _ _ _ 2 s vw,i3];split_ifs with hs2;{change (mS pos (k:ℤ)).card+(mS pos ((n+2-k:ℕ):ℤ)).card=n;rw[G9 k (by omega) hkn,G9 (n+2-k) (by omega) (by omega)];omega};{rfl})
   antichain_sig_le:=fun A hA s=>by
    classical
    rw[nY _ _ A 2 s (fun v hv=>xH v (hA.1 hv)),nY _ _ (oW n) 2 s vw,i3];split_ifs with hs2
    ·
     let f:(Fin n->ℤ)->Fin n:=fun v=> if h:∃i j:Fin n,i.val<=j.val/\v=nk i j then h.choose else ⟨0,by omega⟩
     have pl:Set.InjOn f (A:Set (Fin n->ℤ)):=fun u hu v hv pF=>by
      have qS:=(q4 u).mp (hA.1 hu);have r7:=(q4 v).mp (hA.1 hv);dsimp only[f] at pF;rw[gC qS,gC r7] at pF;rcases qS.choose_spec with⟨ju,Pu,s5⟩;rcases r7.choose_spec with⟨jv,Pv,s6⟩;by_contra hne;rcases fj ju.val jv.val with pH | pH;{exact hA.2 u hu v hv hne (fun t=>by rw[s5,s6];dsimp only[nk];rw[pF];split_ifs<;>omega)};{exact hA.2 v hv u hu (Ne.symm hne) (fun t=>by rw[s5,s6];dsimp only[nk];rw[pF];split_ifs<;>omega)}
     calc A.card=(A.image f).card:=(bZ pl).symm
      _<=(univ:O (Fin n)).card:=c5 (bO _)
      _=n:=by simp
    {exact le_rfl}
   antichain_sig_symm:=fun pO qg=>by
    classical
    have xI:∀(f:ℤ->ℕ),(∀s,s≠2->f s=0)->(pos.powerset.filter (fun A=>gp (m6 pos A/\∀s:ℤ,nX (gq n hn) (fun _=>1) A s=f s))).card=(ig n n (f 2) (f 2)).card:=by
     intro f sb;rw[<-m4 (fu n)];refine bR (fun A _=>(m3 n n).filter (fun ij=>nk ij.1 ij.2∈A)) ?_ ?_ ?_
     ·
      intro A hA;simp only[bG,bP,fZ] at hA;rcases hA with⟨pf,⟨_,qh⟩,Az⟩;have r8:A.card=f 2:=(by have h2:=Az 2;rw[nY _ _ A 2 2 (fun v hv=>xH v (pf hv)),gB rfl] at h2;exact h2);simp only[bG,bT,fZ];refine⟨⟨bU _ _,?_⟩,?_⟩
      ·
       have B0:((m3 n n).filter (fun ij=>nk ij.1 ij.2∈A)).image (fun ij=>nk ij.1 ij.2)=A:=(by ext v;simp only[bM,bG];constructor;{rintro⟨ij,⟨_,pM⟩,rfl⟩;exact pM};{intro hv;rcases (q4 v).mp (pf hv) with⟨i,j,pG,rfl⟩;exact⟨(i,j),⟨a3 ⟨aQ ⟨bH _,bH _⟩,pG⟩,hv⟩,rfl⟩});have pl:Set.InjOn (fun ij:Fin n × Fin n=>nk ij.1 ij.2) (((m3 n n).filter (fun ij=>nk ij.1 ij.2∈A)):Set _):=(by intro u hu v hv pF;have qS:=(a0 (a0 hu).1).2;have r7:=(a0 (a0 hv).1).2;rcases no qS r7 pF with⟨h1,h2⟩;exact ba h1 h2)
       calc ((m3 n n).filter (fun ij=>nk ij.1 ij.2∈A)).card
        _=(((m3 n n).filter (fun ij=>nk ij.1 ij.2∈A)).image (fun ij=>nk ij.1 ij.2)).card:=(bZ pl).symm
        _=A.card:=by rw[B0]
        _=f 2:=r8
      {intro u hu v hv hne ⟨h1,h2⟩;have qS:=(a0 (a0 hu).1).2;have r7:=(a0 (a0 hv).1).2;have Pw:nk u.1 u.2≠nk v.1 v.2:=fun h=>(by rcases no qS r7 h with⟨e1,e2⟩;exact hne (ba e1 e2));exact qh _ (a0 hu).2 _ (a0 hv).2 Pw ((np qS r7).mpr ⟨h1,h2⟩)}
     {intro px h1 q8 h2 pF;simp only[bG,bP] at h1 h2;ext v;by_cases hv:v∈pos;{rcases (q4 v).mp hv with⟨i,j,pG,rfl⟩;have pM:=ac pF (i,j);have Px:(i,j)∈m3 n n:= a3 ⟨aQ ⟨bH _,bH _⟩,pG⟩;simp only[bG,Px,fc] at pM;exact pM};{exact⟨fun h=>ft (h1.1 h) hv,fun h=>ft (h2.1 h) hv⟩}};{intro S hS;simp only[bG,bT,fZ] at hS;rcases hS with⟨⟨vB,xJ⟩,yv⟩;let A:=S.image (fun ij=>nk ij.1 ij.2);have Py:Set.InjOn (fun ij:Fin n × Fin n=>nk ij.1 ij.2) (S:Set _):=(by intro u hu v hv pF;rcases no (a0 (vB hu)).2 (a0 (vB hv)).2 pF with⟨e1,e2⟩;exact ba e1 e2);refine⟨A,?_,?_⟩;{simp only[bG,bP,fZ];have pf:A⊆pos:=dH vB;refine⟨pf,⟨pf,?_⟩,?_⟩;{intro x hx y hy hne pH;rcases a4 hx with⟨u,hu,rfl⟩;rcases a4 hy with⟨v,hv,rfl⟩;have qk:u≠v:=fun h=>hne (by subst h;rfl);exact yv u hu v hv qk ((np (a0 (vB hu)).2 (a0 (vB hv)).2).mp pH)};{intro s;rw[nY _ _ A 2 s (fun v hv=>xH v (pf hv))];split_ifs with hs2;{subst hs2;rw[bZ Py,xJ]};{exact (sb s hs2).symm}}};{ext ij;simp only[bG,A,bM];constructor;{rintro⟨pG,⟨u,hu,pF⟩⟩;rcases no (a0 (vB hu)).2 (a0 pG).2 pF with⟨e1,e2⟩;have:u=ij:=ba e1 e2;rwa[<-this]};{intro pG;exact⟨vB pG,ij,pG,rfl⟩}}}
    have B1:∀s,s≠2->pO s=0:=fun s hs=>(by have h1:=qg s;rw[nY _ _ _ 2 s vw,gA hs] at h1;omega);have B2:∀s,s≠2->nX (gq n hn) (fun _=>1) (oW n) s-pO s=0:= fun s hs=>(by rw[nY _ _ _ 2 s vw,gA hs];omega);have xK:pO 2<=n:=(by have h1:=qg 2;rw[nY _ _ _ 2 2 vw,gB rfl,i3] at h1;exact h1);rw[xI pO B1,xI _ B2];rw[nY _ _ _ 2 2 vw,gB rfl,i3]
    exact ip n (pO 2) xK }
def nq {n:ℕ} (p q:Fin (2*n-1)):Fin n->ℤ:=
 fun k=>(if p.val<=k.val/\k.val<=q.val then 1 else 0) +
      (if 1<=k.val/\2*n-1-k.val<=q.val then 1 else 0)
def nu {n:ℕ} (p q:Fin (2*n-1)):Fin n->ℤ:=
 fun k=>(if p.val<=k.val/\k.val<=q.val then 1 else 0) +
      (if k.val+1< n/\2*n-2-k.val<=q.val then 1 else 0)
lemma nr {n:ℕ} (hn:2<=n) {p q:Fin (2*n-1)} (pJ:p.val<=q.val) (pg:p.val+q.val<=2*n-2): p6 (nq p q)=(q.val-p.val+1:ℕ):=by
 dsimp only[p6,nq];rw[bi,cP,cP]
 have h1:(univ.filter (fun k:Fin n=>p.val<=k.val/\k.val<=q.val)).card=min q.val (n-1)-p.val+1:=by
  have hbij:(univ.filter (fun k:Fin n=>p.val<=k.val/\k.val<=q.val)).card=(Icc p.val (min q.val (n-1))).card:=by
   refine bR (fun k _=>k.val) ?_ (fun _ _ _ _ h=>bI h) ?_
   ·
    intro k hk;simp only[bG,bH,fc] at hk
    have:=k.isLt;simp only[c7];omega
   {intro m hm;simp only[c7] at hm;exact⟨⟨m,by omega⟩,by simp;omega,rfl⟩}
  rw[hbij,df];omega
 have h2:(univ.filter (fun k:Fin n=>1<=k.val/\2*n-1-k.val<=q.val)).card=if q.val<=n-1 then 0 else q.val-(n-1):=by
  split_ifs with hq
  ·
   rw[bm];ext k;simp only[bG,bH,fc,bf,ff]
   have:=k.isLt;omega
  ·
   have hbij:(univ.filter (fun k:Fin n=>1<=k.val/\2*n-1-k.val<=q.val)).card=(Icc (2*n-1-q.val) (n-1)).card:=by
    refine bR (fun k _=>k.val) ?_ (fun _ _ _ _ h=>bI h) ?_
    ·
     intro k hk;simp only[bG,bH,fc] at hk
     have:=k.isLt;simp only[c7];omega
    ·
     intro m hm;simp only[c7] at hm
     have:=q.isLt
     exact⟨⟨m,by omega⟩,by simp;omega,rfl⟩
   rw[hbij,df];have:=q.isLt;omega
 rw[h1,h2];split_ifs<;>omega
lemma nv {n:ℕ} (hn:2<=n) {p q:Fin (2*n-1)} (pJ:p.val<=q.val) (pg:p.val+q.val<=2*n-2): p6 (nu p q)=(q.val-p.val+1:ℕ):=by
 dsimp only[p6,nu];rw[bi,cP,cP]
 have h1:(univ.filter (fun k:Fin n=>p.val<=k.val/\k.val<=q.val)).card=min q.val (n-1)-p.val+1:=by
  have hbij:(univ.filter (fun k:Fin n=>p.val<=k.val/\k.val<=q.val)).card=(Icc p.val (min q.val (n-1))).card:=by
   refine bR (fun k _=>k.val) ?_ (fun _ _ _ _ h=>bI h) ?_
   ·
    intro k hk;simp only[bG,bH,fc] at hk
    have:=k.isLt;simp only[c7];omega
   {intro m hm;simp only[c7] at hm;exact⟨⟨m,by omega⟩,by simp;omega,rfl⟩}
  rw[hbij,df];omega
 have h2:(univ.filter (fun k:Fin n=>k.val+1< n/\2*n-2-k.val<=q.val)).card=if q.val<=n-1 then 0 else q.val-(n-1):=by
  split_ifs with hq
  ·
   rw[bm];ext k;simp only[bG,bH,fc,bf,ff]
   have:=k.isLt;omega
  ·
   have hbij:(univ.filter (fun k:Fin n=>k.val+1< n/\2*n-2-k.val<=q.val)).card=(Icc (2*n-2-q.val) (n-2)).card:=by
    refine bR (fun k _=>k.val) ?_ (fun _ _ _ _ h=>bI h) ?_
    ·
     intro k hk;simp only[bG,bH,fc] at hk
     have:=k.isLt;simp only[c7];omega
    ·
     intro m hm;simp only[c7] at hm
     have:=q.isLt
     exact⟨⟨m,by omega⟩,by simp;omega,rfl⟩
   rw[hbij,df];have:=q.isLt;omega
 rw[h1,h2];split_ifs<;>omega
lemma nt {n:ℕ} (hn:2<=n) {qC q5 qJ qc:Fin (2*n-1)} (h1:qC.val<=q5.val/\qC.val+q5.val<=2*n-2) (h2:qJ.val<=qc.val/\qJ.val+qc.val<=2*n-2): (∀k:Fin n,nq qC q5 k<=nq qJ qc k)↔qJ.val<=qC.val/\q5.val<=qc.val:=by constructor;{intro h;have hp:qJ.val<=qC.val:=(by have hk:=h ⟨qC.val,by omega⟩;dsimp only[nq] at hk;split_ifs at hk<;>omega);have hq:q5.val<=qc.val:=(by by_cases hqn:q5.val<=n-1;{have hk:=h ⟨q5.val,by omega⟩;dsimp only[nq] at hk;split_ifs at hk<;>omega};{have xL:=q5.isLt;have hk:=h ⟨2*n-1-q5.val,by omega⟩;dsimp only[nq] at hk;split_ifs at hk<;>omega});exact⟨hp,hq⟩};{rintro⟨hp,hq⟩ k;dsimp only[nq];split_ifs<;>omega}
lemma nw {n:ℕ} (hn:2<=n) {qC q5 qJ qc:Fin (2*n-1)} (h1:qC.val<=q5.val/\qC.val+q5.val<=2*n-2) (h2:qJ.val<=qc.val/\qJ.val+qc.val<=2*n-2): (∀k:Fin n,nu qC q5 k<=nu qJ qc k)↔qJ.val<=qC.val/\q5.val<=qc.val:=by constructor;{intro h;have hp:qJ.val<=qC.val:=(by have hk:=h ⟨qC.val,by omega⟩;dsimp only[nu] at hk;split_ifs at hk<;>omega);have hq:q5.val<=qc.val:=(by by_cases hqn:q5.val<=n-1;{have hk:=h ⟨q5.val,by omega⟩;dsimp only[nu] at hk;split_ifs at hk<;>omega};{have xL:=q5.isLt;have hk:=h ⟨2*n-2-q5.val,by omega⟩;dsimp only[nu] at hk;split_ifs at hk<;>omega});exact⟨hp,hq⟩};{rintro⟨hp,hq⟩ k;dsimp only[nu];split_ifs<;>omega}
lemma iM {n:ℕ} (hn:2<=n) (v:Fin n->ℤ) (k:Fin n): ∑ j:Fin n,v j*(gr n hn) j k=if h:k.val+1< n then 2*v k-(if h0:0< k.val then v ⟨k.val-1,by omega⟩ else 0)-v ⟨k.val+1,h⟩ else 2*v k-2*v ⟨n-2,by omega⟩:=by
 rw[iP _ (fun j k h1 h2 h3=>by simp[gr,h1,h2,h3])];have vz:=k.isLt;have xF:(gr n hn) k k=2:=(by simp[gr]);rw[xF];by_cases h1:k.val+1< n;{simp only[h1,↓reduceDIte];have ty:(gr n hn) ⟨k.val+1,h1⟩ k=-1:=(by simp only[gr,Fin.ext_iff,val_mk];split_ifs<;>first | rfl | omega);rw[ty];by_cases h0:0< k.val;{simp only[h0,↓reduceDIte];have qo:(gr n hn) ⟨k.val-1,by omega⟩ k=-1:=(by simp only[gr,Fin.ext_iff,val_mk];split_ifs<;>first | rfl | omega);rw[qo];ring};{simp only[h0,↓reduceDIte];ring}};{have h0:0< k.val:=(by omega);have pj:(⟨k.val-1,by omega⟩:Fin n)=⟨n-2,by omega⟩:=bI (by dsimp;omega);simp only[h1,h0,↓reduceDIte,pj];have qo:(gr n hn) ⟨n-2,by omega⟩ k=-2:=(by simp only[gr,Fin.ext_iff,val_mk];split_ifs<;>first | rfl | omega);rw[qo];ring}
lemma iN {n:ℕ} (hn:2<=n) (v:Fin n->ℤ) (k:Fin n): ∑ j:Fin n,v j*(gs n hn) j k=if h1:k.val+1< n then 2*v k-(if h0:0< k.val then v ⟨k.val-1,by omega⟩ else 0)-(if k.val+2=n then 2 else 1)*v ⟨k.val+1,h1⟩ else 2*v k-v ⟨n-2,by omega⟩:=by
 rw[iP _ (fun j k h1 h2 h3=>by simp[gs,h1,h2,h3])];have vz:=k.isLt;have xF:(gs n hn) k k=2:=(by simp[gs]);rw[xF];by_cases h1:k.val+1< n;{simp only[h1,↓reduceDIte];have ty:(gs n hn) ⟨k.val+1,h1⟩ k=if k.val+2=n then -2 else -1:=(by simp only[gs,Fin.ext_iff,val_mk];split_ifs<;>first | rfl | omega);rw[ty];by_cases h0:0< k.val;{simp only[h0,↓reduceDIte];have qo:(gs n hn) ⟨k.val-1,by omega⟩ k=-1:=(by simp only[gs,Fin.ext_iff,val_mk];split_ifs<;>first | rfl | omega);rw[qo];split_ifs<;>ring};{simp only[h0,↓reduceDIte];split_ifs<;>ring}};{have h0:0< k.val:=(by omega);have pj:(⟨k.val-1,by omega⟩:Fin n)=⟨n-2,by omega⟩:=bI (by dsimp;omega);simp only[h1,h0,↓reduceDIte,pj];have qo:(gs n hn) ⟨n-2,by omega⟩ k=-1:=(by simp only[gs,Fin.ext_iff,val_mk];split_ifs<;>first | rfl | omega);rw[qo];ring}
lemma ng {n:ℕ} (hn:2<=n) (p q:Fin (2*n-1)) (pJ:p.val<=q.val) (pg:p.val+q.val<=2*n-2) (k:Fin n) (hne:nq p q≠kU k): oI (gr n hn) k (nq p q)∈(gn n).image (fun pq=>nq pq.1 pq.2):=by
 have q4:∀v,v∈(gn n).image (fun pq=>nq pq.1 pq.2) ↔ ∃p q:Fin (2*n-1),p.val<=q.val/\p.val+q.val<=2*n-2/\v=nq p q:=(by intro v;simp only[gn,bM,bG,bY,bH,fc,cU];exact⟨fun⟨p,q,⟨h1,h2⟩,hv⟩=>⟨p,q,h1,h2,hv.symm⟩,fun⟨p,q,h1,h2,hv⟩=>⟨p,q,⟨h1,h2⟩,hv.symm⟩⟩)
 have pU:oI (gr n hn) k (nq p q) k=if h:k.val+1< n then
    (if h0:0< k.val then nq p q ⟨k.val-1,by omega⟩ else 0) +
    nq p q ⟨k.val+1,h⟩-nq p q k
   else 2*nq p q ⟨n-2,by omega⟩-nq p q k:=by
  dsimp only[oI];rw[gB rfl,iM hn];split_ifs<;>ring
 have pt:∀(p' q':Fin (2*n-1)),p'.val<=q'.val->p'.val+q'.val<=2*n-2->oI (gr n hn) k (nq p q) k=nq p' q' k->(∀t:Fin n,t.val≠k.val->nq p q t=nq p' q' t)→ oI (gr n hn) k (nq p q)∈(gn n).image (fun pq=>nq pq.1 pq.2):= fun p' q' h1 h2 hk ht=>(q4 _).mpr ⟨p',q',h1,h2,oJ hk ht⟩;have xL:=q.isLt;have vz:=k.isLt;have Pz:¬(p.val=k.val/\q.val=k.val):=(by rintro⟨vC,Q0⟩;apply hne;ext t;dsimp only[nq,kU];by_cases htk:t=k;{ subst t;grind };{ have:=c6 htk;grind });by_cases hkn:k.val+1< n;{by_cases hp1:p.val=k.val/\q.val< 2*n-2-k.val;{exact pt ⟨p.val+1,by omega⟩ q (by dsimp;omega) (by dsimp;omega) (by rw[pU];simp only[nq,val_mk];grind) (fun t htk=>by simp only[nq,val_mk];grind)};{by_cases hp2:p.val=k.val+1;{exact pt ⟨k.val,by omega⟩ q (by dsimp;omega) (by dsimp;omega) (by rw[pU];simp only[nq,val_mk];grind) (fun t htk=>by simp only[nq,val_mk];grind)};{by_cases hq1:q.val=k.val;{exact pt p ⟨q.val-1,by omega⟩ (by dsimp;omega) (by dsimp;omega) (by rw[pU];simp only[nq,val_mk];grind) (fun t htk=>by simp only[nq,val_mk];grind)};{by_cases hq2:q.val+1=k.val;{exact pt p ⟨k.val,by omega⟩ (by dsimp;omega) (by dsimp;omega) (by rw[pU];simp only[nq,val_mk];grind) (fun t htk=>by simp only[nq,val_mk];grind)};{by_cases hq3:1<=k.val/\q.val=2*n-2-k.val/\p.val< k.val;{exact pt p ⟨q.val+1,by omega⟩ (by dsimp;omega) (by dsimp;omega) (by rw[pU];simp only[nq,val_mk];grind) (fun t htk=>by simp only[nq,val_mk];grind)};{by_cases hq4:1<=k.val/\q.val=2*n-1-k.val;{exact pt p ⟨q.val-1,by omega⟩ (by dsimp;omega) (by dsimp;omega) (by rw[pU];simp only[nq,val_mk];grind) (fun t htk=>by simp only[nq,val_mk];grind)};{exact pt p q pJ pg (by rw[pU,gC hkn];simp only[nq,val_mk];by_cases hk0:0< k.val<;>simp only[hk0,↓reduceDIte]<;>grind) (fun _ _=>rfl)}}}}}}};{have ab6:k.val=n-1:=(by omega);by_cases hq1:q.val=n-2;{exact pt p ⟨n,by omega⟩ (by dsimp;omega) (by dsimp;omega) (by rw[pU];simp only[nq,val_mk];grind) (fun t htk=>by simp only[nq,val_mk];grind)};{by_cases hq2:q.val=n;{exact pt p ⟨n-2,by omega⟩ (by dsimp;omega) (by dsimp;omega) (by rw[pU];simp only[nq,val_mk];grind) (fun t htk=>by simp only[nq,val_mk];grind)};{exact pt p q pJ pg (by rw[pU,gD hkn];simp only[nq,val_mk];grind) (fun _ _=>rfl)}}}
lemma nT {n:ℕ} (hn:2<=n) (p q:Fin (2*n-1)) (pJ:p.val<=q.val) (pg:p.val+q.val<=2*n-2): nR (gr n hn) (fun i:Fin n=>if i.val+1=n then 1 else 2) (nq p q)=if q.val=n-1 then 2 else 4:=by
 let dB:Fin n->ℕ:=fun i=>if i.val+1=n then 1 else 2;have xM:∀k:Fin n,(gr n hn) k k=2:=fun k=>(by simp[gr]);have yw:∀i j:Fin n,(gr n hn) i j*(dB j:ℤ)=(gr n hn) j i*(dB i:ℤ):=fun i j=>(by simp only[gr,dB];have hi:=i.isLt;have hj:=j.isLt;by_cases h:i=j;{subst h;simp};{simp only[h,Ne.symm h,↓reduceIte];split_ifs<;>omega});generalize hd:q.val-p.val=diff
 induction diff using cO generalizing p q with
 | ind diff ih=>
  by_cases h0:diff=0;{have pF:p=q:=bI (by omega);subst pF;have xG:nq p p=kU ⟨p.val,by omega⟩:=(by ext t;simp only[nq,kU];by_cases ht:t.val=p.val;{have:t=⟨p.val,by omega⟩:=bI ht;rw[gB this];split_ifs<;>omega};{have:t≠⟨p.val,by omega⟩:=fun h=>ht (fh Fin.val h);rw[gA this];split_ifs<;>omega});rw[xG,nS,xM];dsimp[dB];split_ifs<;>omega};{by_cases hq_lo:q.val< n-1;{let k:Fin n:=⟨q.val,by omega⟩;have pN:oI (gr n hn) k (nq p q)=nq p ⟨q.val-1,by omega⟩:= oJ (by dsimp only[oI];rw[gB rfl,iM hn];simp only[nq,val_mk];grind) (fun t htk=>by simp only[nq,val_mk];grind);rw[<-nW xM yw k,pN,ih (q.val-1-p.val) (by omega) p ⟨q.val-1,by omega⟩ (by dsimp;omega) (by dsimp;omega) rfl];dsimp;split_ifs<;>omega};{by_cases hq_mid:q.val=n-1;{let k:Fin n:=⟨p.val,by omega⟩;have pN:oI (gr n hn) k (nq p q)=nq ⟨p.val+1,by omega⟩ q:= oJ (by dsimp only[oI];rw[gB rfl,iM hn];simp only[nq,val_mk];grind) (fun t htk=>by simp only[nq,val_mk];grind);rw[<-nW xM yw k,pN,ih (q.val-(p.val+1)) (by omega) ⟨p.val+1,by omega⟩ q (by dsimp;omega) (by dsimp;omega) rfl]};{by_cases hq_n:q.val=n;{let k:Fin n:=⟨n-1,by omega⟩;have pN:oI (gr n hn) k (nq p q)=nq p ⟨n-2,by omega⟩:= oJ (by dsimp only[oI];rw[gB rfl,iM hn];simp only[nq,val_mk];grind) (fun t htk=>by simp only[nq,val_mk];grind);rw[<-nW xM yw k,pN,ih (n-2-p.val) (by omega) p ⟨n-2,by omega⟩ (by dsimp;omega) (by dsimp;omega) rfl];dsimp;split_ifs<;>omega};{have xL:=q.isLt;let k:Fin n:=⟨2*n-1-q.val,by omega⟩;have pN:oI (gr n hn) k (nq p q)=nq p ⟨q.val-1,by omega⟩:= oJ (by dsimp only[oI];rw[gB rfl,iM hn];simp only[nq,val_mk];grind) (fun t htk=>by simp only[nq,val_mk];grind);rw[<-nW xM yw k,pN,ih (q.val-1-p.val) (by omega) p ⟨q.val-1,by omega⟩ (by dsimp;omega) (by dsimp;omega) rfl];dsimp;split_ifs<;>omega}}}}
def md (n:ℕ) (hn:2<=n) (C:Matrix (Fin n) (Fin n) ℤ) (d:Fin n->ℕ) (root:Fin (2*n-1)->Fin (2*n-1)->(Fin n->ℤ)) (qp u5:ℤ) (tK:qp≠u5) (s7:Fin (2*n-1) × Fin (2*n-1)->Prop) [DecidablePred s7] (Q1:∀i,0< d i) (B3:∀i j,C i j*(d j:ℤ)=C j i*(d i:ℤ)) (sk:∀k,C k k=2) (B4:∀k:Fin n,2*(d k:ℤ)=if k.val+1=n then qp else u5) (B5:∀p q t,0<=root p q t) (pb:∀{p q:Fin (2*n-1)},p.val<=q.val->p.val+q.val<=2*n-2->p6 (root p q)=(q.val-p.val+1:ℕ)) (pH:∀{qC q5 qJ qc:Fin (2*n-1)},(qC.val<=q5.val/\qC.val+q5.val<=2*n-2)->(qJ.val<=qc.val/\qJ.val+qc.val<=2*n-2)->((∀t:Fin n,root qC q5 t<=root qJ qc t)↔qJ.val<=qC.val/\q5.val<=qc.val)) (Q2:∀k:Fin n,root ⟨k.val,by have:=k.isLt;omega⟩ ⟨k.val,by have:=k.isLt;omega⟩=kU k) (Q3:∀p q:Fin (2*n-1),p.val<=q.val->p.val+q.val<=2*n-2->∀k:Fin n,root p q≠kU k->oI C k (root p q)∈(gn n).image (fun pq=>root pq.1 pq.2)) (Q4:∀(k:ℕ) (m:Fin n) (_:2<=k) (_:k<=2*n-1),0< root ⟨if k<=n then min m.val (n-k) else 0,by split_ifs<;>omega⟩ ⟨(if k<=n then min m.val (n-k) else 0)+k-1,by split_ifs<;>omega⟩ m) (hq:∀p q:Fin (2*n-1),p.val<=q.val->p.val+q.val<=2*n-2->nR C d (root p q)=if s7 (p,q) then qp else u5) (Q5:∀u v:Fin (2*n-1) × Fin (2*n-1),u∈gn n->v∈gn n->s7 u->s7 v->u≠v->(v.1.val<=u.1.val/\u.2.val<=v.2.val)\/(u.1.val<=v.1.val/\v.2.val<=u.2.val)) (Q6:∀k:ℕ,2<=k->k<=2*n-1->nX C d (mS ((gn n).image (fun pq=>root pq.1 pq.2)) k) qp+nX C d (mS ((gn n).image (fun pq=>root pq.1 pq.2)) ((2*n-1+2-k:ℕ):ℤ)) qp=1) (Q7:∀(S S':O (Fin (2*n-1) × Fin (2*n-1))) (I:O (Fin (2*n-1))),S⊆gn n->S'⊆gn n->I.card<=2*n-1->I.card=2*S.card-(if ∃pq∈S,pq.1.val+pq.2.val=2*n-2 then 1 else 0)->2*n-1-I.card=2*S'.card-(if ∃pq∈S',pq.1.val+pq.2.val=2*n-2 then 1 else 0)->((⟨n-1,by omega⟩:Fin (2*n-1))∈I↔∃pq∈S,pq.2.val=n-1)->((⟨n-1,by omega⟩:Fin (2*n-1))∉I↔∃pq∈S',pq.2.val=n-1)->(if ∃pq∈S,s7 pq then 1 else 0)+(if ∃pq∈S',s7 pq then 1 else 0)=1): gQ n C:=by
 classical
 let pos:O (Fin n->ℤ):=(gn n).image (fun pq=>root pq.1 pq.2);have q4:∀v,v∈pos↔∃p q:Fin (2*n-1),p.val<=q.val/\p.val+q.val<=2*n-2/\v=root p q:=(by intro v;simp only[pos,gn,bM,bG,bY,bH,fc,cU];exact⟨fun⟨p,q,⟨h1,h2⟩,hv⟩=>⟨p,q,h1,h2,hv.symm⟩,fun⟨p,q,h1,h2,hv⟩=>⟨p,q,⟨h1,h2⟩,hv.symm⟩⟩);have pl:∀{qC q5 qJ qc:Fin (2*n-1)},(qC.val<=q5.val/\qC.val+q5.val<=2*n-2)->(qJ.val<=qc.val/\qJ.val+qc.val<=2*n-2)->root qC q5=root qJ qc->qC=qJ/\q5=qc:=fun h1 h2 pF=>(by have ha:=(pH h1 h2).mp (fun t=>fl (fi pF t));have hb:=(pH h2 h1).mp (fun t=>fl (fi pF.symm t));exact⟨bI (by omega),bI (by omega)⟩);have yx:Set.InjOn (fun pq:Fin (2*n-1) × Fin (2*n-1)=>root pq.1 pq.2) (gn n:Set _):= fun u hu v hv pF=>(by rcases pl (a0 hu).2 (a0 hv).2 pF with⟨e1,e2⟩;exact ba e1 e2);have xN:∀v∈pos,nR C d v=qp\/nR C d v=u5:=(by intro v hv;rcases (q4 v).mp hv with⟨p,q,h1,h2,rfl⟩;rw[hq p q h1 h2];split_ifs<;>tauto)
 have w2:nX C d (oW n) qp=1/\nX C d (oW n) u5=n-1/\∀s:ℤ,s≠qp->s≠u5->nX C d (oW n) s=0:=by
  have Ga:=nZ C d (oW n) tK (fun v hv=>by
   rcases a4 hv with⟨k,_,rfl⟩;rw[nS,sk,B4 k];split_ifs<;>tauto)
  have h1:nX C d (oW n) qp=1:=(by dsimp only[nX];have pF:(oW n).filter (fun v=>nR C d v=qp)={kU ⟨n-1,by omega⟩}:=(by ext v;simp only[oW,bG,bM,bH,fc,bX];constructor;{rintro⟨⟨k,rfl⟩,hqv⟩;rw[nS,sk,B4 k] at hqv;have:k.val+1=n:=(by by_contra h;rw[gA h] at hqv;exact tK hqv.symm);congr 1;exact bI (by dsimp;omega)};{rintro rfl;refine⟨⟨⟨n-1,by omega⟩,rfl⟩,?_⟩;rw[nS,sk,B4];rw[gB (by dsimp;omega)]});rw[pF,cC]);have hcard:=i3 n;have pg:=Ga.1;exact⟨h1,by omega,Ga.2⟩
 have Gb:∀k:ℕ,1<=k->k<=2*n-1->(mS pos k).card=(2*n-1-k)/2+1:=(by intro k hk1 qG;have hbij:(range ((2*n-1-k)/2+1)).card=(mS pos k).card:=(by refine bR (fun p hp=> root ⟨p,by have:=a8 hp;omega⟩ ⟨p+k-1,by have:=a8 hp;omega⟩) ?_ ?_ ?_;{intro p hp;have ab7:=a8 hp;simp only[mS,bG];refine⟨(q4 _).mpr ⟨⟨p,by omega⟩,⟨p+k-1,by omega⟩,by dsimp;omega,by dsimp;omega,rfl⟩,?_⟩;rw[pb (by dsimp;omega) (by dsimp;omega)];dsimp;omega};{intro a ha b hb pF;have ha':=a8 ha;have tI:=a8 hb;exact fh Fin.val (pl ⟨by dsimp;omega,by dsimp;omega⟩ ⟨by dsimp;omega,by dsimp;omega⟩ pF).1};{intro v hv;simp only[mS,bG] at hv;rcases (q4 v).mp hv.1 with⟨p,q,pJ,pg,rfl⟩;rw[pb pJ pg] at hv;refine⟨p.val,a9 (by omega),?_⟩;congr 1<;>exact bI (by dsimp;omega)});rw[<-hbij,dG])
 have Gc:∃qw:O (Fin n->ℤ)->O (Fin n->ℤ),∀A,m6 pos A->m6 pos (qw A)/\qw (qw A)=A/\∀s:ℤ,nX C d A s+nX C d (qw A) s=nX C d (oW n) s:=by
  rcases gm (show 1<=n by omega) with⟨pe,qN,vD,B6⟩;let qH (A:O (Fin n->ℤ)):O (Fin (2*n-1) × Fin (2*n-1)):= (gn n).filter (fun pq=>root pq.1 pq.2∈A);let u6 (S:O (Fin (2*n-1) × Fin (2*n-1))):O (Fin n->ℤ):= S.image (fun pq=>root pq.1 pq.2);let r2 (I:O (Fin (2*n-1))):O (Fin (2*n-1)):=univ\I.image Fin.rev;let qw (A:O (Fin n->ℤ)):O (Fin n->ℤ):=u6 (qN (r2 (pe (qH A))));have x2:∀I:O (Fin (2*n-1)),(r2 I).image Fin.rev=univ\I:=(by intro I;ext x;simp only[r2,bM,ck,bH,fc];exact⟨fun⟨y,hy,he⟩ hx=>hy ⟨Fin.rev y,he▸hx,bn y⟩,fun hx=>⟨Fin.rev x,fun⟨z,hz,Af⟩=>hx ((by rw[<-bn z,Af,bn]:z=x)▸hz),bn x⟩⟩);have Q8:∀I,r2 (r2 I)=I:=fun I=>(by dsimp only[r2];rw[x2 I,cS (bO I)]);have Q9:∀m,∀I∈ot n m,r2 I∈ot n (2*n-1-m):=(by intro m I hI;simp only[ot,bG,bT,bO,fc] at hI ⊢;refine⟨by dsimp only[r2];rw[cl,cm,bj,bk,bg _ bt,hI.1],fun x hx=>?_⟩;rw[x2 I];have rN:∀S:O (Fin (2*n-1)),iH (univ\S) x+iH S x=(univ.filter (fun i:Fin (2*n-1)=>i.val<=x)).card:=fun S=>(by dsimp only[iH];rw[<-be];{congr 1;ext i;simp only[bS,bG,ck,bH,fc];tauto};{rw[bd];intro i h1 h2;exact (aR (a0 h1).1).2 (a0 h2).1});have h1:=rN I;have h2:=rN (I.image Fin.rev);have h3:=hI.2 x hx;dsimp only[r2];omega);have Qa:∀I,(⟨n-1,by omega⟩:Fin (2*n-1))∈r2 I↔(⟨n-1,by omega⟩:Fin (2*n-1))∉I:=(by intro I;simp only[r2,ck,bH,fc,bM];have Gd:Fin.rev (⟨n-1,by omega⟩:Fin (2*n-1))=⟨n-1,by omega⟩:=(by ext;rw[bV];dsimp;omega);exact⟨fun h hm=>h ⟨⟨n-1,by omega⟩,hm,Gd⟩,fun h ⟨x,hx,hxe⟩=>h ((by rw[<-bn x,hxe,Gd]:x=_)▸hx)⟩);refine⟨qw,fun A ⟨pf,qh⟩=>?_⟩
  have B7:∀B,B⊆pos->u6 (qH B)=B:=by
   intro B hB;ext v;simp only[u6,qH,bM,bG]
   exact⟨fun⟨_,⟨_,hm⟩,he⟩=>he▸hm,fun hv=>by
    rcases (q4 v).mp (hB hv) with⟨p,q,h1,h2,rfl⟩
    exact⟨(p,q),⟨a3 ⟨aQ ⟨bH _,bH _⟩,h1,h2⟩,hv⟩,rfl⟩⟩
  have Qb:∀S,S⊆gn n->qH (u6 S)=S:=(by intro S hS;ext pq;simp only[qH,u6,bG,bM];exact⟨fun⟨pJ,u,hu,pF⟩=>by rw[<-yx (hS hu) pJ pF];exact hu,fun pJ=>⟨hS pJ,pq,pJ,rfl⟩⟩);have u7:qH A⊆gn n:=bU _ _;have yy:m7 (qH A):=fun u hu v hv hne ⟨h1,h2⟩=> qh _ (a0 hu).2 _ (a0 hv).2 (fun h=>hne (yx (u7 hu) (u7 hv) h)) ((pH (a0 (u7 hu)).2 (a0 (u7 hv)).2).mpr ⟨h1,h2⟩);rcases vD (qH A) u7 yy with⟨xD,Qc,rC,Qd,_⟩;have Qe:=Q9 (pe (qH A)).card (pe (qH A)) xD;rcases B6 _ _ Qe with⟨u8,B8,Gf⟩;rcases vD _ u8 B8 with⟨_,_,B9,Gg,_⟩;rw[Gf] at B9 Gg;have Gh:qw A⊆pos:=dH u8
  have yr:m6 pos (qw A):=⟨Gh,fun x hx y hy hne Ba=>by
   rcases a4 hx with⟨u,hu,rfl⟩;rcases a4 hy with⟨v,hv,rfl⟩
   exact B8 u hu v hv (fun h=>hne (by subst h;rfl)) ((pH (a0 (u8 hu)).2 (a0 (u8 hv)).2).mp Ba)⟩
  have Bb:qw (qw A)=A:=(by dsimp only[qw];rw[Qb _ u8,Gf,Q8,Qc,B7 A pf]);have Qf:A.card=(qH A).card:=(by nth_rw 1 [<-B7 A pf];exact bZ (yx.mono u7));have Qg:(qw A).card=(qN (r2 (pe (qH A)))).card:=bZ (yx.mono u8);have Gi:(r2 (pe (qH A))).card=2*n-1-(pe (qH A)).card:=(by dsimp only[r2];rw[cl,cm,bj,bk,bg _ bt]);have Gj:(pe (qH A)).card<=2*n-1:=by simpa using eY (pe (qH A))
  have xO:A.card+(qw A).card=n:=by
   rw[Qf,Qg];have rd:(if ∃pq∈qH A,pq.1.val+pq.2.val=2*n-2 then 1 else 0)<=1:=(by split_ifs;exact le_rfl;exact bb 1);have Qh:(if ∃pq∈qH A,pq.1.val+pq.2.val=2*n-2 then 1 else 0)=1->1<=(qH A).card:=(by split_ifs with h;{ intro _;exact aG (let ⟨pq,pJ,_⟩:=h;⟨pq,pJ⟩) };{ intro h0;cases h0 });have sa:(if ∃pq∈qN (r2 (pe (qH A))),pq.1.val+pq.2.val=2*n-2 then 1 else 0)<=1:=(by split_ifs;exact le_rfl;exact bb 1);have Qi:(if ∃pq∈qN (r2 (pe (qH A))),pq.1.val+pq.2.val=2*n-2 then 1 else 0)=1->1<=(qN (r2 (pe (qH A)))).card:=(by split_ifs with h;{ intro _;exact aG (let ⟨pq,pJ,_⟩:=h;⟨pq,pJ⟩) };{ intro h0;cases h0 })
   exact (by omega:∀a a' c1 c2 b1 b2 n:ℕ,2<=n->c1<=2*n-1->c2=2*n-1-c1->c1=2*a-b1->b1<=1->(b1=1->1<=a)->c2=2*a' - b2->b2<=1->(b2=1->1<=a')->a+a'=n)
    _ _ _ _ _ _ n hn Gj Gi rC rd Qh B9 sa Qi
  have Gk:∀S,S⊆gn n->m7 S->nX C d (u6 S) qp=if ∃pq∈S,s7 pq then 1 else 0:=by
   intro S hS Gl;dsimp only[nX]
   have xP:((u6 S).filter (fun v=>nR C d v=qp)).card<=1:=by
    apply aY;intro x hx y hy;rcases a4 (a0 hx).1 with⟨u,hu,rfl⟩;rcases a4 (a0 hy).1 with⟨v,hv,rfl⟩;have qS:=(a0 (hS hu)).2;have r7:=(a0 (hS hv)).2;have Bc:=(a0 hx).2;rw[hq u.1 u.2 qS.1 qS.2] at Bc;have Bd:=(a0 hy).2;rw[hq v.1 v.2 r7.1 r7.2] at Bd;have Fz:s7 u:=(by by_contra h;rw[gA h] at Bc;exact tK Bc.symm);have G0:s7 v:=(by by_contra h;rw[gA h] at Bd;exact tK Bd.symm);by_contra hne;have huv:u≠v:=fun h=>hne (by subst h;rfl);rcases Q5 u v (hS hu) (hS hv) Fz G0 huv with h | h;{exact Gl u hu v hv huv h};{exact Gl v hv u hu huv.symm h}
   split_ifs with hex;{rcases hex with⟨pq,pJ,Qj⟩;have w3:=(a0 (hS pJ)).2;have hpos:0< ((u6 S).filter (fun v=>nR C d v=qp)).card:= aG ⟨root pq.1 pq.2,a3 ⟨bc _ pJ,by rw[hq pq.1 pq.2 w3.1 w3.2,gB Qj]⟩⟩;omega};{rw[bm];ext v;simp only[bG,bf,ff,fg];intro hv hqv;rcases a4 hv with⟨pq,pJ,rfl⟩;have w3:=(a0 (hS pJ)).2;rw[hq pq.1 pq.2 w3.1 w3.2] at hqv;have:s7 pq:=(by by_contra h;rw[gA h] at hqv;exact tK hqv.symm);exact hex ⟨pq,pJ,this⟩}
  have Qk:nX C d A qp=if ∃pq∈qH A,s7 pq then 1 else 0:=(by nth_rw 1 [<-B7 A pf];exact Gk (qH A) u7 yy);have Ql:nX C d (qw A) qp=if ∃pq∈qN (r2 (pe (qH A))),s7 pq then 1 else 0:= Gk _ u8 B8
  have Gm:nX C d A qp+nX C d (qw A) qp=1:=by
   rw[Qk,Ql]
   exact Q7 (qH A) (qN (r2 (pe (qH A)))) (pe (qH A)) u7 u8 Gj
    rC (Gi.symm.trans B9) Qd ((Qa _).symm.trans Gg)
  refine⟨yr,Bb,fun s=>?_⟩;have Gn:=nZ C d A tK (fun v hv=>xN v (pf hv));have Go:=nZ C d (qw A) tK (fun v hv=>xN v (Gh hv));by_cases hs1:s=qp;{subst hs1;rw[Gm,w2.1]}
  ·
   by_cases hs2:s=u5
   ·
    subst hs2;rw[w2.2.1]
    exact (by omega:∀a1 a2 b1 b2 ca Gp n:ℕ,2<=n->a1+a2=ca->b1+b2=Gp->ca+Gp=n->a1+b1=1->a2+b2=n-1)
     _ _ _ _ _ _ n hn Gn.1 Go.1 xO Gm
   {rw[Gn.2 s hs1 hs2,Go.2 s hs1 hs2,w2.2.2 s hs1 hs2]}
 exact
  {
   pos:=pos,d:=d,d_pos:=Q1,d_symm:=B3
   nonneg:=fun v hv t=>by rcases (q4 v).mp hv with⟨p,q,_,_,rfl⟩;exact B5 p q t
   ht_pos:=fun v hv=>by rcases (q4 v).mp hv with⟨p,q,h1,h2,rfl⟩;rw[pb h1 h2];omega
   simple_mem:=fun k=>(q4 _).mpr ⟨⟨k.val,by have:=k.isLt;omega⟩,⟨k.val,by have:=k.isLt;omega⟩,le_rfl,by dsimp;have:=k.isLt;omega,(Q2 k).symm⟩
   refl_closed:=fun v hv k hne=>by rcases (q4 v).mp hv with⟨p,q,h1,h2,rfl⟩;exact Q3 p q h1 h2 k hne
   hmax:=2*n-1,hmax_pos:=by omega
   ht_le_hmax:=fun v hv=>by rcases (q4 v).mp hv with⟨p,q,h1,h2,rfl⟩;rw[pb h1 h2];have:=q.isLt;omega
   exists_hmax:=⟨root ⟨0,by omega⟩ ⟨2*n-2,by omega⟩,(q4 _).mpr ⟨⟨0,by omega⟩,⟨2*n-2,by omega⟩,by dsimp;omega,by dsimp;omega,rfl⟩,by rw[pb (by dsimp;omega) (by dsimp;omega)];dsimp;omega⟩
   layer_full_supp:=fun k hk2 qG m=>(by let p:Fin (2*n-1):=⟨if k<=n then min m.val (n-k) else 0,by split_ifs<;>omega⟩;let q:Fin (2*n-1):=⟨(if k<=n then min m.val (n-k) else 0)+k-1,by split_ifs<;>omega⟩;refine⟨root p q,a3 ⟨(q4 _).mpr ⟨p,q,by dsimp[p,q];split_ifs<;>omega,by dsimp[p,q];split_ifs<;>omega,rfl⟩,by rw[pb (by dsimp[p,q];split_ifs<;>omega) (by dsimp[p,q];split_ifs<;>omega)];dsimp[p,q];split_ifs<;>omega⟩,Q4 k m hk2 qG⟩)
   antichain_sig_le:=fun A hA s=>by rcases Gc with⟨qw,w4⟩;have:=(w4 A hA).2.2 s;omega
   layer_len_symm:=fun k hk2 qG s=>by
    have ht1:=nZ C d (mS pos k) tK (fun v hv=>xN v (a0 hv).1);have ht2:=nZ C d (mS pos ((2*n-1+2-k:ℕ):ℤ)) tK (fun v hv=>xN v (a0 hv).1);have Qm:=Gb k (by omega) qG;have Qn:=Gb (2*n-1+2-k) (by omega) (by omega);have qV:nX C d (mS pos k) qp+nX C d (mS pos ((2*n-1+2-k:ℕ):ℤ)) qp=1:= Q6 k hk2 qG;by_cases hs1:s=qp;{subst hs1;rw[qV,w2.1]}
    ·
     by_cases hs2:s=u5
     ·
      subst hs2;rw[w2.2.1]
      exact (by omega:∀a1 a2 b1 b2 t1 t2 k n:ℕ,2<=n->2<=k->k<=2*n-1->a1+a2=t1->b1+b2=t2->t1=(2*n-1-k)/2+1->t2=(2*n-1-(2*n-1+2-k))/2+1->a1+b1=1->a2+b2=n-1)
       _ _ _ _ _ _ k n hn hk2 qG ht1.1 ht2.1 Qm Qn qV
     {rw[ht1.2 s hs1 hs2,ht2.2 s hs1 hs2,w2.2.2 s hs1 hs2]}
   antichain_sig_symm:=fun pO qg=>by
    rcases Gc with⟨qw,w4⟩;refine bR (fun A _=>qw A) ?_ ?_ ?_;{intro A hA;simp only[bG,bP,fZ] at hA ⊢;rcases w4 A hA.2.1 with⟨Gq,_,pg⟩;exact⟨Gq.1,Gq,fun s=>by have:=pg s;have:=hA.2.2 s;have:=qg s;omega⟩};{intro px h1 q8 h2 pF;simp only[bG,bP,fZ] at h1 h2;rw[<-(w4 px h1.2.1).2.1,<-(w4 q8 h2.2.1).2.1,pF]}
    ·
     intro A' ro;simp only[bG,bP,fZ] at ro;rcases w4 A' ro.2.1 with⟨u9,Bb,pg⟩;refine⟨qw A',?_,Bb⟩;simp only[bG,bP,fZ]
     exact⟨u9.1,u9,fun s=>by have:=pg s;have:=ro.2.2 s;have:=qg s;omega⟩ }
def mg (n:ℕ) (hn:2<=n):gQ n (DT.cartan (.B n hn)):=by
 show gQ n (gr n hn);let dB:Fin n->ℕ:=fun i=>if i.val+1=n then 1 else 2
 refine md n hn (gr n hn) dB nq 2 4 (by decide) (fun pq=>pq.2.val=n-1) (fun i=>by dsimp[dB];split_ifs<;>omega) (fun i j=>by simp only[gr,dB];have:=i.isLt;have:=j.isLt;by_cases h:i=j;{ subst h;simp };{ simp only[h,Ne.symm h,↓reduceIte];split_ifs<;>omega }) (fun k=>by simp[gr]) (fun k=>by dsimp[dB];split_ifs<;>omega) (fun p q t=>by dsimp[nq];split_ifs<;>omega) (fun h1 h2=>nr hn h1 h2) (fun h1 h2=>nt hn h1 h2) (fun k=>by ext t;dsimp[nq,kU];have:=k.isLt;have:=t.isLt;by_cases htk:t=k;{ subst t;rw[gB rfl];split_ifs<;>omega };{ have:t.val≠k.val:=c6 htk;rw[gA htk];split_ifs<;>omega }) (fun p q h1 h2 k hne=>ng hn p q h1 h2 k hne) (fun k m hk2 ts=>by dsimp only[nq];have:=m.isLt;split_ifs<;>omega) (fun p q h1 h2=>nT hn p q h1 h2)
  (fun u v _ _ hu hv _=>by rcases fj u.1.val v.1.val with h | h;{ right;exact⟨h,by omega⟩ };{ left;exact⟨h,by omega⟩ })
  (fun k hk2 ts=>by
   have Gr:∀m:ℕ,1<=m->m<=2*n-1->nX (gr n hn) dB (mS ((gn n).image (fun pq=>nq pq.1 pq.2)) m) 2=if m<=n then 1 else 0:=(by intro m hm1 Qo;dsimp only[nX];split_ifs with hmn;{have pF:(mS ((gn n).image (fun pq=>nq pq.1 pq.2)) m).filter (fun v=>nR (gr n hn) dB v=2)={nq ⟨n-m,by omega⟩ ⟨n-1,by omega⟩}:=(by ext v;simp only[mS,gn,bG,bM,bY,bH,fc,cU,bX];constructor;{rintro⟨⟨⟨p,q,⟨h1,h2⟩,rfl⟩,pb⟩,hqv⟩;rw[nT hn p q h1 h2] at hqv;have:q.val=n-1:=(by by_contra h;rw[gA h] at hqv;omega);rw[nr hn h1 h2] at pb;congr 1<;>exact bI (by dsimp;omega)};{rintro rfl;refine⟨⟨⟨⟨n-m,by omega⟩,⟨n-1,by omega⟩,⟨by dsimp;omega,by dsimp;omega⟩,rfl⟩,by rw[nr hn (by dsimp;omega) (by dsimp;omega)];dsimp;omega⟩,by rw[nT hn _ _ (by dsimp;omega) (by dsimp;omega)];dsimp;rw[gB rfl]⟩});rw[pF,cC]};{rw[bm];ext v;simp only[mS,gn,bG,bM,bY,bH,fc,cU,bf,ff,fg];rintro⟨⟨p,q,⟨h1,h2⟩,rfl⟩,pb⟩ hqv;rw[nT hn p q h1 h2] at hqv;have:q.val=n-1:=(by by_contra h;rw[gA h] at hqv;omega);rw[nr hn h1 h2] at pb;omega})
   rw[Gr k (by omega) ts,Gr (2*n-1+2-k) (by omega) (by omega)];split_ifs<;>omega)
  (fun _ _ I _ _ _ _ _ hm1 yM=>by by_cases h:(⟨n-1,by omega⟩:Fin (2*n-1))∈I;{ rw[gB (hm1.mp h),gA (by rw[<-yM];exact not_not.mpr h)] };{ rw[gA (by rw[<-hm1];exact h),gB (yM.mp h)] })
lemma nh {n:ℕ} (hn:2<=n) (p q:Fin (2*n-1)) (pJ:p.val<=q.val) (pg:p.val+q.val<=2*n-2) (k:Fin n) (hne:nu p q≠kU k): oI (gs n hn) k (nu p q)∈(gn n).image (fun pq=>nu pq.1 pq.2):=by
 have q4:∀v,v∈(gn n).image (fun pq=>nu pq.1 pq.2) ↔ ∃p q:Fin (2*n-1),p.val<=q.val/\p.val+q.val<=2*n-2/\v=nu p q:=(by intro v;simp only[gn,bM,bG,bY,bH,fc,cU];exact⟨fun⟨p,q,⟨h1,h2⟩,hv⟩=>⟨p,q,h1,h2,hv.symm⟩,fun⟨p,q,h1,h2,hv⟩=>⟨p,q,⟨h1,h2⟩,hv.symm⟩⟩)
 have pU:oI (gs n hn) k (nu p q) k=if h1:k.val+1< n then
    (if h0:0< k.val then nu p q ⟨k.val-1,by omega⟩ else 0) +
    (if k.val+2=n then 2 else 1)*nu p q ⟨k.val+1,h1⟩-nu p q k
   else nu p q ⟨n-2,by omega⟩-nu p q k:=by
  dsimp only[oI];rw[gB rfl,iN hn];split_ifs<;>ring
 have pt:∀(p' q':Fin (2*n-1)),p'.val<=q'.val->p'.val+q'.val<=2*n-2->oI (gs n hn) k (nu p q) k=nu p' q' k->(∀t:Fin n,t.val≠k.val->nu p q t=nu p' q' t)→ oI (gs n hn) k (nu p q)∈(gn n).image (fun pq=>nu pq.1 pq.2):= fun p' q' h1 h2 hk ht=>(q4 _).mpr ⟨p',q',h1,h2,oJ hk ht⟩;have xL:=q.isLt;have vz:=k.isLt;have Pz:¬(p.val=k.val/\q.val=k.val):=(by rintro⟨vC,Q0⟩;apply hne;ext t;dsimp only[nu,kU];by_cases htk:t=k;{ subst t;grind };{ have:=c6 htk;grind });by_cases hkn:k.val+1=n;{by_cases hq1:q.val=n-2;{exact pt p ⟨n-1,by omega⟩ (by dsimp;omega) (by dsimp;omega) (by rw[pU];simp only[nu,val_mk];grind) (fun t htk=>by simp only[nu,val_mk];grind)};{by_cases hq2:q.val=n-1;{exact pt p ⟨n-2,by omega⟩ (by dsimp;omega) (by dsimp;omega) (by rw[pU];simp only[nu,val_mk];grind) (fun t htk=>by simp only[nu,val_mk];grind)};{exact pt p q pJ pg (by rw[pU];simp only[nu,val_mk];grind) (fun _ _=>rfl)}}};{by_cases hk2:k.val+2=n;{by_cases hq1:q.val=n-1/\p.val< n-2;{exact pt p ⟨n,by omega⟩ (by dsimp;omega) (by dsimp;omega) (by rw[pU];simp only[nu,val_mk];grind) (fun t htk=>by simp only[nu,val_mk];grind)};{by_cases hq2:q.val=n/\p.val=n-2;{exact pt ⟨n-1,by omega⟩ ⟨n-1,by omega⟩ le_rfl (by dsimp;omega) (by rw[pU];simp only[nu,val_mk];grind) (fun t htk=>by simp only[nu,val_mk];grind)};{by_cases hq3:q.val=n/\p.val< n-2;{exact pt p ⟨n-1,by omega⟩ (by dsimp;omega) (by dsimp;omega) (by rw[pU];simp only[nu,val_mk];grind) (fun t htk=>by simp only[nu,val_mk];grind)};{by_cases hp1:p.val=n-1;{exact pt ⟨n-2,by omega⟩ ⟨n,by omega⟩ (by dsimp;omega) (by dsimp;omega) (by rw[pU];simp only[nu,val_mk];grind) (fun t htk=>by simp only[nu,val_mk];grind)};{by_cases hq4:q.val=n-2/\p.val< n-2;{exact pt p ⟨n-3,by omega⟩ (by dsimp;omega) (by dsimp;omega) (by rw[pU];simp only[nu,val_mk];grind) (fun t htk=>by simp only[nu,val_mk];grind)};{by_cases hq5:q.val+1=n-2;{exact pt p ⟨n-2,by omega⟩ (by dsimp;omega) (by dsimp;omega) (by rw[pU];simp only[nu,val_mk];grind) (fun t htk=>by simp only[nu,val_mk];grind)};{exact pt p q pJ pg (by rw[pU];simp only[nu,val_mk];grind) (fun _ _=>rfl)}}}}}}};{by_cases hself1:p.val=k.val/\q.val=2*n-2-k.val;{exact pt ⟨k.val+1,by omega⟩ ⟨2*n-3-k.val,by omega⟩ (by dsimp;omega) (by dsimp;omega) (by rw[pU];simp only[nu,val_mk];grind) (fun t htk=>by simp only[nu,val_mk];grind)};{by_cases hself2:p.val=k.val+1/\q.val=2*n-3-k.val;{exact pt ⟨k.val,by omega⟩ ⟨2*n-2-k.val,by omega⟩ (by dsimp;omega) (by dsimp;omega) (by rw[pU];simp only[nu,val_mk];grind) (fun t htk=>by simp only[nu,val_mk];grind)};{by_cases hp1:p.val=k.val/\q.val< 2*n-3-k.val;{exact pt ⟨p.val+1,by omega⟩ q (by dsimp;omega) (by dsimp;omega) (by rw[pU];simp only[nu,val_mk];grind) (fun t htk=>by simp only[nu,val_mk];grind)};{by_cases hp2:p.val=k.val+1;{exact pt ⟨k.val,by omega⟩ q (by dsimp;omega) (by dsimp;omega) (by rw[pU];simp only[nu,val_mk];grind) (fun t htk=>by simp only[nu,val_mk];grind)};{by_cases hq1:q.val=k.val;{exact pt p ⟨q.val-1,by omega⟩ (by dsimp;omega) (by dsimp;omega) (by rw[pU];simp only[nu,val_mk];grind) (fun t htk=>by simp only[nu,val_mk];grind)};{by_cases hq2:q.val+1=k.val;{exact pt p ⟨k.val,by omega⟩ (by dsimp;omega) (by dsimp;omega) (by rw[pU];simp only[nu,val_mk];grind) (fun t htk=>by simp only[nu,val_mk];grind)};{by_cases hq3:q.val=2*n-3-k.val/\p.val< k.val;{exact pt p ⟨q.val+1,by omega⟩ (by dsimp;omega) (by dsimp;omega) (by rw[pU];simp only[nu,val_mk];grind) (fun t htk=>by simp only[nu,val_mk];grind)};{by_cases hq4:q.val=2*n-2-k.val/\p.val< k.val;{exact pt p ⟨q.val-1,by omega⟩ (by dsimp;omega) (by dsimp;omega) (by rw[pU];simp only[nu,val_mk];grind) (fun t htk=>by simp only[nu,val_mk];grind)};{exact pt p q pJ pg (by rw[pU];simp only[nu,val_mk];grind) (fun _ _=>rfl)}}}}}}}}}}
lemma nU {n:ℕ} (hn:2<=n) (p q:Fin (2*n-1)) (pJ:p.val<=q.val) (pg:p.val+q.val<=2*n-2): nR (gs n hn) (fun i:Fin n=>if i.val+1=n then 2 else 1) (nu p q)=if p.val+q.val=2*n-2 then 4 else 2:=by
 let dC:Fin n->ℕ:=fun i=>if i.val+1=n then 2 else 1;have xQ:∀k:Fin n,(gs n hn) k k=2:=fun k=>(by simp[gs]);have yz:∀i j:Fin n,(gs n hn) i j*(dC j:ℤ)=(gs n hn) j i*(dC i:ℤ):=fun i j=>(by simp only[gs,dC];have hi:=i.isLt;have hj:=j.isLt;by_cases h:i=j;{subst h;simp};{simp only[h,Ne.symm h,↓reduceIte];split_ifs<;>omega});generalize hd:q.val-p.val=diff
 induction diff using cO generalizing p q with
 | ind diff ih=>
  by_cases h0:diff=0;{have pF:p=q:=bI (by omega);subst pF;have xG:nu p p=kU ⟨p.val,by omega⟩:=(by ext t;simp only[nu,kU];by_cases ht:t.val=p.val;{have:t=⟨p.val,by omega⟩:=bI ht;rw[gB this];split_ifs<;>omega};{have:t≠⟨p.val,by omega⟩:=fun h=>ht (fh Fin.val h);rw[gA this];split_ifs<;>omega});rw[xG,nS,xQ];dsimp[dC];split_ifs<;>omega};{by_cases hself:p.val+q.val=2*n-2;{let k:Fin n:=⟨p.val,by omega⟩;have pN:oI (gs n hn) k (nu p q)=nu ⟨p.val+1,by omega⟩ ⟨q.val-1,by omega⟩:= oJ (by dsimp only[oI];rw[gB rfl,iN hn];simp only[nu,val_mk];grind) (fun t htk=>by simp only[nu,val_mk];grind);rw[<-nW xQ yz k,pN,ih ((q.val-1)-(p.val+1)) (by omega) ⟨p.val+1,by omega⟩ ⟨q.val-1,by omega⟩ (by dsimp;omega) (by dsimp;omega) rfl];dsimp;split_ifs<;>omega};{by_cases hq_lo:q.val< n-1;{let k:Fin n:=⟨q.val,by omega⟩;have pN:oI (gs n hn) k (nu p q)=nu p ⟨q.val-1,by omega⟩:= oJ (by dsimp only[oI];rw[gB rfl,iN hn];simp only[nu,val_mk];grind) (fun t htk=>by simp only[nu,val_mk];grind);rw[<-nW xQ yz k,pN,ih (q.val-1-p.val) (by omega) p ⟨q.val-1,by omega⟩ (by dsimp;omega) (by dsimp;omega) rfl];dsimp;split_ifs<;>omega};{by_cases hq_mid:q.val=n-1;{let k:Fin n:=⟨n-1,by omega⟩;have pN:oI (gs n hn) k (nu p q)=nu p ⟨n-2,by omega⟩:= oJ (by dsimp only[oI];rw[gB rfl,iN hn];simp only[nu,val_mk];grind) (fun t htk=>by simp only[nu,val_mk];grind);rw[<-nW xQ yz k,pN,ih (n-2-p.val) (by omega) p ⟨n-2,by omega⟩ (by dsimp;omega) (by dsimp;omega) rfl];dsimp;split_ifs<;>omega};{have xL:=q.isLt;let k:Fin n:=⟨2*n-2-q.val,by omega⟩;have pN:oI (gs n hn) k (nu p q)=nu p ⟨q.val-1,by omega⟩:= oJ (by dsimp only[oI];rw[gB rfl,iN hn];simp only[nu,val_mk];grind) (fun t htk=>by simp only[nu,val_mk];grind);rw[<-nW xQ yz k,pN,ih (q.val-1-p.val) (by omega) p ⟨q.val-1,by omega⟩ (by dsimp;omega) (by dsimp;omega) rfl];dsimp;split_ifs<;>omega}}}}
def mh (n:ℕ) (hn:2<=n):gQ n (DT.cartan (.C n hn)):=by
 show gQ n (gs n hn);let dC:Fin n->ℕ:=fun i=>if i.val+1=n then 2 else 1
 refine md n hn (gs n hn) dC nu 4 2 (by decide) (fun pq=>pq.1.val+pq.2.val=2*n-2) (fun i=>by dsimp[dC];split_ifs<;>omega) (fun i j=>by simp only[gs,dC];have:=i.isLt;have:=j.isLt;by_cases h:i=j;{ subst h;simp };{ simp only[h,Ne.symm h,↓reduceIte];split_ifs<;>omega }) (fun k=>by simp[gs]) (fun k=>by dsimp[dC];split_ifs<;>omega) (fun p q t=>by dsimp[nu];split_ifs<;>omega) (fun h1 h2=>nv hn h1 h2) (fun h1 h2=>nw hn h1 h2) (fun k=>by ext t;dsimp[nu,kU];have:=k.isLt;have:=t.isLt;by_cases htk:t=k;{ subst t;rw[gB rfl];split_ifs<;>omega };{ have:t.val≠k.val:=c6 htk;rw[gA htk];split_ifs<;>omega }) (fun p q h1 h2 k hne=>nh hn p q h1 h2 k hne) (fun k m hk2 ts=>by dsimp only[nu];have:=m.isLt;split_ifs<;>omega) (fun p q h1 h2=>nU hn p q h1 h2)
  (fun u v _ _ hu hv _=>by rcases fj u.1.val v.1.val with h | h;{ right;exact⟨h,by omega⟩ };{ left;exact⟨h,by omega⟩ })
  (fun k hk2 ts=>by
   have Gs:∀m:ℕ,1<=m->m<=2*n-1->nX (gs n hn) dC (mS ((gn n).image (fun pq=>nu pq.1 pq.2)) m) 4=if m%2=1 then 1 else 0:=(by intro m hm1 Qo;dsimp only[nX];split_ifs with hmo;{have pF:(mS ((gn n).image (fun pq=>nu pq.1 pq.2)) m).filter (fun v=>nR (gs n hn) dC v=4)={nu ⟨(2*n-1-m)/2,by omega⟩ ⟨(2*n-1-m)/2+m-1,by omega⟩}:=(by ext v;simp only[mS,gn,bG,bM,bY,bH,fc,cU,bX];constructor;{rintro⟨⟨⟨p,q,⟨h1,h2⟩,rfl⟩,pb⟩,hqv⟩;rw[nU hn p q h1 h2] at hqv;have:p.val+q.val=2*n-2:=(by by_contra h;rw[gA h] at hqv;omega);rw[nv hn h1 h2] at pb;congr 1<;>exact bI (by dsimp;omega)};{rintro rfl;refine⟨⟨⟨⟨(2*n-1-m)/2,by omega⟩,⟨(2*n-1-m)/2+m-1,by omega⟩,⟨by dsimp;omega,by dsimp;omega⟩,rfl⟩,by rw[nv hn (by dsimp;omega) (by dsimp;omega)];dsimp;omega⟩,by rw[nU hn _ _ (by dsimp;omega) (by dsimp;omega)];dsimp;rw[gB (by omega)]⟩});rw[pF,cC]};{rw[bm];ext v;simp only[mS,gn,bG,bM,bY,bH,fc,cU,bf,ff,fg];rintro⟨⟨p,q,⟨h1,h2⟩,rfl⟩,pb⟩ hqv;rw[nU hn p q h1 h2] at hqv;have:p.val+q.val=2*n-2:=(by by_contra h;rw[gA h] at hqv;omega);rw[nv hn h1 h2] at pb;omega})
   rw[Gs k (by omega) ts,Gs (2*n-1+2-k) (by omega) (by omega)];split_ifs<;>omega)
  (fun S S' I _ _ Ft Qp Qq _ _=>by
   have rd:(if ∃pq∈S,pq.1.val+pq.2.val=2*n-2 then 1 else 0)<=1:=(by split_ifs;exact le_rfl;exact bb 1);have sa:(if ∃pq∈S',pq.1.val+pq.2.val=2*n-2 then 1 else 0)<=1:=(by split_ifs;exact le_rfl;exact bb 1);have h1:(if ∃pq∈S,pq.1.val+pq.2.val=2*n-2 then 1 else 0)=1->1<=S.card:=(by split_ifs with h;{ intro _;exact aG (let ⟨pq,pJ,_⟩:=h;⟨pq,pJ⟩) };{ intro h0;cases h0 });have h2:(if ∃pq∈S',pq.1.val+pq.2.val=2*n-2 then 1 else 0)=1->1<=S'.card:=(by split_ifs with h;{ intro _;exact aG (let ⟨pq,pJ,_⟩:=h;⟨pq,pJ⟩) };{ intro h0;cases h0 })
   exact (by omega:∀c1 b1 b2 a1 a2 n:ℕ,2<=n->c1<=2*n-1->c1=2*a1-b1->2*n-1-c1=2*a2-b2->b1<=1->b2<=1->(b1=1->1<=a1)->(b2=1->1<=a2)->b1+b2=1)
    _ _ _ _ _ n hn Ft Qp Qq rd sa h1 h2)
def o3 {n:ℕ} (i j:Fin n):Fin n->ℤ:=fun k=>if i.val<=k.val/\k.val< j.val then 1 else 0
def o0 {n:ℕ} (i:Fin (n-1)):Fin n->ℤ:=fun k=>if k.val+1=n then 1 else if i.val<=k.val/\k.val+2< n then 1 else 0
def nx {n:ℕ} (i j:Fin (n-1)):Fin n->ℤ:=fun k=>if n<=k.val+2 then 1 else (if i.val<=k.val then 1 else 0)+(if j.val<=k.val then 1 else 0)
def nF (n:ℕ):O (Fin n->ℤ):=
 (((univ:O (Fin n)) ×ˢ univ).filter (fun ij=>ij.1.val< ij.2.val)).image
  (fun ij=>o3 ij.1 ij.2) ∪
 (univ:O (Fin (n-1))).image o0 ∪
 (((univ:O (Fin (n-1))) ×ˢ univ).filter (fun ij=>ij.1.val< ij.2.val)).image
  (fun ij=>nx ij.1 ij.2)
lemma o4 {n:ℕ} {i j:Fin n} (pG:i.val< j.val): p6 (o3 i j)=(j.val-i.val:ℕ):=by dsimp only[p6,o3];rw[cP];have hbij:(univ.filter (fun k:Fin n=>i.val<=k.val/\k.val< j.val)).card=(Ico i.val j.val).card:=(by refine bR (fun k _=>k.val) (fun k hk=>ar (by simp at hk;exact hk)) (fun _ _ _ _ h=>bI h) (fun m hm=>⟨⟨m,by simp at hm;have:=j.isLt;omega⟩,by simp at hm ⊢;exact hm,rfl⟩));rw[hbij,ej]
lemma o1 {n:ℕ} (hn:4<=n) (i:Fin (n-1)): p6 (o0 i)=(n-1-i.val:ℕ):=by
 have wf:=i.isLt;have uy:∀k:Fin n,o0 i k=(if k.val+1=n then (1:ℤ) else 0)+(if i.val<=k.val/\k.val+2< n then 1 else 0):=(by intro k;dsimp only[o0];split_ifs<;>omega);dsimp only[p6];simp_rw[uy];rw[bi,cP,cP]
 have h1:(univ.filter (fun k:Fin n=>k.val+1=n)).card=1:=by
  have:univ.filter (fun k:Fin n=>k.val+1=n)={⟨n-1,by omega⟩}:=by
   ext k;simp only[bG,bH,fc,bX,Fin.ext_iff]
   have:=k.isLt;omega
  rw[this,cC]
 have h2:(univ.filter (fun k:Fin n=>i.val<=k.val/\k.val+2< n)).card=n-2-i.val:=(by have hbij:(univ.filter (fun k:Fin n=>i.val<=k.val/\k.val+2< n)).card=(Ico i.val (n-2)).card:=(by refine bR (fun k _=>k.val) (fun k hk=>ar (by simp at hk;omega)) (fun _ _ _ _ h=>bI h) (fun m hm=>⟨⟨m,by simp at hm;omega⟩,by simp at hm ⊢;omega,rfl⟩));rw[hbij,ej]);rw[h1,h2];omega
lemma ny {n:ℕ} (hn:4<=n) {i j:Fin (n-1)} (pG:i.val< j.val): p6 (nx i j)=(2*n-2-i.val-j.val:ℕ):=by
 have rg:=j.isLt;have uy:∀k:Fin n,nx i j k=(if n<=k.val+2 then (1:ℤ) else 0)+(if k.val+2< n/\i.val<=k.val then 1 else 0)+(if k.val+2< n/\j.val<=k.val then 1 else 0):=(by intro k;dsimp only[nx];split_ifs<;>omega);dsimp only[p6];simp_rw[uy];rw[bi,bi,cP,cP,cP]
 have h1:(univ.filter (fun k:Fin n=>n<=k.val+2)).card=2:=by
  have:univ.filter (fun k:Fin n=>n<=k.val+2)={⟨n-2,by omega⟩,⟨n-1,by omega⟩}:=by
   ext k;simp only[bG,bH,fc,bx,bX,Fin.ext_iff]
   have:=k.isLt;omega
  rw[this,fC (fun h=>by have:=fh Fin.val h;dsimp at this;omega)]
 have h2:∀u:ℕ,u<=n-2->(univ.filter (fun k:Fin n=>k.val+2< n/\u<=k.val)).card=n-2-u:=(by intro u hu;have hbij:(univ.filter (fun k:Fin n=>k.val+2< n/\u<=k.val)).card=(Ico u (n-2)).card:=(by refine bR (fun k _=>k.val) (fun k hk=>ar (by simp at hk;omega)) (fun _ _ _ _ h=>bI h) (fun m hm=>⟨⟨m,by simp at hm;omega⟩,by simp at hm ⊢;omega,rfl⟩));rw[hbij,ej]);rw[h1,h2 i.val (by omega),h2 j.val (by omega)];omega
lemma o5 {n:ℕ} {pc qB pd qE:Fin n} (h1:pc.val< qB.val) (h2:pd.val< qE.val) (pF:o3 pc qB=o3 pd qE):pc=pd/\qB=qE:=by
 have vt:pd.val<=pc.val:=by
  have:=fi pF pc;dsimp only[o3] at this;split_ifs at this<;>omega
 have hi2:pc.val<=pd.val:=by
  have:=fi pF pd;dsimp only[o3] at this;split_ifs at this<;>omega
 have hj1:qB.val<=qE.val:=by
  have:=fi pF ⟨qB.val-1,by have:=qB.isLt;omega⟩;dsimp only[o3] at this;split_ifs at this<;>omega
 have hj2:qE.val<=qB.val:=by
  have:=fi pF ⟨qE.val-1,by have:=qE.isLt;omega⟩;dsimp only[o3] at this;split_ifs at this<;>omega
 exact⟨bI (by omega),bI (by omega)⟩
lemma o2 {n:ℕ} (hn:4<=n) {pc pd:Fin (n-1)} (pF:o0 pc=o0 pd):pc=pd:=by
 have vt:=pc.isLt;have hi2:=pd.isLt;apply bI;by_contra hne;rcases lt_or_gt_of_ne hne with hlt | hgt
 ·
  have:=fi pF ⟨pc.val,by omega⟩;dsimp only[o0] at this;split_ifs at this<;>omega
 ·
  have:=fi pF ⟨pd.val,by omega⟩;dsimp only[o0] at this;split_ifs at this<;>omega
lemma nz {n:ℕ} (hn:4<=n) {pc qB pd qE:Fin (n-1)} (h1:pc.val< qB.val) (h2:pd.val< qE.val) (pF:nx pc qB=nx pd qE):pc=pd/\qB=qE:=by
 have h1lt:=qB.isLt;have h2lt:=qE.isLt
 have hi:pc.val=pd.val:=by
  by_contra hne;rcases lt_or_gt_of_ne hne with hlt | hgt
  ·
   have:=fi pF ⟨pc.val,by omega⟩;dsimp only[nx] at this;split_ifs at this<;>omega
  ·
   have:=fi pF ⟨pd.val,by omega⟩;dsimp only[nx] at this;split_ifs at this<;>omega
 have hj:qB.val=qE.val:=by
  by_contra hne;rcases lt_or_gt_of_ne hne with hlt | hgt
  ·
   have:=fi pF ⟨qB.val,by omega⟩;dsimp only[nx] at this;split_ifs at this<;>omega
  ·
   have:=fi pF ⟨qE.val,by omega⟩;dsimp only[nx] at this;split_ifs at this<;>omega
 exact⟨bI hi,bI hj⟩
lemma iO {n:ℕ} (hn:4<=n) (v:Fin n->ℤ) (k:Fin n): ∑ j:Fin n,v j*(gt n hn) j k=if h1:k.val+3< n then 2*v k-(if h0:0< k.val then v ⟨k.val-1,by omega⟩ else 0)-v ⟨k.val+1,by omega⟩ else if h2:k.val+3=n then 2*v k-(if h0:0< k.val then v ⟨k.val-1,by omega⟩ else 0)-v ⟨n-2,by omega⟩-v ⟨n-1,by omega⟩ else 2*v k-v ⟨n-3,by omega⟩:=by
 have hC:∀x:Fin n,(gt n hn) x k=if x=k then 2
   else if (x.val+1=k.val/\k.val+1< n)\/(k.val+1=x.val/\x.val+1< n) then -1
   else if (x.val+3=n/\k.val+1=n)\/(k.val+3=n/\x.val+1=n) then -1
   else 0:=fun _=>rfl
 have vz:=k.isLt;by_cases h1:k.val+3< n
 ·
  rw[gC h1];let S:O (Fin n):={k}∪(if h0:0< k.val then {⟨k.val-1,by omega⟩} else ∅)∪{⟨k.val+1,by omega⟩};rw[<-cG (bO S)]
  ·
   have ww:Disjoint ({k}:O (Fin n)) (if h0:0< k.val then {⟨k.val-1,by omega⟩} else ∅):=(by split_ifs with h0;{rw[ei];intro h;have:=fh Fin.val h;dsimp at this;omega};{simp})
   have wx:Disjoint (({k}:O (Fin n))∪if h0:0< k.val then {⟨k.val-1,by omega⟩} else ∅) {⟨k.val+1,by omega⟩}:=by
    rw[dg];intro x hx hx2;rw[aU hx] at hx2;split_ifs at hx2 with h0<;>simp only[bS,bX,bf,gF] at hx2;{rcases hx2 with h | h<;>(have:=fh Fin.val h;dsimp at this;omega)}
    ·
     have:=fh Fin.val hx2;dsimp at this;omega
   dsimp only[S];rw[c9 wx,c9 ww,cL,cL,hC k,gB rfl];have ty:(gt n hn) ⟨k.val+1,by omega⟩ k=-1:=(by rw[hC,gA (fun h=>by have:=fh Fin.val h;dsimp at this;omega),gB (inr ⟨rfl,by dsimp;omega⟩)]);rw[ty];by_cases h0:0< k.val;{simp only[h0,↓reduceDIte,cL];have qo:(gt n hn) ⟨k.val-1,by omega⟩ k=-1:=(by rw[hC];simp only[Fin.ext_iff,val_mk];split_ifs<;>first | rfl | omega);rw[qo];ring};{simp only[h0,↓reduceDIte,ek];ring}
  ·
   intro j _ qx;rw[hC];have hne:j≠k:=fun h=>qx (by subst h;simp[S])
   have sM:j.val+1≠k.val:=fun h=>qx (by
    have h0:0< k.val:=by omega
    have hj:j=⟨k.val-1,by omega⟩:=bI (by dsimp;omega);simp[S,h0,hj])
   have rM:k.val+1≠j.val:=fun h=>qx (by
    have hj:j=⟨k.val+1,by omega⟩:=bI (by dsimp;omega);simp[S,hj])
   rw[gA hne,gA (by omega),gA (by omega)];ring
 ·
  by_cases h2:k.val+3=n
  ·
   rw[gD h1,gC h2];let S:O (Fin n):={k}∪(if h0:0< k.val then {⟨k.val-1,by omega⟩} else ∅) ∪ {⟨n-2,by omega⟩}∪{⟨n-1,by omega⟩};rw[<-cG (bO S)]
   ·
    have ww:Disjoint ({k}:O (Fin n)) (if h0:0< k.val then {⟨k.val-1,by omega⟩} else ∅):=(by split_ifs with h0;{rw[ei];intro h;have:=fh Fin.val h;dsimp at this;omega};{simp})
    have wx:Disjoint (({k}:O (Fin n))∪if h0:0< k.val then {⟨k.val-1,by omega⟩} else ∅) {⟨n-2,by omega⟩}:=by
     rw[dg];intro x hx hx2;rw[aU hx] at hx2;split_ifs at hx2 with h0<;>simp only[bS,bX,bf,gF] at hx2;{rcases hx2 with h | h<;>(have:=fh Fin.val h;dsimp at this;omega)}
     ·
      have:=fh Fin.val hx2;dsimp at this;omega
    have Qr:Disjoint ((({k}:O (Fin n))∪(if h0:0< k.val then {⟨k.val-1,by omega⟩} else ∅))∪{⟨n-2,by omega⟩}) {⟨n-1,by omega⟩}:=(by rw[dg];intro x hx hx2;rw[aU hx] at hx2;split_ifs at hx2 with h0<;>simp only[bS,bX,bf,gF] at hx2;{rcases hx2 with (h | h) | h<;>(have:=fh Fin.val h;dsimp at this;omega)};{rcases hx2 with h | h<;>(have:=fh Fin.val h;dsimp at this;omega)});dsimp only[S];rw[c9 Qr,c9 wx,c9 ww,cL,cL,cL,hC k,gB rfl];have qa:(gt n hn) ⟨n-2,by omega⟩ k=-1:=(by rw[hC,gA (fun h=>by have:=fh Fin.val h;dsimp at this;omega),gB (inr ⟨by dsimp;omega,by dsimp;omega⟩)]);have sW:(gt n hn) ⟨n-1,by omega⟩ k=-1:=(by rw[hC,gA (fun h=>by have:=fh Fin.val h;dsimp at this;omega),gA (by dsimp;omega),gB (inr ⟨by omega,by dsimp;omega⟩)]);rw[qa,sW];by_cases h0:0< k.val;{simp only[h0,↓reduceDIte,cL];have qo:(gt n hn) ⟨k.val-1,by omega⟩ k=-1:=(by rw[hC];simp only[Fin.ext_iff,val_mk];split_ifs<;>first | rfl | omega);rw[qo];ring};{simp only[h0,↓reduceDIte,ek];ring}
   ·
    intro j _ qx;rw[hC];have hne:j≠k:=fun h=>qx (by subst h;simp[S])
    have sM:j.val+1≠k.val:=fun h=>qx (by
     have h0:0< k.val:=by omega
     have hj:j=⟨k.val-1,by omega⟩:=bI (by dsimp;omega);simp[S,h0,hj])
    have rM:j.val≠n-2:=fun h=>qx (by have hj:j=⟨n-2,by omega⟩:=bI (by dsimp;omega);simp[S,hj]);have ti:j.val≠n-1:=fun h=>qx (by have hj:j=⟨n-1,by omega⟩:=bI (by dsimp;omega);simp[S,hj]);rw[gA hne,gA (by omega),gA (by omega)];ring
  ·
   rw[gD h1,gD h2];have Qs:k.val=n-2\/k.val=n-1:=(by omega);let S:O (Fin n):={k,⟨n-3,by omega⟩};rw[<-cG (bO S)]
   ·
    have hne:k≠⟨n-3,by omega⟩:=fun h=>(by have:=fh Fin.val h;dsimp at this;omega);rw[dx hne,hC k,gB rfl,hC];rw[gA (Ne.symm hne)];rcases Qs with hk2 | hk1;{rw[gB (inl ⟨by dsimp;omega,by omega⟩)];ring};{rw[gA (by dsimp;omega),gB (inl ⟨by dsimp;omega,by omega⟩)];ring}
   {intro j _ qx;rw[hC];have hne:j≠k:=fun h=>qx (by subst h;simp[S]);have ti:j.val≠n-3:=fun h=>qx (by have hj:j=⟨n-3,by omega⟩:=bI (by dsimp;omega);simp[S,hj]);have rg:=j.isLt;rw[gA hne,gA (by omega),gA (by omega)];ring}
lemma nL {n:ℕ} (hn:4<=n) (v:Fin n->ℤ):v∈nF n ↔ (∃i j:Fin (n-1),i.val< j.val/\v=o3 ⟨i.val,by have:=i.isLt;omega⟩ ⟨j.val,by have:=j.isLt;omega⟩)\/(∃i:Fin (n-1),v=o3 ⟨i.val,by have:=i.isLt;omega⟩ ⟨n-1,by omega⟩)\/(∃i:Fin (n-1),v=o0 i)\/(∃i j:Fin (n-1),i.val< j.val/\v=nx i j):=by simp only[nF,bS,bM,bG,bY,bH,fc,cU];constructor;{rintro ((⟨i,j,pG,rfl⟩ |⟨i,rfl⟩) |⟨i,j,pG,rfl⟩);{by_cases hjn:j.val=n-1;{right;left;exact⟨⟨i.val,by omega⟩,by congr 1;exact bI hjn⟩};{left;have rg:=j.isLt;exact⟨⟨i.val,by omega⟩,⟨j.val,by omega⟩,pG,rfl⟩}};{right;right;left;exact⟨i,rfl⟩};{right;right;right;exact⟨i,j,pG,rfl⟩}};{rintro (⟨i,j,pG,rfl⟩ |⟨i,rfl⟩ |⟨i,rfl⟩ |⟨i,j,pG,rfl⟩);{left;left;exact⟨⟨i.val,by have:=i.isLt;omega⟩,⟨j.val,by have:=j.isLt;omega⟩,pG,rfl⟩};{left;left;exact⟨⟨i.val,by have:=i.isLt;omega⟩,⟨n-1,by omega⟩,by dsimp;have:=i.isLt;omega,rfl⟩};{left;right;exact⟨i,rfl⟩};{right;exact⟨i,j,pG,rfl⟩}}
lemma nG {n:ℕ} (hn:4<=n) (i j:Fin (n-1)) (pG:i.val< j.val): o3 (n:=n) ⟨i.val,by have:=i.isLt;omega⟩ ⟨j.val,by have:=j.isLt;omega⟩ ⟨n-2,by omega⟩=0/\o3 (n:=n) ⟨i.val,by have:=i.isLt;omega⟩ ⟨j.val,by have:=j.isLt;omega⟩ ⟨n-1,by omega⟩=0:=by
 have:=i.isLt;have:=j.isLt;constructor<;>(dsimp[o3];split_ifs<;>omega)
lemma nI {n:ℕ} (hn:4<=n) (i:Fin (n-1)): o3 (n:=n) ⟨i.val,by have:=i.isLt;omega⟩ ⟨n-1,by omega⟩ ⟨n-2,by omega⟩=1/\o3 (n:=n) ⟨i.val,by have:=i.isLt;omega⟩ ⟨n-1,by omega⟩ ⟨n-1,by omega⟩=0:=by
 have:=i.isLt;constructor<;>(dsimp[o3];split_ifs<;>omega)
lemma nH {n:ℕ} (hn:4<=n) (i:Fin (n-1)): o0 (n:=n) i ⟨n-2,by omega⟩=0/\o0 (n:=n) i ⟨n-1,by omega⟩=1:=by constructor<;>(dsimp[o0];split_ifs<;>omega)
lemma nJ {n:ℕ} (hn:4<=n) (i j:Fin (n-1)): nx (n:=n) i j ⟨n-2,by omega⟩=1/\nx (n:=n) i j ⟨n-1,by omega⟩=1:=by constructor<;>(dsimp[nx];split_ifs<;>omega)
lemma ga {n:ℕ} (hn:4<=n) {A:O (Fin n->ℤ)} (hA:m6 (nF n) A) {pc pd:Fin (n-1)} (h1:o3 (n:=n) ⟨pc.val,by have:=pc.isLt;omega⟩ ⟨n-1,by omega⟩∈A) (h2:o3 (n:=n) ⟨pd.val,by have:=pd.isLt;omega⟩ ⟨n-1,by omega⟩∈A):pc=pd:=by
 by_contra hne;rcases lt_or_gt_of_ne (c6 hne) with hlt | hgt;{exact hA.2 _ h2 _ h1 (fun h=>by rcases o5 (by dsimp;have:=pd.isLt;omega) (by dsimp;have:=pc.isLt;omega) h with⟨e,_⟩;exact hne (bI (by simpa using (fh Fin.val e).symm))) (fun t=>by dsimp[o3];split_ifs<;>omega)};{exact hA.2 _ h1 _ h2 (fun h=>by rcases o5 (by dsimp;have:=pc.isLt;omega) (by dsimp;have:=pd.isLt;omega) h with⟨e,_⟩;exact hne (bI (by simpa using fh Fin.val e))) (fun t=>by dsimp[o3];split_ifs<;>omega)}
lemma gZ {n:ℕ} (hn:4<=n) {A:O (Fin n->ℤ)} (hA:m6 (nF n) A) {pc pd:Fin (n-1)} (h1:o0 (n:=n) pc∈A) (h2:o0 (n:=n) pd∈A):pc=pd:=by
 by_contra hne;rcases lt_or_gt_of_ne (c6 hne) with hlt | hgt;{exact hA.2 _ h2 _ h1 (fun h=>hne (o2 hn h).symm) (fun t=>by dsimp[o0];split_ifs<;>omega)};{exact hA.2 _ h1 _ h2 (fun h=>hne (o2 hn h)) (fun t=>by dsimp[o0];split_ifs<;>omega)}
lemma gU {n k:ℕ} (hn:4<=n): (((nF n).powerset.filter (fun A=>gp (m6 (nF n) A/\A.card=k))).filter (fun A=>¬(∃i:Fin (n-1),o3 ⟨i.val,by have:=i.isLt;omega⟩ ⟨n-1,by omega⟩∈A)/\¬(∃i:Fin (n-1),o0 i∈A))).card=(n-2).choose k*(n-1).choose k:=by
 classical
 let AK:=(nF n).powerset.filter (fun A=>gp (m6 (nF n) A/\A.card=k));let rV (A:O (Fin n->ℤ)):Prop:=∃i:Fin (n-1),o3 ⟨i.val,by have:=i.isLt;omega⟩ ⟨n-1,by omega⟩∈A;let rh (A:O (Fin n->ℤ)):Prop:=∃i:Fin (n-1),o0 i∈A;let C0:=AK.filter (fun A=>¬rV A/\¬rh A);change C0.card=(n-2).choose k*(n-1).choose k;have pQ:=nL hn;have s8:=nG hn;have uA:=nI hn;have st:=nH hn;have s9:=nJ hn;have Gu:=ou (m:=n-1) (k:=k) (by omega);have hm1:n-1-1=n-2:=(by omega);rw[hm1] at Gu;rw[<-Gu];let m:=n-1;have Qt:1<=m:=(by omega);have h2m:2*m-1=2*n-3:=(by omega);have ab8:2*m-2=2*n-4:=(by omega);rcases gm Qt with⟨pe,qN,vD,B6⟩;let rL:O (Fin (2*m-1) × Fin (2*m-1)):= (gn m).filter (fun pq=>pq.1.val+pq.2.val< 2*m-2)
 let rW (pq:Fin (2*m-1) × Fin (2*m-1)):Fin n->ℤ:= if h1:pq.1.val< n/\pq.2.val< n-2 then
   o3 ⟨pq.1.val,h1.1⟩ ⟨pq.2.val+1,by omega⟩
  else if h2:pq.1.val< n-1/\2*n-4-pq.2.val< n-1 then
   nx ⟨pq.1.val,h2.1⟩ ⟨2*n-4-pq.2.val,h2.2⟩
  else 0
 have w5:∀(pq:Fin (2*m-1) × Fin (2*m-1)) (pJ:pq∈rL) (hq:pq.2.val< n-2),rW pq=o3 (n:=n) ⟨pq.1.val,by
    have h1:=(a0 (a0 pJ).1).2;omega⟩ ⟨pq.2.val+1,by omega⟩:=by
  intro pq pJ hq;have h1:=(a0 (a0 pJ).1).2;dsimp only[rW];rw[gC ⟨by omega,hq⟩]
 have w6:∀(pq:Fin (2*m-1) × Fin (2*m-1)) (pJ:pq∈rL) (hq:¬pq.2.val< n-2),rW pq=nx (n:=n) ⟨pq.1.val,by
    have h1:=(a0 (a0 pJ).1).2
    have h2:=(a0 pJ).2;dsimp only[m] at h1 h2;omega⟩
    ⟨2*n-4-pq.2.val,by omega⟩:=by
  intro pq pJ hq;have h1:=(a0 (a0 pJ).1).2;have h2:=(a0 pJ).2;dsimp only[m] at h1 h2;dsimp only[rW];rw[gD (by omega),gC ⟨by omega,by omega⟩]
 have Be:∀pq∈rL,rW pq∈nF n/\rW pq ⟨n-2,by omega⟩=rW pq ⟨n-1,by omega⟩:=(by intro pq pJ;have h1:=(a0 (a0 pJ).1).2;have h2:=(a0 pJ).2;dsimp only[m] at h1 h2;by_cases hq:pq.2.val< n-2;{rw[w5 pq pJ hq];refine⟨(pQ _).mpr (inl ⟨⟨pq.1.val,by omega⟩,⟨pq.2.val+1,by omega⟩,by dsimp;omega,rfl⟩),?_⟩;have hc:=s8 ⟨pq.1.val,by omega⟩ ⟨pq.2.val+1,by omega⟩ (by dsimp;omega);dsimp at hc;omega};{rw[w6 pq pJ hq];refine⟨(pQ _).mpr (inr (inr (inr ⟨⟨pq.1.val,by omega⟩,⟨2*n-4-pq.2.val,by omega⟩,by dsimp;omega,rfl⟩))),?_⟩;have hc:=s9 ⟨pq.1.val,by omega⟩ ⟨2*n-4-pq.2.val,by omega⟩;omega})
 have w7:∀u∈rL,∀v∈rL,(∀t:Fin n,rW u t<=rW v t)↔v.1.val<=u.1.val/\u.2.val<=v.2.val:=by
  intro u hu v hv;have qe:=(a0 (a0 hu).1).2;have rA:=(a0 hu).2;have pw:=(a0 (a0 hv).1).2;have qZ:=(a0 hv).2;dsimp only[m] at qe rA pw qZ;by_cases hqu:u.2.val< n-2<;>by_cases hqv:v.2.val< n-2;{rw[w5 u hu hqu,w5 v hv hqv];constructor;{intro h;have hi:v.1.val<=u.1.val:=(by have:=h ⟨u.1.val,by omega⟩;dsimp[o3] at this;split_ifs at this<;>omega);have hj:u.2.val<=v.2.val:=(by have:=h ⟨u.2.val,by omega⟩;dsimp[o3] at this;split_ifs at this<;>omega);exact⟨hi,hj⟩};{rintro⟨h1,h2⟩ t;dsimp[o3];split_ifs<;>omega}};{rw[w5 u hu hqu,w6 v hv hqv];constructor;{intro h;have hi:=h ⟨u.1.val,by omega⟩;dsimp[o3,nx] at hi;split_ifs at hi<;>omega};{rintro⟨h1,h2⟩ t;dsimp[o3,nx];split_ifs<;>omega}};{rw[w6 u hu hqu,w5 v hv hqv];constructor;{intro h;have hn1:=h ⟨n-1,by omega⟩;dsimp[nx,o3] at hn1;split_ifs at hn1<;>omega};{rintro⟨h1,h2⟩;omega}}
  ·
   rw[w6 u hu hqu,w6 v hv hqv];constructor
   ·
    intro h
    have hi:v.1.val<=u.1.val:=by
     have:=h ⟨u.1.val,by omega⟩;dsimp[nx] at this;split_ifs at this<;>omega
    have hj:2*n-4-v.2.val<=2*n-4-u.2.val:=by
     have:=h ⟨2*n-4-u.2.val,by omega⟩;dsimp[nx] at this;split_ifs at this<;>omega
    exact⟨hi,by omega⟩
   {rintro⟨h1,h2⟩ t;dsimp[nx];split_ifs<;>omega}
 have w8:Set.InjOn rW (rL:Set _):=fun u hu v hv pF=>(by have h1:=(w7 u hu v hv).mp (fun t=>fl (fi pF t));have h2:=(w7 v hv u hu).mp (fun t=>fl (fi pF.symm t));exact ba (bI (by omega)) (bI (by omega)));have Gv:∀v∈nF n,(∀i:Fin (n-1),v≠o3 ⟨i.val,by have:=i.isLt;omega⟩ ⟨n-1,by omega⟩)→ (∀i:Fin (n-1),v≠o0 i)→ ∃pq∈rL,rW pq=v:=(by intro v hv h10 h01;rcases (pQ v).mp hv with⟨i,j,pG,rfl⟩ |⟨i,rfl⟩ |⟨i,rfl⟩ |⟨i,j,pG,rfl⟩;{have rg:=j.isLt;let pq:Fin (2*m-1) × Fin (2*m-1):=(⟨i.val,by omega⟩,⟨j.val-1,by omega⟩);have pJ:pq∈rL:=(by simp only[pq,rL,gn,bG,bY,bH,fc];dsimp only[m];omega);refine⟨pq,pJ,?_⟩;rw[w5 pq pJ (by dsimp[pq];omega)];congr 1<;>exact bI (by dsimp[pq];omega)};{exact ft rfl (h10 i)};{exact ft rfl (h01 i)};{have rg:=j.isLt;let pq:Fin (2*m-1) × Fin (2*m-1):=(⟨i.val,by omega⟩,⟨2*n-4-j.val,by omega⟩);have pJ:pq∈rL:=(by simp only[pq,rL,gn,bG,bY,bH,fc];dsimp only[m];omega);refine⟨pq,pJ,?_⟩;rw[w6 pq pJ (by dsimp[pq];omega)];congr 1<;>exact bI (by dsimp[pq];omega)});let qi (A:O (Fin n->ℤ)):O (Fin (2*m-1) × Fin (2*m-1)):= rL.filter (fun pq=>rW pq∈A);refine bR (fun A _=>pe (qi A)) ?_ ?_ ?_
 ·
  intro A hA;simp only[C0,AK,bG,bP,fZ] at hA;rcases hA with⟨⟨pf,⟨_,qh⟩,r8⟩,Bf,xR⟩;have vE:qi A⊆rL:=bU _ _;have Qu:qi A⊆gn m:=vE.trans (bU _ _);have yy:m7 (qi A):=fun u hu v hv hne ⟨h1,h2⟩=> qh _ (a0 hu).2 _ (a0 hv).2 (fun h=>hne (w8 (vE hu) (vE hv) h)) ((w7 u (vE hu) v (vE hv)).mpr ⟨h1,h2⟩);have B0:(qi A).image rW=A:=(by ext v;simp only[qi,bM,bG];constructor;{rintro⟨pq,⟨_,pM⟩,rfl⟩;exact pM};{intro hv;rcases Gv v (pf hv) (fun i pF=>Bf ⟨i,pF▸hv⟩) (fun i pF=>xR ⟨i,pF▸hv⟩) with⟨pq,pJ,rfl⟩;exact⟨pq,⟨pJ,hv⟩,rfl⟩})
  have xJ:(qi A).card=k:=by calc (qi A).card=((qi A).image rW).card:=(bZ (w8.mono vE)).symm
   _=A.card:=by rw[B0]
   _=k:=r8
  rcases vD (qi A) Qu yy with⟨xD,_,rC,_,_⟩;have z0:¬∃pq∈qi A,pq.1.val+pq.2.val=2*m-2:=(by rintro⟨pq,pJ,hs⟩;have:=(a0 (vE pJ)).2;omega);rw[gA z0,xJ,eB] at rC;rwa[<-rC]
 {intro px h1 q8 h2 pF;simp only[C0,AK,bG,bP,fZ] at h1 h2;have xS:qi px⊆rL:=bU _ _;have xT:qi q8⊆rL:=bU _ _;have Qv:=xS.trans (bU _ _);have Qw:=xT.trans (bU _ _);have Qx:m7 (qi px):=fun u hu v hv hne ⟨ha,hb⟩=> h1.1.2.1.2 _ (a0 hu).2 _ (a0 hv).2 (fun h=>hne (w8 (xS hu) (xS hv) h)) ((w7 u (xS hu) v (xS hv)).mpr ⟨ha,hb⟩);have Qy:m7 (qi q8):=fun u hu v hv hne ⟨ha,hb⟩=> h2.1.2.1.2 _ (a0 hu).2 _ (a0 hv).2 (fun h=>hne (w8 (xT hu) (xT hv) h)) ((w7 u (xT hu) v (xT hv)).mpr ⟨ha,hb⟩);have Qz:qi px=qi q8:=(by rw[<-(vD (qi px) Qv Qx).2.1,<-(vD (qi q8) Qw Qy).2.1,pF]);ext v;by_cases hv:v∈nF n/\(∀i:Fin (n-1),v≠o3 ⟨i.val,by have:=i.isLt;omega⟩ ⟨n-1,by omega⟩)/\(∀i:Fin (n-1),v≠o0 i);{rcases Gv v hv.1 hv.2.1 hv.2.2 with⟨pq,pJ,rfl⟩;have h:=ac Qz pq;simp only[qi,bG,pJ,fc] at h;exact h};{constructor;{intro pw;exfalso;apply hv;exact⟨h1.1.1 pw,fun i sQ=>h1.2.1 ⟨i,sQ▸pw⟩,fun i sQ=>h1.2.2 ⟨i,sQ▸pw⟩⟩};{intro qZ;exfalso;apply hv;exact⟨h2.1.1 qZ,fun i sQ=>h2.2.1 ⟨i,sQ▸qZ⟩,fun i sQ=>h2.2.2 ⟨i,sQ▸qZ⟩⟩}}}
 ·
  intro I hI;rcases B6 (2*k) I hI with⟨Bg,yv,Gw⟩;rcases vD (qN I) Bg yv with⟨_,_,rC,_,Gx⟩;rw[Gw] at rC Gx;have Gy:I.card=2*k:=(bT.mp (a0 hI).1).2;have z0:¬∃pq∈qN I,pq.1.val+pq.2.val=2*m-2:=(by rw[<-Gx,Gy];simp[Nat.mul_mod_right])
  have uB:qN I⊆rL:=fun pq pJ=> a3 ⟨Bg pJ,by
    have:=(a0 (Bg pJ)).2.2
    have hne:pq.1.val+pq.2.val≠2*m-2:=fun h=>z0 ⟨pq,pJ,h⟩
    omega⟩
  have xJ:(qN I).card=k:=(by rw[gA z0,eB,Gy] at rC;omega);let A:=(qN I).image rW;have R0:qi A=qN I:=(by ext pq;simp only[qi,A,bG,bM];exact⟨fun⟨pJ,u,hu,pF⟩=>w8 (uB hu) pJ pF▸hu,fun pJ=>⟨uB pJ,pq,pJ,rfl⟩⟩);refine⟨A,?_,by rw[R0,Gw]⟩;simp only[C0,AK,bG,bP,fZ];have pf:A⊆nF n:=fun v hv=>(by rcases a4 hv with⟨pq,pJ,rfl⟩;exact (Be pq (uB pJ)).1)
  refine⟨⟨pf,⟨pf,fun x hx y hy hne pH=>by
   rcases a4 hx with⟨u,hu,rfl⟩;rcases a4 hy with⟨v,hv,rfl⟩
   exact yv u hu v hv (fun h=>hne (by subst h;rfl)) ((w7 u (uB hu) v (uB hv)).mp pH)⟩,
   by rw[bZ (w8.mono uB),xJ]⟩,?_,?_⟩
  {rintro⟨i,hi⟩;rcases a4 hi with⟨pq,pJ,pF⟩;have h1:=(Be pq (uB pJ)).2;rw[pF] at h1;have h2:=uA i;omega};{rintro⟨i,hi⟩;rcases a4 hi with⟨pq,pJ,pF⟩;have h1:=(Be pq (uB pJ)).2;rw[pF] at h1;have h2:=st i;omega}
lemma gW {n a b s:ℕ} (hn:4<=n) (ha:a<=n-2) (hb:b<=n-2) (hab:a<=b): ((nF n).powerset.filter (fun B=>gp (m6 (nF n) B/\B.card=s/\∀v∈B,(∃i j:Fin (n-1),i.val< a/\i.val< j.val/\v=o3 ⟨i.val,by have:=i.isLt;omega⟩ ⟨j.val,by have:=j.isLt;omega⟩)\/(∃i j:Fin (n-1),b< i.val/\i.val< j.val/\v=nx i j)))).card=∑ r∈range (s+1),(ig a (n-2) (s-r) (s-r)).card*(n-2-b).choose (2*r):=by
 classical
 have pQ:=nL hn;have s8:=nG hn;have s9:=nJ hn;let w9:=(nF n).powerset.filter (fun B=>gp (m6 (nF n) B/\B.card=s/\∀v∈B,(∃i j:Fin (n-1),i.val< a/\i.val< j.val/\v=o3 ⟨i.val,by have:=i.isLt;omega⟩ ⟨j.val,by have:=j.isLt;omega⟩)\/(∃i j:Fin (n-1),b< i.val/\i.val< j.val/\v=nx i j)));let rt (v:Fin n->ℤ):Bool:=decide (v ⟨n-1,by omega⟩=1);have R1:w9.card=∑ r∈range (s+1),(w9.filter (fun B=>(B.filter (fun v=>rt v)).card=r)).card:=(by rw[<-cw];{congr 1;ext B;simp only[cX,cT,bG];constructor;{intro hB;have uC:B.card=s:=(by simp only[w9,bG,fZ] at hB;exact hB.2.2.1);have pH:(B.filter (fun v=>rt v)).card<=s:=uC▸f5 _ _;exact⟨(B.filter (fun v=>rt v)).card,by omega,hB,rfl⟩};{rintro⟨_,_,hB,_⟩;exact hB}};{intro ab9 _ ac0 _ hne;change Disjoint _ _;rw[bd];intro B h1 h2;exact hne ((a0 h1).2.symm.trans (a0 h2).2)});rw[R1];apply bJ rfl;intro r hr;have ac1:r<=s:=ap (a8 hr);rw[<-m4 ha,<-og (n-2-b) r,<-db];let f0 (pq:Fin a × Fin (n-2)):Fin n->ℤ:= o3 ⟨pq.1.val,by have:=pq.1.isLt;omega⟩ ⟨pq.2.val+1,by have:=pq.2.isLt;omega⟩;let f1 (ij:Fin (n-2-b) × Fin (n-2-b)):Fin n->ℤ:= nx ⟨b+1+ij.1.val,by have:=ij.1.isLt;omega⟩ ⟨b+1+ij.2.val,by have:=ij.2.isLt;omega⟩;have z1:Set.InjOn f0 (m3 a (n-2):Set _):=fun u hu v hv pF=>(by have qS:=(a0 hu).2;have r7:=(a0 hv).2;rcases o5 (by dsimp;omega) (by dsimp;omega) pF with⟨e1,e2⟩;exact ba (bI (by simpa using fh Fin.val e1)) (bI (by have:=fh Fin.val e2;dsimp at this;omega)));have xU:Set.InjOn f1 (oe (n-2-b):Set _):=fun u hu v hv pF=>(by have qS:=(a0 hu).2;have r7:=(a0 hv).2;rcases nz hn (by dsimp;omega) (by dsimp;omega) pF with⟨e1,e2⟩;exact ba (bI (by have:=fh Fin.val e1;dsimp at this;omega)) (bI (by have:=fh Fin.val e2;dsimp at this;omega)));have Gz:∀u∈m3 a (n-2),∀v∈m3 a (n-2),(∀t,f0 u t<=f0 v t)↔v.1.val<=u.1.val/\u.2.val<=v.2.val:=fun u hu v hv=>(by have qS:=(a0 hu).2;have r7:=(a0 hv).2;constructor;{intro h;have hi:v.1.val<=u.1.val:=(by have:=h ⟨u.1.val,by have:=u.1.isLt;omega⟩;dsimp[f0,o3] at this;split_ifs at this<;>omega);have hj:u.2.val<=v.2.val:=(by have:=h ⟨u.2.val,by have:=u.2.isLt;omega⟩;dsimp[f0,o3] at this;split_ifs at this<;>omega);exact⟨hi,hj⟩};{rintro⟨h1,h2⟩ t;dsimp[f0,o3];split_ifs<;>omega});have H0:∀u∈oe (n-2-b),∀v∈oe (n-2-b),(∀t,f1 u t<=f1 v t)↔v.1.val<=u.1.val/\v.2.val<=u.2.val:=fun u hu v hv=>(by have qS:=(a0 hu).2;have r7:=(a0 hv).2;have rA:=u.2.isLt;have qZ:=v.2.isLt;constructor;{intro h;have hi:=h ⟨b+1+u.1.val,by omega⟩;dsimp[f1,nx] at hi;have hj:=h ⟨b+1+u.2.val,by omega⟩;dsimp[f1,nx] at hj;split_ifs at hi hj<;>omega};{rintro⟨h1,h2⟩ t;dsimp[f1,nx];split_ifs<;>omega});refine bR (fun B _=>((m3 a (n-2)).filter (fun pq=>f0 pq∈B),(oe (n-2-b)).filter (fun ij=>f1 ij∈B))) ?_ ?_ ?_
 ·
  intro B hB;simp only[bG,w9,bP,fZ] at hB;rcases hB with⟨⟨qq,⟨_,sx⟩,uC,ri⟩,R2⟩
  have R3:((m3 a (n-2)).filter (fun pq=>f0 pq∈B)).image f0=B.filter (fun v=>¬rt v):=(by ext v;simp only[bM,bG];constructor;{rintro⟨pq,⟨pJ,pM⟩,rfl⟩;refine⟨pM,?_⟩;have w3:=(a0 pJ).2;have hc:=s8 ⟨pq.1.val,by have:=pq.1.isLt;omega⟩ ⟨pq.2.val+1,by have:=pq.2.isLt;omega⟩ (by dsimp;omega);dsimp at hc;simp[rt,f0];omega};{rintro⟨hv,R4⟩;rcases ri v hv with⟨i,j,uD,pG,rfl⟩ |⟨i,j,wA,pG,rfl⟩;{have rg:=j.isLt;refine⟨(⟨i.val,uD⟩,⟨j.val-1,by omega⟩),⟨a3 ⟨aQ ⟨bH _,bH _⟩,by dsimp;omega⟩,?_⟩,?_⟩;{convert hv using 2<;>exact bI (by dsimp;omega)};{dsimp only[f0];congr 1<;>exact bI (by dsimp;omega)}};{have hc:=s9 i j;simp[rt,hc.2] at R4}})
  have R5:((oe (n-2-b)).filter (fun ij=>f1 ij∈B)).image f1=B.filter (fun v=>rt v):=(by ext v;simp only[bM,bG];constructor;{rintro⟨ij,⟨_,pM⟩,rfl⟩;refine⟨pM,?_⟩;simp[rt,f1,(s9 _ _).2]};{rintro⟨hv,Bh⟩;rcases ri v hv with⟨i,j,uD,pG,rfl⟩ |⟨i,j,wA,pG,rfl⟩;{have hc:=s8 i j pG;simp[rt] at Bh;omega};{have rg:=j.isLt;refine⟨(⟨i.val-(b+1),by omega⟩,⟨j.val-(b+1),by omega⟩),⟨a3 ⟨aQ ⟨bH _,bH _⟩,by dsimp;omega⟩,?_⟩,?_⟩;{convert hv using 2<;>exact bI (by dsimp;omega)};{dsimp only[f1];congr 1<;>exact bI (by dsimp;omega)}}})
  have ac2:=i1 B (fun v=>rt v=true);have R6:((m3 a (n-2)).filter (fun pq=>f0 pq∈B)).card=s-r:=(by rw[<-bZ (z1.mono (bU _ _)),R3];simp only[Bool.not_eq_true] at *;omega);have vv:((oe (n-2-b)).filter (fun ij=>f1 ij∈B)).card=r:=(by rw[<-bZ (xU.mono (bU _ _)),R5];exact R2);simp only[bY,bG,bT,fZ];refine⟨⟨⟨bU _ _,R6⟩,fun u hu v hv hne ⟨h1,h2⟩=> sx _ (a0 hu).2 _ (a0 hv).2 (fun h=>hne (z1 (a0 hu).1 (a0 hv).1 h)) ((Gz u (a0 hu).1 v (a0 hv).1).mpr ⟨h1,h2⟩)⟩,⟨⟨bU _ _,vv⟩,fun u hu v hv hne ⟨h1,h2⟩=> sx _ (a0 hu).2 _ (a0 hv).2 (fun h=>hne (xU (a0 hu).1 (a0 hv).1 h)) ((H0 u (a0 hu).1 v (a0 hv).1).mpr ⟨h1,h2⟩)⟩⟩
 ·
  intro uE h1 uF h2 pF;simp only[bG,w9,fZ] at h1 h2;have H1:(m3 a (n-2)).filter (fun pq=>f0 pq∈uE)=(m3 a (n-2)).filter (fun pq=>f0 pq∈uF):=fh fst pF;have h1eq:(oe (n-2-b)).filter (fun ij=>f1 ij∈uE)=(oe (n-2-b)).filter (fun ij=>f1 ij∈uF):=fh snd pF;ext v
  have xV:∀(X Y:O (Fin n->ℤ)),(∀w∈X,(∃i j:Fin (n-1),i.val< a/\i.val< j.val/\w=o3 ⟨i.val,by have:=i.isLt;omega⟩ ⟨j.val,by have:=j.isLt;omega⟩)\/(∃i j:Fin (n-1),b< i.val/\i.val< j.val/\w=nx i j))->((m3 a (n-2)).filter (fun pq=>f0 pq∈X)=(m3 a (n-2)).filter (fun pq=>f0 pq∈Y))->((oe (n-2-b)).filter (fun ij=>f1 ij∈X)=(oe (n-2-b)).filter (fun ij=>f1 ij∈Y))->v∈X->v∈Y:=(by intro X Y R7 h0 h1 Bi;rcases R7 v Bi with⟨i,j,uD,pG,rfl⟩ |⟨i,j,wA,pG,rfl⟩;{have rg:=j.isLt;let pq:Fin a × Fin (n-2):=(⟨i.val,uD⟩,⟨j.val-1,by omega⟩);have pJ:pq∈m3 a (n-2):=a3 ⟨aQ ⟨bH _,bH _⟩,by dsimp[pq];omega⟩;have R8:f0 pq=o3 ⟨i.val,by omega⟩ ⟨j.val,by omega⟩:=(by dsimp[f0,pq];congr 1<;>exact bI (by dsimp;omega));have pM:=ac h0 pq;simp only[bG,pJ,fc,R8] at pM;exact pM.mp Bi};{have rg:=j.isLt;let ij:Fin (n-2-b) × Fin (n-2-b):=(⟨i.val-(b+1),by omega⟩,⟨j.val-(b+1),by omega⟩);have R9:ij∈oe (n-2-b):=a3 ⟨aQ ⟨bH _,bH _⟩,by dsimp[ij];omega⟩;have Ra:f1 ij=nx i j:=(by dsimp[f1,ij];congr 1<;>exact bI (by dsimp;omega));have pM:=ac h1 ij;simp only[bG,R9,fc,Ra] at pM;exact pM.mp Bi})
  exact⟨xV uE uF h1.1.2.2.2 H1 h1eq,xV uF uE h2.1.2.2.2 H1.symm h1eq.symm⟩
 ·
  intro⟨S0,S1⟩ hS;simp only[bY,bG,bT,fZ] at hS;rcases hS with⟨⟨⟨sy,Rb⟩,Rc⟩,⟨⟨uG,H2⟩,Rd⟩⟩;let B:=S0.image f0∪S1.image f1
  have qU:Disjoint (S0.image f0) (S1.image f1):=by
   rw[bd];intro v qQ pw;rcases a4 qQ with⟨u,hu,rfl⟩;rcases a4 pw with⟨w,hw,pF⟩
   have:=u.2.isLt;have h0:=fi pF ⟨n-1,by omega⟩;dsimp[f0,f1,o3,nx] at h0;split_ifs at h0<;>omega
  have qq:B⊆nF n:=(by intro v hv;rcases aC hv with hv | hv;{rcases a4 hv with⟨u,hu,rfl⟩;exact (pQ _).mpr (inl ⟨⟨u.1.val,by have:=u.1.isLt;omega⟩,⟨u.2.val+1,by have:=u.2.isLt;omega⟩,by dsimp;have:=(a0 (sy hu)).2;omega,rfl⟩)};{rcases a4 hv with⟨w,hw,rfl⟩;exact (pQ _).mpr (inr (inr (inr ⟨⟨b+1+w.1.val,by have:=w.1.isLt;omega⟩,⟨b+1+w.2.val,by have:=w.2.isLt;omega⟩,by dsimp;have:=(a0 (uG hw)).2;omega,rfl⟩)))});refine⟨B,?_,?_⟩
  ·
   simp only[bG,w9,bP,fZ];refine⟨⟨qq,⟨qq,fun x hx y hy hne pH=>?_⟩,?_,?_⟩,?_⟩
   ·
    rcases aC hx with hx | hx<;>rcases aC hy with hy | hy;{rcases a4 hx with⟨u,hu,rfl⟩;rcases a4 hy with⟨v,hv,rfl⟩;exact Rc u hu v hv (fun h=>hne (by subst h;rfl)) ((Gz u (sy hu) v (sy hv)).mp pH)};{rcases a4 hx with⟨u,hu,rfl⟩;rcases a4 hy with⟨w,hw,rfl⟩;have hi:=pH ⟨u.1.val,by have:=u.1.isLt;omega⟩;have qS:=(a0 (sy hu)).2;have qe:=u.1.isLt;have rA:=u.2.isLt;dsimp[f0,f1,o3,nx] at hi;split_ifs at hi<;>omega};{rcases a4 hx with⟨w,hw,rfl⟩;rcases a4 hy with⟨u,hu,rfl⟩;have hn1:=pH ⟨n-1,by omega⟩;have qS:=(a0 (sy hu)).2;have rA:=u.2.isLt;dsimp[f0,f1,o3,nx] at hn1;split_ifs at hn1<;>omega};{rcases a4 hx with⟨u,hu,rfl⟩;rcases a4 hy with⟨v,hv,rfl⟩;exact Rd u hu v hv (fun h=>hne (by subst h;rfl)) ((H0 u (uG hu) v (uG hv)).mp pH)}
   {rw[be qU,bZ (z1.mono sy),bZ (xU.mono uG),Rb,H2];omega};{intro v hv;rcases aC hv with hv | hv;{rcases a4 hv with⟨u,hu,rfl⟩;exact inl ⟨⟨u.1.val,by have:=u.1.isLt;omega⟩,⟨u.2.val+1,by have:=u.2.isLt;omega⟩,u.1.isLt,by dsimp;have:=(a0 (sy hu)).2;omega,rfl⟩};{rcases a4 hv with⟨w,hw,rfl⟩;exact inr ⟨⟨b+1+w.1.val,by have:=w.1.isLt;omega⟩,⟨b+1+w.2.val,by have:=w.2.isLt;omega⟩,by dsimp;omega,by dsimp;have:=(a0 (uG hw)).2;omega,rfl⟩}}
   ·
    have Re:B.filter (fun v=>rt v)=S1.image f1:=(by ext v;simp only[B,bG,bS,bM];constructor;{rintro⟨(⟨u,hu,rfl⟩ |⟨w,hw,rfl⟩),Bh⟩;{have hc:=s8 ⟨u.1.val,by have:=u.1.isLt;omega⟩ ⟨u.2.val+1,by have:=u.2.isLt;omega⟩ (by dsimp;have:=(a0 (sy hu)).2;omega);dsimp at hc;simp[rt,f0] at Bh;omega};{exact⟨w,hw,rfl⟩}};{rintro⟨w,hw,rfl⟩;exact⟨inr ⟨w,hw,rfl⟩,by simp[rt,f1,(s9 _ _).2]⟩})
    rw[Re,bZ (xU.mono uG),H2]
  {apply ba;{ext u;simp only[bG,B,bS,bM];constructor;{rintro⟨hu,⟨u',qS,pF⟩ |⟨w,hw,pF⟩⟩;{exact z1 (sy qS) hu pF▸qS};{exfalso;have sM:=fi pF ⟨n-1,by omega⟩;dsimp[f0,f1,o3,nx] at sM;have rA:=u.2.isLt;split_ifs at sM<;>omega}};{intro hu;exact⟨sy hu,inl ⟨u,hu,rfl⟩⟩}};{ext w;simp only[bG,B,bS,bM];constructor;{rintro⟨hw,⟨u,hu,pF⟩ |⟨w',H3,pF⟩⟩;{exfalso;have sM:=fi pF ⟨n-1,by omega⟩;dsimp[f0,f1,o3,nx] at sM;have rA:=u.2.isLt;split_ifs at sM<;>omega};{exact xU (uG H3) hw pF▸H3}};{intro hw;exact⟨uG hw,inr ⟨w,hw,rfl⟩⟩}}}
lemma gV {n k:ℕ} (hn:4<=n) (hkn:k<=n): (((nF n).powerset.filter (fun A=>gp (m6 (nF n) A/\A.card=k))).filter (fun A=>(∃i:Fin (n-1),o3 (n:=n) ⟨i.val,by have:=i.isLt;omega⟩ ⟨n-1,by omega⟩∈A)/\(∃i:Fin (n-1),o0 i∈A))).card=if 2<=k then (n-2).choose (k-2)*(n.choose k+(n-1).choose k) else 0:=by
 classical
 let AK:=(nF n).powerset.filter (fun A=>gp (m6 (nF n) A/\A.card=k));let rV (A:O (Fin n->ℤ)):Prop:=∃i:Fin (n-1),o3 (n:=n) ⟨i.val,by have:=i.isLt;omega⟩ ⟨n-1,by omega⟩∈A;let rh (A:O (Fin n->ℤ)):Prop:=∃i:Fin (n-1),o0 i∈A;let C2:=AK.filter (fun A=>rV A/\rh A);change C2.card=_;have pQ:=nL hn;have s8:=nG hn;have uA:=nI hn;have st:=nH hn;have s9:=nJ hn;have Bj:=fun a b s ha hb hab=>gW (n:=n) (a:=a) (b:=b) (s:=s) hn ha hb hab;have xW:=fun A hA pc pd=>@ga n hn A hA pc pd;have Bk:=fun A hA pc pd=>@gZ n hn A hA pc pd;by_cases hk2:2<=k
 ·
  rw[gB hk2,<-gT hn hk2 hkn]
  have Bl:C2.card=∑ a∈range (n-1),∑ b∈range (n-1),(C2.filter (fun A=>(if ha':a< n-1 then o3 (n:=n) ⟨a,by omega⟩ ⟨n-1,by omega⟩∈A else False)/\(if tI:b< n-1 then o0 (n:=n) ⟨b,tI⟩∈A else False))).card:=by
   have Rf:C2.card=∑ ab∈range (n-1) ×ˢ range (n-1),(C2.filter (fun A=>(if ha':ab.1< n-1 then o3 (n:=n) ⟨ab.1,by omega⟩ ⟨n-1,by omega⟩∈A else False)/\(if tI:ab.2< n-1 then o0 (n:=n) ⟨ab.2,tI⟩∈A else False))).card:=by
    rw[<-cw];{congr 1;ext A;simp only[cX,bY,cT,bG];constructor;{intro hA;rcases (a0 hA).2 with⟨⟨a,ha⟩,⟨b,hb⟩⟩;exact⟨(a.val,b.val),⟨a.isLt,b.isLt⟩,hA,by simp only[a.isLt,↓reduceDIte];exact ha,by simp only[b.isLt,↓reduceDIte];exact hb⟩};{rintro⟨_,_,hA,_⟩;exact hA}}
    ·
     intro qC H4 qJ H5 hne;change Disjoint _ _;rw[bd];intro A h1 h2
     have pS:m6 (nF n) A:=by
      have:=(a0 (a0 h1).1).1
      simp only[AK,bG,fZ] at this;exact this.2.1
     have H6:qC.1< n-1:=a8 (aP H4).1;have H7:qJ.1< n-1:=a8 (aP H5).1;have H8:qC.2< n-1:=a8 (aP H4).2;have H9:qJ.2< n-1:=a8 (aP H5).2;have pn:=(a0 h1).2;simp only[H6,H8,↓reduceDIte] at pn;have h2':=(a0 h2).2;simp only[H7,H9,↓reduceDIte] at h2';have ha:=xW A pS ⟨qC.1,H6⟩ ⟨qJ.1,H7⟩ pn.1 h2'.1;have hb:=Bk A pS ⟨qC.2,H8⟩ ⟨qJ.2,H9⟩ pn.2 h2'.2;exact hne (ba (fh Fin.val ha) (fh Fin.val hb))
   rw[Rf,Finset.sum_product]
  rw[Bl];apply bJ rfl;intro a ha;apply bJ rfl;intro b hb;have ru:a< n-1:=a8 ha;have tL:b< n-1:=a8 hb;simp only[ru,tL,↓reduceDIte];have xX:=Bj (min a b) (max a b) (k-2) (by omega) (by omega) (min_le_max);have yq:k-2+1=k-1:=(by omega);rw[yq] at xX;rw[<-xX];let pY:Fin n->ℤ:=o3 ⟨a,by omega⟩ ⟨n-1,by omega⟩;let qK:Fin n->ℤ:=o0 ⟨b,tL⟩
  have z2:pY≠qK:=fun h=>by
   have:=fi h ⟨n-1,by omega⟩;dsimp[pY,qK,o3,o0] at this;split_ifs at this<;>omega
  refine bR (fun A _=>(A.erase pY).erase qK) ?_ ?_ ?_
  ·
   intro A hA;have v9:=(a0 hA).1;rcases (a0 hA).2 with⟨tM,z3⟩;have Rg:pY∈A:=tM;simp only[C2,AK,bG,bP,fZ] at v9;rcases v9 with⟨⟨pf,⟨_,qh⟩,r8⟩,_,_⟩;have Rh:qK∈A.erase pY:=aB ⟨z2.symm,z3⟩;have sz:(A.erase pY).erase qK⊆nF n:=((bQ _ _).trans (bQ _ _)).trans pf;simp only[bG,bP,fZ];refine⟨sz,⟨sz,fun u hu v hv=>qh u (bW (bW hu)) v (bW (bW hv))⟩,by rw[bw Rh,bw Rg,r8];omega,fun v hv=>?_⟩;have qF:=bW (bW hv);have Bm:=(aA hv).1;have Bn:=(aA (bW hv)).1;rcases (pQ v).mp (pf qF) with⟨i,j,pG,rfl⟩ |⟨i,rfl⟩ |⟨i,rfl⟩ |⟨i,j,pG,rfl⟩
   {left;refine⟨i,j,?_,pG,rfl⟩;have uD:i.val< a:=(by by_contra hge;exact qh _ qF pY tM Bn (fun t=>by dsimp[pY,o3];split_ifs<;>omega));have wA:i.val< b:=(by by_contra hge;exact qh _ qF qK z3 Bm (fun t=>by dsimp[qK,o3,o0];have:=j.isLt;split_ifs<;>omega));omega};{exfalso;have he:=xW A ⟨pf,qh⟩ i ⟨a,ru⟩ qF tM;exact Bn (by dsimp only[pY];congr 1;exact bI (by simpa using fh Fin.val he))};{exfalso;have:=Bk A ⟨pf,qh⟩ i ⟨b,tL⟩ qF z3;exact Bm (by congr 1)};{right;refine⟨i,j,?_,pG,rfl⟩;have uD:a< i.val:=(by by_contra hge;exact qh pY tM _ qF Bn.symm (fun t=>by dsimp[pY,o3,nx];split_ifs<;>omega));have wA:b< i.val:=(by by_contra hge;exact qh qK z3 _ qF Bm.symm (fun t=>by dsimp[qK,o0,nx];split_ifs<;>omega));omega}
  {intro px h1 q8 h2 pF;have Ri:qK∈px.erase pY:=aB ⟨z2.symm,(a0 h1).2.2⟩;have Rj:qK∈q8.erase pY:=aB ⟨z2.symm,(a0 h2).2.2⟩;have sN:px.erase pY=q8.erase pY:=(by rw[<-cF Ri,<-cF Rj,pF]);rw[<-cF (a0 h1).2.1,<-cF (a0 h2).2.1,sN]}
  ·
   intro B hB;simp only[bG,bP,fZ] at hB;rcases hB with⟨qq,⟨_,sx⟩,uC,ri⟩
   have Rk:pY∉B:=fun xY=>(by rcases ri pY xY with⟨i,j,_,pG,pF⟩ |⟨i,j,_,_,pF⟩;{have h1:=uA ⟨a,ru⟩;have h2:=s8 i j pG;change pY ⟨n-2,by omega⟩=1/\pY ⟨n-1,by omega⟩=0 at h1;rw[pF] at h1;omega};{have h1:=uA ⟨a,ru⟩;have h2:=s9 i j;change pY ⟨n-2,by omega⟩=1/\pY ⟨n-1,by omega⟩=0 at h1;rw[pF] at h1;omega})
   have Ha:qK∉B:=fun xY=>(by rcases ri qK xY with⟨i,j,_,pG,pF⟩ |⟨i,j,_,_,pF⟩;{have h1:=st ⟨b,tL⟩;have h2:=s8 i j pG;change qK ⟨n-2,by omega⟩=0/\qK ⟨n-1,by omega⟩=1 at h1;rw[pF] at h1;omega};{have h1:=st ⟨b,tL⟩;have h2:=s9 i j;change qK ⟨n-2,by omega⟩=0/\qK ⟨n-1,by omega⟩=1 at h1;rw[pF] at h1;omega})
   have Hb:pY∉insert qK B:=fun h=>(by rcases aO h with h | h;{exact z2 h};{exact Rk h})
   refine⟨insert pY (insert qK B),?_,by rw[d3 Hb,d3 Ha]⟩;have Rl:pY∈nF n:=(pQ _).mpr (inr (inl ⟨⟨a,ru⟩,rfl⟩));have Rm:qK∈nF n:=(pQ _).mpr (inr (inr (inl ⟨⟨b,tL⟩,rfl⟩)));have pf:insert pY (insert qK B)⊆nF n:=d4 Rl (d4 Rm qq);simp only[bG,C2,AK,bP,fZ];refine⟨⟨⟨pf,⟨pf,fun u hu v hv hne pH=>?_⟩,by rw[c4 Hb,c4 Ha,uC];omega⟩,⟨⟨a,ru⟩,cY _ _⟩,⟨⟨b,tL⟩,e9 (cY _ _)⟩⟩,cY _ _,e9 (cY _ _)⟩;rcases aO hu with rfl | qe<;>rcases aO hv with rfl | pw;{exact hne rfl}
   ·
    rcases aO pw with rfl | rv
    ·
     have:=pH ⟨n-2,by omega⟩;dsimp[pY,qK,o3,o0] at this;split_ifs at this<;>omega
    ·
     rcases ri v rv with⟨i,j,_,pG,rfl⟩ |⟨i,j,hmax,_,rfl⟩
     ·
      have:=j.isLt;have h0:=pH ⟨n-2,by omega⟩;dsimp[pY,o3] at h0;split_ifs at h0<;>omega
     ·
      have:=pH ⟨a,by omega⟩;dsimp[pY,o3,nx] at this;split_ifs at this<;>omega
   ·
    rcases aO qe with rfl | rx
    ·
     have:=pH ⟨n-1,by omega⟩;dsimp[pY,qK,o3,o0] at this;split_ifs at this<;>omega
    ·
     rcases ri u rx with⟨i,j,tB,_,rfl⟩ |⟨i,j,_,_,rfl⟩
     ·
      have:=pH ⟨i.val,by have:=i.isLt;omega⟩;dsimp[pY,o3] at this;split_ifs at this<;>omega
     ·
      have:=pH ⟨n-1,by omega⟩;dsimp[pY,o3,nx] at this;split_ifs at this<;>omega
   ·
    rcases aO qe with rfl | rx<;>rcases aO pw with rfl | rv;{exact hne rfl}
    ·
     rcases ri v rv with⟨i,j,_,pG,rfl⟩ |⟨i,j,hmax,_,rfl⟩
     ·
      have:=pH ⟨n-1,by omega⟩;have h1:=st ⟨b,tL⟩;have h2:=s8 i j pG;dsimp[qK] at this;omega
     ·
      have:=pH ⟨b,by omega⟩;dsimp[qK,o0,nx] at this;split_ifs at this<;>omega
    ·
     rcases ri u rx with⟨i,j,tB,_,rfl⟩ |⟨i,j,_,_,rfl⟩
     ·
      have:=pH ⟨i.val,by have:=i.isLt;omega⟩;dsimp[qK,o3,o0] at this;split_ifs at this<;>omega
     ·
      have:=pH ⟨n-2,by omega⟩;have h1:=st ⟨b,tL⟩;have h2:=s9 i j;dsimp[qK] at this;omega
    {exact sx u rx v rv hne pH}
 ·
  rw[gA hk2,bm];ext A;simp only[C2,AK,bG,fZ,bf,ff];rintro⟨⟨_,_,hcard⟩,⟨a,ha⟩,⟨b,hb⟩⟩
  have hne:o3 ⟨a.val,by have:=a.isLt;omega⟩ ⟨n-1,by omega⟩≠o0 b:=fun h=>by
   have:=fi h ⟨n-1,by omega⟩;have h1:=uA a;have h2:=st b;omega
  have yq:({o3 (n:=n) ⟨a.val,by have:=a.isLt;omega⟩ ⟨n-1,by omega⟩,o0 b}:O _)⊆A:=(by intro x hx;rcases aO hx with rfl | hx;{exact ha};{exact (aU hx)▸hb})
  have:=c5 yq;rw[fC hne] at this;omega
lemma gR {n k:ℕ} (hn:4<=n) (hkn:k<=n): ((nF n).powerset.filter (fun A=>gp (m6 (nF n) A/\A.card=k))).card=(n-2).choose k*(n-1).choose k+2*(if 1<=k then (n-2).choose (k-1)*(n-1).choose k else 0)+(if 2<=k then (n-2).choose (k-2)*(n.choose k+(n-1).choose k) else 0):=by
 classical
 let AK:=(nF n).powerset.filter (fun A=>gp (m6 (nF n) A/\A.card=k));let rV (A:O (Fin n->ℤ)):Prop:=∃i:Fin (n-1),o3 ⟨i.val,by have:=i.isLt;omega⟩ ⟨n-1,by omega⟩∈A;let rh (A:O (Fin n->ℤ)):Prop:=∃i:Fin (n-1),o0 i∈A;let C0:=AK.filter (fun A=>¬rV A/\¬rh A);let t0:=AK.filter (fun A=>rV A/\¬rh A);let z4:=AK.filter (fun A=>¬rV A/\rh A);let C2:=AK.filter (fun A=>rV A/\rh A);have Rn:AK.card=C0.card+t0.card+z4.card+C2.card:=(by have h1:=i1 AK rV;have h2:=i1 (AK.filter rV) rh;have h3:=i1 (AK.filter (fun A=>¬rV A)) rh;have Ro:(AK.filter (fun A=>¬rV A)).filter (fun A=>¬rh A)=C0:=(by ext A;simp[C0];tauto);have Rp:(AK.filter rV).filter (fun A=>¬rh A)=t0:=(by ext A;simp[t0];tauto);have Rq:(AK.filter (fun A=>¬rV A)).filter rh=z4:=(by ext A;simp[z4];tauto);have Rr:(AK.filter rV).filter rh=C2:=(by ext A;simp[C2];tauto);rw[Rr,Rp] at h2;rw[Rq,Ro] at h3;omega);have pQ:=nL hn;have s8:=nG hn;have uA:=nI hn;have st:=nH hn;have s9:=nJ hn
 have Rs:z4.card=t0.card:=by
  let tN:Fin n->Fin n:=fun t=> if t.val=n-2 then ⟨n-1,by omega⟩ else if t.val=n-1 then ⟨n-2,by omega⟩ else t;let qr:(Fin n->ℤ)->(Fin n->ℤ):=fun v t=>v (tN t);have Hc:∀t:Fin n,tN (tN t)=t:=fun t=>(by dsimp only[tN];have:=t.isLt;by_cases h1:t.val=n-2;{rw[gB h1,gA (by dsimp;omega),gB rfl];exact bI h1.symm};{by_cases h2:t.val=n-1;{rw[gA h1,gB h2,gB rfl];exact bI h2.symm};{rw[gA h1,gA h2,gA h1,gA h2]}})
  have vF:∀v:Fin n->ℤ,qr (qr v)=v:=fun v=>(by ext t;dsimp only[qr];rw[Hc]);have Rt:∀(i j:Fin (n-1)),i.val< j.val->qr (o3 (n:=n) ⟨i.val,by have:=i.isLt;omega⟩ ⟨j.val,by have:=j.isLt;omega⟩)=o3 (n:=n) ⟨i.val,by have:=i.isLt;omega⟩ ⟨j.val,by have:=j.isLt;omega⟩:=(by intro i j pG;ext t;have:=i.isLt;have:=j.isLt;have:=t.isLt;dsimp[qr,tN,o3];split_ifs<;>(try dsimp only at *)<;>omega);have z5:∀i:Fin (n-1),qr (o3 (n:=n) ⟨i.val,by have:=i.isLt;omega⟩ ⟨n-1,by omega⟩)=o0 i:=(by intro i;ext t;have:=i.isLt;have:=t.isLt;dsimp[qr,tN,o3,o0];split_ifs<;>(try dsimp only at *)<;>omega);have Bo:∀i:Fin (n-1),qr (o0 i)=o3 (n:=n) ⟨i.val,by have:=i.isLt;omega⟩ ⟨n-1,by omega⟩:=fun i=>(by rw[<-z5 i,vF]);have Ru:∀(i j:Fin (n-1)),qr (nx (n:=n) i j)=nx (n:=n) i j:=(by intro i j;ext t;have:=i.isLt;have:=j.isLt;have:=t.isLt;dsimp[qr,tN,nx];split_ifs<;>(try simp only[val_mk] at *)<;>omega);have Rv:∀v∈nF n,qr v∈nF n:=(by intro v hv;rcases (pQ v).mp hv with⟨i,j,pG,rfl⟩ |⟨i,rfl⟩ |⟨i,rfl⟩ |⟨i,j,pG,rfl⟩;{rw[Rt i j pG];exact hv};{rw[z5 i];exact (pQ _).mpr (inr (inr (inl ⟨i,rfl⟩)))};{rw[Bo i];exact (pQ _).mpr (inr (inl ⟨i,rfl⟩))};{rw[Ru i j];exact hv});have Hd:Injective qr:=fun u v h=>(by rw[<-vF u,<-vF v,h]);have Rw:∀u v:Fin n->ℤ,(∀t,qr u t<=qr v t)↔∀t,u t<=v t:=fun u v=> ⟨fun h t=>by have:=h (tN t);dsimp only[qr] at this;rwa[Hc] at this,fun h t=>h (tN t)⟩
  have He:∀A∈AK,A.image qr∈AK:=fun A hA=>by
   simp only[AK,bG,bP,fZ] at hA ⊢;rcases hA with⟨pf,⟨_,qh⟩,r8⟩;have pK:A.image qr⊆nF n:=fun v hv=>by rcases a4 hv with⟨u,hu,rfl⟩;exact Rv u (pf hu)
   exact⟨pK,⟨pK,fun x hx y hy hne pH=>by
    rcases a4 hx with⟨u,hu,rfl⟩;rcases a4 hy with⟨v,hv,rfl⟩
    exact qh u hu v hv (fun h=>hne (by subst h;rfl)) ((Rw u v).mp pH)⟩,
    by rw[bg _ Hd,r8]⟩
  refine bR (fun A _=>A.image qr) ?_ ?_ ?_;{intro A hA;rcases a0 hA with⟨xZ,Bf,Rx⟩;refine a3 ⟨He A xZ,?_,?_⟩;{rcases Rx with⟨i,hi⟩;exact⟨i,a5 ⟨o0 i,hi,Bo i⟩⟩};{rintro⟨i,hi⟩;rcases a4 hi with⟨u,hu,pF⟩;exact Bf ⟨i,(by rw[<-vF u,pF,Bo i]:u=_)▸hu⟩}};{intro px _ q8 _ pF;ext v;simpa[Hd.eq_iff] using ac pF (qr v)};{intro A hA;rcases a0 hA with⟨xZ,Ry,xR⟩;refine⟨A.image qr,a3 ⟨He A xZ,?_,?_⟩,by ext v;simp only[bM];exact⟨fun⟨_,⟨u,hu,rfl⟩,h⟩=>by rw[<-h,vF];exact hu,fun hv=>⟨qr v,⟨v,hv,rfl⟩,vF v⟩⟩⟩;{rintro⟨i,hi⟩;rcases a4 hi with⟨u,hu,pF⟩;exact xR ⟨i,(by rw[<-vF u,pF,z5 i]:u=_)▸hu⟩};{rcases Ry with⟨i,hi⟩;exact⟨i,a5 ⟨_,hi,z5 i⟩⟩}}
 have Rz:C0.card=(n-2).choose k*(n-1).choose k:=gU hn;have Bj:=fun a b s ha hb hab=>gW (n:=n) (a:=a) (b:=b) (s:=s) hn ha hb hab;have xW:=fun A hA pc pd=>@ga n hn A hA pc pd;have Bk:=fun A hA pc pd=>@gZ n hn A hA pc pd
 have S2:t0.card=if 1<=k then (n-2).choose (k-1)*(n-1).choose k else 0:=by
  by_cases hk1:1<=k
  ·
   rw[gB hk1,<-gS hn hk1 hkn]
   have Bl:t0.card=∑ a∈range (n-1),(t0.filter (fun A=>if ha':a< n-1 then o3 (n:=n) ⟨a,by omega⟩ ⟨n-1,by omega⟩∈A else False)).card:=by
    rw[<-cw];{congr 1;ext A;simp only[cX,cT,bG];constructor;{intro hA;rcases (a0 hA).2.1 with⟨a,ha⟩;exact⟨a.val,a.isLt,hA,by simp only[a.isLt,↓reduceDIte];exact ha⟩};{rintro⟨_,_,hA,_⟩;exact hA}}
    ·
     intro a₁ S3 a₂ S5 hne;change Disjoint _ _;rw[bd];intro A h1 h2
     have pS:m6 (nF n) A:=by
      have:=(a0 (a0 h1).1).1
      simp only[AK,bG,fZ] at this;exact this.2.1
     have Hf:a₁< n-1:=a8 S3;have Hg:a₂< n-1:=a8 S5;have pn:=(a0 h1).2;simp only[Hf,↓reduceDIte] at pn;have h2':=(a0 h2).2;simp only[Hg,↓reduceDIte] at h2'
     have:=xW A pS ⟨a₁,Hf⟩ ⟨a₂,Hg⟩ pn h2'
     exact hne (fh Fin.val this)
   rw[Bl];apply bJ rfl;intro a ha;have ru:a< n-1:=a8 ha;simp only[ru,↓reduceDIte];have xX:=Bj a a (k-1) (by omega) (by omega) le_rfl;have Aw:k-1+1=k:=(by omega);rw[Aw] at xX;rw[<-xX];let pY:Fin n->ℤ:=o3 ⟨a,by omega⟩ ⟨n-1,by omega⟩;refine bR (fun A _=>A.erase pY) ?_ ?_ ?_
   ·
    intro A hA;have v9:=(a0 hA).1;have tM:pY∈A:=(a0 hA).2;simp only[t0,AK,bG,bP,fZ] at v9;rcases v9 with⟨⟨pf,⟨_,qh⟩,r8⟩,_,xR⟩;simp only[bG,bP,fZ];have sz:A.erase pY⊆nF n:=(bQ _ _).trans pf;refine⟨sz,⟨sz,fun u hu v hv=>qh u (bW hu) v (bW hv)⟩,by rw[bw tM,r8],fun v hv=>?_⟩;have qF:=bW hv;have Bp:=(aA hv).1;rcases (pQ v).mp (pf qF) with⟨i,j,pG,rfl⟩ |⟨i,rfl⟩ |⟨i,rfl⟩ |⟨i,j,pG,rfl⟩;{left;refine⟨i,j,?_,pG,rfl⟩;by_contra hge;exact qh _ qF pY tM Bp (fun t=>by dsimp[pY,o3];split_ifs<;>omega)};{exfalso;have he:=xW A ⟨pf,qh⟩ i ⟨a,ru⟩ qF tM;exact Bp (by dsimp only[pY];congr 1;exact bI (by simpa using fh Fin.val he))};{exact ft ⟨i,qF⟩ xR};{right;refine⟨i,j,?_,pG,rfl⟩;by_contra hge;exact qh pY tM _ qF Bp.symm (fun t=>by dsimp[pY,o3,nx];split_ifs<;>omega)}
   {intro px h1 q8 h2 pF;rw[<-cF (a0 h1).2,<-cF (a0 h2).2,pF]}
   ·
    intro B hB;simp only[bG,bP,fZ] at hB;rcases hB with⟨qq,⟨_,sx⟩,uC,ri⟩
    have Hh:pY∉B:=fun xY=>(by rcases ri pY xY with⟨i,j,_,pG,pF⟩ |⟨i,j,_,_,pF⟩;{have h1:=uA ⟨a,ru⟩;have h2:=s8 i j pG;change pY ⟨n-2,by omega⟩=1/\pY ⟨n-1,by omega⟩=0 at h1;rw[pF] at h1;omega};{have h1:=uA ⟨a,ru⟩;have h2:=s9 i j;change pY ⟨n-2,by omega⟩=1/\pY ⟨n-1,by omega⟩=0 at h1;rw[pF] at h1;omega})
    refine⟨insert pY B,?_,d3 Hh⟩;have Hi:pY∈nF n:=(pQ _).mpr (inr (inl ⟨⟨a,ru⟩,rfl⟩));simp only[bG,t0,AK,bP,fZ];refine⟨⟨⟨d4 Hi qq,⟨d4 Hi qq,fun u hu v hv hne pH=>?_⟩,by rw[c4 Hh,uC];omega⟩,⟨⟨a,ru⟩,cY _ _⟩,?_⟩,cY _ _⟩
    ·
     rcases aO hu with rfl | rx<;>rcases aO hv with rfl | rv;{exact hne rfl}
     ·
      rcases ri v rv with⟨i,j,uD,pG,rfl⟩ |⟨i,j,wA,pG,rfl⟩
      ·
       have:=j.isLt;have h0:=pH ⟨n-2,by omega⟩;dsimp[pY,o3] at h0;split_ifs at h0<;>omega
      ·
       have:=pH ⟨a,by omega⟩;dsimp[pY,o3,nx] at this;split_ifs at this<;>omega
     ·
      rcases ri u rx with⟨i,j,uD,pG,rfl⟩ |⟨i,j,wA,pG,rfl⟩
      ·
       have:=pH ⟨i.val,by have:=i.isLt;omega⟩;dsimp[pY,o3] at this;split_ifs at this<;>omega
      ·
       have:=pH ⟨n-1,by omega⟩;dsimp[pY,o3,nx] at this;split_ifs at this<;>omega
     {exact sx u rx v rv hne pH}
    ·
     rintro⟨i,hi⟩;rcases aO hi with pF | S6
     ·
      have:=fi pF ⟨n-1,by omega⟩;dsimp[pY,o3,o0] at this;split_ifs at this<;>omega
     {rcases ri _ S6 with⟨i',j',_,xa,pF⟩ |⟨i',j',_,_,pF⟩;{have h1:=st i;have h2:=s8 i' j' xa;rw[pF] at h1;omega};{have h1:=st i;have h2:=s9 i' j';rw[pF] at h1;omega}}
  {rw[gA hk1,bm];ext A;simp only[t0,AK,bG,fZ,bf,ff];rintro⟨⟨_,_,hcard⟩,⟨i,hi⟩,_⟩;have hpos:0< A.card:=aG ⟨_,hi⟩;omega}
 have S7:C2.card=if 2<=k then (n-2).choose (k-2)*(n.choose k+(n-1).choose k) else 0:=gV hn hkn;rw[Rn,Rz,Rs,S2,S7];omega
lemma nK {n:ℕ} (v:Fin n->ℤ):v∈nF n ↔ (∃i j:Fin n,i.val< j.val/\v=o3 i j)\/(∃i:Fin (n-1),v=o0 i)\/(∃i j:Fin (n-1),i.val< j.val/\v=nx i j):=by simp only[nF,bS,bM,bG,bY,bH,fc,cU];constructor;{rintro ((⟨i,j,pG,rfl⟩ |⟨i,rfl⟩) |⟨i,j,pG,rfl⟩);{exact inl ⟨i,j,pG,rfl⟩};{exact inr (inl ⟨i,rfl⟩)};{exact inr (inr ⟨i,j,pG,rfl⟩)}};{rintro (⟨i,j,pG,rfl⟩ |⟨i,rfl⟩ |⟨i,j,pG,rfl⟩);{exact inl (inl ⟨i,j,pG,rfl⟩)};{exact inl (inr ⟨i,rfl⟩)};{exact inr ⟨i,j,pG,rfl⟩}}
lemma ni {n:ℕ} (hn:4<=n) (v:Fin n->ℤ) (hv:v∈nF n) (k:Fin n) (hne:v≠kU k):oI (gt n hn) k v∈nF n:=by
 have pQ:=nK (n:=n)
 have pU:oI (gt n hn) k v k=if h1:k.val+3< n then
    (if h0:0< k.val then v ⟨k.val-1,by omega⟩ else 0)+v ⟨k.val+1,by omega⟩-v k
   else if h2:k.val+3=n then
    (if h0:0< k.val then v ⟨k.val-1,by omega⟩ else 0)+v ⟨n-2,by omega⟩+v ⟨n-1,by omega⟩-v k
   else v ⟨n-3,by omega⟩-v k:=by
  dsimp only[oI];rw[gB rfl,iO hn];split_ifs<;>ring
 have vz:=k.isLt;rcases (pQ v).mp hv with⟨i,j,pG,rfl⟩ |⟨i,rfl⟩ |⟨i,j,pG,rfl⟩;{have wf:=i.isLt;have rg:=j.isLt;by_cases hkn:k.val=n-1;{by_cases hj2:j.val=n-2;{exact (pQ _).mpr (inr (inl ⟨⟨i.val,by omega⟩,oJ (by rw[pU];dsimp only[o3,o0];grind) (fun t htk=>by dsimp only[o3,o0];grind)⟩))};{by_cases hj1:j.val=n-1/\i.val< n-2;{exact (pQ _).mpr (inr (inr ⟨⟨i.val,by omega⟩,⟨n-2,by omega⟩,by dsimp;omega,oJ (by rw[pU];dsimp only[o3,nx];grind) (fun t htk=>by dsimp only[o3,nx];grind)⟩))};{exact (pQ _).mpr (inl ⟨i,j,pG,oJ (by rw[pU];dsimp only[o3];grind) (fun _ _=>rfl)⟩)}}};{have ac3:¬(k.val=i.val/\j.val=i.val+1):=(by rintro⟨h1,h2⟩;apply hne;ext t;dsimp only[o3,kU];by_cases htk:t=k;{ subst t;grind };{ have:=c6 htk;grind });by_cases hki:k.val=i.val;{exact (pQ _).mpr (inl ⟨⟨i.val+1,by omega⟩,j,by dsimp;omega,oJ (by rw[pU];dsimp only[o3];grind) (fun t htk=>by dsimp only[o3];grind)⟩)};{by_cases hkj:k.val+1=j.val;{exact (pQ _).mpr (inl ⟨i,⟨j.val-1,by omega⟩,by dsimp;omega,oJ (by rw[pU];dsimp only[o3];grind) (fun t htk=>by dsimp only[o3];grind)⟩)};{by_cases hki1:k.val+1=i.val;{exact (pQ _).mpr (inl ⟨k,j,by omega,oJ (by rw[pU];dsimp only[o3];grind) (fun t htk=>by dsimp only[o3];grind)⟩)};{by_cases hkj1:k.val=j.val;{exact (pQ _).mpr (inl ⟨i,⟨j.val+1,by omega⟩,by dsimp;omega,oJ (by rw[pU];dsimp only[o3];grind) (fun t htk=>by dsimp only[o3];grind)⟩)};{exact (pQ _).mpr (inl ⟨i,j,pG,oJ (by rw[pU];dsimp only[o3];grind) (fun _ _=>rfl)⟩)}}}}}};{have wf:=i.isLt;by_cases hkn:k.val=n-1;{have ac4:i.val< n-2:=(by by_contra hge;apply hne;ext t;dsimp only[o0,kU];by_cases htk:t=k;{ subst t;grind };{ have:=c6 htk;grind });exact (pQ _).mpr (inl ⟨⟨i.val,by omega⟩,⟨n-2,by omega⟩,by dsimp;omega,oJ (by rw[pU];dsimp only[o0,o3];grind) (fun t htk=>by dsimp only[o0,o3];grind)⟩)};{by_cases hkn2:k.val=n-2;{by_cases hi2:i.val< n-2;{exact (pQ _).mpr (inr (inr ⟨i,⟨n-2,by omega⟩,hi2,oJ (by rw[pU];dsimp only[o0,nx];grind) (fun t htk=>by dsimp only[o0,nx];grind)⟩))};{exact (pQ _).mpr (inr (inl ⟨i,oJ (by rw[pU];dsimp only[o0];grind) (fun _ _=>rfl)⟩))}};{by_cases hki:k.val=i.val;{exact (pQ _).mpr (inr (inl ⟨⟨i.val+1,by omega⟩,oJ (by rw[pU];dsimp only[o0];grind) (fun t htk=>by dsimp only[o0];grind)⟩))};{by_cases hki1:k.val+1=i.val;{exact (pQ _).mpr (inr (inl ⟨⟨k.val,by omega⟩,oJ (by rw[pU];dsimp only[o0];grind) (fun t htk=>by dsimp only[o0];grind)⟩))};{exact (pQ _).mpr (inr (inl ⟨i,oJ (by rw[pU];dsimp only[o0];grind) (fun _ _=>rfl)⟩))}}}}}
 {have rg:=j.isLt;by_cases hkn:k.val=n-1;{by_cases hj2:j.val=n-2;{exact (pQ _).mpr (inl ⟨⟨i.val,by omega⟩,⟨n-1,by omega⟩,by dsimp;omega,oJ (by rw[pU];dsimp only[nx,o3];grind) (fun t htk=>by dsimp only[nx,o3];grind)⟩)};{exact (pQ _).mpr (inr (inr ⟨i,j,pG,oJ (by rw[pU];dsimp only[nx];grind) (fun _ _=>rfl)⟩))}};{by_cases hkn2:k.val=n-2;{by_cases hj2:j.val=n-2;{exact (pQ _).mpr (inr (inl ⟨i,oJ (by rw[pU];dsimp only[nx,o0];grind) (fun t htk=>by dsimp only[nx,o0];grind)⟩))};{exact (pQ _).mpr (inr (inr ⟨i,j,pG,oJ (by rw[pU];dsimp only[nx];grind) (fun _ _=>rfl)⟩))}};{by_cases hki:k.val=i.val/\i.val+1< j.val;{exact (pQ _).mpr (inr (inr ⟨⟨i.val+1,by omega⟩,j,by dsimp;omega,oJ (by rw[pU];dsimp only[nx];grind) (fun t htk=>by dsimp only[nx];grind)⟩))};{by_cases hki1:k.val+1=i.val;{exact (pQ _).mpr (inr (inr ⟨⟨k.val,by omega⟩,j,by dsimp;omega,oJ (by rw[pU];dsimp only[nx];grind) (fun t htk=>by dsimp only[nx];grind)⟩))};{by_cases hkj:k.val=j.val;{exact (pQ _).mpr (inr (inr ⟨i,⟨j.val+1,by omega⟩,by dsimp;omega,oJ (by rw[pU];dsimp only[nx];grind) (fun t htk=>by dsimp only[nx];grind)⟩))};{by_cases hkj1:k.val+1=j.val/\i.val< k.val;{exact (pQ _).mpr (inr (inr ⟨i,⟨k.val,by omega⟩,by dsimp;omega,oJ (by rw[pU];dsimp only[nx];grind) (fun t htk=>by dsimp only[nx];grind)⟩))};{exact (pQ _).mpr (inr (inr ⟨i,j,pG,oJ (by rw[pU];dsimp only[nx];grind) (fun _ _=>rfl)⟩))}}}}}}}
lemma nV {n:ℕ} (hn:4<=n) (v:Fin n->ℤ) (hv:v∈nF n): nR (gt n hn) (fun _=>1) v=2:=by
 have pQ:=nK (n:=n);have uH:∀k:Fin n,(gt n hn) k k=2:=fun k=>(by simp[gt]);have wB:∀i j:Fin n,(gt n hn) i j*((fun _:Fin n=>(1:ℕ)) j:ℤ)=(gt n hn) j i*((fun _:Fin n=>(1:ℕ)) i:ℤ):=fun i j=>(by simp only[cu,fq,gt];by_cases h:i=j;{subst h;simp};{simp only[h,Ne.symm h,↓reduceIte,fo]});have ac5:1<=p6 v:=(by rcases (pQ v).mp hv with⟨i,j,pG,rfl⟩ |⟨i,rfl⟩ |⟨i,j,pG,rfl⟩;{rw[o4 pG];omega};{rw[o1 hn i];have:=i.isLt;omega};{rw[ny hn pG];have:=j.isLt;omega});generalize hH:(p6 v).toNat=H
 induction H using cO generalizing v with
 | ind H ih=>
  rcases (pQ v).mp hv with⟨i,j,pG,rfl⟩ |⟨i,rfl⟩ |⟨i,j,pG,rfl⟩;{have rg:=j.isLt;by_cases h1:i.val+1=j.val;{have vG:o3 i j=kU i:=(by ext t;simp only[o3,kU];by_cases hti:t=i;{subst t;grind};{have:t.val≠i.val:=fun h=>hti (bI h);split_ifs<;>omega});rw[vG,nS,uH];simp};{let k:Fin n:=⟨j.val-1,by omega⟩;have pN:oI (gt n hn) k (o3 i j)=o3 i ⟨j.val-1,by omega⟩:=(by ext t;dsimp only[oI];rw[iO hn];dsimp only[o3];by_cases htk:t=k;{subst t;grind};{have:t.val≠k.val:=fun h=>htk (bI h);simp only[htk,↓reduceIte];grind});rw[<-nW uH (by simpa using wB) k,pN];have uI:=o4 pG;have sc:=o4 (show i.val< (⟨j.val-1,by omega⟩:Fin n).val by dsimp;omega);have vH:(p6 (o3 i ⟨j.val-1,by omega⟩)).toNat< H:=(by rw[<-hH,uI,sc];dsimp;omega);have vI:1<=p6 (o3 i ⟨j.val-1,by omega⟩):=(by rw[sc];dsimp;omega);exact ih _ vH _ ((pQ _).mpr (inl ⟨i,⟨j.val-1,by omega⟩,by dsimp;omega,rfl⟩)) vI rfl}};{have wf:=i.isLt;by_cases h1:i.val=n-2;{have vG:o0 i=kU ⟨n-1,by omega⟩:=(by ext t;dsimp[o0,kU];by_cases ht:t=⟨n-1,by omega⟩;{subst ht;dsimp;split_ifs<;>omega};{have:t.val≠n-1:=fun h=>ht (bI h);have:=t.isLt;rw[gA ht];split_ifs<;>omega});rw[vG,nS,uH];simp};{let k:Fin n:=⟨n-1,by omega⟩;let i':Fin n:=⟨i.val,by omega⟩;let m':Fin n:=⟨n-2,by omega⟩;have pN:oI (gt n hn) k (o0 i)=o3 i' m':=(by ext t;dsimp only[oI];rw[iO hn];dsimp[o0,o3,i',m',k];by_cases htk:t=k;{subst t;grind};{have:t.val≠n-1:=fun h=>htk (bI h);have:=t.isLt;split_ifs<;>omega});rw[<-nW uH (by simpa using wB) k,pN];have uI:=o1 hn i;have sc:=o4 (show i'.val< m'.val by dsimp[i',m'];omega);have vH:(p6 (o3 i' m')).toNat< H:=(by rw[<-hH,uI,sc];dsimp[i',m'];omega);have vI:1<=p6 (o3 i' m'):=(by rw[sc];dsimp[i',m'];omega);exact ih _ vH _ ((pQ _).mpr (inl ⟨i',m',by dsimp[i',m'];omega,rfl⟩)) vI rfl}}
  {have rg:=j.isLt;by_cases hj2:j.val=n-2;{let k:Fin n:=⟨n-1,by omega⟩;let i':Fin n:=⟨i.val,by omega⟩;have pN:oI (gt n hn) k (nx i j)=o3 i' k:=(by ext t;dsimp only[oI];by_cases htk:t=k;{subst t;rw[gB rfl,iO hn,gD (by dsimp[k];omega),gD (by dsimp[k];omega)];have pw:nx i j k=1:=(by dsimp[nx,k];split_ifs<;>omega);have tG:nx i j ⟨n-3,by omega⟩=1:=(by dsimp[nx];split_ifs<;>omega);have z6:o3 i' k k=0:=(by dsimp[o3,i',k];split_ifs<;>omega);rw[pw,tG,z6];ring};{have:t.val≠n-1:=fun h=>htk (bI h);have:=t.isLt;rw[gA htk];dsimp[nx,o3,i',k];split_ifs<;>omega});rw[<-nW uH (by simpa using wB) k,pN];have uI:=ny hn pG;have sc:=o4 (show i'.val< k.val by dsimp[i',k];omega);have vH:(p6 (o3 i' k)).toNat< H:=(by rw[<-hH,uI,sc];dsimp[i',k];omega);have vI:1<=p6 (o3 i' k):=(by rw[sc];dsimp[i',k];omega);exact ih _ vH _ ((pQ _).mpr (inl ⟨i',k,by dsimp[i',k];omega,rfl⟩)) vI rfl};{let k:Fin n:=⟨j.val,by omega⟩;have hkv:k.val=j.val:=rfl;have pN:oI (gt n hn) k (nx i j)=nx i ⟨j.val+1,by omega⟩:=(by ext t;dsimp only[oI];by_cases htk:t=k;{subst t;rw[gB rfl,iO hn];have hk0:0< k.val:=(by omega);have qQ:nx i j k=2:=(by dsimp[nx];split_ifs<;>omega);have xb:nx i j ⟨k.val-1,by omega⟩=1:=(by dsimp[nx];split_ifs<;>omega);have z6:nx i ⟨j.val+1,by omega⟩ k=1:=(by dsimp[nx];split_ifs<;>omega);by_cases h1:k.val+3< n;{have S8:nx i j ⟨k.val+1,by omega⟩=2:=(by dsimp[nx];split_ifs<;>omega);rw[gC h1,gC hk0,qQ,xb,S8,z6];ring};{have h2:k.val+3=n:=(by omega);have qZ:nx i j ⟨n-2,by omega⟩=1:=(by dsimp[nx];split_ifs<;>omega);have pw:nx i j ⟨n-1,by omega⟩=1:=(by dsimp[nx];split_ifs<;>omega);rw[gD h1,gC h2,gC hk0,qQ,xb,qZ,pw,z6];ring}};{have:t.val≠k.val:=fun h=>htk (bI h);rw[gA htk];dsimp[nx];split_ifs<;>omega});rw[<-nW uH (by simpa using wB) k,pN];have uI:=ny hn pG;have sc:=ny hn (show i.val< (⟨j.val+1,by omega⟩:Fin (n-1)).val by dsimp;omega);have vH:(p6 (nx i ⟨j.val+1,by omega⟩)).toNat< H:=(by rw[<-hH,uI,sc];dsimp;omega);have vI:1<=p6 (nx i ⟨j.val+1,by omega⟩):=(by rw[sc];dsimp;omega);exact ih _ vH _ ((pQ _).mpr (inr (inr ⟨i,⟨j.val+1,by omega⟩,by dsimp;omega,rfl⟩))) vI rfl}}
def mi (n:ℕ) (hn:4<=n):gQ n (DT.cartan (.D n hn)):=by
 show gQ n (gt n hn);let pos:=nF n;have pQ:=nK (n:=n);have uH:∀k:Fin n,(gt n hn) k k=2:=fun k=>(by simp[gt]);have wB:∀i j:Fin n,(gt n hn) i j*((fun _:Fin n=>(1:ℕ)) j:ℤ)=(gt n hn) j i*((fun _:Fin n=>(1:ℕ)) i:ℤ):=fun i j=>(by simp only[cu,fq,gt];by_cases h:i=j;{subst h;simp};{simp only[h,Ne.symm h,↓reduceIte,fo]});have S9:∀v∈pos,∀k:Fin n,v≠kU k->oI (gt n hn) k v∈pos:= fun v hv k hne=>ni hn v hv k hne;have xc:∀v∈pos,nR (gt n hn) (fun _=>1) v=2:= fun v hv=>nV hn v hv;have wC:∀v∈oW n,nR (gt n hn) (fun _=>1) v=2:=(by intro v hv;rcases a4 hv with⟨k,_,rfl⟩;rw[nS,uH];simp)
 have Hj:∀k:ℕ,2<=k->k<=2*n-3->(mS pos k).card=if k<=n-1 then (n-k)+1+(k-1)/2 else (2*n-1-k)/2:=by
  intro k hk2 qG;let L1:=(mS pos k).filter (fun v=>v ⟨n-1,by omega⟩=0);let L2:=(mS pos k).filter (fun v=>v ⟨n-2,by omega⟩=0/\v ⟨n-1,by omega⟩=1);let L3:=(mS pos k).filter (fun v=>v ⟨n-2,by omega⟩=1/\v ⟨n-1,by omega⟩=1)
  have sn:Disjoint L1 L2:=aE fun v h1 h2=>by
   have:=(a0 h1).2;have:=(a0 h2).2.2;omega
  have Sa:Disjoint (L1∪L2) L3:=aE fun v s4 h3=>by
   have Hk:=(a0 h3).2;rcases aC s4 with h1 | h2
   ·
    have:=(a0 h1).2;omega
   ·
    have:=(a0 h2).2;omega
  have hu:L1∪L2∪L3=mS pos k:=(by ext v;simp only[L1,L2,L3,bS,bG];constructor;{rintro ((⟨h,_⟩ |⟨h,_⟩) |⟨h,_⟩)<;>exact h};{intro hv;rcases (pQ v).mp (a0 hv).1 with⟨i,j,pG,rfl⟩ |⟨i,rfl⟩ |⟨i,j,_,rfl⟩;{left;left;exact⟨hv,by simp only[o3,val_mk];split_ifs<;>omega⟩};{left;right;exact⟨hv,by simp only[o0,val_mk];split_ifs<;>omega,by simp only[o0,val_mk];split_ifs<;>omega⟩};{right;exact⟨hv,by simp only[nx,val_mk];split_ifs<;>omega,by simp only[nx,val_mk];split_ifs<;>omega⟩}})
  have tc:L1.card=if k<=n-1 then n-k else 0:=by
   split_ifs with hkn1
   ·
    have hbij:(range (n-k)).card=L1.card:=by
     refine bR (fun i hi=>o3 ⟨i,by have:=a8 hi;omega⟩ ⟨i+k,by have:=a8 hi;omega⟩) ?_ ?_ ?_;{intro i hi;have:=a8 hi;simp only[L1,mS,bG];refine⟨⟨(pQ _).mpr (inl ⟨⟨i,by omega⟩,⟨i+k,by omega⟩,by dsimp;omega,rfl⟩),by rw[o4 (by dsimp;omega)];dsimp;omega⟩,by simp only[o3,val_mk];split_ifs<;>omega⟩};{intro a ha b hb pF;have:=a8 ha;have:=a8 hb;rcases o5 (by dsimp;omega) (by dsimp;omega) pF with⟨e,_⟩;exact fh Fin.val e};{intro v hv;simp only[L1,mS,bG] at hv;rcases (pQ v).mp hv.1.1 with⟨i,j,pG,rfl⟩ |⟨i,rfl⟩ |⟨i,j,_,rfl⟩;{rw[o4 pG] at hv;have:=j.isLt;refine⟨i.val,a9 (by omega),by congr 1<;>exact bI (by dsimp;omega)⟩};{dsimp[o0] at hv;split_ifs at hv<;>omega};{dsimp[nx] at hv;split_ifs at hv<;>omega}}
    rw[<-hbij,dG]
   {rw[bm];ext v;simp only[L1,mS,bG,bf,ff];rintro⟨⟨hv,pb⟩,h0⟩;rcases (pQ v).mp hv with⟨i,j,pG,rfl⟩ |⟨i,rfl⟩ |⟨i,j,_,rfl⟩;{rw[o4 pG] at pb;have:=j.isLt;omega};{dsimp[o0] at h0;split_ifs at h0<;>omega};{dsimp[nx] at h0;split_ifs at h0<;>omega}}
  have wX:L2.card=if k<=n-1 then 1 else 0:=(by split_ifs with hkn1;{have pF:L2={o0 ⟨n-1-k,by omega⟩}:=(by ext v;simp only[L2,mS,bG,bX];constructor;{rintro⟨⟨hv,pb⟩,h0,h1⟩;rcases (pQ v).mp hv with⟨i,j,_,rfl⟩ |⟨i,rfl⟩ |⟨i,j,_,rfl⟩;{dsimp[o3] at h1;split_ifs at h1<;>omega};{rw[o1 hn i] at pb;congr 1;exact bI (by dsimp;have:=i.isLt;omega)};{dsimp[nx] at h0;split_ifs at h0<;>omega}};{rintro rfl;exact⟨⟨(pQ _).mpr (inr (inl ⟨⟨n-1-k,by omega⟩,rfl⟩)),by rw[o1 hn];dsimp;omega⟩,by simp only[o0,val_mk];split_ifs<;>omega,by simp only[o0,val_mk];split_ifs<;>omega⟩});rw[pF,cC]};{rw[bm];ext v;simp only[L2,mS,bG,bf,ff];rintro⟨⟨hv,pb⟩,h0,h1⟩;rcases (pQ v).mp hv with⟨i,j,_,rfl⟩ |⟨i,rfl⟩ |⟨i,j,_,rfl⟩;{dsimp[o3] at h1;split_ifs at h1<;>omega};{rw[o1 hn i] at pb;omega};{dsimp[nx] at h0;split_ifs at h0<;>omega}})
  have Sb:L3.card=if k<=n-1 then (k-1)/2 else (2*n-1-k)/2:=by
   let S:=2*n-2-k;let lo:=if k<=n-1 then n-k else 0;let pr:=if k<=n-1 then (k-1)/2 else (2*n-1-k)/2
   have hbij:(range pr).card=L3.card:=by
    refine bR (fun t ht=> nx ⟨lo+t,by have:=a8 ht;dsimp[lo,pr] at *;split_ifs at*<;>omega⟩ ⟨S-(lo+t),by have:=a8 ht;dsimp[S,lo,pr] at *;split_ifs at*<;>omega⟩) ?_ ?_ ?_;{intro t ht;have ht':=a8 ht;simp only[L3,mS,bG];have hlt:lo+t< S-(lo+t):=(by dsimp[S,lo,pr] at *;split_ifs at*<;>omega);refine⟨⟨(pQ _).mpr (inr (inr ⟨⟨lo+t,by dsimp[S,lo,pr] at *;split_ifs at*<;>omega⟩,⟨S-(lo+t),by dsimp[S,lo,pr] at *;split_ifs at*<;>omega⟩,hlt,rfl⟩)),by rw[ny hn hlt];dsimp[S,lo,pr] at *;split_ifs at*<;>omega⟩,by simp only[nx,val_mk];split_ifs<;>omega,by simp only[nx,val_mk];split_ifs<;>omega⟩}
    ·
     intro a ha b hb pF;have ha':=a8 ha;have tI:=a8 hb;rcases nz hn (by dsimp[S,lo,pr] at *;split_ifs at*<;>omega) (by dsimp[S,lo,pr] at *;split_ifs at*<;>omega) pF with⟨e,_⟩
     have:=fh Fin.val e;dsimp at this;omega
    {intro v hv;simp only[L3,mS,bG] at hv;rcases (pQ v).mp hv.1.1 with⟨i,j,_,rfl⟩ |⟨i,rfl⟩ |⟨i,j,pG,rfl⟩;{dsimp[o3] at hv;split_ifs at hv<;>omega};{dsimp[o0] at hv;split_ifs at hv<;>omega};{rw[ny hn pG] at hv;have:=j.isLt;refine⟨i.val-lo,a9 (by dsimp[S,lo,pr] at *;split_ifs at*<;>omega),?_⟩;congr 1<;>exact bI (by dsimp[S,lo,pr] at *;split_ifs at*<;>omega)}}
   rw[<-hbij,dG]
  rw[<-hu,be Sa,be sn,tc,wX,Sb];split_ifs<;>omega
 exact
  {
   pos:=pos
   d:=fun _=>1
   d_pos:=fun _=>Nat.one_pos
   d_symm:=by simpa using wB
   nonneg:=fun v hv t=>(by rcases (pQ v).mp hv with⟨i,j,_,rfl⟩ |⟨i,rfl⟩ |⟨i,j,_,rfl⟩;{simp only[o3,val_mk];split_ifs<;>omega};{simp only[o0,val_mk];split_ifs<;>omega};{simp only[nx,val_mk];split_ifs<;>omega})
   ht_pos:=fun v hv=>(by rcases (pQ v).mp hv with⟨i,j,pG,rfl⟩ |⟨i,rfl⟩ |⟨i,j,pG,rfl⟩;{rw[o4 pG];omega};{rw[o1 hn i];have:=i.isLt;omega};{rw[ny hn pG];have:=j.isLt;omega})
   simple_mem:=fun k=>by
    have vz:=k.isLt;by_cases hkn:k.val=n-1
    ·
     exact (pQ _).mpr (inr (inl ⟨⟨n-2,by omega⟩,by
      ext t;dsimp only[o0,kU];have:=t.isLt;by_cases htk:t=k;{subst t;rw[gB rfl];split_ifs<;>omega}
      ·
       have:t.val≠k.val:=fun h=>htk (bI h);rw[gA htk];split_ifs<;>omega⟩))
    ·
     exact (pQ _).mpr (inl ⟨k,⟨k.val+1,by omega⟩,by dsimp;omega,by
      ext t;dsimp only[o3,kU];have:=t.isLt;by_cases htk:t=k;{subst t;rw[gB rfl];split_ifs<;>omega}
      ·
       have:t.val≠k.val:=fun h=>htk (bI h);rw[gA htk];split_ifs<;>omega⟩)
   refl_closed:=S9
   hmax:=2*n-3
   hmax_pos:=by omega
   ht_le_hmax:=fun v hv=>(by rcases (pQ v).mp hv with⟨i,j,pG,rfl⟩ |⟨i,rfl⟩ |⟨i,j,pG,rfl⟩;{rw[o4 pG];have:=j.isLt;omega};{rw[o1 hn i];omega};{rw[ny hn pG];omega})
   exists_hmax:=⟨nx ⟨0,by omega⟩ ⟨1,by omega⟩,(pQ _).mpr (inr (inr ⟨⟨0,by omega⟩,⟨1,by omega⟩,by dsimp;omega,rfl⟩)),by rw[ny hn (by dsimp;omega)];dsimp;omega⟩
   layer_full_supp:=fun k hk2 qG m=>(by have ac6:=m.isLt;by_cases hkn1:k<=n-1;{by_cases hm:m.val=n-1;{refine⟨o0 ⟨n-1-k,by omega⟩,a3 ⟨(pQ _).mpr (inr (inl ⟨⟨n-1-k,by omega⟩,rfl⟩)),by rw[o1 hn];dsimp;omega⟩,by simp only[o0,val_mk];split_ifs<;>omega⟩};{let tJ:=min m.val (n-1-k);refine⟨o3 ⟨tJ,by omega⟩ ⟨tJ+k,by omega⟩,a3 ⟨(pQ _).mpr (inl ⟨⟨tJ,by omega⟩,⟨tJ+k,by omega⟩,by dsimp;omega,rfl⟩),by rw[o4 (by dsimp;omega)];dsimp;omega⟩,by dsimp[o3,tJ];split_ifs<;>omega⟩}};{refine⟨nx ⟨0,by omega⟩ ⟨2*n-2-k,by omega⟩,a3 ⟨(pQ _).mpr (inr (inr ⟨⟨0,by omega⟩,⟨2*n-2-k,by omega⟩,by dsimp;omega,rfl⟩)),by rw[ny hn (by dsimp;omega)];dsimp;omega⟩,by simp only[nx,val_mk];split_ifs<;>omega⟩})
   layer_len_symm:=fun k hk2 qG s=>(by dsimp only[mS];rw[nY _ _ _ 2 s (fun v hv=>xc v (bU _ _ hv)),nY _ _ _ 2 s (fun v hv=>xc v (bU _ _ hv)),nY _ _ _ 2 s wC,i3];split_ifs with hs2;{change (mS pos (k:ℤ)).card+(mS pos ((2*n-3+2-k:ℕ):ℤ)).card=n;rw[Hj k hk2 qG,Hj (2*n-3+2-k) (by omega) (by omega)];split_ifs<;>omega};{rfl})
   antichain_sig_le:=fun A hA s=>by
    classical
    rw[nY _ _ A 2 s (fun v hv=>xc v (hA.1 hv)),nY _ _ (oW n) 2 s wC,i3];split_ifs with hs2
    ·
     let Bq:=A.filter (fun v=>v ⟨n-2,by omega⟩=1/\v ⟨n-1,by omega⟩=0);let Br:=A.filter (fun v=>v ⟨n-2,by omega⟩=0/\v ⟨n-1,by omega⟩=1);let vJ:=A.filter (fun v=>v ⟨n-2,by omega⟩=v ⟨n-1,by omega⟩)
     have ac7:Bq.card<=1:=aY fun u hu v hv=>by
      rcases a0 hu with⟨rU,qe,Sc⟩;rcases a0 hv with⟨qF,pw,qQ⟩;rcases (nL hn u).mp (hA.1 rU) with⟨i,j,pG,rfl⟩ |⟨i,rfl⟩ |⟨i,rfl⟩ |⟨i,j,_,rfl⟩
      ·
       have:=nG hn i j pG;omega
      ·
       rcases (nL hn v).mp (hA.1 qF) with⟨i',j',xa,rfl⟩ |⟨i',rfl⟩ |⟨i',rfl⟩ |⟨i',j',_,rfl⟩
       ·
        have:=nG hn i' j' xa;omega
       {rw[ga hn hA rU qF]}
       ·
        have:=nH hn i';omega
       ·
        have:=nJ hn i' j';omega
      ·
       have:=nH hn i;omega
      ·
       have:=nJ hn i j;omega
     have ac8:Br.card<=1:=aY fun u hu v hv=>by
      rcases a0 hu with⟨rU,Sc,qe⟩;rcases a0 hv with⟨qF,qQ,pw⟩;rcases (nL hn u).mp (hA.1 rU) with⟨i,j,pG,rfl⟩ |⟨i,rfl⟩ |⟨i,rfl⟩ |⟨i,j,_,rfl⟩
      ·
       have:=nG hn i j pG;omega
      ·
       have:=nI hn i;omega
      ·
       rcases (nL hn v).mp (hA.1 qF) with⟨i',j',xa,rfl⟩ |⟨i',rfl⟩ |⟨i',rfl⟩ |⟨i',j',_,rfl⟩
       ·
        have:=nG hn i' j' xa;omega
       ·
        have:=nI hn i';omega
       {rw[gZ hn hA rU qF]}
       ·
        have:=nJ hn i' j';omega
      ·
       have:=nJ hn i j;omega
     have ac9:vJ.card<=n-2:=by
      let f:(Fin n->ℤ)->Fin (n-2):=fun v=> if h:∃i j:Fin (n-1),i.val< j.val/\(v=o3 ⟨i.val,by have:=i.isLt;omega⟩ ⟨j.val,by have:=j.isLt;omega⟩\/v=nx i j)
       then ⟨h.choose.val,by rcases h.choose_spec with⟨j,pG,_⟩;have:=j.isLt;omega⟩
       else ⟨0,by omega⟩
      have Hl:∀v∈vJ,∃i j:Fin (n-1),i.val< j.val/\(v=o3 ⟨i.val,by have:=i.isLt;omega⟩ ⟨j.val,by have:=j.isLt;omega⟩\/v=nx i j):=(by intro v hv;rcases a0 hv with⟨qF,pF⟩;rcases (nL hn v).mp (hA.1 qF) with⟨i,j,pG,rfl⟩ |⟨i,rfl⟩ |⟨i,rfl⟩ |⟨i,j,pG,rfl⟩;{exact⟨i,j,pG,inl rfl⟩};{dsimp[o3] at pF;have:=i.isLt;split_ifs at pF<;>omega};{dsimp[o0] at pF;split_ifs at pF<;>omega};{exact⟨i,j,pG,inr rfl⟩})
      have pl:Set.InjOn f (vJ:Set (Fin n->ℤ)):=fun u hu v hv pF=>by
       have qS:=Hl u hu;have r7:=Hl v hv;dsimp only[f] at pF;rw[gC qS,gC r7] at pF;have ad0:qS.choose.val=r7.choose.val:=(by simpa using fh Fin.val pF);rcases qS.choose_spec with⟨ju,Pu,s5 | s5⟩<;>rcases r7.choose_spec with⟨jv,Pv,s6 | s6⟩
       ·
        by_contra hne;rcases fj ju.val jv.val with pH | pH;{exact hA.2 u (a0 hu).1 v (a0 hv).1 hne (fun t=>by rw[s5,s6];dsimp[o3];split_ifs<;>omega)};{exact hA.2 v (a0 hv).1 u (a0 hu).1 (Ne.symm hne) (fun t=>by rw[s5,s6];dsimp[o3];split_ifs<;>omega)}
       {exfalso;have:=ju.isLt;have hn1:n-1< n:=(by omega);have Bt:u≠v:=fun h=>(by have h1:u ⟨n-1,hn1⟩=0:=(by rw[s5];dsimp[o3];split_ifs<;>omega);have h2:v ⟨n-1,hn1⟩=1:=(by rw[s6];dsimp[nx];split_ifs<;>omega);rw[h] at h1;omega);exact hA.2 u (a0 hu).1 v (a0 hv).1 Bt (fun t=>by rw[s5,s6];dsimp[o3,nx];split_ifs<;>omega)};{exfalso;have:=jv.isLt;have hn1:n-1< n:=(by omega);have Sd:v≠u:=fun h=>(by have h1:v ⟨n-1,hn1⟩=0:=(by rw[s6];dsimp[o3];split_ifs<;>omega);have h2:u ⟨n-1,hn1⟩=1:=(by rw[s5];dsimp[nx];split_ifs<;>omega);rw[h] at h1;omega);exact hA.2 v (a0 hv).1 u (a0 hu).1 Sd (fun t=>by rw[s5,s6];dsimp[o3,nx];split_ifs<;>omega)}
       ·
        by_contra hne;rcases fj ju.val jv.val with pH | pH;{exact hA.2 v (a0 hv).1 u (a0 hu).1 (Ne.symm hne) (fun t=>by rw[s5,s6];dsimp[nx];split_ifs<;>omega)};{exact hA.2 u (a0 hu).1 v (a0 hv).1 hne (fun t=>by rw[s5,s6];dsimp[nx];split_ifs<;>omega)}
      calc vJ.card=(vJ.image f).card:=(bZ pl).symm
       _<=(univ:O (Fin (n-2))).card:=c5 (bO _)
       _=n-2:=by simp
     have Se:A⊆Bq∪Br∪vJ:=fun v hv=>(by simp only[Bq,Br,vJ,bS,bG];rcases (nL hn v).mp (hA.1 hv) with⟨i,j,pG,rfl⟩ |⟨i,rfl⟩ |⟨i,rfl⟩ |⟨i,j,_,rfl⟩;{right;refine⟨hv,?_⟩;dsimp[o3];have:=j.isLt;split_ifs<;>omega};{left;left;refine⟨hv,?_,?_⟩<;>(dsimp[o3];have:=i.isLt;split_ifs<;>omega)};{left;right;refine⟨hv,?_,?_⟩<;>(dsimp[o0];split_ifs<;>omega)};{right;refine⟨hv,?_⟩;dsimp[nx];split_ifs<;>omega})
     have pH:=(c5 Se).trans ((fD _ _).trans (Nat.add_le_add_right (fD _ _) _));omega
    {exact le_rfl}
   antichain_sig_symm:=fun pO qg=>by
    classical
    have B1:∀s,s≠2->pO s=0:=fun s hs=>(by have h1:=qg s;rw[nY _ _ _ 2 s wC,gA hs] at h1;omega);have B2:∀s,s≠2->nX (gt n hn) (fun _=>1) (oW n) s-pO s=0:= fun s hs=>(by rw[nY _ _ _ 2 s wC,gA hs];omega);have xK:pO 2<=n:=(by have h1:=qg 2;rw[nY _ _ _ 2 2 wC,gB rfl,i3] at h1;exact h1);have xI:∀(f:ℤ->ℕ),(∀s,s≠2->f s=0)->(pos.powerset.filter (fun A=>gp (m6 pos A/\∀s:ℤ,nX (gt n hn) (fun _=>1) A s=f s))).card=((nF n).powerset.filter (fun A=>gp (m6 (nF n) A/\A.card=f 2))).card:=(by intro f sb;congr 1;ext A;simp only[bG,bP,fZ];constructor;{rintro⟨pK,pS,tO⟩;have h2:=tO 2;rw[nY _ _ A 2 2 (fun v hv=>xc v (pK hv)),gB rfl] at h2;exact⟨pK,pS,h2⟩};{rintro⟨pK,pS,hcard⟩;refine⟨pK,pS,fun s=>?_⟩;rw[nY _ _ A 2 s (fun v hv=>xc v (pK hv))];split_ifs with hs2;{subst hs2;exact hcard};{exact (sb s hs2).symm}});rw[xI pO B1,xI _ B2];rw[nY _ _ _ 2 2 wC,gB rfl,i3];rw[gR hn xK,gR hn (by omega:n-pO 2<=n),gX hn xK,gX hn (by omega:n-pO 2<=n)]
    exact gY hn xK }
end C
namespace E
open K C
def hG:Matrix (Fin 2) (Fin 2) ℤ:=DT.cartan .G2
def h9:Matrix (Fin 4) (Fin 4) ℤ:=DT.cartan .F4
def gu:Matrix (Fin 6) (Fin 6) ℤ:=DT.cartan .E6
def gw:Matrix (Fin 7) (Fin 7) ℤ:=DT.cartan .E7
def h7:Matrix (Fin 8) (Fin 8) ℤ:=DT.cartan .E8
lemma hF:h9=![![2,-1,0,0],![-1,2,-2,0],![0,-1,2,-1],![0,0,-1,2]]:=by ext i j;fin_cases i<;>fin_cases j<;>rfl
lemma gv:gu=![![2,-1,0,0,0,0],![-1,2,-1,0,0,0],![0,-1,2,-1,0,-1],![0,0,-1,2,-1,0],![0,0,0,-1,2,0],![0,0,-1,0,0,2]]:=by ext i j;fin_cases i<;>fin_cases j<;>rfl
lemma gz:gw=![![2,-1,0,0,0,0,0],![-1,2,-1,0,0,0,0],![0,-1,2,-1,0,0,-1],![0,0,-1,2,-1,0,0],![0,0,0,-1,2,-1,0],![0,0,0,0,-1,2,0],![0,0,-1,0,0,0,2]]:=by ext i j;fin_cases i<;>fin_cases j<;>rfl
lemma h8:h7=![![2,-1,0,0,0,0,0,0],![-1,2,-1,0,0,0,0,0],![0,-1,2,-1,0,0,0,-1],![0,0,-1,2,-1,0,0,0],![0,0,0,-1,2,-1,0,0],![0,0,0,0,-1,2,-1,0],![0,0,0,0,0,-1,2,0],![0,0,-1,0,0,0,0,2]]:=by ext i j;fin_cases i<;>fin_cases j<;>rfl
def oK:List ℕ->Bool
 | []=>true
 | [_]=>true
 | x::y::r=>decide (x< y)&&oK (y::r)
def o9:ℕ->List ℕ->List ℕ->List ℕ
 | 0,xs,_=>xs
 | _+1,[],_=>[]
 | _+1,xs,[]=>xs
 | f+1,x::xs,y::ys=>
  if x==y then o9 f xs ys
  else if x< y then x::o9 f xs (y::ys)
  else o9 f (x::xs) ys
def o8 (xs ys:List ℕ):List ℕ:=o9 (xs.length+ys.length) xs ys
def oH:ℕ->List ℕ->List ℕ->List ℕ
 | 0,_,_=>[]
 | _+1,[],_=>[]
 | _+1,_,[]=>[]
 | f+1,x::xs,y::ys=>
  if x==y then x::oH f xs ys
  else if x< y then oH f xs (y::ys)
  else oH f (x::xs) ys
def oG (xs ys:List ℕ):List ℕ:=oH (xs.length+ys.length) xs ys
def oP:ℕ->List ℕ->List ℕ->Bool
 | 0,[],_=>true
 | 0,_::_,_=>false
 | _+1,[],_=>true
 | _+1,_::_,[]=>false
 | f+1,x::xs,y::ys=>
  if x==y then oP f xs ys else if x< y then false else oP f (x::xs) ys
def oO (xs ys:List ℕ):Bool:=oP (xs.length+ys.length) xs ys
def oB:ℕ->List ℕ->List ℕ->Bool
 | 0,_,_=>false
 | _+1,[],_=>true
 | _+1,_,[]=>true
 | f+1,x::xs,y::ys=>
  if x==y then false else if x< y then oB f xs (y::ys) else oB f (x::xs) ys
def oA (xs ys:List ℕ):Bool:=oB (xs.length+ys.length+1) xs ys
def oU:ℕ->List ℕ->List ℕ->List ℕ
 | 0,xs,ys=>xs++ys
 | _+1,[],ys=>ys
 | _+1,xs,[]=>xs
 | f+1,x::xs,y::ys=>
  if x==y then x::oU f xs ys
  else if x< y then x::oU f xs (y::ys)
  else y::oU f (x::xs) ys
def oT (xs ys:List ℕ):List ℕ:=oU (xs.length+ys.length) xs ys
def oE:List ℕ->ℕ->List ℕ->Bool
 | x::xs,p,ys=>(x==p)&&(xs==ys)
 | [],_,_=>false
lemma oN {x:ℕ} {xs:List ℕ} (h:oK (x::xs)=true):oK xs=true:=by
 cases xs with
 | nil=>rfl
 | cons y r=>simp only[oK,bN] at h;exact h.2
lemma oL {x:ℕ} {xs:List ℕ} (h:oK (x::xs)=true):∀y∈xs,x< y:=by
 induction xs generalizing x with
 | nil=>intro _ hy;cases hy
 | cons y r ih=>
  simp only[oK,bN,fZ] at h;intro z hz;rcases an hz with rfl | z7;{exact h.1};{exact fz h.1 (ih h.2 z z7)}
lemma oM:∀{xs:List ℕ},oK xs=true->xs.Nodup
 | [],_=>e7
 | x::xs,h=>ak ⟨fun hx=>g0 x (oL h x hx),oM (oN h)⟩
lemma mY:∀f xs ys,xs.length+ys.length<=f->oK xs=true->oK ys=true->∀a,a∈o9 f xs ys↔a∈xs/\a∉ys:=by
 intro f;induction f with
 | zero=>intro xs ys ph _ _ a;cases xs<;>simp_all [o9]
 | succ f ih=>
  intro xs ys ph q0 q9 a
  cases xs with | nil=>simp[o9] | cons x xs=>
  cases ys with | nil=>simp[o9] | cons y ys=>
  dsimp only[o9];by_cases hxy:x=y;{subst hxy;simp only[beq_self_eq_true,↓reduceIte];rw[ih xs ys (by simp at ph ⊢;omega) (oN q0) (oN q9)];simp only[bl,gE];exact⟨fun⟨ha,py⟩=>⟨inr ha,fun h=>g0 x (h▸oL q0 a ha),py⟩,fun⟨h,hne,py⟩=>⟨h.elim (fun h=>ft h hne) id,py⟩⟩}
  ·
   rw[gA (by simp[fb hxy])];by_cases hlt:x< y;{rw[gB hlt];simp only[bl];rw[ih xs (y::ys) (by simp at ph ⊢;omega) (oN q0) q9];simp only[bl,gE];exact⟨fun h=>h.elim (by rintro rfl;exact⟨inl rfl,fm hlt,fun hx=>g0 a (fz hlt (oL q9 a hx))⟩) (fun⟨ha,py⟩=>⟨inr ha,py⟩),fun⟨h,Sf,py⟩=>h.elim inl (fun ha=>inr ⟨ha,Sf,py⟩)⟩}
   ·
    rw[gA hlt];rw[ih (x::xs) ys (by simp at ph ⊢;omega) q0 (oN q9)];simp only[bl,gE]
    exact⟨fun⟨ha,py⟩=>⟨ha,fun h=>by rcases ha with h1 | h2;{ omega };{ exact ft (oL q0 y (h▸h2)) (by omega) },py⟩,fun⟨ha,_,py⟩=>⟨ha,py⟩⟩
lemma mX {xs ys:List ℕ} (q0:oK xs=true) (q9:oK ys=true) (a:ℕ): a∈o8 xs ys↔a∈xs/\a∉ys:=mY _ xs ys le_rfl q0 q9 a
lemma ma:∀f xs ys,xs.length+ys.length<=f->oK xs=true->oK ys=true->∀a,a∈oH f xs ys↔a∈xs/\a∈ys:=by
 intro f;induction f with
 | zero=>intro xs ys ph _ _ a;cases xs<;>simp_all [oH]
 | succ f ih=>
  intro xs ys ph q0 q9 a
  cases xs with | nil=>simp[oH] | cons x xs=>
  cases ys with | nil=>simp[oH] | cons y ys=>
  dsimp only[oH];by_cases hxy:x=y;{subst hxy;simp only[beq_self_eq_true,↓reduceIte,bl];rw[ih xs ys (by simp at ph ⊢;omega) (oN q0) (oN q9)];exact⟨fun h=>h.elim (fun h=>⟨inl h,inl h⟩) (fun⟨h1,h2⟩=>⟨inr h1,inr h2⟩),fun⟨h1,h2⟩=>h1.elim inl (fun ha=>h2.elim inl (fun hb=>inr ⟨ha,hb⟩))⟩}
  ·
   rw[gA (by simp[fb hxy])];by_cases hlt:x< y
   ·
    rw[gB hlt];rw[ih xs (y::ys) (by simp at ph ⊢;omega) (oN q0) q9];simp only[bl]
    exact⟨fun⟨h1,h2⟩=>⟨inr h1,h2⟩,fun⟨h1,h2⟩=>⟨h1.elim (fun h=>by
     subst h;rcases h2 with h2 | h2;{ omega };{ exact ft (oL q9 a h2) (by omega) }) id,h2⟩⟩
   ·
    rw[gA hlt];rw[ih (x::xs) ys (by simp at ph ⊢;omega) q0 (oN q9)];simp only[bl]
    exact⟨fun⟨h1,h2⟩=>⟨h1,inr h2⟩,fun⟨h1,h2⟩=>⟨h1,h2.elim (fun h=>by
     subst h;rcases h1 with h1 | h1;{ omega };{ exact ft (oL q0 a h1) (by omega) }) id⟩⟩
lemma mZ {xs ys:List ℕ} (q0:oK xs=true) (q9:oK ys=true) (a:ℕ): a∈oG xs ys↔a∈xs/\a∈ys:=ma _ xs ys le_rfl q0 q9 a
lemma oQ:∀f xs ys,xs.length+ys.length<=f->oK xs=true->oK ys=true->oP f xs ys=true->∀a,a∈xs->a∈ys:=by
 intro f;induction f with
 | zero=>intro xs ys ph _ _ _ a ha;cases xs<;>simp_all
 | succ f ih=>
  intro xs ys ph q0 q9 pK a ha
  cases xs with | nil=>cases ha | cons x xs=>
  cases ys with | nil=>simp[oP] at pK | cons y ys=>
  dsimp only[oP] at pK;by_cases hxy:x=y;{subst hxy;simp only[beq_self_eq_true,↓reduceIte] at pK;exact (an ha).elim (fun h=>h▸e4) (fun ha'=>eZ _ (ih xs ys (by simp at ph ⊢;omega) (oN q0) (oN q9) pK a ha'))};{rw[gA (by simp[fb hxy])] at pK;by_cases hlt:x< y;{rw[gB hlt] at pK;cases pK};{rw[gA hlt] at pK;exact eZ _ (ih (x::xs) ys (by simp at ph ⊢;omega) q0 (oN q9) pK a ha)}}
lemma oR {xs ys:List ℕ} (q0:oK xs=true) (q9:oK ys=true) (h:oO xs ys=true):∀a,a∈xs->a∈ys:=oQ _ xs ys le_rfl q0 q9 h
lemma oC:∀f xs ys,xs.length+ys.length< f->oK xs=true->oK ys=true->oB f xs ys=true->∀a,a∈xs->a∉ys:=by
 intro f;induction f with
 | zero=>intro _ _ ph;omega
 | succ f ih=>
  intro xs ys ph q0 q9 hd a ha
  cases xs with | nil=>cases ha | cons x xs=>
  cases ys with | nil=>simp | cons y ys=>
  dsimp only[oB] at hd;by_cases hxy:x=y;{subst hxy;simp at hd}
  ·
   rw[gA (by simp[fb hxy])] at hd;by_cases hlt:x< y
   ·
    rw[gB hlt] at hd;rcases an ha with rfl | ha';{simp only[bl,gE];exact⟨fm hlt,fun hx=>g0 a (fz hlt (oL q9 a hx))⟩};{exact ih xs (y::ys) (by simp at ph ⊢;omega) (oN q0) q9 hd a ha'}
   {rw[gA hlt] at hd;simp only[bl,gE];refine⟨?_,ih (x::xs) ys (by simp at ph ⊢;omega) q0 (oN q9) hd a ha⟩;rintro rfl;rcases an ha with h1 | h2;{omega};{exact ft (oL q0 a h2) (by omega)}}
lemma oD {xs ys:List ℕ} (q0:oK xs=true) (q9:oK ys=true) (h:oA xs ys=true):∀a,a∈xs->a∉ys:=oC _ xs ys (by omega) q0 q9 h
lemma mc:∀f xs ys,xs.length+ys.length<=f->oK xs=true->oK ys=true->∀a,a∈oU f xs ys↔a∈xs\/a∈ys:=by
 intro f;induction f with
 | zero=>intro xs ys ph _ _ a;cases xs<;>cases ys<;>simp_all [oU]
 | succ f ih=>
  intro xs ys ph q0 q9 a
  cases xs with | nil=>simp[oU] | cons x xs=>
  cases ys with | nil=>simp[oU] | cons y ys=>
  dsimp only[oU];by_cases hxy:x=y;{subst hxy;simp only[beq_self_eq_true,↓reduceIte,bl];rw[ih xs ys (by simp at ph ⊢;omega) (oN q0) (oN q9)];tauto};{rw[gA (by simp[fb hxy])];by_cases hlt:x< y;{rw[gB hlt];simp only[bl];rw[ih xs (y::ys) (by simp at ph ⊢;omega) (oN q0) q9];simp only[bl];tauto};{rw[gA hlt];simp only[bl];rw[ih (x::xs) ys (by simp at ph ⊢;omega) q0 (oN q9)];simp only[bl];tauto}}
lemma mb {xs ys:List ℕ} (q0:oK xs=true) (q9:oK ys=true) (a:ℕ): a∈oT xs ys↔a∈xs\/a∈ys:=mc _ xs ys le_rfl q0 q9 a
lemma oF {xs ys:List ℕ} {p:ℕ} (q0:oK xs=true) (he:oE xs p ys=true):p∈xs/\∀a,a∈ys↔a∈xs/\a≠p:=by
 cases xs with
 | nil=>simp[oE] at he
 | cons x r=>
  simp only[oE,bN,fa] at he;rcases he with⟨rfl,rfl⟩;refine⟨e4,fun a=>?_⟩;simp only[bl];exact⟨fun ha=>⟨inr ha,ne_of_gt (oL q0 a ha)⟩,fun⟨h,hne⟩=>h.elim (fun h=>ft h hne) id⟩
lemma i2 {m:ℕ} {xs:List ℕ} (pa:xs.Nodup) (hlt:∀a∈xs,a< m): (univ.filter (fun i:Fin m=>i.val∈xs)).card=xs.length:=by rw[<-ct pa];refine bR (fun i _=>i.val) (fun i hi=>aK (a0 hi).2) (fun _ _ _ _ h=>bI h) (fun a ha=>let Hm:=aJ ha;⟨⟨a,hlt a Hm⟩,a3 ⟨bH _,Hm⟩,rfl⟩)
def mN:List ℤ->List ℤ->Bool
 | x::xs,y::ys=>if x< y then true else if x==y then mN xs ys else false
 | _,_=>false
def lZ (u v:List ℤ):Bool:=
 let su:=u.foldl (·+·) 0;let sv:=v.foldl (·+·) 0
 if su< sv then true else if su==sv then mN u v else false
lemma mO:∀u,mN u u=false
 | []=>rfl
 | x::xs=>by simp only[mN,g0,↓reduceIte,beq_self_eq_true];exact mO xs
lemma mP:∀{u v w},mN u v=true->mN v w=true->mN u w=true
 | x::xs,y::ys,z::zs,h1,h2=>by
  dsimp only[mN] at h1 h2 ⊢;by_cases hxy:x< y;{by_cases hyz:y< z;{rw[gB (fz hxy hyz)]};{rw[gA hyz] at h2;by_cases hye:y=z;{subst hye;rw[gB hxy]};{rw[gA (by simp[fb hye])] at h2;cases h2}}};{rw[gA hxy] at h1;by_cases hxe:x=y;{subst hxe;simp only[beq_self_eq_true,↓reduceIte] at h1;by_cases hyz:x< z;{rw[gB hyz]};{rw[gA hyz] at h2 ⊢;by_cases hze:x=z;{subst hze;simp only[beq_self_eq_true,↓reduceIte] at h2 ⊢;exact mP h1 h2};{rw[gA (by simp[fb hze])] at h2;cases h2}}};{rw[gA (by simp[fb hxe])] at h1;cases h1}}
 | [],_,_,h,_ | _::_,[],_,h,_ | _::_,_::_,[],_,h=>by cases h
lemma lc {u v w:List ℤ} (h1:lZ u v=true) (h2:lZ v w=true):lZ u w=true:=by dsimp only[lZ] at h1 h2 ⊢;set su:=u.foldl (·+·) 0;set sv:=v.foldl (·+·) 0;set sw:=w.foldl (·+·) 0;by_cases h1lt:su< sv;{by_cases h2lt:sv< sw;{rw[gB (fz h1lt h2lt)]};{rw[gA h2lt] at h2;by_cases h2eq:sv=sw;{rw[<-h2eq,gB h1lt]};{rw[gA (by simp[fb h2eq])] at h2;cases h2}}};{rw[gA h1lt] at h1;by_cases h1eq:su=sv;{rw[h1eq] at h1 ⊢;simp only[beq_self_eq_true,↓reduceIte] at h1;by_cases h2lt:sv< sw;{rw[gB h2lt]};{rw[gA h2lt] at h2 ⊢;by_cases h2eq:sv=sw;{rw[h2eq] at h2 ⊢;simp only[beq_self_eq_true,↓reduceIte] at h2 ⊢;exact mP h1 h2};{rw[gA (by simp[fb h2eq])] at h2;cases h2}}};{rw[gA (by simp[fb h1eq])] at h1;cases h1}}
lemma lb (u:List ℤ):lZ u u=false:=by dsimp only[lZ];simp only[g0,↓reduceIte,beq_self_eq_true,mO]
lemma la {f:ℕ->List ℤ} {m:ℕ} (pN:∀i,i+1< m->lZ (f i) (f (i+1))=true) {a b:Fin m} (pF:f a.val=f b.val):a=b:=by
 have vK:∀{x y},x< y->y< m->lZ (f x) (f y)=true:=by
  intro x y hxy Sg;obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_lt hxy
  induction d with
  | zero=>exact pN x Sg
  | succ d ih=>rw[show x+(d+1)+1=x+d+1+1 by omega];exact lc (ih (by omega) (by omega)) (pN (x+d+1) (by omega))
 by_contra hne;rcases lt_or_gt_of_ne (c6 hne) with hlt | hgt;{have h1:=vK hlt b.isLt;rw[pF,lb] at h1;cases h1};{have h1:=vK hgt a.isLt;rw[pF,lb] at h1;cases h1}
lemma mR {n:ℕ} {p:ℕ->Bool} (h:(List.range n).all p=true):∀i< n,p i=true:=fun i hi=>b4 h i (b7 hi)
def mI:List ℤ->List ℤ->Bool
 | x::xs,y::ys=>decide (x<=y)&&mI xs ys
 | [],[]=>true
 | _,_=>false
lemma mJ {r:ℕ} {u v:List ℤ} (hu:u.length=r) (hv:v.length=r): mI u v=true↔∀t:Fin r,u.getD t.val 0<=v.getD t.val 0:=by
 induction r generalizing u v with
 | zero=>cases u<;>cases v<;>simp_all [mI]
 | succ r ih=>
  cases u with | nil=>simp at hu | cons x xs=>
  cases v with | nil=>simp at hv | cons y ys=>
  simp only[mI,bN,fZ];rw[ih (by simp at hu;omega) (by simp at hv;omega)];exact⟨fun⟨h1,h2⟩ t=>Fin.cases h1 h2 t,fun hall=>⟨hall 0,fun t=>hall t.succ⟩⟩
def lQ:Fin 6->(Fin 2->ℤ)
 | 0=>![1,0] | 1=>![0,1] | 2=>![1,1] | 3=>![2,1] | 4=>![3,1] | 5=>![3,2]
def lP:Fin 2->ℕ:=![1,3]
def nN:O (Fin 2->ℤ):=univ.image lQ
lemma lR:Injective lQ:=by decide
lemma lU:∀i:Fin 6,nR hG lP (lQ i)=if i.val=0\/i.val=2\/i.val=3 then 2 else 6:=by decide
lemma lT:∀A:O (Fin 6),(∀u∈A,∀v∈A,u≠v->¬∀t:Fin 2,lQ u t<=lQ v t)→ (A.filter (fun u=>u.val=0\/u.val=2\/u.val=3)).card<=1/\(A.filter (fun u=>¬(u.val=0\/u.val=2\/u.val=3))).card<=1:=by decide
lemma lS:∀s l:Fin 2,(univ.filter (fun A:O (Fin 6)=> (∀u∈A,∀v∈A,u≠v->¬∀t:Fin 2,lQ u t<=lQ v t)/\(A.filter (fun u=>u.val=0\/u.val=2\/u.val=3)).card=s.val/\(A.filter (fun u=>¬(u.val=0\/u.val=2\/u.val=3))).card=l.val)).card=(univ.filter (fun A:O (Fin 6)=> (∀u∈A,∀v∈A,u≠v->¬∀t:Fin 2,lQ u t<=lQ v t)/\(A.filter (fun u=>u.val=0\/u.val=2\/u.val=3)).card=1-s.val/\(A.filter (fun u=>¬(u.val=0\/u.val=2\/u.val=3))).card=1-l.val)).card:=by decide
lemma lV (B:O (Fin 6)) (s:ℤ): nX hG lP (B.image lQ) s=if s=2 then (B.filter (fun u=>u.val=0\/u.val=2\/u.val=3)).card else if s=6 then (B.filter (fun u=>¬(u.val=0\/u.val=2\/u.val=3))).card else 0:=by dsimp only[nX];rw[el,bg _ lR];split_ifs with h2 h6;{subst h2;congr 1;ext u;simp only[bG,lU];exact and_congr_right fun _=>(by decide:∀x:Fin 6,(if x.val=0\/x.val=2\/x.val=3 then (2:ℤ) else 6)=2↔x.val=0\/x.val=2\/x.val=3) u};{subst h6;congr 1;ext u;simp only[bG,lU];exact and_congr_right fun _=>(by decide:∀x:Fin 6,(if x.val=0\/x.val=2\/x.val=3 then (2:ℤ) else 6)=6↔¬(x.val=0\/x.val=2\/x.val=3)) u};{rw[bm,d5];intro u _;rw[lU];split_ifs<;>omega}
lemma lW (s:ℤ): nX hG lP (oW 2) s=(if s=2 then 1 else 0)+(if s=6 then 1 else 0):=by
 have hS:oW 2=({0,1}:O (Fin 6)).image lQ:=by
  ext v;simp only[oW,bM,bH,fc,bx,bX]
  exact⟨fun⟨j,hj⟩=>by subst hj;fin_cases j<;>[exact⟨0,inl rfl,by decide⟩;exact⟨1,inr rfl,by decide⟩],
      fun⟨i,hi,hv⟩=>by subst hv;rcases hi with rfl | rfl;{ exact⟨0,by decide⟩ };{ exact⟨1,by decide⟩ }⟩
 rw[hS,lV];split_ifs<;>first | omega | decide | rfl
def mo:gQ 2 (DT.cartan .G2):=by
 show gQ 2 hG;exact
 {
  pos:=nN,d:=lP,d_pos:=by decide,d_symm:=by decide
  nonneg:=fun v hv=>by rcases a4 hv with⟨i,_,rfl⟩;revert i;decide
  ht_pos:=fun v hv=>by rcases a4 hv with⟨i,_,rfl⟩;revert i;decide
  simple_mem:=fun k=>by fin_cases k<;>[exact a5 ⟨0,bH _,by decide⟩;exact a5 ⟨1,bH _,by decide⟩]
  refl_closed:=fun v hv k hne=>(by rcases a4 hv with⟨i,_,rfl⟩;have h:∀(i:Fin 6) (k:Fin 2),lQ i≠kU k->∃j:Fin 6,oI hG k (lQ i)=lQ j:=(by decide);rcases h i k hne with⟨j,hj⟩;rw[hj];exact bc _ (bH j))
  hmax:=5,hmax_pos:=by decide
  ht_le_hmax:=fun v hv=>by rcases a4 hv with⟨i,_,rfl⟩;revert i;decide
  exists_hmax:=⟨lQ 5,bc _ (bH 5),by decide⟩
  layer_full_supp:=fun k hk2 Sh i=>(by have hk:k=2\/k=3\/k=4\/k=5:=(by omega);rcases hk with rfl | rfl | rfl | rfl;{exact⟨lQ 2,a3 ⟨bc _ (bH 2),by decide⟩,by fin_cases i<;>decide⟩};{exact⟨lQ 3,a3 ⟨bc _ (bH 3),by decide⟩,by fin_cases i<;>decide⟩};{exact⟨lQ 4,a3 ⟨bc _ (bH 4),by decide⟩,by fin_cases i<;>decide⟩};{exact⟨lQ 5,a3 ⟨bc _ (bH 5),by decide⟩,by fin_cases i<;>decide⟩})
  layer_len_symm:=fun k hk2 Sh s=>by
   rw[lW];have rj:∀(m:ℕ) (pP:Fin 6),(∀j:Fin 6,p6 (lQ j)=(m:ℤ)↔j=pP)→ mS nN (m:ℤ)=({pP}:O (Fin 6)).image lQ:=(by intro m pP vL;ext v;simp only[mS,nN,bG,bM,bH,fc,bX];exact⟨fun⟨⟨j,hj⟩,pb⟩=>⟨pP,rfl,by rw[<-hj,(vL j).mp (hj.symm▸pb)]⟩,by rintro⟨j,hj,rfl⟩;subst hj;exact⟨⟨j,rfl⟩,(vL j).mpr rfl⟩⟩);have hk:k=2\/k=3\/k=4\/k=5:=(by omega);rcases hk with rfl | rfl | rfl | rfl;{rw[rj 2 2 (by decide),show (5+2-2:ℕ)=5 from rfl,rj 5 5 (by decide),lV,lV];split_ifs<;>first | omega | decide};{rw[rj 3 3 (by decide),show (5+2-3:ℕ)=4 from rfl,rj 4 4 (by decide),lV,lV];split_ifs<;>first | omega | decide};{rw[rj 4 4 (by decide),show (5+2-4:ℕ)=3 from rfl,rj 3 3 (by decide),lV,lV];split_ifs<;>first | omega | decide};{rw[rj 5 5 (by decide),show (5+2-5:ℕ)=2 from rfl,rj 2 2 (by decide),lV,lV];split_ifs<;>first | omega | decide}
  antichain_sig_le:=fun A hA s=>by
   classical
   let B:O (Fin 6):=univ.filter (fun u=>lQ u∈A);have qs:B.image lQ=A:=(by ext v;simp only[B,bM,bG,bH,fc];exact⟨fun⟨u,hu,hv⟩=>hv▸hu,fun hv=>by rcases a4 (hA.1 hv) with⟨u,_,rfl⟩;exact⟨u,hv,rfl⟩⟩);have pH:=lT B (fun u hu v hv hne=>hA.2 _ (a0 hu).2 _ (a0 hv).2 (fun h=>hne (lR h)));rw[<-qs,lV,lW];split_ifs<;>omega
  antichain_sig_symm:=fun pO qg=>by
   classical
   have Bu:pO 2<=1:=(by have:=qg 2;rw[lW] at this;simp at this;omega);have ad1:pO 6<=1:=(by have:=qg 6;rw[lW] at this;simp at this;omega);have h0:∀s,s≠2->s≠6->pO s=0:=fun s h2 h6=>(by have:=qg s;rw[lW,gA h2,gA h6] at this;omega);have uh:∀s,s≠2->s≠6->nX hG lP (oW 2) s-pO s=0:=fun s h2 h6=>(by rw[lW,gA h2,gA h6];omega);have sd:∀(f:ℤ->ℕ),(∀s,s≠2->s≠6->f s=0)->(nN.powerset.filter (fun A=>gp (m6 nN A/\∀s:ℤ,nX hG lP A s=f s))).card=(univ.filter (fun B:O (Fin 6)=> (∀u∈B,∀v∈B,u≠v->¬∀t:Fin 2,lQ u t<=lQ v t)/\(B.filter (fun u=>u.val=0\/u.val=2\/u.val=3)).card=f 2/\(B.filter (fun u=>¬(u.val=0\/u.val=2\/u.val=3))).card=f 6)).card:=(by intro f sb;symm;refine bR (fun B _=>B.image lQ) ?_ (fun uE _ uF _ pF=>by ext u;simpa[lR.eq_iff] using ac pF (lQ u)) ?_;{intro B hB;simp only[bG,bH,fc] at hB;rcases hB with⟨pS,hs2,Si⟩;simp only[bG,bP,fZ];have pK:B.image lQ⊆nN:=dH (bO B);refine⟨pK,⟨pK,fun x hx y hy hne=>?_⟩,fun s=>?_⟩;{rcases a4 hx with⟨u,hu,rfl⟩;rcases a4 hy with⟨v,hv,rfl⟩;exact pS u hu v hv (fun h=>hne (by subst h;rfl))};{rw[lV];split_ifs with h2 h6;{ subst h2;exact hs2 };{ subst h6;exact Si };{ exact (sb s h2 h6).symm }}};{intro A hA;simp only[bG,bP,fZ] at hA;rcases hA with⟨pK,⟨_,pS⟩,tO⟩;let B:O (Fin 6):=univ.filter (fun u=>lQ u∈A);have qs:B.image lQ=A:=(by ext v;simp only[B,bM,bG,bH,fc];exact⟨fun⟨u,hu,hv⟩=>hv▸hu,fun hv=>by rcases a4 (pK hv) with⟨u,_,rfl⟩;exact⟨u,hv,rfl⟩⟩);refine⟨B,a3 ⟨bH _,fun u hu v hv hne=>pS _ (a0 hu).2 _ (a0 hv).2 (fun h=>hne (lR h)),?_,?_⟩,qs⟩;{have h2:=tO 2;rw[<-qs,lV,gB rfl] at h2;exact h2};{have h6:=tO 6;rw[<-qs,lV,gA (by decide),gB rfl] at h6;exact h6}});rw[sd pO h0,sd _ uh,show nX hG lP (oW 2) 2-pO 2=1-pO 2 by rw[lW];simp,show nX hG lP (oW 2) 6-pO 6=1-pO 6 by rw[lW];simp]
   exact lS ⟨pO 2,by omega⟩ ⟨pO 6,by omega⟩ }
def b4N (i m:ℕ) (r:List ℕ):List ℕ:=match m%16 with
 | 0=>r | 1=>i::r | 2=>(i+1)::r | 3=>i::(i+1)::r
 | 4=>(i+2)::r | 5=>i::(i+2)::r | 6=>(i+1)::(i+2)::r | 7=>i::(i+1)::(i+2)::r
 | 8=>(i+3)::r | 9=>i::(i+3)::r | 10=>(i+1)::(i+3)::r | 11=>i::(i+1)::(i+3)::r
 | 12=>(i+2)::(i+3)::r | 13=>i::(i+2)::(i+3)::r | 14=>(i+1)::(i+2)::(i+3)::r | _=>i::(i+1)::(i+2)::(i+3)::r
def bL:ℕ->ℕ->ℕ->List ℕ | _,_,0=>[] | 0,_,_=>[] | k+1,i,m=>b4N i m (bL k (i+4) (m/16))
def kv:List ℕ:=[0x248009048240001008040200,0x91289488089249288049088,0x51a5195114d12d1491291489]
def ku (i:ℕ):List ℤ:=let m:=kv.getD (i/8) 0/2^(12*(i%8));[(m%8:ℕ),((m/8)%8:ℕ),((m/64)%8:ℕ),((m/512)%8:ℕ)]
def kz:List ℕ:=[0x2a88b3306239429080e418cc312046204a101000,0x93d8f72e2a435b0819e84b96751d4e5a5256890c,0xbdef6b5ab7acad59d294a46737d6128cdd16424d]
def kw (i k:ℕ):ℕ:=(kz.getD (i/8) 0/2^(20*(i%8)+5*k))%32
def l5 (i:Fin 24):Fin 4->ℤ:=fun j=>(ku i.val).getD j.val 0
def ko:Fin 4->ℕ:=![2,2,1,1]
def nM:O (Fin 4->ℤ):=univ.image l5
def kq (i:ℕ):Bool:=[0,0,1,1,0,0,1,0,1,0,0,0,1,1,0,1,1,0,1,0,0,1,1,1].getD i 0==1
def l3:Fin 4->Fin 24
 | 0=>3
 | 1=>2
 | 2=>1
 | 3=>0
def kn:List ℕ:=[16739473,16777138,16777188,16767560,16739475,16777126,16767564,16739511,16774438,16767598,16737719,16730879,16765806,16065975,16736255,16683886,16089087,16703487,16252927,16441343,16777215,16777215,16777215,16777215]
def km (i:ℕ):List ℕ:=bL 6 0 (kn.getD i 0)
def kr (i:ℕ):List ℕ:=(List.range 24).filter (fun j=>mI (ku i) (ku j)||mI (ku j) (ku i))
def kk (i:Fin 24):O (Fin 24):=univ.filter (fun j:Fin 24=>j.val∈km i.val)
def p4 (xs:List ℕ):O (Fin 24):=univ.filter (fun i:Fin 24=>i.val∈xs)
structure gc where
 elems:List ℕ
 kind:ℕ
 piv:ℕ
 s0:ℕ
 s1:ℕ
 p:List ℕ
def uP6:ℕ->ℕ->List ℕ | 0,_=>[] | k+1,m=>(m%64)::uP6 k (m/64)
def ks:List ℕ:=[72083982350024704,0x80000001080000,0x210020204afc0000,0,0x2180206146fe0000,72057594055360512,0x618028a242ff0000,8796109864960,0x618230e33eff8000,8796109832192,0x820231243affc000,72066390148415488,0x21800925ba0ac000,0x8e204398536ffe000,8796109807616,0x8e20641c6b2fff000,581799323410432,0x419c83200b000,0x1942864227aefff800,17592202858496,0x40801269ae009800,0x10219830642892afffc00,0x80080001002400,0x10419a38642caa6fffe00,72057594054707712,0x10419e3864b0ba2ffff00,0x80100001009200,0x80000001000200,0x20801b6d22009300,0x1861a44064b8c9effff80,0x80100001002500,8796109799680,0x210013ef1e002580,0x18622840a540e9affffc0,8796109799488,0x18622a48a545096ffffe0,0x208223ee1a009340,0x4102245216009360,0x28a2b250a54b192fffff0,0x21801070160025a0,0x80080001000120,0x20042001513920025b0,0x30a3ba50e5d330efffff8,0x80000001000010,0x20800d758e000018,0x30a43c51065950afffffc,17592202821704,8796109799432,595896815321164,0x30a4c2590661686fffffe,0x61042d128e009368,0x610635f90a00936c,0x8c18636198600936e,0x261064e610669882ffffff]
def kp (i:ℕ):Option gc:=if i< 54 then let v:=ks.getD i 0;let hq:=v/16777216;some ⟨bL 6 0 (v%16777216),hq%4,(hq/4)%32,(hq/128)%64,(hq/8192)%64,1::uP6 8 (hq/524288)⟩ else none
def l2 (p0 p1:List ℕ):List ℕ:=(List.range 9).map fun pP=>p0.getD pP 0+(if pP/3==0 then 0 else p1.getD (pP-3) 0)
def l1 (p0 p1:List ℕ):List ℕ:=(List.range 9).map fun pP=>p0.getD pP 0+(if pP%3==0 then 0 else p1.getD (pP-1) 0)
def l4 (xs:List ℕ):Bool:=oK xs&&xs.all (·< 24)
def ki (i:ℕ):Bool:=
 match kp i with
 | none=>false
 | some nd=>
  l4 nd.elems &&
  if nd.kind==0 then nd.elems.isEmpty&&nd.p==[1,0,0,0,0,0,0,0,0]
  else if nd.kind==1 then
   nd.elems.all (fun e=>oO nd.elems (km e)) &&
   (nd.p==[1,(nd.elems.filter kq).length,0,(nd.elems.filter (fun e=>!kq e)).length,0,0,0,0,0])
  else nd.s0< i&&nd.s1< i &&
   match kp nd.s0,kp nd.s1 with
   | some n0,some n1=>
    oE nd.elems nd.piv n0.elems&&(o8 nd.elems (km nd.piv)==n1.elems) &&
    (if kq nd.piv then (nd.p==l1 n0.p n1.p)&&(n1.p.getD 2 0==0)&&(n1.p.getD 5 0==0)&&(n1.p.getD 8 0==0)
     else (nd.p==l2 n0.p n1.p)&&(n1.p.getD 6 0==0)&&(n1.p.getD 7 0==0)&&(n1.p.getD 8 0==0))
   | _,_=>false
def kj (lo:ℕ):ℕ->Bool | 0=>true | k+1=>if ki (lo+k) then kj lo k else false
theorem l8:kj 0 54=true:=by rfl
theorem l7:(List.range 24).all (fun i=>km i==kr i&&l4 (km i))=true:=by rfl
theorem lA:(List.range 24).all (fun i=>(ku i).length==4)=true:=by rfl
theorem lE:(List.range 23).all (fun i=>lZ (ku i) (ku (i+1)))=true:=by rfl
def kt (v:List ℤ):ℤ:=
 let v0:=v.getD 0 0;let v1:=v.getD 1 0;let v2:=v.getD 2 0;let v3:=v.getD 3 0
 4*v0*v0+4*v1*v1+2*v2*v2+2*v3*v3-4*v0*v1-4*v1*v2-2*v2*v3
def l0 (k:ℕ) (v:List ℤ):List ℤ:=
 let v0:=v.getD 0 0;let v1:=v.getD 1 0;let v2:=v.getD 2 0;let v3:=v.getD 3 0
 match k with | 0=>[v1-v0,v1,v2,v3] | 1=>[v0,v0+v2-v1,v2,v3] | 2=>[v0,v1,2*v1+v3-v2,v3] | _=>[v0,v1,v2,v2-v3]
theorem lB:(List.range 24).all (fun i=> let v:=ku i;let ht:=v.foldl (·+·) 0;v.all (fun x=>decide (0<=x))&&decide (1<=ht)&&decide (ht<=11)&&decide (kt v=if kq i then 4 else 2))=true:=by rfl
theorem lD:(List.range 24).all (fun i=>(List.range 4).all (fun k=> let j:=kw i k;decide (j< 24)&&(if i==[3,2,1,0].getD k 0 then true else l0 k (ku i)==ku j)))=true:=by rfl
theorem l9:(List.range 10).all (fun d=> let k:ℤ:=(d+2:ℕ);let k':ℤ:=(11+2-(d+2):ℕ);let L:=(List.range 24).filter (fun i=>(ku i).foldl (·+·) 0==k);let L':=(List.range 24).filter (fun i=>(ku i).foldl (·+·) 0==k');((List.range 4).all (fun t=>L.any (fun i=>decide (0< (ku i).getD t 0)))) && ((L.filter kq).length+(L'.filter kq).length==2) && ((L.filter (fun i=>!kq i)).length+(L'.filter (fun i=>!kq i)).length==2))=true:=by rfl
lemma l6:Injective l5:=fun a b hab=>by
 apply la (f:=ku) (m:=24) (fun i hi=>mR lE i (by omega))
 have ha:=fa.mp (mR lA a.val a.isLt)
 have hb:=fa.mp (mR lA b.val b.isLt)
 apply fE (ha.trans hb.symm);intro t h1 h2
 simpa[l5,bq,h1,h2] using fi hab ⟨t,by omega⟩
lemma lL (i:Fin 24):p6 (l5 i)=(ku i.val).foldl (·+·) 0:=by
 have ph:=fa.mp (mR lA i.val i.isLt)
 match h:ku i.val with
 | [a,b,c,d]=>simp[p6,l5,h,en]
 | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_=>simp[h] at ph
lemma lG (i:Fin 24):nR h9 ko (l5 i)=if kq i.val then 4 else 2:=by have hq:nR h9 ko (l5 i)=kt (ku i.val):=(by rw[hF];simp[nR,l5,kt,ko,en];ring);rw[hq];have hp:=mR lB i.val i.isLt;simp only[bN,fZ] at hp;exact hp.2
lemma lI (k:Fin 4) (i:Fin 24) (t:Fin 4): oI h9 k (l5 i) t=(l0 k.val (ku i.val)).getD t.val 0:=by rw[hF];fin_cases k<;>fin_cases t<;>simp[oI,l5,l0,en]<;>ring
lemma kl (i j:Fin 24): j∈kk i↔(∀t:Fin 4,l5 i t<=l5 j t)\/(∀t:Fin 4,l5 j t<=l5 i t):=by have hc:=mR l7 i.val i.isLt;simp only[bN,fa] at hc;dsimp only[kk];rw[bG,and_iff_right (bH _),hc.1];simp only[kr,cQ,d6,j.isLt,fc,Bool.or_eq_true];rw[mJ (fa.mp (mR lA i.val i.isLt)) (fa.mp (mR lA j.val j.isLt)),mJ (fa.mp (mR lA j.val j.isLt)) (fa.mp (mR lA i.val i.isLt))];rfl
def kh (S:O (Fin 24)) (ns nl:ℕ):ℕ:=
 (S.powerset.filter (fun A=>(A.filter (fun u=>!kq u.val)).card=ns/\(A.filter (fun u=>kq u.val)).card=nl /\
  ∀u∈A,∀v∈A,u≠v->v∉kk u)).card
lemma lF:∀(i:ℕ) (hi:i< 54) (nd:gc),kp i=some nd->∀ns nl:ℕ,kh (p4 nd.elems) ns nl=if ns< 3/\nl< 3 then nd.p.getD (3*ns+nl) 0 else 0:=by
 have Sj:∀i< 54,ki i=true:=by
  have wD:∀lo pr,kj lo pr=true->∀j,lo<=j->j< lo+pr->ki j=true:=by
   intro lo pr;induction pr with | zero=>intro _ _ h1 h2;omega | succ pr ih=>
   intro h j h1 h2;dsimp only[kj] at h;split_ifs at h with hc;by_cases hj:j=lo+pr;{ subst hj;exact hc };{ exact ih h j h1 (by omega) }
  exact fun i hi=>wD 0 54 l8 i (bb _) (by omega)
 intro i;induction i using cO with | ind i ih=>
 intro hi nd vM ns nl;have ur:=Sj i hi;rw[ki,vM] at ur;simp only[bN] at ur;rcases ur with⟨sL,qT⟩;have Hn:=sL;simp only[l4,bN,dJ,fZ] at Hn;rcases Hn with⟨z8,Ho⟩;by_cases hk0:nd.kind==0;{rw[gB hk0] at qT;simp only[bN,fF,fa] at qT;have hS:p4 nd.elems=∅:=(by ext x;simp[p4,qT.1]);rw[hS,qT.2];dsimp only[kh];rw[fG,dh];by_cases h00:ns=0/\nl=0;{rcases h00 with⟨rfl,rfl⟩;simp};{rw[gA (by intro hc;simp at hc;exact h00 ⟨hc.1.symm,hc.2.symm⟩),dE];split_ifs with hlt;{have:3*ns+nl=1\/3*ns+nl=2\/3*ns+nl=3\/3*ns+nl=4\/3*ns+nl=5\/3*ns+nl=6\/3*ns+nl=7\/3*ns+nl=8:=(by omega);rcases this with h | h | h | h | h | h | h | h<;>rw[h]<;>rfl};{rfl}}}
 ·
  rw[gA hk0] at qT;by_cases hk1:nd.kind==1
  ·
   rw[gB hk1] at qT;simp only[bN,dJ,fa] at qT;have Sk:∀u∈p4 nd.elems,∀v∈p4 nd.elems,v∈kk u:=fun u hu v hv=>(by have Sl:=(bN _ _).mp (mR l7 u.val u.isLt);exact a3 ⟨bH _,oR z8 ((bN _ _).mp Sl.2).1 (qT.1 u.val (a0 hu).2) v.val (a0 hv).2⟩);have xP:∀A∈(p4 nd.elems).powerset,(∀u∈A,∀v∈A,u≠v->v∉kk u)->A.card<=1:=fun A hA ha=> aY fun u hu v hv=>(by by_contra hne;exact ha u hu v hv hne (Sk u (aH hA hu) v (aH hA hv)));have Sm:∀(p:ℕ->Bool),((p4 nd.elems).filter (fun u=>p u.val)).card=(nd.elems.filter p).length:=fun p=>(by rw[<-i2 ((oM z8).filter _) (fun a ha=>Ho a (cQ.mp ha).1)];congr 1;ext u;simp[p4,cQ]);rw[qT.2];dsimp only[kh];by_cases h00:ns=0/\nl=0;{rcases h00 with⟨rfl,rfl⟩;have pF:(p4 nd.elems).powerset.filter (fun A=>(A.filter (fun u=>!kq u.val)).card=0/\(A.filter (fun u=>kq u.val)).card=0/\∀u∈A,∀v∈A,u≠v->v∉kk u)={∅}:=(by ext A;simp only[bG,bP,bX];refine⟨fun⟨_,h1,h2,_⟩=>di.mpr fun u hu=>?_,fun h=>h▸by simp⟩;by_cases hl:kq u.val=true;{have:0< (A.filter (fun u=>kq u.val)).card:=aG ⟨u,a3 ⟨hu,hl⟩⟩;omega};{have Sn:(!kq u.val)=true:=(by simp[bE hl]);have:0< (A.filter (fun u=>!kq u.val)).card:=aG ⟨u,a3 ⟨hu,Sn⟩⟩;omega});rw[pF];simp}
   ·
    have vv:∀(p:ℕ->Bool),((p4 nd.elems).powerset.filter (fun A=>(A.filter (fun u=>p u.val)).card=1/\(A.filter (fun u=>!p u.val)).card=0/\∀u∈A,∀v∈A,u≠v->v∉kk u)).card=(nd.elems.filter p).length:=fun p=>by
     rw[<-Sm];symm
     refine bR (fun u _=>{u}) (fun u hu=>by
       simp only[bG,bP] at hu ⊢
       exact⟨aw hu.1,by simp[dh,hu.2],by simp[dh,hu.2],fun x hx y hy hne=>by simp at hx hy;exact ft (hx.trans hy.symm) hne⟩)
      (fun _ _ _ _ h=>fH h) (fun A hA=>by
       simp only[bG,bP] at hA;have:=xP A (aI hA.1) hA.2.2.2;have hpos:0< A.card:=aG (let ⟨u,hu⟩:=aF (by omega:0< (A.filter (fun u=>p u.val)).card);⟨u,(a0 hu).1⟩);rcases ax (by omega:A.card=1) with⟨u,rfl⟩
       exact⟨u,a3 ⟨hA.1 (fI u),by by_contra hn;have pn:=hA.2.1;rw[dh,gA hn] at pn;simp at pn⟩,rfl⟩)
    by_cases h10:ns=1/\nl=0;{rcases h10 with⟨rfl,rfl⟩;simp only[show 1< 3/\0< 3 by decide,↓reduceIte];change _=(nd.elems.filter (fun e=>!kq e)).length;have h:=vv (fun e=>!kq e);simp only[Bool.not_not] at h;exact h}
    ·
     by_cases h01:ns=0/\nl=1;{rcases h01 with⟨rfl,rfl⟩;simp only[show 0< 3/\1< 3 by decide,↓reduceIte];change _=(nd.elems.filter kq).length;rw[<-vv kq];congr 1;ext A;simp only[bG];tauto}
     ·
      have wE:(p4 nd.elems).powerset.filter (fun A=>(A.filter (fun u=>!kq u.val)).card=ns/\(A.filter (fun u=>kq u.val)).card=nl/\∀u∈A,∀v∈A,u≠v->v∉kk u)=∅:=(by ext A;simp only[bG,bP,bf,ff];rintro⟨pK,h1,h2,pS⟩;have pH:=xP A (aI pK) pS;have pg:(A.filter (fun u=>!kq u.val)).card+(A.filter (fun u=>kq u.val)).card=A.card:=(by rw[<-be (aE fun u ha hb=>by simp at ha hb;rw[hb.2] at ha;simp at ha)];congr 1;ext u;simp only[bS,bG];cases kq u.val<;>simp);omega);rw[wE,dE];split_ifs with hlt;{have:3*ns+nl=2\/3*ns+nl=4\/3*ns+nl=5\/3*ns+nl=6\/3*ns+nl=7\/3*ns+nl=8:=(by omega);rcases this with h | h | h | h | h | h<;>rw[h]<;>rfl};{rfl}
  ·
   rw[gA hk1] at qT;simp only[bN,fZ] at qT;rcases qT with⟨⟨xd,vN⟩,qd⟩
   cases h0:kp nd.s0 with | none=>rw[h0] at qd;simp at qd | some n0=>
   cases h1:kp nd.s1 with | none=>rw[h0,h1] at qd;simp at qd | some n1=>
   rw[h0,h1] at qd;simp only[bN,fa] at qd;rcases qd with⟨⟨Bv,Ad⟩,wF⟩;rcases oF z8 Bv with⟨Hp,So⟩;have z9:nd.piv< 24:=Ho nd.piv Hp;let piv:Fin 24:=⟨nd.piv,z9⟩;have Bw:piv∈p4 nd.elems:=a3 ⟨bH _,Hp⟩;have x4:p4 n0.elems=(p4 nd.elems).erase piv:=(by ext u;simp only[p4,bG,bH,fc,cZ,So];exact⟨fun⟨a,b⟩=>⟨fun h=>b (fh Fin.val h),a⟩,fun⟨a,b⟩=>⟨b,fun h=>a (bI h)⟩⟩);have Sp:oK (km nd.piv)=true:=((bN _ _).mp ((bN _ _).mp (mR l7 nd.piv z9)).2).1;have sr:p4 n1.elems=p4 nd.elems\kk piv:=(by ext u;simp only[p4,kk,bG,bH,fc,ck];rw[<-Ad,mX z8 Sp]);have Sq:∀u v:Fin 24,v∈kk u↔u∈kk v:=fun u v=>(by rw[kl,kl,fo]);have Sr:piv∈kk piv:=(kl piv piv).mpr (inl fun _=>le_rfl);let P:=(p4 nd.elems).powerset.filter (fun A=>(A.filter (fun u=>!kq u.val)).card=ns/\(A.filter (fun u=>kq u.val)).card=nl/\∀u∈A,∀v∈A,u≠v->v∉kk u);have rN:=(D.i1 P (fun A=>piv∉A)).symm;have Ss:(P.filter (fun A=>piv∉A)).card=kh (p4 n0.elems) ns nl:=(by congr 1;ext A;simp only[P,x4,bG,bP];exact⟨fun⟨⟨hs,h1,h2,h3⟩,tP⟩=>⟨fun u hu=>aB ⟨fun h=>tP (h▸hu),hs hu⟩,h1,h2,h3⟩,fun⟨hs,h1,h2,h3⟩=>⟨⟨hs.trans (bQ _ _),h1,h2,h3⟩,fun hp=>(aA (hs hp)).1 rfl⟩⟩)
   have Hq:∀(Bx Bz:ℕ),(∀A:O (Fin 24),piv∈A->((A.filter (fun u=>!kq u.val)).card=ns/\(A.filter (fun u=>kq u.val)).card=nl ↔ ((A.erase piv).filter (fun u=>!kq u.val)).card=Bx/\((A.erase piv).filter (fun u=>kq u.val)).card=Bz))→ (P.filter (fun A=>¬piv∉A)).card=kh (p4 n1.elems) Bx Bz:=by
    intro Bx Bz rc;refine bR (fun A _=>A.erase piv) ?_ (fun px h1 q8 h2 pF=>by have hp1:piv∈px:=not_not.mp (a0 h1).2;have hp2:piv∈q8:=not_not.mp (a0 h2).2;rw[<-cF hp1,<-cF hp2,pF]) ?_;{intro A hA;simp only[P,bG,bP,not_not] at hA;rcases hA with⟨⟨hs,h1,h2,ha⟩,se⟩;have hc:=(rc A se).mp ⟨h1,h2⟩;exact a3 ⟨aI (fun u hu=>by rw[sr];exact aS ⟨hs (bW hu),ha piv se u (bW hu) (aA hu).1.symm⟩),hc.1,hc.2,fun u hu v hv=>ha u (bW hu) v (bW hv)⟩}
    ·
     intro B hB;simp only[bG,bP,sr] at hB;rcases hB with⟨hs,h1,h2,ha⟩;have tP:piv∉B:=fun hp=>(aR (hs hp)).2 Sr;have Hr:=(rc (insert piv B) (cY _ _)).mpr (by rw[d3 tP];exact⟨h1,h2⟩);refine⟨insert piv B,a3 ⟨a3 ⟨aI (d4 Bw (hs.trans Finset.sdiff_subset)),Hr.1,Hr.2,fun u hu v hv hne=>?_⟩,by simp⟩,d3 tP⟩;rcases aO hu with rfl | rx<;>rcases aO hv with rfl | rv;{exact ft rfl hne};{exact (aR (hs rv)).2};{exact fun h=>(aR (hs rx)).2 ((Sq u piv).mp h)};{exact ha u rx v rv hne}
   change P.card=_;rw[rN,Ss,ih nd.s0 xd (by omega) n0 h0 ns nl];by_cases wG:kq nd.piv=true
   ·
    rw[gB wG] at wF;simp only[bN,fa] at wF;rcases wF with⟨⟨⟨hp,N2⟩,hz5⟩,C1⟩;by_cases hnl0:nl=0
    ·
     subst hnl0
     have C3:(P.filter (fun A=>¬piv∉A)).card=0:=ae (al fun A hA hm=>by
      push Not at hm;have:=(a0 hA).2.2.1
      have:0< (A.filter (fun u=>kq u.val)).card:=aG ⟨piv,a3 ⟨hm,wG⟩⟩;omega)
     rw[C3,fp,hp];split_ifs with hlt;{simp only[l1,bq,dL,dN (by omega:3*ns+0< 9)];simp[show (3*ns+0)%3=0 by omega]};{rfl}
    ·
     rw[Hq ns (nl-1) (fun A se=>by
       have ad2:0< (A.filter (fun u=>kq u.val)).card:=aG ⟨piv,a3 ⟨se,wG⟩⟩;rw[eE,fK (by simp[piv,wG]),eE,bw (a3 ⟨se,wG⟩)]
       omega),
      ih nd.s1 vN (by omega) n1 h1 ns (nl-1),hp]
     by_cases hlt:ns< 3/\nl< 3;{rw[gB hlt,gB hlt,gB ⟨hlt.1,by omega⟩];simp only[l1,bq,dL,dN (by omega:3*ns+nl< 9)];simp[show nl%3≠0 by omega,show 3*ns+nl-1=3*ns+(nl-1) by omega]};{rw[gA hlt,gA hlt];split_ifs with ud;{rw[zero_add];have:3*ns+(nl-1)=2\/3*ns+(nl-1)=5\/3*ns+(nl-1)=8:=(by omega);rcases this with h | h | h<;>rw[h]<;>assumption};{rfl}}
   ·
    have xe:kq nd.piv=false:=bE wG;rw[gA (by simp[xe])] at wF;simp only[bN,fa] at wF;rcases wF with⟨⟨⟨hp,hz6⟩,hz7⟩,C1⟩;by_cases hns0:ns=0
    ·
     subst hns0
     have C3:(P.filter (fun A=>¬piv∉A)).card=0:=ae (al fun A hA hm=>by
      push Not at hm;have:=(a0 hA).2.1
      have:0< (A.filter (fun u=>!kq u.val)).card:=aG ⟨piv,a3 ⟨hm,by simp[piv,xe]⟩⟩;omega)
     rw[C3,fp,hp];split_ifs with hlt;{simp only[l2,bq,dL,dN (by omega:3*0+nl< 9)];simp[show ¬(3<=nl) by omega]};{rfl}
    ·
     rw[Hq (ns-1) nl (fun A se=>by
       have ad3:0< (A.filter (fun u=>!kq u.val)).card:=aG ⟨piv,a3 ⟨se,by simp[piv,xe]⟩⟩;rw[eE,bw (a3 ⟨se,by simp[piv,xe]⟩),eE,fK (by simp[piv,xe])]
       omega),
      ih nd.s1 vN (by omega) n1 h1 (ns-1) nl,hp]
     by_cases hlt:ns< 3/\nl< 3;{rw[gB hlt,gB hlt,gB ⟨by omega,hlt.2⟩];simp only[l2,bq,dL,dN (by omega:3*ns+nl< 9)];simp[show ¬(3*ns+nl< 3) by omega,show 3*ns+nl-3=3*(ns-1)+nl by omega]};{rw[gA hlt,gA hlt];split_ifs with ud;{rw[zero_add];have:3*(ns-1)+nl=6\/3*(ns-1)+nl=7\/3*(ns-1)+nl=8:=(by omega);rcases this with h | h | h<;>rw[h]<;>assumption};{rfl}}
lemma lH (B:O (Fin 24)) (s:ℤ): nX h9 ko (B.image l5) s=if s=2 then (B.filter (fun u=>!kq u.val)).card else if s=4 then (B.filter (fun u=>kq u.val)).card else 0:=by dsimp only[nX];rw[el,bg _ l6];split_ifs with h2 h4;{subst h2;congr 1;ext u;simp only[bG,lG];cases kq u.val<;>simp};{subst h4;congr 1;ext u;simp only[bG,lG];cases kq u.val<;>simp};{rw[bm,d5];intro u _;rw[lG];split_ifs<;>omega}
lemma lJ:∀k:Fin 4,l5 (l3 k)=kU k:=by decide
lemma lK (s:ℤ):nX h9 ko (oW 4) s=(if s=2 then 2 else 0)+(if s=4 then 2 else 0):=by
 have hS:oW 4=(univ.image l3).image l5:=(by ext v;simp only[oW,bM,bH,fc];exact⟨fun⟨k,hk⟩=>⟨l3 k,⟨k,rfl⟩,hk▸lJ k⟩,fun⟨_,⟨k,rfl⟩,hv⟩=>⟨k,hv▸(lJ k).symm⟩⟩);rw[hS,lH];split_ifs<;>first | omega | decide | rfl
def mn:gQ 4 (DT.cartan .F4):=by
 show gQ 4 h9;exact
 {
  pos:=nM,d:=ko,d_pos:=by decide,d_symm:=by decide
  nonneg:=fun v hv t=>(by rcases a4 hv with⟨i,_,rfl⟩;have hp:=mR lB i.val i.isLt;simp only[bN,dJ,fZ] at hp;have ph:=fa.mp (mR lA i.val i.isLt);have hlt:t.val< (ku i.val).length:=(by omega);dsimp only[l5];rw[bq,bv hlt];exact hp.1.1.1 _ (bK hlt))
  ht_pos:=fun v hv=>by rcases a4 hv with⟨i,_,rfl⟩;rw[lL];have hp:=mR lB i.val i.isLt;simp only[bN,fZ] at hp;exact hp.1.1.2
  simple_mem:=fun k=>a5 ⟨l3 k,bH _,lJ k⟩
  refl_closed:=fun v hv k hne=>(by rcases a4 hv with⟨i,_,rfl⟩;have hr:=mR (mR lD i.val i.isLt) k.val k.isLt;simp only[bN,fZ] at hr;have qk:i.val≠(l3 k).val:=fun h=>hne (by rw[<-lJ k];congr 1;exact bI h);have vM:[3,2,1,0].getD k.val 0=(l3 k).val:=(by fin_cases k<;>rfl);rw[vM,gA (by simp[fb qk]),fa] at hr;exact a5 ⟨⟨kw i.val k.val,hr.1⟩,bH _,by ext t;rw[lI];dsimp only[l5];rw[hr.2]⟩)
  hmax:=11,hmax_pos:=by decide
  ht_le_hmax:=fun v hv=>by rcases a4 hv with⟨i,_,rfl⟩;rw[lL];have hp:=mR lB i.val i.isLt;simp only[bN,fZ] at hp;exact hp.1.2
  exists_hmax:=⟨l5 23,bc _ (bH 23),by rw[lL];rfl⟩
  layer_full_supp:=fun k hk2 Hs t=>(by have hl:=mR l9 (k-2) (by omega);simp only[bN] at hl;rcases fL.mp (mR hl.1.1 t.val t.isLt) with⟨i,t3,hpos⟩;simp only[cQ,d6,fa,fZ] at t3 hpos;exact⟨l5 ⟨i,t3.1⟩,a3 ⟨bc _ (bH _),by rw[lL,t3.2];congr 1;omega⟩,hpos⟩)
  layer_len_symm:=fun k hk2 Hs s=>(by rw[lK];have rj:∀m:ℤ,mS nM m=(univ.filter (fun i:Fin 24=>(ku i.val).foldl (·+·) 0=m)).image l5:=fun m=>(by ext v;simp only[mS,nM,bG,bM,bH,fc];exact⟨fun⟨⟨i,hi⟩,pb⟩=>⟨i,by rw[<-lL,hi,pb],hi⟩,fun⟨i,pb,hi⟩=>⟨⟨i,hi⟩,by rw[<-hi,lL,pb]⟩⟩);rw[rj k,rj _,lH,lH];have tw:∀(m:ℤ) (p:ℕ->Bool),((univ.filter (fun i:Fin 24=>(ku i.val).foldl (·+·) 0=m)).filter (fun u=>p u.val)).card=(((List.range 24).filter (fun i=>(ku i).foldl (·+·) 0==m)).filter p).length:=fun m p=>(by rw[<-i2 ((fM.filter _).filter _) (fun a ha=>by simp only[cQ,d6] at ha;exact ha.1.1)];congr 1;ext u;simp[cQ,u.isLt,and_comm]);have hl:=mR l9 (k-2) (by omega);simp only[bN,fa] at hl;have hk1:((k-2+2:ℕ):ℤ)=(k:ℤ):=(by omega);have tE:((11+2-(k-2+2):ℕ):ℤ)=((11+2-k:ℕ):ℤ):=(by omega);split_ifs with h2 h4;{omega};{rw[tw _ (fun i=>!kq i),tw _ (fun i=>!kq i),<-hk1,<-tE,hl.2]};{rw[tw _ kq,tw _ kq,<-hk1,<-tE,hl.1.2]};{rfl})
  antichain_sig_le:=fun A hA s=>by
   classical
   let B:O (Fin 24):=univ.filter (fun u=>l5 u∈A);have qs:B.image l5=A:=(by ext v;simp only[B,bM,bG,bH,fc];exact⟨fun⟨u,hu,hv⟩=>hv▸hu,fun hv=>by rcases a4 (hA.1 hv) with⟨u,_,rfl⟩;exact⟨u,hv,rfl⟩⟩);let ns:=(B.filter (fun u=>!kq u.val)).card;let nl:=(B.filter (fun u=>kq u.val)).card
   have Ht:0< kh univ ns nl:=by
    refine aG ⟨B,a3 ⟨aI (bO B),rfl,rfl,fun u hu v hv hne hc=>?_⟩⟩;rcases (kl u v).mp hc with pH | hge;{exact hA.2 _ (a0 hu).2 _ (a0 hv).2 (fun h=>hne (l6 h)) pH};{exact hA.2 _ (a0 hv).2 _ (a0 hu).2 (fun h=>hne (l6 h).symm) hge}
   have zA:kp 53=some ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23],2,0,49,52,[1,12,8,12,39,12,8,12,1]⟩:=rfl;have C4:univ=p4 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]:=(by ext u;fin_cases u<;>decide);rw[C4,lF 53 (by decide) _ zA ns nl] at Ht;have hlt:ns< 3/\nl< 3:=(by by_contra h;rw[gA h] at Ht;omega);rw[<-qs,lH,lK];split_ifs<;>omega
  antichain_sig_symm:=fun pO qg=>by
   classical
   have Bu:pO 2<=2:=(by have:=qg 2;rw[lK] at this;simp at this;omega);have ad4:pO 4<=2:=(by have:=qg 4;rw[lK] at this;simp at this;omega);have h0:∀s,s≠2->s≠4->pO s=0:=fun s h2 h4=>(by have:=qg s;rw[lK,gA h2,gA h4] at this;omega);have uh:∀s,s≠2->s≠4->nX h9 ko (oW 4) s-pO s=0:=fun s h2 h4=>by rw[lK,gA h2,gA h4];omega
   have sd:∀(f:ℤ->ℕ),(∀s,s≠2->s≠4->f s=0)->(nM.powerset.filter (fun A=>gp (m6 nM A/\∀s:ℤ,nX h9 ko A s=f s))).card=kh univ (f 2) (f 4):=by
    intro f sb;symm;dsimp only[kh];refine bR (fun B _=>B.image l5) ?_ (fun uE _ uF _ pF=>by ext u;simpa[l6.eq_iff] using ac pF (l5 u)) ?_;{intro B hB;simp only[bG,bP] at hB ⊢;rcases hB with⟨_,hs2,St,pS⟩;have pK:B.image l5⊆nM:=dH (bO B);simp only[fZ];refine⟨pK,⟨pK,fun x hx y hy hne pH=>?_⟩,fun s=>?_⟩;{rcases a4 hx with⟨u,hu,rfl⟩;rcases a4 hy with⟨v,hv,rfl⟩;exact pS u hu v hv (fun h=>hne (by subst h;rfl)) ((kl u v).mpr (inl pH))};{rw[lH];split_ifs with h2 h4;{ subst h2;exact hs2 };{ subst h4;exact St };{ exact (sb s h2 h4).symm }}}
    ·
     intro A hA;simp only[bG,bP,fZ] at hA;rcases hA with⟨pK,⟨_,pS⟩,tO⟩;let B:O (Fin 24):=univ.filter (fun u=>l5 u∈A);have qs:B.image l5=A:=(by ext v;simp only[B,bM,bG,bH,fc];exact⟨fun⟨u,hu,hv⟩=>hv▸hu,fun hv=>by rcases a4 (pK hv) with⟨u,_,rfl⟩;exact⟨u,hv,rfl⟩⟩);refine⟨B,a3 ⟨aI (bO B),?_,?_,fun u hu v hv hne hc=>?_⟩,qs⟩;{have h2:=tO 2;rw[<-qs,lH,gB rfl] at h2;exact h2};{have h4:=tO 4;rw[<-qs,lH,gA (by decide),gB rfl] at h4;exact h4}
     ·
      rcases (kl u v).mp hc with pH | hge;{exact pS _ (a0 hu).2 _ (a0 hv).2 (fun h=>hne (l6 h)) pH};{exact pS _ (a0 hv).2 _ (a0 hu).2 (fun h=>hne (l6 h).symm) hge}
   rw[sd pO h0,sd _ uh,show nX h9 ko (oW 4) 2-pO 2=2-pO 2 by rw[lK];simp,show nX h9 ko (oW 4) 4-pO 4=2-pO 4 by rw[lK];simp];have zA:kp 53=some ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23],2,0,49,52,[1,12,8,12,39,12,8,12,1]⟩:=rfl;have C4:univ=p4 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]:=(by ext u;fin_cases u<;>decide);rw[C4,lF 53 (by decide) _ zA (pO 2) (pO 4),lF 53 (by decide) _ zA (2-pO 2) (2-pO 4),gB ⟨by omega,by omega⟩,gB ⟨by omega,by omega⟩];have xf:pO 2=0\/pO 2=1\/pO 2=2:=(by omega);have xg:pO 4=0\/pO 4=1\/pO 4=2:=by omega
   rcases xf with xf | xf | xf<;>rcases xg with xg | xg | xg<;>rw[xf,xg]<;>rfl }
def jg:List ℕ:=[0x1000008000040000200001000008000040000200000,0x49000000009000048000240200040001200009000048000,0x201240049200000049000248200048001240200240009200,0x201248049240209240000249200049001248200248009240,0x201288049248209248249240001249200249200288009248,0x49249209249201488209288249248200289009249201249,0x201291201489209289249249209488249288200291201289,0x24948924a48820149120929120948924928920a488249488,0x20a49124949124a4892524882014d120949124929120a489,0x25249120a4d12494d14094d124a4912524892094d14014d1,0x24a6d140a6d12524d144a4d120a6d124a4d140a4d14494d1,0x40a71944a7112536d14526d140a7112526d144a6d14524d1,0x45391144a71a45271945371140a71a44a7194527114536d1,0x45395a65395945391a45395945371a45391945271a453719,0x69cba265cba2654ba2653ba26539a265396245396265395a]
def uRaw (m:ℕ):List ℤ:=[(m%8:ℕ),((m/8)%8:ℕ),((m/64)%8:ℕ),((m/512)%8:ℕ),((m/4096)%8:ℕ),((m/32768)%8:ℕ),((m/262144)%8:ℕ),((m/2097152)%8:ℕ)]
def jf (i:ℕ):List ℤ:=uRaw (jg.getD (i/8) 0/2^(24*(i%8)))
def jj:List ℕ:=[0xe1c3870e1c7070c183060c3430e16142851814685081020a0830204060c483140c18304201090408102020440102040810000000002c000,0x1e247882c3c78f1c3870e1c54386263468d281829522306120a10a0c0a2c58b220098b1428804064850a123c1822024489100808f1020408,0x245ce912e5cf972c40b161e78b163654a953838a8d3250a1a1a5061c1a4c993324c59b2e48c0c2428d1218448971644c9120585101260810,0x347d2993e9cba84860f1e3c5931e3090b9d3a7529d4470e232a70e142a6cd9b446cd933e6901434689232864c9f26848a23a789183041018,0x4e9d6215a7d3b056813264c98f2f40acfa54ab0eae3c7522448915a4508d49c468d19a388912836a911942850a742650aa4a98d204080c29,0x68a57af5ebd7a652d142e5cd57255ab59ad4eb56b658c93ac66956354c955ab56c923454a953054898a15cbd1a952a54a046a172250c141f,0x6edde317add8376cd9db660d9ead6ae983576b9e2c5eb9a3468e9a2b66e16b958cd9bb64b193270ad93a62c58b762c553160c1aaa6ca1ba7,0x7eedfc574fe3387ce62387cf9f457af613d6f0db3d7905bbc84f1abc76fdb406aee13374d5d3a7ed20b272f9cb372e5cc070cdc3e64e1c3f,0x8f2e3c28f3a0478d0a34b8335fc68b0253f8b165be8911f44891224a910e4c386f61c38519ec77925dc282f20c18d05d41811603b81023b9,0x9f3e5cf9f5654fa34a749a71e74ea1266d29b1a6cd9342451993264c971e7c6974a2cb952a2ca952a7c499361ce930a4c987226489122448,0xb34ed57a55ebd7a766b56a36eb56b156955b53ead5a546c50b352a54ad5e9d39d4e9d3a93aacdaf2e9529d528ccad468d19b32854a142850,0xbf8afdfbf7ede3bd6f0debd6715ec176edabb76eddb572ce0b186e5cb77addbb75afdbb96abddab6ad5aaf5ae59a97acd9ab62a58b962c58,0xcf9f3e7c99f567cd8f4e6cd9b362cb97168cb970e9c993261cf83464c79b1e3c78f1dfc57f2e2c58af66c386f64c3732e1bb8305cc193060,0xe1bf7efdfb78ecd9bb76eddbb770dbb76edd7bf6eaddb366cd9ab66fd7af5e9dbaf5e8d5ab56ad1b33edd3a736bd3a74e5d1a3465d5a326b,0xefdbbf7efdfbf7eddfaf6eddbb76ebd7b74ebd7af5e9d3a75e7d3a74e7cf9f3e9cb9f3e3cb972e5cf872e5c78f1e3c77f1dfc3870e1c396e]
def jh (i k:ℕ):ℕ:=(jj.getD (i/8) 0/2^(56*(i%8)+7*k))%128
def jm (i:Fin 120):Fin 8->ℤ:=fun j=>(jf i.val).getD j.val 0
def jl:Fin 8->Fin 120
 | 0=>7
 | 1=>6
 | 2=>5
 | 3=>4
 | 4=>3
 | 5=>2
 | 6=>1
 | 7=>0
structure Set4 where
 b0:List ℕ
 b1:List ℕ
 b2:List ℕ
 b3:List ℕ
instance:BEq Set4 where
 beq s t:=s.b0==t.b0&&s.b1==t.b1&&s.b2==t.b2&&s.b3==t.b3
def Set4.isEmpty (s:Set4):Bool:=s.b0.isEmpty&&s.b1.isEmpty&&s.b2.isEmpty&&s.b3.isEmpty
def Set4.len (s:Set4):ℕ:=s.b0.length+s.b1.length+s.b2.length+s.b3.length
def Set4.all (s:Set4) (f:ℕ->Bool):Bool:=s.b0.all f&&s.b1.all (fun x=>f (x+30))&&s.b2.all (fun x=>f (x+60))&&s.b3.all (fun x=>f (x+90))
def Set4.valid (s:Set4):Bool:=
 oK s.b0&&oK s.b1&&oK s.b2&&oK s.b3 &&
 s.b0.all (·< 30)&&s.b1.all (·< 30)&&s.b2.all (·< 30)&&s.b3.all (·< 30)
def Set4.inter (s t:Set4):Set4:=⟨oG s.b0 t.b0,oG s.b1 t.b1,oG s.b2 t.b2,oG s.b3 t.b3⟩
def Set4.sub (s t:Set4):Bool:=oO s.b0 t.b0&&oO s.b1 t.b1&&oO s.b2 t.b2&&oO s.b3 t.b3
def Set4.disj (s t:Set4):Bool:=oA s.b0 t.b0&&oA s.b1 t.b1&&oA s.b2 t.b2&&oA s.b3 t.b3
def Set4.union (s t:Set4):Set4:=⟨oT s.b0 t.b0,oT s.b1 t.b1,oT s.b2 t.b2,oT s.b3 t.b3⟩
def Set4.eraseFirst (s:Set4) (p:ℕ) (t:Set4):Bool:=
 if p< 30 then oE s.b0 p t.b0&&s.b1==t.b1&&s.b2==t.b2&&s.b3==t.b3
 else if p< 60 then s.b0==t.b0&&oE s.b1 (p-30) t.b1&&s.b2==t.b2&&s.b3==t.b3
 else if p< 90 then s.b0==t.b0&&s.b1==t.b1&&oE s.b2 (p-60) t.b2&&s.b3==t.b3
 else s.b0==t.b0&&s.b1==t.b1&&s.b2==t.b2&&oE s.b3 (p-90) t.b3
def Set4.toFinset (s:Set4):O (Fin 120):=
 univ.filter fun u:Fin 120=>
  if u.val< 30 then u.val∈s.b0 else if u.val< 60 then u.val-30∈s.b1
  else if u.val< 90 then u.val-60∈s.b2 else u.val-90∈s.b3
def dM (w:ℕ):ℕ:=if w==0 then 0 else let lo:=(w/4)%128;match w%4 with | 0=>(w/512)*(2^lo) | 1=>2^(w/512)-2^lo | _=>(2^((w/512)%128)-2^lo)-(w/65536)*(2^lo)
def u120 (m:ℕ):Set4:=⟨bL 8 0 (m%1073741824),bL 8 0 ((m/1073741824)%1073741824),bL 8 0 ((m/1152921504606846976)%1073741824),bL 8 0 (m/1237940039285380274899124224)⟩
def uPv:List ℕ->ℕ->List ℕ | _,0=>[] | [],_=>[] | b::bs,q=>(q%b)::uPv bs (q/b)
def jI:List ℕ:=[0x82495575f7fe04,0x111094a71a75d6ef5f7f7efdfa00,0x21041864b1d3d7cf9f600,0x4080c3474f3ee00,70092578304,2207235584,36024294014464,0x20861871e7cfbf7efe00,0x111094a71a75d6ef5f7f7efdf200,0x21041864b1d3d7cfbe600,0x4080c3475f7ce00,0x82495575f7de04,72274124288,36024302386688,0x20861871e7cfbf7e7e00,0x111094a71a75d6ef5f7f7ef9e200,0x21041864b1d3d7df3c600,0x82495d7de7ce04,0x4080c34f7d78e00,0x825975f7d79e04,36094361935360,0x20861871e7cfbf3e3e00,0x111094a71a75d6ef5f7f7cf1c200,0x2864f5f79e3c604,0x21041864b1d3df5d38600,0x82597de5c78e04,0x4082cf7d7970e00,0x10430cbafbf7d7971e04,0x20861871e7df9f1e1e00,0x10820c3a7cfde78e1c204,0x111094a71a75d6ef5f7d74d18200,0x2865f7961c38604,0x21041864b3df5d5930600,0x10cb7dfde5c78e04,0x10430cbafbe5c5870e04,0x20861c79efd797160e00,0x4442529c69d75fbf7cf1c30618,0x10820c3a7de5860c18204,0x111094a71a75d6ef7d7554910200,0x12cf7d7961c38604,0x10430ebef36141830604,0x230c79e7bedd595120600,0x10431cfbf9e5c5870e04,0x2221294e34ebafde386081021c,0x10820d3ef5c5860c18204,0x214b7df7d7961c38604,0x11863cfbcd24040810204,0x111094a73af7defb6d5514100200,0x10431efa716141830604,0x431cf7dfbf9e5c5870e04,0x2221294e34ebef9c306081021c,0x10a34f7cf5c5860c18204,0x8884a539d7bef348284,0x11863dea8504040810204,0x1257beda716141830604,0x431cf7cfa716141830604,0x2221294e3cfbcf1c306081021c,0x1334ebdf7cf5c5860c18204,0x8884a539d7bca2b4,0x11a779688504040810204,0x539ef5ca8504040810204,0x433df3cda716141830604,0x22212dcf3ef3cf1c306081021c,0x8884a539f7282c4,0x1335ef59688504040810204,0x8884a57bdeb482b4,0x53bc71488504040810204,0x8cf7df3cda716141830604,0x1332b7defbef3cf1c306081021c,0x8884b73de3082c4,0x8884a57b942e4,0x1377ac51488504040810204,0x24aceef7df3cda716141830604,0x8df3c71488504040810204,0x4ccadf7bce3082c4,2345368667916,0x24acecf3c71488504040810204,0x8884addb142e4,0x1bd72c51488504040810204,21108553990924,0x8aceeccb142e4,0x24adac72c51488504040810204,1172684579600,0x137bd72c51488504040810204,1192341046032,659641738016,0x25b5ac72c51488504040810204,1173305336592,322679628,1192458486544,659657466656,0x137b5ac72c51488504040810204,1260396,5350298624800,1334192407312,0x9377b5ac72c51488504040810204,10204012,318324,21331560137488,0x55b777b5ac72c51488504040810204,635772,889716,0xab666a4108310,2995068,45964,89723764,168844,86940,693132,2992,11178892,952,964,3000,0,0,0,0,0,0]
def jJ (i:ℕ):Set4:=u120 (dM (jI.getD i 0))
def jM (i lo:ℕ):List ℕ:=
 (List.range 30).filter fun d=>
  let j:=lo+d;!(mI (jf i) (jf j)||mI (jf j) (jf i))
def jL (i:ℕ):Set4:=⟨jM i 0,jM i 30,jM i 60,jM i 90⟩
def jC (lo:ℕ):ℕ->Bool
 | 0=>true
 | k+1=>let i:=lo+k;if (jJ i==jL i)&&(jJ i).valid then jC lo k else false
theorem k8:jC 0 30=true:=by rfl
theorem k9:jC 30 30=true:=by rfl
theorem kA:jC 60 30=true:=by rfl
theorem kB:jC 90 30=true:=by rfl
structure gb where
 elems:Set4
 kind:ℕ
 piv:ℕ
 s0:ℕ
 s1:ℕ
 p:List ℕ
abbrev n0:Option gb:=some ⟨⟨[],[],[],[]⟩,0,0,0,0,[1]⟩
abbrev n1 (e:Set4) (k:ℕ):Option gb:=some ⟨e,1,0,0,0,[1,k]⟩
abbrev n2 (e:Set4) (v a b:ℕ) (p:List ℕ):Option gb:=some ⟨e,2,v,a,b,p⟩
abbrev n3 (e:Set4) (a b:ℕ) (p:List ℕ):Option gb:=some ⟨e,3,0,a,b,p⟩
def dE8 (x:ℕ):gb:=match x%4 with
 | 0=>⟨⟨[],[],[],[]⟩,0,0,0,0,[1]⟩
 | 1=>let s:=u120 (dM (x/4));⟨s,1,0,0,0,[1,s.len]⟩
 | 2=>let p:=16^((x/4)%64);let t:=x/256;let hq:=t/p;let q1:=hq/120;let q2:=q1/1078;⟨u120 (dM (t%p)),2,hq%120,q1%1078,q2%1078,1::uPv [121,1541,6121,9519,6121,1541,121,2] (q2/1078)⟩
 | _=>let p:=16^((x/4)%64);let t:=x/256;let hq:=t/p;let q1:=hq/1078;⟨u120 (dM (t%p)),3,0,hq%1078,q1%1078,1::uPv [121,1541,6121,9519,6121,1541,121,2] (q1/1078)⟩
def jN:List ℕ:=[276958065,2929,0x4174dbbc684106d81e,2913,0x80d5e161110820c2c426,2833,0xc036e70602104186c026,133905,0x406b5f688106c016,0x17bde507f31d10820c32b42a,2769,0x17c1db184de284106192a82a,264865,76429311343765527,0x4719ccbfe00021041864aa02e,2689,76429890945720343,0x7671be677297420830c969c2e,133745,0x21cd693a8929c17,0xd519bde7b3cb420830c9628c32,2609,76431628865539095,0x10471af8f466284106192c68832,68145,0x406d59372868812,0x11c239128c99910820c3258e8436,67635745,2593,0x40f333ce920406841e,0x329d9650272040e841f,0x237040b6ea53b0f420830c963a7c36,8522257,2577,0x40f3d1dcf820a7c1a,0x2371bc13dfd486421041864b1d2703a,264641,0x653283feb441152701f,0x6a2d3db29983373420830c963a66c3a,0x8054983244080c27022,2497,0x885942a427013,0x17b5f93058538101866c22,0x8d8a420e4c3256a84106192c74e683a,0x406fb19fa40a6816,2481,0x329523679e40e6817,0xb0e745ec472ff4110820c3258e9e643e,0x17bdd499a95c4081c27022,76435973378043927,0x4715c65aec0b8103866c22,0x236175b816e2dca102070e6826,0x46be799611e05c12040e1e6426,0xa465d11f1b7bf8983f420830c963a7a5c3e,0x80549857a1041426822,2465,0xbfb8162792082866422,526737,76442345243304983,0x2f63ed28f497820a1a5c22,0xa46a3c9047252dcb3d10820c3258e9ea5442,133457,2417,4777773252629523]
def jO:List ℕ:=[0xa46a3cbf9f16d7590421041864b1d3d65042,0x7fd2520258142541a,2385,0xbf347472c10286501e,0x979d7855cb10296501f,0xa470ddd1a8d295c5b3420830c963a7ae4c42,0x885b1a966c0f,0x2f63ed409dc9204061a6426,0x2f6bd0eff8ed204061a2542a,0x2f73b4c0d5444080c346502a,264529,0x4072e7de42065016,0x472596700dfb8101868e4c2a,0xa4777f5a009592ab2a84106192c74f5e4842,0x17b9deb8b6f581c2541a,0x17c1c28d947410386501e,0x5ec79fc2412b2070e4c1e,0,0x4074c17b51825416,0xbeaed99b43065016,0x17bdcc9cd26b60e4c16,0x2365e558d6470d240e1e481e,0xf6aed1dfec9ed3f15910820c3258e9ebe4446,0x2f67e33d41fc41050d25026,133441,4777773706137619,0x5ebfd5143fcb820a1a64c26,16845121,2369,0x40fb1aedb80864c1a,0x7675a46c4c321041434e482a,0x40761d69220a4816,2353,0x3295243e9320e4817,0x23646b3841c25912082869e442a,0x148e3ef0bf4a1333dde84106192c74f5f23846,2273,67873,2337,0x4077599c9864412,0x3295245c124323817,0x148e624dc3280e70e1510820c3258e9ebe6344a,0x4072e77cb20a4c16,0x7fd762afe4142381a,0xbf38a77758286341a,0x148e62523385e17ca8421041864b1d3d7ce304a,0x17bdd4eca1ca40a1a481e,0x2f6fb6a7c60e40a1a23822,0x886b6f4223813,0x471daaa05ad58143463422,264417,0x40771ad3d2063416,0x5ecf8c39dd94102868e3026,0x148eefc34c82393cd63420830c963a7af9e2c4a,0x23646b384027411204061a3a442e,0x8868cd464c0f,0x17b203be01392021a441e,0x46bff4f41a009be102030d1d23832,2321,0x8870b2c123813,0x46c16fd357cfd15204061a3a63432,0x46c5e031288372c4080c3474e3032,0x7fd6e37368182381a,0xbf38a805d10306341e]
def jW:List ℕ:=[0x17bdd53bb2642060e301e,0x6a25d94edece2a38101868e9e2c32,0x23f8346d6fee0bb5fd284106192c74f5f3e284a,0x2365e6565bb952d2082869e2342e,133329,0x2365e6d49bdd95441050d3c6302e,0x7fd81fdb54142341a,2257,0xbf3cf9a0c8286301a,0x236a57326ee93e3820a1a78e2c2e,0x17b5f9d0608d2021a23422,0x17bdddad1cbc4043463022,264401,0x407b6cf5c2063016,0x2f6fbf5276e380868e2c22,0x6a25d94ee088aa21041434f1e2832,0x336179179359de4ede7420830c963a7af9f21c4e,2161,0x40f9bfe0410c2301a,133313,0xbf3e74f6b21862c1a,67777,2241,0x407d46f43862c12,0x17bdd582cb7a430e281a,0x4b7a9328a264d218721c1f,0x3884843341dc89c785684106192c74f5f3e6184e,264305,0x407ca937e2061816,2209,0x3295253fae2261817,0x3884a79045ba84e4dd510820c3258e9ebe7ce1452,0x17bdd53ba97b20a1a2c1e,0x407b6cb9b20a2c16,0x2f6fb72a241720a1a21c22,2225,0x887b7ff221c13,0x471dab0716f64143461822,0x5ecf8c8ae3bd82868e1422,0x388535015eb6dca512c21041864b1d3d7cf9e1052,0xb0e15b6b516a3df8101868e9e21c36,0x329525265f8621c17,0xd43e5f494f3f3d6102030d1d3c6183a,0xd43fda6766de195204061a3a78e143a,0x161b0f363bedd5ac4080c3474f1e103a,0x6be0e0ef7932a00becb420830c963a7af9f3e0c52,0x2365e616790b8ca40a1a3a2826,0x17bdd56f08ba20a1a281e,0x46c5df3432aca672050d1d21c2a,0x407d46e5220a2816,0x32952593db10521c1b,0x6a22e3122d8a98640a1a3a6182a,0x8d7fe6f025922ed8143474e142a,0x7fdc32a5f81821c1a,0xbf3e36d2e10306181e,0x17bdd58cb9f52060e141e,0xb0dfe00ddc7acf4102868e9e102e,0x2f6fb7029ad740c1c21c22,0x8878141421c13,0x471dab328e9e8183861822,0x5ecf8c8aee0d103070e1426,0x2365e6167fd6ab42060e1e1026,0x524260cae6f2a653332050d1d3e0c2e,0x7b74aef0da83368dfe0b821041864b1d3d7cf9f20056]
def jX:List ℕ:=[143150385,3377,0x42118e8c18884b441e,0x4288bad8e4442533822,68833,0xc0d37a394111094b3026,0xc14a47c718884a532426,2165905,0x17e712ee48111094a7202a,19601,3217,0x4083b2c20272012,0x17c9c8ae6a572221294f1c2a,3185,0x17cdbebec5932221294e30c2e,68657,0x17d5a28bafc24442529c7082e,0x40f9c2d1b4c30c16,0xbf45ddbea9870816,0x5edb7fba7100111094a71b0032,3073,0x5edf75cacbc58884a538d2f432,4328401,0x196f21ea1092f41b,0xa5e1653cfd24111094a71a6f036,3009,0x196f2a592106f01b,0xece354af2efb2221294e34eec36,0xbfbb4fddd130c2f41e,0x17ce410f9c26186f01e,0x4719bdb539d34c30eec1e,0x6a22e410c00e0618884a538d3ae436,68529,2993,0x408689d0910ae416,0x6a245f2ed9c5d5f2221294e34eadc3a,68465,2961,4780796385352723,0x6a2754adf45e9be4442529c69d6d83a,0x32a60d099484116d81f,0x8d874dcba870efd8884a538d3aed43a,0xbf3652ab7420c2dc1e,0x13d85051c684186d81e,0x17cd939eef3d10830ed422,0xb0ed30ac3c0f34b2221294e34ebacc3e,0x7fe7ce9f6852d816,0x888cd5d12d813,0x17b5f267b2b510a6d41a,2897,0x885169f6d40f,0x2f63e644a593429acc1a,0xf7a44327f3995798884a538d3aeac43e,133937,76497312235045911,0xf7a738a70e129f0111094a71a75d6c042,0x12f431f08b42104596c027,0x1cbcaf3826d6bf564442529c69d75ab842,0x406ae78e510ad416,0x7fe94a4f110a2c41a,0xbf2cf36682146c01a,0x17bdd468b8ae851ab81a,0x1ef2aeca021dcf958884a538d3aeb6b442,2785]
def jY:List ℕ:=[0x4b7a9437272cf10820c36b42b,0x524fa49906285cc31c111094a71a75d6eb046,8522449,0x40f10219c4106b01a,0x329d9a2a69410eb01b,0x5251da80ee05d73b424442529c69d75baa846,0xa5d9564c4ccd10822cb2b42a,0x236a5730d049d2c21045966b02a,0x236bd28de423b828411659aa82a,0xa492042ffc378a40a18884a538d3aeb76a446,2705,0x653287b2121051aa81f,0x96ebabf29129820a36a41f,0x148ecc67c18d35a89c0111094a71a75d6eea04a,68241,0x408b9a05886a012,0x6521aec30f48ea017,0x148f13204e2b11ebf7f2221294e34ebadde9c4a,0x1792f324ad8c69420830c9e9c2f,0x2e3bf1accc2e4239f3d8884a538d3aeb77a944a,0x417ec1e1f820c29c1e,0xbfb38c20520830a9422,0x12f324654b120a34a9423,0x2e3cc5cd9208c44782b2221294e34ebaddea8c4e,133681,0x12f324ab09a820caa8c23,0x2e3d99ee57e346358ba4442529c69d75bbd6884e,0x88969376a00f,0x17b1fcb2351d4329416,2641,0x17b5f2c2949310ca8c1a,4781810068917267,0x470de4682d622196881a,0x2e3e03fdfe1e017a8318884a538d3aeb77ae844e,0x2e3fac3530ada1906d8111094a71a75d6ef5e8052,0x406d60b704128016,0x4b7a9434b457540c1e801f,0x3362b753d3f26e5f9ef2221294e34ebaddebe7c52,0xb0d40a12eed1183420830c9e28c32,0x21cd83848a28c17,0xb0d9f493088390284106193c68832,0x4074c7b9bc28c12,0xbec9e45fa1868816,0xb0de64b1ffa6a6110820c3278e8436,0x2591597419e80a0821041864f1e8036,0x52564343a866b4fd1f420830c9e3e7c36,0x7b6a65ada501076cc58a58884a538d3aeb77afa7452,0xff3542fa920830a28426,0x1bc2e65e4841061468026,2561,0x88595336800f,0x17c9b8da3c5f820c28e7c26,0x329d9afc14820e7c1b,0x235ffb19650c1e520830a3a742a,0x7b6f88956c8baaaa41e1c111094a71a75d6ef5f67056,0x194322c162b20832aa8427,0x196bfcea208a841b,0x104797455d68841065568026,0x329523360d4168017,0x236d4b75401bc57820caae7c26,0x4b7a9434f93b88a2e7c1b,0x5232e8beeb9ec5956520832aba742a,0xa461653795d27fbbe441065576702a,0x1712efb9c05cb3d4cec62b2221294e34ebaddebee6c56]
def jZ:List ℕ:=[2513,0x4b7443b1ede2681018e6c23,0x171341e60705241f0121924442529c69d75bbd7de6856,0x7ff130c144122701a,0xbf3146e021048a681e,0x88a4cb9a6c0f,0xe25025ceaf83e1049e681f,0x1714386203bd856b0947c98884a538d3aeb77afbe6456,0x1715d3557b4806806463b0111094a71a75d6ef5f7e605a,0x2362f05814258fc40c1e27022,0x65194d896d4162701b,0x6a1a0294f2009138183c66c22,0x8d7706f0808a202103078e6826,0x979d780f361048e681f,0xf788278c5fb94a92060f1e6426,0xa46a3b2d357b4aac0840c1e3e6026,0x2673130f39b72c70562aa72221294e34ebaddebefe5c5a,0x8859542227413,0x236175f8a6106e21041851d2682e,133537,4782444063647763,0x23646b77c08a5a920830a3a6642e,0x2368dc144bd769041061474e602e,0x4071943b020a6016,0x6521af80d560e6017,0x6a2168b24b23fa7820c28e9e5c2e,0x2674099ce376b93ede09e58884a538d3aeb77afbfa545a,67969,2433,0x4095b9fff865c12,0x6521b44d5329a5417,0x267409a14eff831ca43bc4111094a71a75d6ef5f7f6505e,0x979d7c95381049a681f,0x5ec3b1d8cb184126a601e,0x17bdd4afe9984122a601e,0x2365e558f79e32f824d65c1e,0xbeae23ac824a6016,0x17bdceae52274965c16,0x46c5de37d0070ed20935a5422,0x32952867d421a5417,0x6a22e215cac57344126b65022,0x267500312dd1fdd42f3afb2221294e34ebaddebefee4c5e,0x26750037cf5a5594ebc38a4442529c69d75bbd7dfde485e,0x4b7a93288648c4123a601f,0x2362f0193cef2ed2091d25422,4782945803064339,0x2365e59859c05844123a65022,0x2f6fb891bdf52091525422,0x88ac2b6125413,0x471dac9a22dc4122a65022,0x8d7b75d4cfbc5d382474e4c22,0xb0db6eb3849da821048e9e4826,0x26769b1999c6012e7367918884a538d3aeb77afbfbe445e,0x3d84b9e09c89f18606c7b0111094a71a75d6ef5f7f7e4062,0x6a22e3d064fb57c41061474f25032,0x2f6fb04dc05c24b2501a,0xb0de656f2181273820c28e9e64c32,0xb0dfe0cbf3b97021041851d3ce4836,0x7ff6804dc20a2501a,0xbf37b2c02828a481a,0x979d78e62f828e481b,0x11af10167d26a46920830a3a79e4436,0x5246cc3c1e7d3fa36841061474f3e4036,0x4535eb1151d876e0231ae64442529c69d75bbd7dfdfa3862]
def ja:List ℕ:=[0x40f9c715a10c2481a,133409,0xbf5bd87612186441a,0x17bdd5247c10430e401a,0x4b7a9328e03b210c3a381f,0x45363d4203935f0ad2be358884a538d3aeb77afbfbf63462,2305,0x979d7dbb248296341b,0x45363d48a4a568c68d3934111094a71a75d6ef5f7f7ee3066,0x5ecf8beb611a1048a9a4826,0x2365e61676db3084122a6a4026,0x17bdd514ae4820a2a401e,0x46c5df344dd724e1048a9aa382a,0x407761ee820a4016,0x329529321682a3817,0x6a22e31248b516d20915356342a,0x32952914ab2163417,0x8d7fe6f043737b44122a6ae302a,0x45378602947f6208b8cf3b2221294e34ebaddebefefde2c66,0x45387c96df2198c3add48a4442529c69d75bbd7dfdfbe2866,0x7b011ab03969cf9e6b46d18884a538d3aeb77afbfbf7e2466,0x5249023bb05ab747ed20830a3a79f2343a,4783706599470099,0x5249026b084c7e78e441061474f3e6303a,0x2f6fb8fc68051051523422,0x88b73d7123413,0x471daceb23dc20a2a63022,0x524fa3c40c13de3933820c28e9e7ce2c3a,0x52540f7c2dd8db58521041851d3cf9e283e,0x148e85a1e6495eb37b920830a3a79f3e243e,0x99be7d9109b54d7c59bab72221294e34ebaddebefefdfa1c6a,0x17c1cd6763f4430e2301e,0x7ffbb054420a2301a,0x471dacf8f853861c62c1e,0x5ecf8c817b5210c38e2822,0x2365e6167c0a5d921871e2422,0xaf69ad29210e2657861c7a1c23,0xa16dc1c0ef9d843e7787164442529c69d75bbd7dfdfbf6186a,133281,0x407e2c0691062416,0x4b776b6c5da86a361817,0xa16e13ef6bcf2c8b2af8bd8884a538d3aeb77afbfbf7ee146a,2193,0x12dcab7608a23e8286ae1423,0xa16f5c9c19fb741266af0c111094a71a75d6ef5f7f7efde106e,0xa1729256d8dd1bcc99ebc32221294e34ebaddebefefdfbe0c6e,0x142ba736f43824c7606e02a4442529c69d75bbd7dfdfbf7e086e,0xb0dfe00dd5b84621048a9aba282e,0x524260cae6f2892b51209153576242e,0x5ecf8c6dbaea828a9a2822,0x2365e6167ee131110515362426,0xa479b397cd095d2d8782454d5da1c2e,0xbf3edb9ea828a281a,0x17bdd5b6a49910516241e,0x4b7a9328ed66b4145a1c1f,0xf6aa6552b53408daee1048a9abb61832,0x148d8e1845d8098c38d209153576e1432,0x4b7a9328ea83f2062e141f,0x19b09933f45ab5e19144122a6aede1032,0x1ed40e60c2bbe3f7bc382454d5dbe0c32,0x7b27a21e4bccbfcfd0d0a1048a9abb7e0836,0x3010b84a3ea19f559d7e9770111094a71a75d6ef5f7f7efdfa0072,247573,3857]
def jb:List ℕ:=[0x433ae6b10f1c112,0x4392bd27ff1bd12,12017,0xc1fcd25e6f1b912,3809,0x1015dd8035f1b512,3793,0x140bedda84f1b112,11969,0x1befbac4b3f1ad12,3761,0x1fe5cb1f02f1a912,44705,0x2bb7549911f1a512,3729,0x2fad64f360f1a112,11921,0x40a3cdcc817a012,0x17e18efe761ff19d12,175745,3713,0x41ae863cf1579c16,0x2f9b4c131266f19912,3681,3697,0x88cce737980f,0x47493ff1ff85f19512,20065,0x40a4ea5bd279412,0x5efb218b8334f19112,0x810fcb0bd55b9416,3665,0xc0716ece4ab79016,0xa608da355dfbf18d12,3633,20033,4785394447518739,0xd560cbdeea5af18912,20017,0x40a646152278812,0xed12ad786e09f18512,0x8006ad7739b8c12,0xbf67d303a1378816,0x17bdd81aa52126f8416,0x236eca488bd8570f18112,151057,3601,0x412cbeb381278016,0x237045a5815924ff17d12,36337,3585,4785665986755603,0x23733b249bf1eaef17912,0x17c1ce34dd879bb7c16,0x17c9b203c4c61377781a,0x46d7a3e30a58b1df17512,3537,0x40f9cb2571337c16,0xbf69ad3662677816,0x979d7fa5284cf7417,0xb0e8c47ec63f754f17112,19921,0x40a8fd8f4277012,0xb0ea3f9cdfd7b7bf16d12]
def jc:List ℕ:=[0xbfbb588bb13336c1a,0xb0eeb0398e6d3c2f16912,19873,560561,0x32aa91304576817,0xb0f78fba641bc71f16512,0x17d093bba94ccb641a,0x25e1048e2364cef641b,0x2592a51ecd753000f16112,3457,0x19741f071113601b,0x2592ec20bce761d7f15d12,150897,7164659603299347,0x25933322ac5993aef15912,0x23a21944f71332b5c1e,3441,0x27983f58fe26657581e,0x25941fc2b0def9d5f15512,0x4130f165524b5416,17894753,0xca5c67213f8acf541b,0x2e6b7840b8c0b5b4f15112,19793,3409,0x40acf0f1c275012,0x2e6b8ff29a5c32b3f14d12,0x2e6b900644b1de02f14912,0x8092b4adb92b4c16,0xbfc92aba21257481a,0x2e6bd710124824c9f14512,0x5edf466be2cb22b3b4c1e,0x5ef2f0c38a3a45677481e,0xa5fcbe59d1018acef441e,0x3de4a02444912370f14112,0x21e7a3784447581b,0x5ed3859bbe9c9995b501e,3393,0x5ed77bac20e31332b74c22,0x5eeb25ea1b8226656f4822,36145,0x4082a0ce2474812,0x769d0a4643a94ccadf4422,0xfe9722bcb222334c1e,0x23974bef7a44467481e,0x17d57ba817a1888cf441e,0x237041b2158d7109995bf4022,0x5284aea3fbf257e77ff13d12,3313,3329,0x88e459273c0f,0x5284aebba9e636d8d6f13912,0x32b6f917774442573823,0x5286e4ea8fbd0d3c95f13512,0x17bde0ecda7792b33c1a,0x17c1d7071e1e12567381e,4786782260901907,0x4719c8b88e5524acf341e,0x528d862bf1621d76b4f13112,19665,0x65650546858884b73423,3281,4780205344764947,0x5edf4f06cdcc111096f3026]
def jd:List ℕ:=[0x52965d9c1d558a54cbf12d12,0x237041f176d24ee26656fb3826,0x2371be0ad2092d54ccadf73426,0x40f9cd1364633816,0xbf448d2f58c73416,0x23762e68d4158fc9995bef3026,0xb0ed31280987fb31332b7df2c2a,0x1ed92ab927c70764dcaf12912,36017,3249,0x40b2fde5a472812,0x1ed92abaa2e5211cc31f12512,0x7671ba660c6392b3b2c1e,0x2f63e8d498cb231b2c1a,0x46be79975ee801a1256772822,0x46bff4b577c2af924acef2422,0x291efa40d7ee322e800f12112,0x40b182884273012,0x40f9ce3f11332416,35985,0xbf75c6da82672016,3233,0x979d8124b626f2017,0x291f6451f889ee547c7f11d12,0x4b840cff70d762221295f1c2b,0x2e42d97ec768f3529eef11912,0x5edf538987018884b732426,0x7fd596ae98632416,0x8e3b36ee25e8111096e7202a,0xd54114092a0722212dcf1c2a,0x2371bd8c119963e44425b9f182a,0x3367697efc87d70167df11512,0xb0ed31676b8a4094ccadf7b242a,0x2f67def6ba318c6b241a,0xf7a5be8301d7e189995bef7202a,0xf7aa2ee0d2caa571332b7def1c2e,0x11b0e985ba3d168e26656fbdf182e,0x525ab0ecd7ab85aa654ccadf7bf142e,0x7b74b2ab8ad716798833cf11112,0x80153f5c72331c16,0x88edbc7131c13,0x17b5f5508a4e4671816,3169,0x8886ab47180f,0x2f63e92d7d2d8cf1416,35953,0x40841dcee471812,0x17b1ff4a12c58f1412,0x235e7fbb8cf46b4119f101a,0x7b79d56ff55e1b1daa833f10d12,68689,3153,0x40b82d924871012,0x6521b8e4bf14f0c17,0x7b79d5b6adeab8fa0da8af10912,0xaf7c8a397503e1d8444252bdf082f,0xf682a3c69be9bdc3915a1f10512,0x17bdd5ea41f699b1816,0x17c1cf29e2bb4cd30c1a,0x17c9afc7966299a7081a,0x5ecf8cf657291334f041e,3137,0x12dcab760c1c961335f041f,0xf6972e917eae3637cb040f10112]
def jP:List ℕ:=[3089,0x88f85ea130413,0x2bd4d1fea1ec06715111094a73f0033,0x2e206a9b1ebf13dcfb9987f0fd12,0x2373386b823c56322212dcf30c2e,0x237338e98bf911244425b9e7082e,0x46dc120547b06f98884b73cf042e,0xd44d2b01d340fb0111096e79f0032,0x12dd431371bc9f111094a71f0033,0x148c09410fd6a29ade722212dcf3efc32,0x4cd806c4a04d9ab654d896f0f912,0x801a2fdf08630016,0x88f843e230013,0x17b5f597aa6710c6fc1a,3057,0x88888526fc0f,0x2f63e9749d46218ef81a,0x96e234c0a2604219ef81b,0x4cd8ab18c1fe038179ff1df0f512,0x1c499fb14c2f62539ef41b,0x4cda980c502cee6be8617cf0f112,68545,134113,0x32acfb061186f41b,0x25deea1965b234ef01b,0x4cda9826d2fa71776e697bf0ed12,0x5e49d2e19e48432221294e75eec37,0x4ce103485c564b3867e132f0e912,0x979d7ac740130f041b,0x6a170d94c32ecff4cd3afc1e,0x88f929aafc0f,0x6a18887400df5151334eaf422,0x19766726108af41b,0x6a1cf892f7e2d242669d6f022,0x32a59e452146f01b,0x6a25d813cd523334cd3aeec22,0xd439edef0a2bda299a75ee822,0x4ce2f0566d3b0b3a8b2dc1f0e512,0x12dd75979c0fe18884a538f2f433,0x8d81620fd4daa5c111094a71e6f036,0x8d8a4190e2aafc32221294e3ceec36,0x1ef17b143fb3b74a4442529c79ee836,0x97a5f525f8130e2f41f,0x472199274c6c261c6f01e,0xd519aa064b234c38eec1e,0x6a216775dd3e51a9871ee81e,0xf6ac9ac4530a871d618884a538f3ee436,0x63f0bcd471762e0b07a110f0e112,0x2f6bcd4b667b10c72ec1e,0x21d81b24452ec17,0x8e13ccfb14ca218e6e81e,35761,0x4086977f246e812,0xa5c5ae949789431cee41e,2977,0x32952e153a10ee417,0x23676038e4277208639ee01e,0x63f10f0df99d03f00dbe5ff0dd12,0x408599f6210ae816,0x80213a187852dc16,4262801,0x410c138482086e01a,0x96eed541daf9d495edc1b,0x63f1b36af1b9529a0468aef0d912]
def jQ:List ℕ:=[0x4b80e6d3141a48c31ed81f,0x63f205a00f43eb010d1b1df0d512,0x32d3dc377617fa698884a539d7ae436,0xf6c2b36c021be64038111094a73af6e03a,0x13cffb6441114ae41a,0x17c5b190fc582296e01a,0xf6c4e99ae01afede0f2221294e75eedc3a,0x65328ef826414edc1b,0xf6c95552fa0697cf564442529cebded83a,0x148fe72dd926d8ebc158884a539d7bed43a,0x82b29e046173c1b45d1f1cf0d112,0x97ae3dfcda851ae81b,0x471da6ce6b1f428d2dc1e,0x767986367f46851a6d81e,0x8e333de36a8d10a34ed422,0x236ec6148e34c4421469ed022,0x82b2f048f58fb57aafe993f0cd12,2881,0x36cdc8148e98b16872221294e34ebecc3f,0xa91bbd4accc397aad47692f0c912,0x329da164bd208ee01b,0x46c5deb6bee4816218e7ad822,0x329da17f7d821ad81b,0x6a245d34964d9cd431cf6d422,0x2f7b848ab9fe8a5ad81a,0x2361763622ead35114b6d41e,0x52375476fdb2116a2c8639eed022,68433,0x408891fac86d012,0x329522b9728ed013,0x52398a473b91c1431310c73decc26,0x96e234c0b797d429ecc1b,0xf68dabf7a45cda9052218e7bec826,0xc0250bb9c36acc7cce1459f0c512,0x417eced5b410c2cc1e,0xbfcf9ac9282186c81e,0x97a5f67d158218ec81f,0xe2534e11c1dc910431ec423,0xc0260237f5c413b6dc8cb8f0c112,0x14900a93bc07324f46b2221294e75efacc3e,0x2e3fcf702e324db418a4442529cebdf6c83e,0x2362f11524a586b452dacc1e,0x6a1a0390db7285a8a5b6c81e,0x3da7f9514348f1f70318884a539d7beec43e,0x97a5f6c60310430ec423,0x3da86363de848a28fb8111094a73af7dec042,0x11c56c8d974dc5889eec18ff0bd12,2801,0x2a7035fc79499c230c79ec027,0x629c6a214c0cc6b334618f3ebc27,0x1616fd0559a3c7c80cb8bcef0b912,0xbf2c8232d214ad41a,0x17bdd647521c4296d01a,0x329526c981216d017,0x235e7fbb9d8064210a5ac81e,0x88902b36d00f,0x17b2005e9e0221ac816,0x46ba0938977d601214b6c41e,2849,0x890e81cac80f,0x328cbbe94316c413,0x6a159276b5d0fa84296ec01e,0x979d83da2c214ec01b,0xd426b3127159067852debc1e]
def jR:List ℕ:=[0x32952f32b810ec017,0x4b7442a3fa41b21ebc17,0x523988e44d75b2aa0610a5beb822,0x1691f147edfa0a58258189df0b512,68337,0x40c77e03e86b812,0xaf604002833029db10820d3eb42b,0x170cdb465b043eb336d4954f0b112,0x106c5e6d0e7d0036246f111094a71a75d7eb047,0x30467747aa200e42114277d3f0ad12,0xff702925510430c2b426,0x13e742b05c2086186b026,0x1793ef9798d92d208639eb027,0x89164756b80f,0x4b776ae6a2c2d411eb01b,0x52398972514c550b4b410c73eac26,0x304e268be0a6d922c1fa07b2f0a912,0x161a698c38bd0f4d11863cf2b42a,0x18506925e9994314230c79e6b02a,0x52564448020f17536b4618f3ceac2a,0x17c9b87e5563410c30eac26,0x52587a8e91e7c0ab728c31e79ea82a,0x3055da4e5d756f7fc6f23119f0a512,133777,0x9704ebeb706e0821871ea827,0x2bd93d24069ba938310430ebea42b,0x30749616304c96a34f1edca8f0a112,0x17b2008a1e13432ac16,2737,0x17b5f6b42ad110caa41a,4791060505732115,0x470de859c3a02196a01a,0x1c49082d47a91f259ea01b,0x307498031d39fa8a5b0b63d7f09d12,0x309356aeb5c2ed00c8dee24ef09912,0x408ba948e4129816,0x36c911582f0b20be5841061d3e982f,0x30b9ba595235e1407513c6b5f09512,0x106d0dbf284e160cc9bb4442529c69d75faa847,0x7b370b1c493a883e966598884a538d3aebf6a446,0x12dd104bca527d20ab6a41f,0x7b4b962dd73c7d416f790111094a71a75d7eea04a,0x4074d6511c2a412,0xbf08fdd28186a016,0x12f109c96ef58ea017,0x7b4b9701f21856086733f2221294e34ebafde9c4a,0x26736508a813fbce42408e4442529c69d75fbe984a,0x4cd70fa51b083b7a7724f58884a538d3aebf7e944a,0x2019f537c4a37a14fb08afcacf09112,0x17cdb2aeb927410c30e29c2a,0x2f876bb911de821861c6982a,2657,76431842957760535,0x5edf618c819510430c38e942e,0x97a5f817f320830e9423,0x6a188931b0fa11c20861871e902e,0x41bcb9f88d06dffbf20861c79e902f,0x201cd633599ad2cb4611b5943f08d12,0x970b3be986f7f410c32ea9c2b,0x32a60da674820ca9c1f,0x6a2d3d332f887e6821865d6982a,0x6521aede675169817,0xb0e5c9d10b8ca1510430cbae942e,0xe25cc6d78ab1b208b2e9423]
def jS:List ℕ:=[0xf68fe1988e395b182420861975e902e,0x1ed104a385588aad9f3410c32ebe8c2e,0x201fb743795cfe01a8455ee8af08912,0x5ebfc5dd1ebe865a981a,0x329522ec4141a9817,0x2362efda9e05f6d10cb6941e,0x17bdce2108fe61a9816,0x235e7fbb2244575c369416,0x522e7cd76a065627ac2196e901e,68193,0x40cfe39cd869412,0x89282eb6940f,0x17b201049fc410e9016,0x5230b29001d5f9ea83432de8c1e,0xbec838e764529816,0x17bdd23b33a58a69416,0x32952fe0738269417,0x235e7fbb23bf96c114e901a,0x46ba09381cdf7fb229e8c1a,0xf684d46fb6c1373c3a865be881e,0x202127c3d55e3776dea039fe1f08512,2625,0x389242c57f14a410820c3259e8437,0x20212801731f39927dbda24c0f08112,0x8030a8ebb20928c1a,0xbf2efe6f010492801e,0x329da3ffa720416841f,0x20dffbc2e00b6bd6950cbe801f,0x2022989b7a56c9cdc76333177f07d12,0x202765f7dd6fbdac15cd729aef07912,0xca10bb5b991126981b,0x19aecd898fc881f1bc3420830e9f28c32,0xca2190377428b28c1b,0x19af5af4be84421736a841061d3e68832,0x17b9e49e341320d28c1a,0x4715c4457fd241a6881a,0x19afc5075980fe9fbe910820c3a7ce8436,0x19b16d3e8c1057478c021041874f9e8036,0xe263164d9fd4b50c9e801f,0x291a012372a150c22f7420830e9f3e7c36,0x7b601cf7749fb607d9a96841061d3e7e7836,0x23198c7bc037c6a6f02a1d815f07512,0x8d7412aead4f1c910430c38f28432,0x1979ac6a2092841b,0x8d7882cda7e7ee020861871e68032,133633,0x893111b128413,0x6510e8242da68013,0xd42e1a6aa6a050f410c30e3ce7c32,0xf7928367a9e06ae821861c79e7832,0x40907b80620a7816,0x4b7a9434b5cd21061e781f,0x52402b126ac9cee0a510430c38f3e7436,0x231a077f6bca08960da0833f4f07112,0x291646c180a74119d5910430cbafa8432,0x893110f68c0f,0x9795129a06209a841b,0x2916b0d126a3246a51020861975f68032,0xe25025cf412f9104b6801f,0x387e709cacb7e48df57410c32ebee7c32,0x3da29685d873da1b616821865d7de7832,0x17bdd6986fa64124a781e,0xaf64f713f68a9acd5165e781f,0x7b2cc3a494b0b4663b73d10430cbafbe7436]
def jT:List ℕ:=[0xf6306f36d69fd1d9ea20420861975f7e7036,0x28f0e59543c9ca35b39fcafd3f06d12,133601,2529,0x40d9c3d7d1067416,0xaf56d1df5911965681059e6c23,0x28f16074fcf4bf4e40d356282f06912,0x979d855bbb104b2801f,0x5ec3b3c15996412ca781e,0x2365e5593a2d0ed82596741e,4792092842950675,0xbecd0bc3e28a7816,0x17bdd2d73fe55167416,0x46c5de381410df4104b2e7022,0x32953177f420e7017,0x6a22e2160ecf4b2412cba6822,0x20e0de0014cf29b51412cbe6823,0x28f2d11e6b180033c6730f8c9f06512,0x28f2d1381a4f78dbd78076660f06112,0xaf64f713f68a85bf14327a7823,0x329523385c21a7817,0x523989a199776d826450c9ea7022,0x2f6fbcbaa61410492a7022,0x96ebac798897010496a7023,0xf6944c056011067083a193d66c22,0x4b7443b2864488101966c23,0x148c092add05b36cfca14327ae6826,0x893d2d6a700f,0x471db0e2a59a4124aa6822,0xe2599e0f20b9e4124ae6823,0x23f43303139738543f92864f5e6426,0x2e39df2dbf62443d34850c9ebe6026,0x28f722dd1c088f62156f78197f05d12,0x378996a5023a429210918f676f05912,0x329523386e1267417,0x524260e2a8a9d399fa821861c79f26836,0x2f6fb48e5dda28b2681a,0x5246cc9ac2956c9fe110430c38f3e6643a,0x5246cce1cc5990e75020861871e7ce603a,0x803a89cba20a2681a,0xbf3332890828a601a,0x12f217234d6868e601b,0x52540ebed9fa9c2837410c30e3cf9e5c3a,0x148e1b87e66c47fbf76821861c79f3e583a,0x378b826bc81d7c62bd7eb609df05512,0x40f9d73a820c2601a,133505,0xbfa09ff8f41865c1a,0x17bdd70b140e830e581a,0x96f1fbf158d711069e541f,0x378b82760e1053c6a52019a64f05112,0x6a245d33bd32ae0104b2ea6026,0x5ecf8baf349810492aa6026,0xf7957630837d4bf20965d65c26,0x5246cbdd4f0cd4d1fe412cbae5826,0x2f73a416e2c8a2ca601a,0x7679880abc5f145965c1e,0x236760771147dc628b2e581e,0xa480541bc718b50e55825975e5426,0x4b7a932972d0e1061e541f,0xf6b105d6af435cc994104b2ebe502a,0x378cf35d1a5e8bcf04e51ee23f04d12,2401,0xe25fee955b3648101869e4c2b]
def jU:List ℕ:=[0x378cf36c82cf1822542ab073af04912,0x2365e61695057764124aaa5826,0xaf69ad29210802a34124aea5827,0x17bdd6ff38e620a2a581e,0x523bbf2ad95e12729582495d65426,0x4095cb6e620a5816,0x6521be6f434965417,0x52402ab3a33bd4ae1410492bae502a,0x46c5df3493fa59d82495565426,0x32953289c44165417,0x6a22e3128f3730410492aae502a,0x148d009e4be0f0531bb2092575e4c2a,0x4b7a92a241a6c61e4c17,0x19b00bb87fc3be24dba4124aebe482a,0x378f59e9eb96c2317c1e70661f04512,0x3790cacbd806ee70814d62240f04112,0x4ee13a149cc652b46eb0cb167f03d12,0x148e3ee7df8a45b4adc20861871e7cfa503e,0x46c759950d8596ca2cba501e,0x1ed4bf277c6fb48ea4b410c30e3cf9f64c3e,0x329da5ba0d80964c1b,0x1ed4e285faed8bf6f5a821861c79f3ee483e,0x2f6fbd5e9bcc828aa501e,0x894cb7ca500f,0x471db159325220a2aa4822,0xe2599e0f2e29c20a2ae4823,0x2e3d0c5e317f10fdcd910430c38f3e7de4442,0x33605e30f1fec7eaa4020861871e7cfbe4042,0x7b46736985da546834db7410c30e3cf9f7e3c42,0x51d0fb0c6b70240611ed0d00ef03912,0x17c1d1c99292830e2481e,0x8041d390a20a2481a,0x471db16900911061c64422,0x5ecf8c23c9e020c38e4022,0x2365e6169918fd741871e3c22,0xaf69ad2921179b74830e3e3823,0x51d17600ae6e82897e0ee9dd5f03512,133377,0x409afb7c71063c16,0xe2599e0effa10869e341b,0x51d1761016985abfd0b80847cf03112,0x3295326c5320e5017,0x8d7fe6f08da90324124aaba482a,0xb0dfe00dd39168010492aaea402e,0x524260cae6f43c78372092555d63c2e,0x5ecf8c13fba0828aaa4022,0x2365e6169a15ff710515563c26,0xa479b397cd0dc7486e4124aabae382e,0xbf3900878828a401a,0x17bdd769f17f105163c1e,0x4b7a932983ee620a2e381f,0xf6aa6552b53872f5d582495575e342e,0x4b776b6cf4fa761e3417,0x148d8e1845d8522737410492aaebe3032,0x51d361c252616e2a5bcc9a4dbf02d12,2289,0x20e174eee7f5936a78101868ebe2c33,0x51d4d27606542aea8aee27e9af02912,0x51d82effe7e9cf6df82c91da1f02512,0x806c9290d570ac758ffcb5458f02112,0x7b4b96deb2a8b600e1ded10430c38f3e7dfa3446,0x6521befa8049a3417,0x7b4b97256b3553dffc6fc20861871e7cfbf63046,0x46c5df3499a870d414555a3426]
def jV:List ℕ:=[0x32953314ff41a3417,0x6a22e3129601cf4828aab63026,0x7b5b00235e47011304a2b410c30e3cf9f7ee2c46,0x96ebad01bfb348086ae2c23,0x7b6545cf85fe0a891df2a821861c79f3efde2846,0x7b74af14302175ecedd7910430c38f3e7dfbe244a,0x2674add2134d953ca3a85020861871e7cfbf7e204a,0x8f016c465c0b1413719c5496ff01d12,0x23676134fdb301c20c38f23026,0x2f6fbd9fd4a4828b2301e,0x6a22e312971e4fb41871e62c26,0x3295335ca5a62c13,0x8d7fe6f091dcaca830e3ce2826,0xb0dfe00dd8c0d891061c79e242a,0x524260cae6f46de0f020c38f3e202a,0x1068426d987efe552e3941871e7e1c2b,0x91ebe5ab838b200f7e4aea15ef01912,0x8048dcb4a20c2281a,0xbf3fcb0114186241a,0x17bdd79d5388830e201a,0xaf603f9d6a1cd05a20e3e181f,0x91ec609581b173325999d0ee5f01512,133265,0x409f6ddf81062016,0x2bd51d6c8fd1cbb5c828ebe1423,0x91ee4c0a1f4f8815a7cbe48fcf01112,2177,0x6d9350423fbb969344080c3474f3e103b,0x91f31893fb2c716aa67064ecbf00d12,0x91fd2d120cb31bbdb09ac3a72f00912,0x10c063b71828431a6191fce259f00512,0x4b7a9329858462061e301f,0x19b09933f45b01b1b924124aabafa2832,0x1ed40e60c2bbe22ffe982495575f62432,0x7b27a21e4bccbfedbda8010492aaebee2036,0x3295335c9b2163017,0x8d7fe6f094d261220a2aada282a,0xb0dfe00ddb97ef9414555b6242a,0x524260cae6f48b87e0828aab6e202a,0xf630702e36d6c4272fd572092555d7de1c36,0x895bbbc123013,0x471db1f92c8220a2ca2822,0x5ecf8cb5fd314145962422,0x2365e6169f463a8828b2e2022,0xaf69ad292118cf07105165e1c27,0x17124b32c955a3048ece0e4124aabafbe1836,0x1ec0eb152e87d0b943fc1d82495575f7e1436,0xaf603f9d6a1ce14d20e3e141f,0x266f8af793b9fe6e5dd2c410492aaebefe103a,0xaf69ad292118879d2060e3e1027,0x2e1ecf2779a2353071bcd32092555d7dfe0c3a,0x35cf5c087852d5685e66524124aabafbfe083a,0x2f03cd32d7d66fde8fb48f4982495575f7fe043a,0x2ba652df953794e065db78c7b0f00112]
def jG (i:ℕ):List ℕ:=match i with | 0=>jN | 1=>jO | 2=>jW | 3=>jX | 4=>jY | 5=>jZ | 6=>ja | 7=>jb | 8=>jc | 9=>jd | 10=>jP | 11=>jQ | 12=>jR | 13=>jS | 14=>jT | 15=>jU | 16=>jV | _=>[]
def jH (i:ℕ):Option gb:=if i< 1078 then some (dE8 ((jG (i/64)).getD (i%64) 0)) else none
def mr (a b:List ℕ):List ℕ:=(List.range 9).map fun k=>(List.range (k+1)).foldl (fun C5 j=>C5+a.getD j 0*b.getD (k-j) 0) 0
def i8 (a b:List ℕ):Bool:=(List.range 9).all fun i=>(List.range 9).all fun j=>if i+j>=9 then a.getD i 0*b.getD j 0==0 else true
def gg (a b:List ℕ):List ℕ:=(List.range 9).map fun k=>a.getD k 0+(if k==0 then 0 else b.getD (k-1) 0)
def kW (a b:List ℕ):Bool:=decide (a.length<=9)&&(List.range 9).all (fun k=>a.getD k 0==b.getD k 0)
def jD (i:ℕ):Bool:=
 match jH i with
 | none=>false
 | some nd=>
  nd.elems.valid &&
  if nd.kind==0 then nd.elems.isEmpty&&kW nd.p [1]
  else if nd.kind==1 then
   nd.elems.all (fun e=>nd.elems.disj (jJ e))&&kW nd.p [1,nd.elems.len]
  else if nd.kind==2 then
   nd.s0< i&&nd.s1< i &&
   match jH nd.s0,jH nd.s1 with
   | some n0,some n1=>
    nd.elems.eraseFirst nd.piv n0.elems&&(nd.elems.inter (jJ nd.piv)==n1.elems) &&
    kW nd.p (gg n0.p n1.p)&&(n1.p.getD 8 0==0)
   | _,_=>false
  else
   nd.s0< i&&nd.s1< i &&
   match jH nd.s0,jH nd.s1 with
   | some n0,some n1=>
    n0.elems.disj n1.elems&&(n0.elems.union n1.elems==nd.elems) &&
    n0.elems.all (fun e=>n1.elems.sub (jJ e)) &&
    kW nd.p (mr n0.p n1.p)&&i8 n0.p n1.p
   | _,_=>false
def jE (lo:ℕ):ℕ->Bool | 0=>true | k+1=>if jD (lo+k) then jE lo k else false
theorem jp:jE 0 64=true:=by rfl
theorem jq:jE 64 64=true:=by rfl
theorem k0:jE 128 64=true:=by rfl
theorem k1:jE 192 64=true:=by rfl
theorem k2:jE 256 64=true:=by rfl
theorem k3:jE 320 64=true:=by rfl
theorem k4:jE 384 64=true:=by rfl
theorem k5:jE 448 64=true:=by rfl
theorem k6:jE 512 64=true:=by rfl
theorem k7:jE 576 64=true:=by rfl
theorem jr:jE 640 64=true:=by rfl
theorem js:jE 704 64=true:=by rfl
theorem jt:jE 768 64=true:=by rfl
theorem jw:jE 832 64=true:=by rfl
theorem jx:jE 896 64=true:=by rfl
theorem jy:jE 960 64=true:=by rfl
theorem jz:jE 1024 54=true:=by rfl
theorem kE:(List.range 120).all (fun i=>(jf i).length==8)=true:=by rfl
def i9 (p:ℕ->Bool) (lo:ℕ):ℕ->Bool
 | 0=>true
 | k+1=>if p (lo+k) then i9 p lo k else false
lemma iA {p:ℕ->Bool} {lo pr:ℕ} (h:i9 p lo pr=true): ∀j,lo<=j->j< lo+pr->p j=true:=by
 induction pr with
 | zero=>intro _ h1 h2;omega
 | succ pr ih=>
  intro j h1 h2;dsimp only[i9] at h;split_ifs at h with hc;by_cases hj:j=lo+pr;{ subst hj;exact hc };{ exact ih h j h1 (by omega) }
theorem kK:i9 (fun i=>lZ (jf i) (jf (i+1))) 0 119=true:=by rfl
lemma kJ:∀i< 119,lZ (jf i) (jf (i+1))=true:=fun i hi=>
 iA kK i (bb _) hi
def je (v:List ℤ):ℤ:=
 let v0:=v.getD 0 0;let v1:=v.getD 1 0;let v2:=v.getD 2 0;let v3:=v.getD 3 0
 let v4:=v.getD 4 0;let v5:=v.getD 5 0;let v6:=v.getD 6 0;let v7:=v.getD 7 0
 2*(v0*v0+v1*v1+v2*v2+v3*v3+v4*v4+v5*v5+v6*v6+v7*v7)-2*(v0*v1+v1*v2+v2*v3+v3*v4+v4*v5+v5*v6+v2*v7)
def jk (k:ℕ) (v:List ℤ):List ℤ:=
 let v0:=v.getD 0 0;let v1:=v.getD 1 0;let v2:=v.getD 2 0;let v3:=v.getD 3 0
 let v4:=v.getD 4 0;let v5:=v.getD 5 0;let v6:=v.getD 6 0;let v7:=v.getD 7 0
 match k with
 | 0=>[v1-v0,v1,v2,v3,v4,v5,v6,v7] | 1=>[v0,v0+v2-v1,v2,v3,v4,v5,v6,v7]
 | 2=>[v0,v1,v1+v3+v7-v2,v3,v4,v5,v6,v7] | 3=>[v0,v1,v2,v2+v4-v3,v4,v5,v6,v7]
 | 4=>[v0,v1,v2,v3,v3+v5-v4,v5,v6,v7] | 5=>[v0,v1,v2,v3,v4,v4+v6-v5,v6,v7]
 | 6=>[v0,v1,v2,v3,v4,v5,v5-v6,v7] | _=>[v0,v1,v2,v3,v4,v5,v6,v2-v7]
theorem kG:(List.range 120).all (fun i=> let v:=jf i;let ht:=v.foldl (·+·) 0;v.all (fun x=>decide (0<=x))&&decide (1<=ht)&&decide (ht<=29)&&decide (je v=2))=true:=by rfl
def ji (i:ℕ):Bool:=(List.range 8).all (fun k=>
  let j:=jh i k;decide (j< 120)&&(if i==[7,6,5,4,3,2,1,0].getD k 0 then true else jk k (jf i)==jf j))
theorem kI:i9 ji 0 120=true:=by rfl
lemma kH:∀i< 120,ji i=true:=fun i hi=>
 iA kI i (bb _) hi
theorem kD:(List.range 28).all (fun d=> let k:ℤ:=(d+2:ℕ);let k':ℤ:=(29+2-(d+2):ℕ);let L:=(List.range 120).filter (fun i=>(jf i).foldl (·+·) 0==k);let L':=(List.range 120).filter (fun i=>(jf i).foldl (·+·) 0==k');((List.range 8).all (fun t=>L.any (fun i=>decide (0< (jf i).getD t 0))))&&(L.length+L'.length==8))=true:=by rfl
def j1 (i:ℕ):Bool:=if (jf i).getD 6 0==0 then decide ((jf i).foldl (·+·) 0<=17) else true
theorem j7:i9 j1 0 120=true:=by rfl
lemma j6:∀i< 120,j1 i=true:=fun i hi=>iA j7 i (bb _) hi
theorem j8:(List.range 16).all (fun d=> let k:ℤ:=(d+2:ℕ);let k':ℤ:=(17+2-(d+2):ℕ);let L:=(List.range 120).filter (fun i=>(jf i).getD 6 0==0&&((jf i).foldl (·+·) 0==k));let L':=(List.range 120).filter (fun i=>(jf i).getD 6 0==0&&((jf i).foldl (·+·) 0==k'));([0,1,2,3,4,5,7].all (fun t=>L.any (fun i=>decide (0< (jf i).getD t 0))))&&(L.length+L'.length==7))=true:=by rfl
def iq (i:ℕ):Bool:=if (jf i).getD 5 0==0&&(jf i).getD 6 0==0 then decide ((jf i).foldl (·+·) 0<=11) else true
theorem ix:i9 iq 0 120=true:=by rfl
lemma iw:∀i< 120,iq i=true:=fun i hi=>iA ix i (bb _) hi
theorem iy:(List.range 10).all (fun d=> let k:ℤ:=(d+2:ℕ);let k':ℤ:=(11+2-(d+2):ℕ);let L:=(List.range 120).filter (fun i=>(jf i).getD 5 0==0&&(jf i).getD 6 0==0&&((jf i).foldl (·+·) 0==k));let L':=(List.range 120).filter (fun i=>(jf i).getD 5 0==0&&(jf i).getD 6 0==0&&((jf i).foldl (·+·) 0==k'));([0,1,2,3,4,7].all (fun t=>L.any (fun i=>decide (0< (jf i).getD t 0))))&&(L.length+L'.length==6))=true:=by rfl
lemma Set4.valid_parts {s:Set4} (hv:s.valid=true): oK s.b0=true/\oK s.b1=true/\oK s.b2=true/\oK s.b3=true/\(∀a∈s.b0,a< 30)/\(∀a∈s.b1,a< 30)/\(∀a∈s.b2,a< 30)/\(∀a∈s.b3,a< 30):=by simp only[Set4.valid,bN,dJ,fZ] at hv;exact⟨hv.1.1.1.1.1.1.1,hv.1.1.1.1.1.1.2,hv.1.1.1.1.1.2,hv.1.1.1.1.2,hv.1.1.1.2,hv.1.1.2,hv.1.2,hv.2⟩
lemma Set4.beq_eq {s t:Set4} (h:(s==t)=true):s=t:=by
 cases s;cases t;change (_&&_&&_&&_)=true at h
 simp only[bN,fa] at h;rcases h with⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩;rfl
lemma Set4.card_toFinset {s:Set4} (hv:s.valid=true):s.toFinset.card=s.len:=by
 rcases Set4.valid_parts hv with⟨sB,hs1,hs2,sf,uJ,rd,sa,C6⟩;let xs:List ℕ:=s.b0++s.b1.map (·+30)++s.b2.map (·+60)++s.b3.map (·+90)
 have pa:xs.Nodup:=by
  have sU:(s.b1.map (·+30)).Nodup:=(oM hs1).map (fun _ _ h=>by omega);have pV:(s.b2.map (·+60)).Nodup:=(oM hs2).map (fun _ _ h=>by omega);have sV:(s.b3.map (·+90)).Nodup:=(oM sf).map (fun _ _ h=>by omega);dsimp only[xs];rw[e6,e6,e6]
  refine⟨⟨⟨oM sB,sU,fun a ha b hb=>by rcases am hb with⟨b',tI,rfl⟩;have:=uJ a ha;omega⟩,
      pV,fun a ha b hb=>by rcases am hb with⟨b',tI,rfl⟩;rcases b5 ha with h | h;{ have:=uJ a h;omega };{ rcases am h with⟨a',ha',rfl⟩;have:=rd a' ha';omega }⟩,
      sV,fun a ha b hb=>by rcases am hb with⟨b',tI,rfl⟩;rcases b5 ha with h | h;{ rcases b5 h with h | h;{ have:=uJ a h;omega };{ rcases am h with⟨a',ha',rfl⟩;have:=rd a' ha';omega } };{ rcases am h with⟨a',ha',rfl⟩;have:=sa a' ha';omega }⟩
 have hlt:∀a∈xs,a< 120:=fun a ha=>by
  simp only[xs,ea,List.mem_map] at ha;rcases ha with (((h |⟨x,hx,rfl⟩) |⟨x,hx,rfl⟩) |⟨x,hx,rfl⟩)
  ·
   have:=uJ a h;omega
  ·
   have:=rd x hx;omega
  ·
   have:=sa x hx;omega
  ·
   have:=C6 x hx;omega
 have pF:s.toFinset=univ.filter (fun u:Fin 120=>u.val∈xs):=by
  ext u;simp only[Set4.toFinset,xs,bG,bH,fc,ea,List.mem_map];split_ifs with h1 h2 h3
  ·
   exact⟨fun h=>inl (inl (inl h)),fun h=>by rcases h with (((h |⟨x,_,hx⟩) |⟨x,_,hx⟩) |⟨x,_,hx⟩);{ exact h };all_goals omega⟩
  ·
   exact⟨fun h=>inl (inl (inr ⟨u.val-30,h,by omega⟩)),fun h=>by rcases h with (((h |⟨x,hx,h2'⟩) |⟨x,_,hx⟩) |⟨x,_,hx⟩);{ have:=uJ u.val h;omega };{ rwa[show u.val-30=x by omega] };all_goals omega⟩
  ·
   exact⟨fun h=>inl (inr ⟨u.val-60,h,by omega⟩),fun h=>by rcases h with (((h |⟨x,hx,h2'⟩) |⟨x,hx,Hk⟩) |⟨x,_,hx⟩);{ have:=uJ u.val h;omega };{ have:=rd x hx;omega };{ rwa[show u.val-60=x by omega] };{ omega }⟩
  ·
   exact⟨fun h=>inr ⟨u.val-90,h,by omega⟩,fun h=>by rcases h with (((h |⟨x,hx,h2'⟩) |⟨x,hx,Hk⟩) |⟨x,hx,h4'⟩);{ have:=uJ u.val h;omega };{ have:=rd x hx;omega };{ have:=sa x hx;omega };{ rwa[show u.val-90=x by omega] }⟩
 rw[pF,i2 pa hlt];dsimp only[xs,Set4.len];simp[List.length_append];omega
lemma Set4.sub_imp {s t:Set4} (hs:s.valid=true) (ht:t.valid=true) (h:s.sub t=true):s.toFinset⊆t.toFinset:=by rcases Set4.valid_parts hs with⟨sB,hs1,hs2,sf,_⟩;rcases Set4.valid_parts ht with⟨ht0,ht1,ht2,ht3,_⟩;simp only[Set4.sub,bN] at h;intro u hu;simp only[Set4.toFinset,bG,bH,fc] at hu ⊢;split_ifs at hu ⊢;{exact oR sB ht0 h.1.1.1 _ hu};{exact oR hs1 ht1 h.1.1.2 _ hu};{exact oR hs2 ht2 h.1.2 _ hu};{exact oR sf ht3 h.2 _ hu}
lemma Set4.disj_imp {s t:Set4} (hs:s.valid=true) (ht:t.valid=true) (h:s.disj t=true):Disjoint s.toFinset t.toFinset:=by rcases Set4.valid_parts hs with⟨sB,hs1,hs2,sf,_⟩;rcases Set4.valid_parts ht with⟨ht0,ht1,ht2,ht3,_⟩;simp only[Set4.disj,bN] at h;rw[bd];intro u h1 h2;simp only[Set4.toFinset,bG,bH,fc] at h1 h2;split_ifs at h1 h2;{exact oD sB ht0 h.1.1.1 _ h1 h2};{exact oD hs1 ht1 h.1.1.2 _ h1 h2};{exact oD hs2 ht2 h.1.2 _ h1 h2};{exact oD sf ht3 h.2 _ h1 h2}
lemma Set4.toFinset_union {s t:Set4} (hs:s.valid=true) (ht:t.valid=true):(s.union t).toFinset=s.toFinset∪t.toFinset:=by rcases Set4.valid_parts hs with⟨sB,hs1,hs2,sf,_⟩;rcases Set4.valid_parts ht with⟨ht0,ht1,ht2,ht3,_⟩;ext u;simp only[bS,Set4.toFinset,bG,bH,fc];dsimp only[Set4.union];by_cases h1:u.val< 30;{simp only[h1,↓reduceIte];exact mb sB ht0 _};{by_cases h2:u.val< 60;{simp only[h1,h2,↓reduceIte];exact mb hs1 ht1 _};{by_cases h3:u.val< 90;{simp only[h1,h2,h3,↓reduceIte];exact mb hs2 ht2 _};{simp only[h1,h2,h3,↓reduceIte];exact mb sf ht3 _}}}
lemma Set4.toFinset_inter {s t:Set4} (hs:s.valid=true) (ht:t.valid=true):(s.inter t).toFinset=s.toFinset∩t.toFinset:=by rcases Set4.valid_parts hs with⟨sB,hs1,hs2,sf,_⟩;rcases Set4.valid_parts ht with⟨ht0,ht1,ht2,ht3,_⟩;ext u;simp only[de,Set4.toFinset,bG,bH,fc];dsimp only[Set4.inter];by_cases h1:u.val< 30;{simp only[h1,↓reduceIte];exact mZ sB ht0 _};{by_cases h2:u.val< 60;{simp only[h1,h2,↓reduceIte];exact mZ hs1 ht1 _};{by_cases h3:u.val< 90;{simp only[h1,h2,h3,↓reduceIte];exact mZ hs2 ht2 _};{simp only[h1,h2,h3,↓reduceIte];exact mZ sf ht3 _}}}
lemma Set4.eraseFirst_spec {s t:Set4} {p:ℕ} (hs:s.valid=true) (he:s.eraseFirst p t=true): ∃hp:p< 120,(⟨p,hp⟩:Fin 120)∈s.toFinset/\t.toFinset=s.toFinset.erase ⟨p,hp⟩:=by rcases Set4.valid_parts hs with⟨sB,hs1,hs2,sf,uJ,rd,sa,C6⟩;have tQ:∀{hp:p< 120} {u:Fin 120} {P:Prop},u.val≠p->(P↔u≠⟨p,hp⟩/\P):= fun h=>⟨fun x=>⟨fun e=>h (fh Fin.val e),x⟩,And.right⟩;dsimp only[Set4.eraseFirst] at he;split_ifs at he with h1 h2 h3;{simp only[bN,fa] at he;rcases he with⟨⟨⟨un,xh⟩,xi⟩,xj⟩;rcases oF sB un with⟨uK,qV⟩;refine⟨by omega,by simp[Set4.toFinset,h1,uK],?_⟩;ext u;simp only[cZ,Set4.toFinset,bG,bH,fc,<-xh,<-xi,<-xj];split_ifs with qe rA wu;{rw[qV];exact⟨fun⟨a,b⟩=>⟨fun h=>b (fh Fin.val h),a⟩,fun⟨a,b⟩=>⟨b,fun h=>a (bI h)⟩⟩};all_goals exact tQ (by omega)};{simp only[bN,fa] at he;rcases he with⟨⟨⟨xk,sN⟩,xi⟩,xj⟩;rcases oF hs1 sN with⟨uK,qV⟩;refine⟨by omega,by simp[Set4.toFinset,h1,h2,uK],?_⟩;ext u;simp only[cZ,Set4.toFinset,bG,bH,fc,<-xk,<-xi,<-xj];split_ifs with qe rA wu;{exact tQ (by omega)};{rw[qV];exact⟨fun⟨a,b⟩=>⟨fun h=>b (by have:=fh Fin.val h;dsimp at this;omega),a⟩,fun⟨a,b⟩=>⟨b,fun h=>a (bI (by dsimp;omega))⟩⟩};all_goals exact tQ (by omega)};{simp only[bN,fa] at he;rcases he with⟨⟨⟨xk,xh⟩,Su⟩,xj⟩;rcases oF hs2 Su with⟨uK,qV⟩;refine⟨by omega,by simp[Set4.toFinset,h1,h2,h3,uK],?_⟩;ext u;simp only[cZ,Set4.toFinset,bG,bH,fc,<-xk,<-xh,<-xj];split_ifs with qe rA wu;{exact tQ (by omega)};{exact tQ (by omega)};{rw[qV];exact⟨fun⟨a,b⟩=>⟨fun h=>b (by have:=fh Fin.val h;dsimp at this;omega),a⟩,fun⟨a,b⟩=>⟨b,fun h=>a (bI (by dsimp;omega))⟩⟩};{exact tQ (by omega)}};{simp only[bN,fa] at he;rcases he with⟨⟨⟨xk,xh⟩,xi⟩,Sv⟩;rcases oF sf Sv with⟨uK,qV⟩;have hp:p< 120:=(by have:=C6 _ uK;omega);refine⟨hp,by simp[Set4.toFinset,h1,h2,h3,uK],?_⟩;ext u;simp only[cZ,Set4.toFinset,bG,bH,fc,<-xk,<-xh,<-xi];split_ifs with qe rA wu;{exact tQ (by omega)};{exact tQ (by omega)};{exact tQ (by omega)};{rw[qV];exact⟨fun⟨a,b⟩=>⟨fun h=>b (by have:=fh Fin.val h;dsimp at this;omega),a⟩,fun⟨a,b⟩=>⟨b,fun h=>a (bI (by dsimp;omega))⟩⟩}}
lemma Set4.all_imp {s:Set4} {f:ℕ->Bool} (ha:s.all f=true):∀u∈s.toFinset,f u.val=true:=by simp only[Set4.all,bN,dJ] at ha;intro u hu;simp only[Set4.toFinset,bG,bH,fc] at hu;split_ifs at hu with h1 h2 h3;{exact ha.1.1.1 _ hu};{simpa[show u.val-30+30=u.val by omega] using ha.1.1.2 _ hu};{simpa[show u.val-60+60=u.val by omega] using ha.1.2 _ hu};{simpa[show u.val-90+90=u.val by omega] using ha.2 _ hu}
lemma jn:Injective jm:=fun a b hab=>by
 apply la (f:=jf) (m:=120) (fun i hi=>kJ i (by omega))
 have ha:=fa.mp (mR kE a.val a.isLt);have hb:=fa.mp (mR kE b.val b.isLt)
 apply fE (ha.trans hb.symm);intro t h1 h2
 simpa[jm,bq,h1,h2] using fi hab ⟨t,by omega⟩
lemma kT (i:Fin 120):p6 (jm i)=(jf i.val).foldl (·+·) 0:=by
 have ph:=fa.mp (mR kE i.val i.isLt)
 match h:jf i.val with
 | [a,b,c,d,e,f,g,x]=>simp[p6,jm,h,cc]
 | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] | [_,_,_,_,_,_,_] | _::_::_::_::_::_::_::_::_::_=>simp[h] at ph
lemma kO (i:Fin 120):nR h7 (fun _=>1) (jm i)=2:=by have hq:nR h7 (fun _=>1) (jm i)=je (jf i.val):=(by rw[h8];simp[nR,jm,je,cc];ring);rw[hq];have hp:=mR kG i.val i.isLt;simp only[bN,fZ] at hp;exact hp.2
lemma kP (k:Fin 8) (i:Fin 120) (t:Fin 8): oI h7 k (jm i) t=(jk k.val (jf i.val)).getD t.val 0:=by rw[h8];fin_cases k<;>fin_cases t<;>simp[oI,jm,jk,cc]<;>ring
lemma kM (i:Fin 120):jJ i.val=jL i.val/\(jJ i.val).valid=true:=by
 have wD:∀lo pr,jC lo pr=true->∀j,lo<=j->j< lo+pr->jJ j=jL j/\(jJ j).valid=true:=by
  intro lo pr;induction pr with | zero=>intro _ _ h1 h2;omega | succ pr ih=>
  intro h j h1 h2;dsimp only[jC] at h;split_ifs at h with hc;by_cases hj:j=lo+pr;{ subst hj;exact⟨Set4.beq_eq ((bN _ _).mp hc).1,((bN _ _).mp hc).2⟩ };{ exact ih h j h1 (by omega) }
 have hi:=i.isLt
 if h0:i.val< 30 then exact wD 0 30 k8 i.val (by omega) (by omega)
 else if h1:i.val< 60 then exact wD 30 30 k9 i.val (by omega) (by omega)
 else if h2:i.val< 90 then exact wD 60 30 kA i.val (by omega) (by omega)
 else exact wD 90 30 kB i.val (by omega) (by omega)
lemma jK (i j:Fin 120): j∈(jJ i.val).toFinset↔¬(∀t:Fin 8,jm i t<=jm j t)/\¬(∀t:Fin 8,jm j t<=jm i t):=by
 rw[(kM i).1];dsimp only[Set4.toFinset,jL,jM];rw[bG,and_iff_right (bH _)];have hi:=fa.mp (mR kE i.val i.isLt);have hj:=fa.mp (mR kE j.val j.isLt)
 have vL:∀lo d,lo+d=j.val->(d∈(List.range 30).filter (fun d=>!(mI (jf i.val) (jf (lo+d))||mI (jf (lo+d)) (jf i.val))) ↔ d< 30/\¬(∀t:Fin 8,jm i t<=jm j t)/\¬(∀t:Fin 8,jm j t<=jm i t)):=(by intro lo d hd;simp only[cQ,d6,Bool.not_eq_true',Bool.or_eq_false_iff,hd];rw[fO,fO,ne_eq,ne_eq,mJ hi hj,mJ hj hi];rfl)
 have rg:=j.isLt;split_ifs with h1 h2 h3;{simpa[h1] using vL 0 j.val (by omega)};{simpa[show j.val-30< 30 by omega] using vL 30 (j.val-30) (by omega)};{simpa[show j.val-60< 30 by omega] using vL 60 (j.val-60) (by omega)};{simpa[show j.val-90< 30 by omega] using vL 90 (j.val-90) (by omega)}
def jB (S:O (Fin 120)) (k:ℕ):ℕ:=(S.powerset.filter (fun A=>A.card=k/\∀u∈A,∀v∈A,u≠v->v∈(jJ u.val).toFinset)).card
lemma kF {lo pr:ℕ} (h:jE lo pr=true): ∀i,lo<=i->i< lo+pr->jD i=true:=by
 induction pr with | zero=>intro _ h1 h2;omega | succ pr ih=>
 intro i h1 h2;dsimp only[jE] at h;split_ifs at h with hc;by_cases hi:i=lo+pr;{ subst hi;exact hc };{ exact ih h i h1 (by omega) }
lemma kC {lo m hi:ℕ} (h1:∀i,lo<=i->i< m->jD i=true) (h2:∀i,m<=i->i< hi->jD i=true): ∀i,lo<=i->i< hi->jD i=true:=fun i vA tz=>if hm:i< m then h1 i vA hm else h2 i (by omega) tz
lemma jo:∀i< 1078,jD i=true:=by let j:=@kC;let f:=@kF;have hall:∀i,0<=i->i< 1078->jD i=true:= j (j (j (j (f jp) (f jq)) (j (f k0) (f k1))) (j (j (f k2) (f k3)) (j (f k4) (f k5)))) (j (j (j (f k6) (f k7)) (j (f jr) (f js))) (j (j (f jt) (f jw)) (j (j (f jx) (f jy)) (f jz))));exact fun i hi=>hall i (bb _) hi
lemma kX {a b:List ℕ} (h:kW a b=true) (hb:b.length<=9) (k:ℕ):a.getD k 0=b.getD k 0:=by simp only[kW,bN,fZ] at h;by_cases hk:k< 9;{exact fa.mp (mR h.2 k hk)};{simp[bq,cd (by omega:a.length<=k),cd (by omega:b.length<=k)]}
lemma lM (f:ℕ->ℕ):∀m init,(List.range m).foldl (fun C5 j=>C5+f j) init=init+∑ j∈range m,f j:=by
 intro m;induction m with | zero=>intro init;simp | succ m ih=>intro init;rw[List.range_succ,List.foldl_append,ih,dc];simp[add_assoc]
lemma kN (m:ℕ) (nm:gb) (hm:m< 1078) (Sw:jH m=some nm):nm.p.length<=9:=by
 have qo:=jo m hm;rw[jD,Sw] at qo;have hb:=((bN _ _).mp qo).2;split_ifs at hb;{exact fZ.mp ((bN _ _).mp ((bN _ _).mp hb).2).1};{exact fZ.mp ((bN _ _).mp ((bN _ _).mp hb).2).1}
 ·
  cases hA:jH nm.s0<;>cases hB:jH nm.s1<;>rw[hA,hB] at hb<;>simp at hb
  exact fZ.mp ((bN _ _).mp hb.2.1.2).1
 ·
  cases hA:jH nm.s0<;>cases hB:jH nm.s1<;>rw[hA,hB] at hb<;>simp at hb
  exact fZ.mp ((bN _ _).mp hb.2.1.2).1
lemma kL:∀(i:ℕ) (hi:i< 1078) (nd:gb),jH i=some nd->∀k:ℕ,jB nd.elems.toFinset k=nd.p.getD k 0:=by
 intro i;induction i using cO with | ind i ih=>
 intro hi nd vM k;have ur:=jo i hi;rw[jD,vM] at ur;rcases (bN _ _).mp ur with⟨sL,qT⟩;have rn:∀u v:Fin 120,v∈(jJ u.val).toFinset↔u∈(jJ v.val).toFinset:=fun u v=>(by rw[jK,jK,and_comm]);have Sx:∀u:Fin 120,u∉(jJ u.val).toFinset:=fun u h=>((jK u u).mp h).1 fun _=>le_rfl;by_cases hk0:nd.kind==0
 ·
  rw[gB hk0] at qT;rcases (bN _ _).mp qT with⟨wE,hp⟩;have hS:nd.elems.toFinset=∅:=(by simp only[Set4.isEmpty,bN,fF] at wE;ext u;simp only[Set4.toFinset,bG,bH,fc,bf,ff];split_ifs<;>simp[wE]);rw[hS,kX hp (by decide) k];dsimp only[jB];rw[fG,dh]
  cases k with | zero=>simp | succ k'=>simp
 ·
  rw[gA hk0] at qT;by_cases hk1:nd.kind==1
  ·
   rw[gB hk1] at qT;rcases (bN _ _).mp qT with⟨Sy,hp⟩;rw[kX hp (by simp) k];dsimp only[jB]
   cases k with
   | zero=>
    have pF:nd.elems.toFinset.powerset.filter (fun A=>A.card=0/\∀u∈A,∀v∈A,u≠v->v∈(jJ u.val).toFinset)={∅}:=(by ext A;simp only[bG,bP,bX];exact⟨fun⟨_,hc,_⟩=>ad hc,fun h=>h▸⟨fP _,rfl,by simp⟩⟩);rw[pF];simp
   | succ k'=>
    cases k' with
    | zero=>
     change (nd.elems.toFinset.powerset.filter (fun A=>A.card=1/\∀u∈A,∀v∈A,u≠v->v∈(jJ u.val).toFinset)).card=nd.elems.len;rw[<-Set4.card_toFinset sL];symm;refine bR (fun u _=>{u}) (fun u hu=>a3 ⟨aI (aw hu),cC u,fun x hx y hy hne=>by simp at hx hy;exact ft (hx.trans hy.symm) hne⟩) (fun _ _ _ _ h=>fH h) (fun A hA=>by rcases ax (a0 hA).2.1 with⟨u,rfl⟩;exact⟨u,aH (a0 hA).1 (fI u),rfl⟩)
    | succ rD=>
     have wE:nd.elems.toFinset.powerset.filter (fun A=>A.card=rD+2/\∀u∈A,∀v∈A,u≠v->v∈(jJ u.val).toFinset)=∅:=(by ext A;simp only[bG,bP,bf,ff];rintro⟨pK,hc,pS⟩;have xP:A.card<=1:=aY fun u hu v hv=>(by by_contra hne;exact aD (Set4.disj_imp sL (kM u).2 (Set4.all_imp Sy u (pK hu))) (pK hv) (pS u hu v hv hne));omega);rw[wE,dE];simp
  ·
   rw[gA hk1] at qT;by_cases hk2:nd.kind==2
   ·
    rw[gB hk2] at qT;simp only[bN,fZ] at qT;rcases qT with⟨⟨xd,vN⟩,qd⟩
    cases h0:jH nd.s0 with | none=>rw[h0] at qd;simp at qd | some n0=>
    cases h1:jH nd.s1 with | none=>rw[h0,h1] at qd;simp at qd | some n1=>
    rw[h0,h1] at qd;simp only[bN,fa] at qd;rcases qd with⟨⟨⟨Bv,xB⟩,hp⟩,C1⟩;rcases Set4.eraseFirst_spec sL Bv with⟨z9,Bw,x4⟩;let piv:Fin 120:=⟨nd.piv,z9⟩;have sr:n1.elems.toFinset=nd.elems.toFinset∩(jJ piv.val).toFinset:=(by rw[<-Set4.beq_eq xB,Set4.toFinset_inter sL (kM piv).2]);let P:=nd.elems.toFinset.powerset.filter (fun A=>A.card=k/\∀u∈A,∀v∈A,u≠v->v∈(jJ u.val).toFinset)
    have ye:jB nd.elems.toFinset k=jB n0.elems.toFinset k+(if k=0 then 0 else jB n1.elems.toFinset (k-1)):=by
     change P.card=_;rw[(D.i1 P (fun A=>piv∉A)).symm];congr 1;{congr 1;ext A;simp only[P,x4,bG,bP];exact⟨fun⟨⟨hs,hc,ha⟩,tP⟩=>⟨fun u hu=>aB ⟨fun h=>tP (by subst h;exact hu),hs hu⟩,hc,ha⟩,fun⟨hs,hc,ha⟩=>⟨⟨hs.trans (bQ _ _),hc,ha⟩,fun vC=>(aA (hs vC)).1 rfl⟩⟩}
     ·
      split_ifs with Sz;{subst Sz;exact ae (al fun A hA hm=>by push Not at hm;have:=(a0 hA).2.1;have:=aG ⟨piv,hm⟩;omega)}
      ·
       refine bR (fun A _=>A.erase piv) ?_ (fun px h1 q8 h2 pF=>by have hp1:piv∈px:=not_not.mp (a0 h1).2;have hp2:piv∈q8:=not_not.mp (a0 h2).2;rw[<-cF hp1,<-cF hp2,pF]) ?_;{intro A hA;simp only[P,bG,bP,not_not] at hA;rcases hA with⟨⟨hs,hc,ha⟩,se⟩;exact a3 ⟨aI (fun u hu=>by rw[sr];exact aN ⟨hs (bW hu),ha piv se u (bW hu) (aA hu).1.symm⟩),by rw[bw se,hc],fun u hu v hv=>ha u (bW hu) v (bW hv)⟩}
       ·
        intro B hB;simp only[bG,bP,sr] at hB;rcases hB with⟨hs,hc,ha⟩;have tP:piv∉B:=fun vC=>Sx piv (aL (hs vC)).2;refine⟨insert piv B,a3 ⟨a3 ⟨aI (d4 Bw (hs.trans Finset.inter_subset_left)),by rw[c4 tP,hc];omega,fun u hu v hv hne=>?_⟩,by simp⟩,d3 tP⟩;rcases aO hu with rfl | rx<;>rcases aO hv with rfl | rv;{exact ft rfl hne};{exact (aL (hs rv)).2};{exact (rn u piv).mpr (aL (hs rx)).2};{exact ha u rx v rv hne}
    rw[ye,ih nd.s0 xd (by omega) n0 h0 k,kX hp (by simp[gg]) k];have T0:=kN nd.s0 n0 (by omega) h0;have T1:=kN nd.s1 n1 (by omega) h1;by_cases hk9:k< 9;{simp only[gg,bq,dL,dN hk9];by_cases hk0':k=0;{ subst hk0';simp };{ rw[gA hk0',ih nd.s1 vN (by omega) n1 h1 (k-1)];simp[hk0'] }};{rw[show n0.p.getD k 0=0 by simp[bq,cd (by omega:n0.p.length<=k)],show (gg n0.p n1.p).getD k 0=0 by rw[bq,cd (by simp[gg];omega)];rfl,gA (by omega),ih nd.s1 vN (by omega) n1 h1 (k-1),zero_add];by_cases hk9e:k=9;{subst hk9e;exact C1};{simp[bq,cd (by omega:n1.p.length<=k-1)]}}
   ·
    rw[gA hk2] at qT;simp only[bN,fZ] at qT;rcases qT with⟨⟨xd,vN⟩,qd⟩
    cases h0:jH nd.s0 with | none=>rw[h0] at qd;simp at qd | some n0=>
    cases h1:jH nd.s1 with | none=>rw[h0,h1] at qd;simp at qd | some n1=>
    rw[h0,h1] at qd;simp only[bN] at qd;rcases qd with⟨⟨⟨⟨qU,xl⟩,T2⟩,hp⟩,T3⟩;have qQ:n0.elems.valid=true:=((bN _ _).mp (by have hc:=jo nd.s0 (by omega);rw[jD,h0] at hc;exact hc)).1;have pw:n1.elems.valid=true:=((bN _ _).mp (by have hc:=jo nd.s1 (by omega);rw[jD,h1] at hc;exact hc)).1;have hD:Disjoint n0.elems.toFinset n1.elems.toFinset:=Set4.disj_imp qQ pw qU;have hU:nd.elems.toFinset=n0.elems.toFinset∪n1.elems.toFinset:=(by rw[<-Set4.beq_eq xl,Set4.toFinset_union qQ pw]);have Hu:∀u∈n0.elems.toFinset,∀v∈n1.elems.toFinset,v∈(jJ u.val).toFinset:= fun u hu v hv=>Set4.sub_imp pw (kM u).2 (Set4.all_imp T2 u hu) hv
    have T4:jB nd.elems.toFinset k=∑ j∈range (k+1),jB n0.elems.toFinset j*jB n1.elems.toFinset (k-j):=by
     dsimp only[jB];let F0:=fun j=>n0.elems.toFinset.powerset.filter (fun A=>A.card=j/\∀u∈A,∀v∈A,u≠v->v∈(jJ u.val).toFinset);let F1:=fun j=>n1.elems.toFinset.powerset.filter (fun A=>A.card=j/\∀u∈A,∀v∈A,u≠v->v∈(jJ u.val).toFinset)
     rw[show ∑ j∈range (k+1),(F0 j).card*(F1 (k-j)).card=((range (k+1)).biUnion (fun j=>(F0 j) ×ˢ (F1 (k-j)))).card from by
      rw[cw (fun qB _ qE _ hne=>aE fun p h1 h2=>by
       have a:=(a0 (aP h1).1).2.1;have b:=(a0 (aP h2).1).2.1;omega)]
      exact bJ rfl fun j _=>(db _ _).symm]
     refine bR (fun A _=>(A∩n0.elems.toFinset,A∩n1.elems.toFinset)) ?_ ?_ ?_;{intro A hA;simp only[bG,bP] at hA;rcases hA with⟨hs,hc,ha⟩;have xm:A=(A∩n0.elems.toFinset)∪(A∩n1.elems.toFinset):=(by rw[<-eF,<-hU,aT hs]);have C7:(A∩n0.elems.toFinset).card+(A∩n1.elems.toFinset).card=k:=(by rw[<-be (hD.mono ce ce),<-xm,hc]);refine bC ⟨(A∩n0.elems.toFinset).card,a9 (by omega),aQ ⟨a3 ⟨aI ce,rfl,fun u hu v hv=>ha u (aL hu).1 v (aL hv).1⟩,a3 ⟨aI ce,Nat.eq_sub_of_add_eq' C7,fun u hu v hv=>ha u (aL hu).1 v (aL hv).1⟩⟩⟩};{intro px h1 q8 h2 pF;have yt:px∩n0.elems.toFinset=q8∩n0.elems.toFinset:=fh fst pF;have yu:px∩n1.elems.toFinset=q8∩n1.elems.toFinset:=fh snd pF;rw[<-aT (aH (a0 h1).1),<-aT (aH (a0 h2).1),hU,eF,eF,yt,yu]}
     ·
      intro p hp;rcases bB hp with⟨j,hj,vC⟩;have T5:j<=k:=ap (a8 hj);rcases aP vC with⟨h1,h2⟩;simp only[F0,F1,bG,bP] at h1 h2;refine⟨p.1∪p.2,a3 ⟨aI (hU▸eo h1.1 h2.1),by rw[be (hD.mono h1.1 h2.1),h1.2.1,h2.2.1];omega,fun u hu v hv hne=>?_⟩,ba (by dsimp only;rw[eG,aT h1.1,aZ (hD.symm.mono_left h2.1),eH]) (by dsimp only;rw[eG,aT h2.1,aZ (hD.mono_left h1.1),eK])⟩;rcases aC hu with qe | rA<;>rcases aC hv with pw | qZ;{exact h1.2.2 u qe v pw hne};{exact Hu u (h1.1 qe) v (h2.1 qZ)};{exact (rn u v).mpr (Hu v (h1.1 pw) u (h2.1 rA))};{exact h2.2.2 u rA v qZ hne}
    rw[T4,kX hp (by simp[mr]) k,bJ rfl fun j _=>by rw[ih nd.s0 xd (by omega) n0 h0 j,ih nd.s1 vN (by omega) n1 h1 (k-j)]];by_cases hk9:k< 9;{simp only[mr,bq,dL,dN hk9,Option.map_some,Option.getD_some,lM,zero_add]};{rw[show (mr n0.p n1.p).getD k 0=0 by rw[bq,cd (by simp[mr];omega)];rfl];apply d7;intro j hj;have T5:j<=k:=ap (a8 hj);have T0:=kN nd.s0 n0 (by omega) h0;have T1:=kN nd.s1 n1 (by omega) h1;by_cases hj9:j< 9;{by_cases hkj9:k-j< 9;{have Hv:=mR (mR T3 j hj9) (k-j) hkj9;rw[gB (by omega),fa] at Hv;exact Hv};{simp[bq,cd (by omega:n1.p.length<=k-j)]}};{simp[bq,cd (by omega:n0.p.length<=j)]}}
lemma kQ:∀k:Fin 8,jm (jl k)=kU k:=by decide
lemma kR {r:ℕ} {C:Matrix (Fin r) (Fin r) ℤ} {S:O (Fin 120)} {proj:(Fin 8->ℤ)->(Fin r->ℤ)} (pl:Set.InjOn (fun i:Fin 120=>proj (jm i)) (S:Set (Fin 120))) (pH:∀u∈S,∀v∈S,(∀t:Fin r,proj (jm u) t<=proj (jm v) t)↔(∀t:Fin 8,jm u t<=jm v t)) (tR:∀v∈S.image (fun i=>proj (jm i)),nR C (fun _=>1) v=2) (t4:∀v∈oW r,nR C (fun _=>1) v=2) (rp:∀k,r< k->jB S k=0): ∀A,m6 (S.image (fun i=>proj (jm i))) A->∀s:ℤ,nX C (fun _=>1) A s<=nX C (fun _=>1) (oW r) s:=by
 classical
 intro A hA s;rw[nY _ _ A 2 s (fun v hv=>tR v (hA.1 hv)),nY _ _ (oW r) 2 s t4,i3];split_ifs with hs2;{let B:O (Fin 120):=S.filter (fun u=>proj (jm u)∈A);have qO:B⊆S:=bU _ _;have qs:B.image (fun i=>proj (jm i))=A:=(by ext v;simp only[B,bM,bG];exact⟨fun⟨u,⟨_,hu⟩,hv⟩=>hv▸hu,fun hv=>by rcases a4 (hA.1 hv) with⟨u,C8,rfl⟩;exact⟨u,⟨C8,hv⟩,rfl⟩⟩);have uC:B.card=A.card:=(by rw[<-qs,bZ (pl.mono qO)]);have hpos:0< jB S A.card:=(by refine aG ⟨B,a3 ⟨aI qO,uC,fun u hu v hv hne=>?_⟩⟩;rw[jK];exact⟨fun h1=>hA.2 _ (a0 hu).2 _ (a0 hv).2 (fun h=>hne (pl (qO hu) (qO hv) h)) ((pH u (qO hu) v (qO hv)).mpr h1),fun h2=>hA.2 _ (a0 hv).2 _ (a0 hu).2 (fun h=>hne (pl (qO hv) (qO hu) h).symm) ((pH v (qO hv) u (qO hu)).mpr h2)⟩);by_contra hgt;have:=rp A.card (fB hgt);omega};{exact le_rfl}
lemma kS {r:ℕ} {C:Matrix (Fin r) (Fin r) ℤ} {S:O (Fin 120)} {proj:(Fin 8->ℤ)->(Fin r->ℤ)} (pl:Set.InjOn (fun i:Fin 120=>proj (jm i)) (S:Set (Fin 120))) (pH:∀u∈S,∀v∈S,(∀t:Fin r,proj (jm u) t<=proj (jm v) t)↔(∀t:Fin 8,jm u t<=jm v t)) (tR:∀v∈S.image (fun i=>proj (jm i)),nR C (fun _=>1) v=2) (t4:∀v∈oW r,nR C (fun _=>1) v=2) (Aq:∀k ≤ r,jB S k=jB S (r-k)): ∀pO:ℤ->ℕ,(∀s,pO s<=nX C (fun _=>1) (oW r) s)->((S.image (fun i=>proj (jm i))).powerset.filter (fun A=>gp (m6 (S.image (fun i=>proj (jm i))) A/\∀s,nX C (fun _=>1) A s=pO s))).card=((S.image (fun i=>proj (jm i))).powerset.filter (fun A=>gp (m6 (S.image (fun i=>proj (jm i))) A/\∀s,nX C (fun _=>1) A s=nX C (fun _=>1) (oW r) s-pO s))).card:=by
 classical
 let pos:=S.image (fun i=>proj (jm i));intro pO qg;have Bu:pO 2<=r:=(by have:=qg 2;rw[nY _ _ _ 2 2 t4,gB rfl,i3] at this;exact this);have h0:∀s,s≠2->pO s=0:=fun s hs=>(by have:=qg s;rw[nY _ _ _ 2 s t4,gA hs] at this;omega);have uh:∀s,s≠2->nX C (fun _=>1) (oW r) s-pO s=0:=fun s hs=>(by rw[nY _ _ _ 2 s t4,gA hs];omega);have sd:∀(f:ℤ->ℕ),(∀s,s≠2->f s=0)->(pos.powerset.filter (fun A=>gp (m6 pos A/\∀s,nX C (fun _=>1) A s=f s))).card=jB S (f 2):=(by intro f sb;symm;dsimp only[jB];refine bR (fun B _=>B.image (fun i=>proj (jm i))) ?_ ?_ ?_;{intro B hB;simp only[bG,bP] at hB ⊢;rcases hB with⟨qO,hc,ha⟩;have pK:B.image (fun i=>proj (jm i))⊆pos:=dH qO;simp only[fZ];refine⟨pK,⟨pK,fun x hx y hy hne Ba=>?_⟩,fun s=>?_⟩;{rcases a4 hx with⟨u,hu,rfl⟩;rcases a4 hy with⟨v,hv,rfl⟩;exact ((jK u v).mp (ha u hu v hv (fun h=>hne (by subst h;rfl)))).1 ((pH u (qO hu) v (qO hv)).mp Ba)};{rw[nY _ _ _ 2 s (fun v hv=>tR v (pK hv)),bZ (pl.mono qO)];split_ifs with hs2;{ subst hs2;exact hc };{ exact (sb s hs2).symm }}};{intro uE h1 uF h2 pF;have hs1:=aH (a0 h1).1;have hs2:=aH (a0 h2).1;ext u;constructor<;>intro hu;{rcases a4 (pF▸bc _ hu) with⟨v,hv,vG⟩;exact pl (hs2 hv) (hs1 hu) vG▸hv};{rcases a4 (pF.symm▸bc _ hu) with⟨v,hv,vG⟩;exact pl (hs1 hv) (hs2 hu) vG▸hv}};{intro A hA;simp only[bG,bP,fZ] at hA;rcases hA with⟨pK,⟨_,ha⟩,tO⟩;let B:O (Fin 120):=S.filter (fun u=>proj (jm u)∈A);have qO:B⊆S:=bU _ _;have qs:B.image (fun i=>proj (jm i))=A:=(by ext v;simp only[B,bM,bG];exact⟨fun⟨u,⟨_,hu⟩,hv⟩=>hv▸hu,fun hv=>by rcases a4 (pK hv) with⟨u,C8,rfl⟩;exact⟨u,⟨C8,hv⟩,rfl⟩⟩);refine⟨B,a3 ⟨aI qO,?_,fun u hu v hv hne=>?_⟩,qs⟩;{have h2:=tO 2;rw[nY _ _ _ 2 2 (fun v hv=>tR v (pK hv)),gB rfl,<-qs,bZ (pl.mono qO)] at h2;exact h2};{rw[jK];exact⟨fun h1=>ha _ (a0 hu).2 _ (a0 hv).2 (fun h=>hne (pl (qO hu) (qO hv) h)) ((pH u (qO hu) v (qO hv)).mpr h1),fun h2=>ha _ (a0 hv).2 _ (a0 hu).2 (fun h=>hne (pl (qO hv) (qO hu) h).symm) ((pH v (qO hv) u (qO hu)).mpr h2)⟩}});rw[sd pO h0,sd _ uh,nY _ _ _ 2 2 t4,gB rfl,i3];exact Aq (pO 2) Bu
def me {r:ℕ} (C:Matrix (Fin r) (Fin r) ℤ) (pP:Fin r->Fin 8) (pB:ℕ->Bool) (hmax:ℕ) (T6:0< hmax) (xn:Fin 120) (xo:ℕ) (C9:xo< 1078) (uL:gb) (B3:∀i j:Fin r,C i j*(1:ℤ)=C j i*(1:ℤ)) (pl:Set.InjOn (fun i:Fin 120=>fun j:Fin r=>jm i (pP j)) (univ.filter (fun i:Fin 120=>pB i.val=true):Set (Fin 120))) (pH:∀u∈univ.filter (fun i:Fin 120=>pB i.val=true),∀v∈univ.filter (fun i:Fin 120=>pB i.val=true),(∀t:Fin r,jm u (pP t)<=jm v (pP t))↔(∀t:Fin 8,jm u t<=jm v t)) (wH:∀i:Fin 120,pB i.val=true->p6 (fun j:Fin r=>jm i (pP j))=p6 (jm i)) (Hw:∀i:Fin 120,pB i.val=true->nR C (fun _=>1) (fun j:Fin r=>jm i (pP j))=nR h7 (fun _=>1) (jm i)) (T7:∀i:Fin 120,pB i.val=true->∀k:Fin r,(fun j:Fin r=>oI h7 (pP k) (jm i) (pP j))=oI C k (fun j:Fin r=>jm i (pP j))/\∀j:Fin 120,jm j=oI h7 (pP k) (jm i)->pB j.val=true) (xp:∀k:Fin r,pB (jl (pP k)).val=true/\(fun j:Fin r=>jm (jl (pP k)) (pP j))=kU k) (Hx:∀i:Fin 120,pB i.val=true->(jf i.val).foldl (·+·) (0:ℤ)<=(hmax:ℤ)) (Ca:pB xn.val=true/\(jf xn.val).foldl (·+·) (0:ℤ)=(hmax:ℤ)) (rj:∀k:ℕ,2<=k->k<=hmax->(∀t:Fin r,((List.range 120).filter (fun i=>pB i&&((jf i).foldl (·+·) 0==(k:ℤ)))).any (fun i=>decide (0< (jf i).getD (pP t).val 0))=true)/\((List.range 120).filter (fun i=>pB i&&((jf i).foldl (·+·) 0==(k:ℤ)))).length+((List.range 120).filter (fun i=>pB i&&((jf i).foldl (·+·) 0==((hmax+2-k:ℕ):ℤ)))).length=r) (Hy:univ.filter (fun i:Fin 120=>pB i.val=true)=uL.elems.toFinset) (xq:jH xo=some uL) (ad5:uL.p.length<=r+1) (T8:∀k ≤ r,uL.p.getD k 0=uL.p.getD (r-k) 0): gQ r C:=by
 let S:O (Fin 120):=univ.filter (fun i:Fin 120=>pB i.val=true);let proj:(Fin 8->ℤ)->(Fin r->ℤ):=fun v j=>v (pP j);let pos:O (Fin r->ℤ):=S.image (fun i=>proj (jm i));have tR:∀v∈pos,nR C (fun _=>1) v=2:=fun v hv=>(by rcases a4 hv with⟨i,hi,rfl⟩;rw[Hw i (a0 hi).2];exact kO i);have t4:∀v∈oW r,nR C (fun _=>1) v=2:=fun v hv=>(by rcases a4 hv with⟨k,_,rfl⟩;rw[<-(xp k).2,Hw _ (xp k).1];exact kO _);exact
 {
  pos:=pos,d:=fun _=>1,d_pos:=fun _=>by decide,d_symm:=B3
  nonneg:=fun v hv t=>(by rcases a4 hv with⟨i,_,rfl⟩;have hp:=mR kG i.val i.isLt;simp only[bN,dJ,fZ] at hp;have ph:=fa.mp (mR kE i.val i.isLt);have hlt:(pP t).val< (jf i.val).length:=(by have:=(pP t).isLt;omega);dsimp only[proj,jm];rw[bq,bv hlt];exact hp.1.1.1 _ (bK hlt))
  ht_pos:=fun v hv=>(by rcases a4 hv with⟨i,hi,rfl⟩;rw[wH i (a0 hi).2,kT];have hp:=mR kG i.val i.isLt;simp only[bN,fZ] at hp;exact hp.1.1.2)
  simple_mem:=fun k=>a5 ⟨jl (pP k),a3 ⟨bH _,(xp k).1⟩,(xp k).2⟩
  refl_closed:=fun v hv k hne=>(by rcases a4 hv with⟨i,hi,rfl⟩;have vO:=(a0 hi).2;have hr:=mR (kH i.val i.isLt) (pP k).val (pP k).isLt;simp only[bN,fZ] at hr;have qk:i.val≠(jl (pP k)).val:=fun h=>hne (by rw[<-(xp k).2];congr 1;congr 1;exact bI h);have vM:[7,6,5,4,3,2,1,0].getD (pP k).val 0=(jl (pP k)).val:=(by generalize pP k=ik;fin_cases ik<;>rfl);rw[vM,gA (by simp[fb qk]),fa] at hr;let j:Fin 120:=⟨jh i.val (pP k).val,hr.1⟩;have hj:jm j=oI h7 (pP k) (jm i):=(by ext t;rw[kP];dsimp only[jm,j];rw[hr.2]);rcases T7 i vO k with⟨T9,Ta⟩;rw[<-T9,<-hj];exact a5 ⟨j,a3 ⟨bH _,Ta j hj⟩,rfl⟩)
  hmax:=hmax,hmax_pos:=T6
  ht_le_hmax:=fun v hv=>(by rcases a4 hv with⟨i,hi,rfl⟩;rw[wH i (a0 hi).2,kT];exact Hx i (a0 hi).2)
  exists_hmax:=⟨proj (jm xn),a5 ⟨xn,a3 ⟨bH _,Ca.1⟩,rfl⟩,by rw[wH xn Ca.1,kT,Ca.2]⟩
  layer_full_supp:=fun k hk2 Cb t=>(by rcases fL.mp ((rj k hk2 Cb).1 t) with⟨i,t3,hpos⟩;simp only[cQ,d6,bN,fa,fZ] at t3 hpos;exact⟨proj (jm ⟨i,t3.1⟩),a3 ⟨bc _ (a3 ⟨bH _,t3.2.1⟩),by rw[wH ⟨i,t3.1⟩ t3.2.1,kT,t3.2.2]⟩,hpos⟩)
  layer_len_symm:=fun k hk2 Cb s=>(by rw[nY _ _ (mS pos _) 2 s (fun v hv=>tR v (a0 hv).1),nY _ _ (mS pos _) 2 s (fun v hv=>tR v (a0 hv).1),nY _ _ _ 2 s t4,i3];split_ifs with hs2;{have hcard:∀m:ℤ,(mS pos m).card=((List.range 120).filter (fun i=>pB i&&((jf i).foldl (·+·) 0==m))).length:=fun m=>(by rw[<-i2 (fM.filter _) (fun a ha=>b6 (cQ.mp ha).1)];let T:=univ.filter (fun i:Fin 120=>i.val∈(List.range 120).filter (fun i=>pB i&&((jf i).foldl (·+·) 0==m)));have Tb:(T:Set (Fin 120))⊆(S:Set (Fin 120)):=fun i hi=>(by simp only[T,S,ep,bG,bH,fc,cQ,d6,bN,fa] at hi ⊢;exact hi.2.1);have Tc:mS pos m=T.image (fun i=>proj (jm i)):=(by ext v;simp only[mS,pos,T,S,bG,bM,bH,fc,cQ,d6,bN,fa];exact⟨fun⟨⟨i,vO,hv⟩,pb⟩=>⟨i,⟨i.isLt,vO,by subst hv;rw[<-kT,<-wH i vO];exact pb⟩,hv⟩,fun⟨i,⟨_,vO,pb⟩,hv⟩=>⟨⟨i,vO,hv⟩,by subst hv;rw[wH i vO,kT,pb]⟩⟩);rw[Tc,bZ (pl.mono Tb)]);rw[hcard,hcard];exact (rj k hk2 Cb).2};{rfl})
  antichain_sig_le:=kR (S:=S) (proj:=proj) pl pH tR t4 (fun k hk=>by
   dsimp only[S];rw[Hy,kL xo C9 uL xq k,bq,cd (by omega)];rfl)
  antichain_sig_symm:=kS (S:=S) (proj:=proj) pl pH tR t4 (fun k hk=>by
   dsimp only[S];rw[Hy,kL xo C9 uL xq k,kL xo C9 uL xq (r-k)];exact T8 k hk) }
lemma oV {pB:ℕ->Bool} {S4:Set4} (h0:i9 (fun i=>pB i==(if i< 30 then S4.b0.contains i else if i< 60 then S4.b1.contains (i-30) else if i< 90 then S4.b2.contains (i-60) else S4.b3.contains (i-90))) 0 60=true) (h1:i9 (fun i=>pB i==(if i< 30 then S4.b0.contains i else if i< 60 then S4.b1.contains (i-30) else if i< 90 then S4.b2.contains (i-60) else S4.b3.contains (i-90))) 60 60=true): univ.filter (fun i:Fin 120=>pB i.val=true)=S4.toFinset:=by ext u;simp only[Set4.toFinset,bG,bH,fc];have Hz:=if a:u.val< 60 then iA h0 u.val (bb _) a else iA h1 u.val (by omega) u.isLt;rw[fa] at Hz;rw[Hz];split_ifs<;>simp
def jF:Set4:=⟨List.range 30,List.range 30,List.range 30,List.range 30⟩
def mm:gQ 8 (DT.cartan .E8):=
 me h7 id (fun _=>true) 29 (by decide) 119 1077 (by decide) ⟨jF,2,0,1054,1076,[1,120,1540,6120,9518,6120,1540,120,1]⟩
  (by decide) (fun _ _ _ _ h=>jn h) (fun _ _ _ _=>Iff.rfl) (fun _ _=>rfl) (fun _ _=>rfl)
  (fun _ _ _=>⟨rfl,fun _ _=>rfl⟩) (fun k=>⟨rfl,kQ k⟩)
  (fun i _=>by have hp:=mR kG i.val i.isLt;simp only[bN,fZ] at hp;exact hp.1.2)
  ⟨rfl,rfl⟩
  (fun k hk2 ad6=>by
   have hl:=mR kD (k-2) (by omega);simp only[bN,fa] at hl;have hk1:(k:ℤ)=((k-2+2:ℕ):ℤ):=(by omega);have tE:((29+2-k:ℕ):ℤ)=((29+2-(k-2+2):ℕ):ℤ):=by omega
   exact⟨fun t=>by rw[hk1];exact mR hl.1 t.val t.isLt,by rw[hk1,tE];exact hl.2⟩)
  (by ext u;change _↔u∈jF.toFinset;simp only[Set4.toFinset,bG,bH,fc,fe];dsimp only[jF];have:=u.isLt;split_ifs<;>exact b7 (by omega))
  rfl (by decide) (fun k hk=>by rcases (by omega:k=0\/k=1\/k=2\/k=3\/k=4\/k=5\/k=6\/k=7\/k=8) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl<;>rfl)
def j2:Fin 7->Fin 8:=![0,1,2,3,4,5,7]
def j4 (i:ℕ):Bool:=(jf i).getD 6 0==0
def j5:Set4:=u120 0x8884a538d3aeb77afbfbf7efd
def j3 (i:ℕ):Bool:=j4 i==(if i< 30 then j5.b0.contains i else if i< 60 then j5.b1.contains (i-30) else if i< 90 then j5.b2.contains (i-60) else j5.b3.contains (i-90))
theorem j9:i9 j3 0 60=true:=by rfl
theorem jA:i9 j3 60 60=true:=by rfl
def ml:gQ 7 (DT.cartan .E7):=
 me gw j2 j4 17 (by decide) 99 445 (by decide) ⟨j5,2,0,430,444,[1,63,546,1470,1470,546,63,1]⟩
  (by decide)
  (fun a ha b hb pF=>by
   apply jn;ext t;have Cc:jm a 6=0:=fa.mp (a0 ha).2;have Cd:jm b 6=0:=fa.mp (a0 hb).2
   have hq:=fi pF;fin_cases t;exacts [hq 0,hq 1,hq 2,hq 3,hq 4,hq 5,Cc.trans Cd.symm,hq 6])
  (fun u hu v hv=>⟨fun h t=>by
   have Ce:jm u 6=0:=fa.mp (a0 hu).2;have sY:jm v 6=0:=fa.mp (a0 hv).2
   fin_cases t;exacts [h 0,h 1,h 2,h 3,h 4,h 5,(Ce.trans sY.symm).le,h 6],fun h t=>h (j2 t)⟩)
  (fun i hi=>by have wI:jm i 6=0:=fa.mp hi;simp[p6,j2,er,cc,wI])
  (fun i hi=>by have wI:jm i 6=0:=fa.mp hi;rw[gz,h8];simp[nR,j2,er,cc,wI])
  (fun i hi k=>by
   have wI:jm i 6=0:=fa.mp hi
   refine⟨by rw[gz,h8];ext t;fin_cases k<;>fin_cases t<;>simp[oI,j2,er,cc,wI]<;>ring,fun j hj=>by change ((jm j 6==0)=true);rw[hj];fin_cases k<;>simp[oI,j2,wI]⟩)
  (fun k=>⟨by change ((jm (jl (j2 k)) 6==0)=true);rw[kQ];fin_cases k<;>decide,
        by rw[kQ];ext t;fin_cases k<;>fin_cases t<;>decide⟩)
  (fun i hi=>by have hall:=j6 i.val i.isLt;dsimp only[j1] at hall;dsimp only[j4] at hi;rw[gB hi,fZ] at hall;exact hall)
  ⟨rfl,rfl⟩
  (fun k hk2 ad7=>by
   have hl:=mR j8 (k-2) (by omega);simp only[bN,fa] at hl;have hk1:(k:ℤ)=((k-2+2:ℕ):ℤ):=(by omega);have tE:((17+2-k:ℕ):ℤ)=((17+2-(k-2+2):ℕ):ℤ):=by omega
   exact⟨fun t=>by rw[hk1];exact b4 hl.1 (j2 t).val (by fin_cases t<;>decide),by rw[hk1,tE];exact hl.2⟩)
  (oV j9 jA)
  rfl (by decide) (fun k hk=>by rcases (by omega:k=0\/k=1\/k=2\/k=3\/k=4\/k=5\/k=6\/k=7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl<;>rfl)
def ir:Fin 6->Fin 8:=![0,1,2,3,4,7]
def iu (i:ℕ):Bool:=(jf i).getD 5 0==0&&(jf i).getD 6 0==0
def iv:Set4:=u120 0x10820c3258e9ebe7cf9
def it (i:ℕ):Bool:=iu i==(if i< 30 then iv.b0.contains i else if i< 60 then iv.b1.contains (i-30) else if i< 90 then iv.b2.contains (i-60) else iv.b3.contains (i-90))
theorem iz:i9 it 0 60=true:=by rfl
theorem j0:i9 it 60 60=true:=by rfl
def mj:gQ 6 (DT.cartan .E6):=
 me gu ir iu 11 (by decide) 72 191 (by decide) ⟨iv,2,0,173,190,[1,36,204,351,204,36,1]⟩
  (by decide)
  (fun a ha b hb pF=>by
   apply jn;ext t;have I0:=(bN _ _).mp (a0 ha).2;have I1:=(bN _ _).mp (a0 hb).2;have Td:jm a 5=0:=fa.mp I0.1;have Cc:jm a 6=0:=fa.mp I0.2;have Te:jm b 5=0:=fa.mp I1.1;have Cd:jm b 6=0:=fa.mp I1.2
   have hq:=fi pF;fin_cases t;exacts [hq 0,hq 1,hq 2,hq 3,hq 4,Td.trans Te.symm,Cc.trans Cd.symm,hq 5])
  (fun u hu v hv=>⟨fun h t=>by
   have I2:=(bN _ _).mp (a0 hu).2;have I3:=(bN _ _).mp (a0 hv).2;have Tf:jm u 5=0:=fa.mp I2.1;have Ce:jm u 6=0:=fa.mp I2.2;have so:jm v 5=0:=fa.mp I3.1;have sY:jm v 6=0:=fa.mp I3.2
   fin_cases t;exacts [h 0,h 1,h 2,h 3,h 4,(Tf.trans so.symm).le,(Ce.trans sY.symm).le,h 5],fun h t=>h (ir t)⟩)
  (fun i hi=>by have h:=(bN _ _).mp hi;have h5:jm i 5=0:=fa.mp h.1;have h6:jm i 6=0:=fa.mp h.2;simp[p6,ir,es,cc,h5,h6])
  (fun i hi=>by have h:=(bN _ _).mp hi;have h5:jm i 5=0:=fa.mp h.1;have h6:jm i 6=0:=fa.mp h.2;rw[gv,h8];simp[nR,ir,es,cc,h5,h6])
  (fun i hi k=>by
   have h:=(bN _ _).mp hi;have h5:jm i 5=0:=fa.mp h.1;have h6:jm i 6=0:=fa.mp h.2
   refine⟨by rw[gv,h8];ext t;fin_cases k<;>fin_cases t<;>simp[oI,ir,es,cc,h5,h6]<;>ring,fun j hj=>by change ((jm j 5==0&&jm j 6==0)=true);rw[hj];fin_cases k<;>simp[oI,ir,h5,h6]⟩)
  (fun k=>⟨by change ((jm (jl (ir k)) 5==0&&jm (jl (ir k)) 6==0)=true);rw[kQ];fin_cases k<;>decide,
        by rw[kQ];ext t;fin_cases k<;>fin_cases t<;>decide⟩)
  (fun i hi=>by have hall:=iw i.val i.isLt;dsimp only[iq] at hall;dsimp only[iu] at hi;rw[gB hi,fZ] at hall;exact hall)
  ⟨rfl,rfl⟩
  (fun k hk2 Hs=>by
   have hl:=mR iy (k-2) (by omega);simp only[bN,fa] at hl;have hk1:(k:ℤ)=((k-2+2:ℕ):ℤ):=(by omega);have tE:((11+2-k:ℕ):ℤ)=((11+2-(k-2+2):ℕ):ℤ):=by omega
   exact⟨fun t=>by rw[hk1];exact b4 hl.1 (ir t).val (by fin_cases t<;>decide),by rw[hk1,tE];exact hl.2⟩)
  (oV iz j0)
  rfl (by decide) (fun k hk=>by rcases (by omega:k=0\/k=1\/k=2\/k=3\/k=4\/k=5\/k=6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl<;>rfl)
def mq:(T:DT)→ gQ T.rank T.cartan
 | .A n hn=>mf n hn | .B n hn=>mg n hn | .C n hn=>mh n hn | .D n hn=>mi n hn
 | .G2=>mo | .F4=>mn | .E6=>mj | .E7=>ml | .E8=>mm
end E
namespace B
open K C E OMA.S_mo_331431
open scoped Classical
private lemma oj {α:Type*} [Fintype α] {f:α->ℕ} (h:∑ i:α,f i=1):∃k:α,f k=1/\∀j,j≠k->f j=0:=by have hex:∃k:α,f k≠0:=(by by_contra hall;push Not at hall;have:∑ i:α,f i=0:=d7 fun i _=>hall i;omega);rcases hex with⟨k,hk⟩;have rN:f k+∑ j∈univ.erase k,f j=1:=(by rw[ds _ _ (bH k)];exact h);refine⟨k,by omega,fun j hj=>?_⟩;have Tg:∑ i∈univ.erase k,f i=0:=(by omega);exact (Finset.sum_eq_zero_iff.mp Tg) j (aB ⟨hj,bH j⟩)
lemma ok {α β:Type*} [AddCommMonoid β] {S T:O α} (qu:S⊆T) (g:S->β):(∑ x:T,if h:x.1∈S then g ⟨x.1,h⟩ else 0)=∑ x:S,g x:=by have h1:(∑ x:T,if h:x.1∈S then g ⟨x.1,h⟩ else 0)=∑ a∈T,if h:a∈S then g ⟨a,h⟩ else 0:= dO T (fun a=>if h:a∈S then g ⟨a,h⟩ else 0);have h2:(∑ a∈S,if h:a∈S then g ⟨a,h⟩ else 0)=∑ a∈T,if h:a∈S then g ⟨a,h⟩ else 0:= cG qu fun a _ ha=>(by simp[ha]);have h3:(∑ x:S,if h:x.1∈S then g ⟨x.1,h⟩ else 0)=∑ a∈S,if h:a∈S then g ⟨a,h⟩ else 0:= dO S (fun a=>if h:a∈S then g ⟨a,h⟩ else 0);rw[h1,<-h2,<-h3];exact bJ rfl fun x _=>by simp[x.2]
section GeneralParabolic
variable {ι M N:Type*} [Fintype ι] [AddCommGroup M] [Module U M] [AddCommGroup N] [Module U N]
variable (P:RootPairing ι U M N) [P.IsRootSystem] [P.IsReduced] [P.IsCrystallographic]
variable (b:P.Base)
lemma mV {J:O ι} {x:M}: x∈gM P J↔∃c:J->ℕ,x=∑ j:J,(c j:U)•P.root j.1:=by
 classical
 let S:AddSubmonoid M:= {
   carrier:={y:M|∃c:J->ℕ,y=∑ j:J,(c j:U)•P.root j.1},
   zero_mem':=⟨fun _=>0,by simp⟩,
   add_mem':=by
    rintro a b ⟨ca,rfl⟩ ⟨cb,rfl⟩
    exact⟨fun j=>ca j+cb j,by simp[add_smul,bi]⟩ }
 constructor;{intro hx;have pH:gM P J<=S:=AddSubmonoid.closure_le.mpr fun y hy=>(by simp only[Finset.coe_map,Set.mem_image,ep] at hy;rcases hy with⟨j,hj,rfl⟩;refine⟨fun k=>if k.1=j then 1 else 0,?_⟩;rw[bo ⟨j,hj⟩];{simp};{intro k _ hne;have:k.1≠j:=fun h=>hne (bp h);simp[this]};{intro h;exact ft (bH _) h});exact pH hx};{rintro⟨c,rfl⟩;refine sum_mem fun j _=>?_;have pM:P.root j.1∈gM P J:= dP (ag (a7 ⟨j.1,j.2,rfl⟩));have Th:(c j:U)•P.root j.1=(c j)•P.root j.1:=dj U (c j) _;rw[Th];exact nsmul_mem pM (c j)}
lemma mQ {J:O ι} (hJ:J⊆b.support): LinearIndependent U (fun j:J=>P.root j.1):=by have h0:LinearIndependent U (fun j:(J:Set ι)=>P.root j.1):=b.linearIndepOn_root.mono hJ;exact h0
lemma iY {J:O ι} (hJ:J⊆b.support) {rR rS:J->ℤ} (pF:∑ j:J,(rR j:U)•P.root j.1=∑ j:J,(rS j:U)•P.root j.1):rR=rS:=by have tS:=mQ P b hJ;have h0:∑ j:J,((rR j-rS j:ℤ):U)•P.root j.1=0:=(by simp only[d8,fw,br,g6];exact pF);have Cf:=aj tS (fun j=>((rR j-rS j:ℤ):U)) h0;funext j;have pK:rR j-rS j=0:=(by exact_mod_cast Cf j);exact g6.mp pK
lemma iZ {J:O ι} (hJ:J⊆b.support) {rR rS:J->U} (pF:∑ j:J,rR j•P.root j.1=∑ j:J,rS j•P.root j.1):rR=rS:=by have tS:=mQ P b hJ;have h0:∑ j:J,(rR j-rS j)•P.root j.1=0:=(by simp only[fw,br,g6];exact pF);have Cf:=aj tS (fun j=>rR j-rS j) h0;funext j;exact g6.mp (Cf j)
lemma lX {J:O ι} (hJ:J⊆b.support) {α:ι} {c:J->ℕ} (pT:P.root α=∑ j:J,(c j:U)•P.root j.1): b.height α=∑ j:J,(c j:ℤ)/\b.IsPos α/\1<=b.height α:=by
 classical
 let f:ι->ℤ:=fun i=>if h:i∈J then (c ⟨i,h⟩:ℤ) else 0;have zB:P.root α=∑ i∈b.support,f i•P.root i:=(by rw[pT];have h1:∑ i∈b.support,f i•P.root i=∑ i∈J,f i•P.root i:=(by symm;refine cG hJ fun i _ tT=>by simp[f,tT]);rw[h1,<-dO J];refine bJ rfl fun j _=>?_;simp only[f,j.2,↓reduceDIte,<-dk U,dp]);have pb:b.height α=∑ j:J,(c j:ℤ):=(by rw[b.height_eq_sum zB];have h2:∑ i∈b.support,f i=∑ i∈J,f i:=(by symm;refine cG hJ fun i _ tT=>by simp[f,tT]);rw[h2,<-dO J];exact bJ rfl fun j _=>by simp[f,j.2]);have rX:0<=b.height α:=(by rw[pb];exact fQ fun j _=>fR _);have hne:b.height α≠0:=b.height_ne_zero α;exact⟨pb,by rw[b.isPos_iff];omega,by omega⟩
lemma mW {J:O ι} (hJ:J⊆b.support) {α:ι} (pT:α∈gL P J):b.IsPos α/\1<=b.height α:=by
 classical
 have hc:P.root α∈gM P J:=(a0 pT).2;rcases (mV P).mp hc with⟨c,pg⟩;rcases lX P b hJ pg with⟨_,hpos,h1⟩;exact⟨hpos,h1⟩
lemma oY {J:O ι} {j:ι} (hj:j∈J): j∈gL P J:=by
 classical
 exact a3 ⟨bH _,dP (ag (a7 ⟨j,hj,rfl⟩))⟩
lemma lY {J:O ι} (hJ:J⊆b.support) {α:ι} (pT:α∈gL P J):b.height α=1↔α∈J:=by
 classical
 constructor;{intro h1;rcases (mV P).mp (a0 pT).2 with⟨c,pg⟩;have pb:=(lX P b hJ pg).1;rw[h1] at pb;have Ti:∑ j:J,c j=1:=(by exact_mod_cast pb.symm);rcases oj Ti with⟨j,hj1,hj0⟩;have xq:P.root α=P.root j.1:=(by rw[pg,bo j];{simp[hj1]};{intro k _ hne;simp[hj0 k hne]};{intro h;exact ft (bH _) h});exact P.root.injective xq▸j.2};{intro pM;exact b.height_one_of_mem_support (hJ pM)}
lemma nO {I J:O ι} (pk:I⊆J):gM P I<=gM P J:=
 fS fun _ hx=>by
  simp only[Finset.coe_map,Set.mem_image,ep] at hx ⊢;rcases hx with⟨i,hi,rfl⟩;exact⟨i,pk hi,rfl⟩
lemma nQ {I J:O ι} (pk:I⊆J): gI P I=(gI P J).filter (fun x=>x∈gM P I):=by
 classical
 ext x;simp only[positiveRoots,positiveIndices,bG,cf,bH,fc];constructor;{rintro⟨i,hi,rfl⟩;exact⟨⟨i,nO P pk hi,rfl⟩,hi⟩};{rintro⟨⟨i,_,rfl⟩,hi⟩;exact⟨i,hi,rfl⟩}
lemma o7 {x:M} (hx:x≠0):0< P.RootForm x x:=by
 have rX:0<=P.RootForm x x:=(by rw[P.rootForm_apply_apply];exact fQ fun i _=>gH _);refine g1 rX fun h0=>hx ?_;have Tj:∑ i:ι,P.coroot' i x*P.coroot' i x=0:=(by rw[<-P.rootForm_apply_apply,<-h0]);have Tk:∀i:ι,P.coroot' i x=0:=fun i=>(by have ry:=(Finset.sum_eq_zero_iff_of_nonneg fun j _=>gH (P.coroot' j x)).mp Tj i (bH i);exact mul_self_eq_zero.mp ry);have htop:Submodule.span U (Set.range P.coroot)=⊤:=RootPairing.IsRootSystem.span_coroot_eq_top
 have Tl:P.toLinearMap x=0:=by
  ext y;have hy:y∈Submodule.span U (Set.range P.coroot):=htop.symm▸Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem z hz=>rcases hz with⟨i,rfl⟩;exact Tk i
  | zero=>simp
  | add a b _ _ ha hb=>simp[ha,hb]
  | smul r a _ ha=>simp[ha]
 have Tm:P.toPerfPair x=0:=Tl;exact (EmbeddingLike.map_eq_zero_iff (f:=P.toPerfPair)).mp Tm
private lemma o6 (x y:M):P.RootForm x y=P.RootForm y x:=P.rootForm_symmetric.eq x y
private lemma m2 (i j:ι):(P.pairingIn ℤ i j:U)=P.pairing i j:=P.algebraMap_pairingIn ℤ i j
lemma p5 (i j:ι): 2*P.RootForm (P.root i) (P.root j)=P.pairing i j*P.RootForm (P.root j) (P.root j):=by have h1:=P.rootForm_self_smul_coroot j;have h2:=fh (fun y=>P.toLinearMap (P.root i) y) h1;simp only[fy,map_nsmul,fv,g4,eV,P.toLinearMap_apply_apply_Polarization] at h2;rw[o6 P (P.root j) (P.root i)] at h2;change P.RootForm (P.root j) (P.root j)*P.pairing i j=2*P.RootForm (P.root i) (P.root j) at h2;linarith
lemma nj {J:O ι} (hJ:J⊆b.support) {α j:ι} (pT:α∈gL P J) (hj:j∈J) (hne:α≠j): P.reflectionPerm j α∈gL P J:=by
 classical
 have Tn:=(mW P b hJ pT).1;have Tp:b.IsPos (P.reflectionPerm j α):=Tn.reflectionPerm (hJ hj) hne;rcases (mV P).mp (a0 pT).2 with⟨c,pg⟩;have xr:P.pairing α j=((∑ k:J,(c k:ℤ)*P.pairingIn ℤ k.1 j:ℤ):U):=(by have h0:P.pairing α j=P.coroot' j (P.root α):=rfl;rw[h0,pg,fx,Int.cast_sum];refine bJ rfl fun k _=>?_;rw[fy,fv,Int.cast_mul,dp,show P.coroot' j (P.root k.1)=P.pairing k.1 j from rfl,<-P.algebraMap_pairingIn ℤ];rfl);let m:ℤ:=∑ k:J,(c k:ℤ)*P.pairingIn ℤ k.1 j;let d:J->ℤ:=fun k=>if k.1=j then (c k:ℤ)-m else (c k:ℤ);have I4:P.root (P.reflectionPerm j α)=∑ k:J,(d k:U)•P.root k.1:=(by rw[P.root_reflectionPerm,P.reflection_apply_root,pg,xr];have Tq:(m:U)•P.root j=∑ k:J,(if k.1=j then (m:U) else 0)•P.root k.1:=(by rw[bo ⟨j,hj⟩];{simp};{intro k _ hk;have:k.1≠j:=fun h=>hk (bp h);simp[this]};{intro h;exact ft (bH _) h});change ∑ k:J,(c k:U)•P.root k.1-(m:U)•P.root j=_;rw[Tq,<-br];refine bJ rfl fun k _=>?_;dsimp only[d];split_ifs<;>simp[fw]);let f:ι->ℤ:=fun i=>if h:i∈J then d ⟨i,h⟩ else 0;have zB:P.root (P.reflectionPerm j α)=∑ i∈b.support,f i•P.root i:=(by rw[I4];have h1:∑ i∈b.support,f i•P.root i=∑ i∈J,f i•P.root i:=(by symm;refine cG hJ fun i _ tT=>by simp[f,tT]);rw[h1,<-dO J];exact bJ rfl fun k _=>by simp[f,k.2,<-dk U]);have ue:f.support⊆(b.support:Set ι):=fun i hi=>(by by_contra hni;apply hi;have Cg:i∉J:=fun h=>hni (hJ h);simp[f,Cg])
 have B5:∀k:J,0<=d k:=by
  rcases b.pos_or_neg_of_sum_smul_root_mem f (zB▸fT _) ue with hpos | xt;{intro k;have pH:=(g3 hpos) k.1;simp[f,k.2] at pH;exact pH};{exfalso;have Hx:b.height (P.reflectionPerm j α)<=0:=(by rw[b.height_eq_sum zB];exact dT fun i _=>(g3 xt) i);rw[b.isPos_iff] at Tp;omega}
 refine a3 ⟨bH _,(mV P).mpr ⟨fun k=>(d k).toNat,?_⟩⟩;rw[I4];refine bJ rfl fun k _=>?_;rw[show ((d k).toNat:U)=(d k:U) by exact_mod_cast bh (B5 k)]
lemma oX {J:O ι} (hJ:J⊆b.support) {i j:ι} (hi:i∈J) (hj:j∈J) (hne:i≠j): P.root i+P.root j∈gI P J↔P.pairing i j≠0:=by
 classical
 have Ch:P.root i+P.root j∈gM P J:= add_mem (dP (ag (a7 ⟨i,hi,rfl⟩))) (dP (ag (a7 ⟨j,hj,rfl⟩)));have h1:P.root i+P.root j∈gI P J↔P.root i+P.root j∈Set.range P.root:=(by simp only[positiveRoots,positiveIndices,cf,bG,bH,fc,Set.mem_range];exact⟨fun⟨k,_,hk⟩=>⟨k,hk⟩,fun⟨k,hk⟩=>⟨k,hk.symm▸Ch,hk⟩⟩);rw[h1];have qk:(⟨i,hJ hi⟩:b.support)≠⟨j,hJ hj⟩:=fun h=>hne (fh Subtype.val h);have qo:=b.cartanMatrix_apply_eq_zero_iff qk;have Tr:=b.cartanMatrix_apply_eq_zero_iff_pairing (i:=⟨i,hJ hi⟩) (j:=⟨j,hJ hj⟩);change P.root (⟨i,hJ hi⟩:b.support).1+P.root (⟨j,hJ hj⟩:b.support).1∈Set.range P.root ↔ P.pairing (⟨i,hJ hi⟩:b.support).1 (⟨j,hJ hj⟩:b.support).1≠0;rw[ne_eq,<-Tr,qo,not_not]
lemma nB {J I K:O ι} (hJ:J⊆b.support) (pZ:I∪K=J) (po:gN P I K): Disjoint (gI P I) (gI P K)/\gI P J=gI P I∪gI P K/\(∀A,gK P J A↔A⊆gI P J/\gK P I (A∩gI P I)/\gK P K (A∩gI P K)):=by
 classical
 have pk:I⊆J:=pZ▸cR;have uM:K⊆J:=pZ▸dQ;have Ts:Disjoint (gI P I) (gI P K):=(by rw[bd];intro x rf vP;rcases a6 rf with⟨α,wJ,rfl⟩;rcases a6 vP with⟨β,wK,xu⟩;rcases (mV P).mp (a0 wJ).2 with⟨cI,hI⟩;rcases (mV P).mp (a0 wK).2 with⟨cK,hK⟩;let dI:J->ℤ:=fun j=>if h:j.1∈I then (cI ⟨j.1,h⟩:ℤ) else 0;let dK:J->ℤ:=fun j=>if h:j.1∈K then (cK ⟨j.1,h⟩:ℤ) else 0;have zC:∑ j:J,(dI j:U)•P.root j.1=P.root α:=(by rw[hI];have tU:(∑ j:J,(dI j:U)•P.root j.1)=∑ j:J,if h:j.1∈I then (cI ⟨j.1,h⟩:U)•P.root j.1 else 0:= bJ rfl fun j _=>(by dsimp only[dI];split_ifs<;>simp);rw[tU];exact ok pk (fun x:I=>(cI x:U)•P.root x.1));have Ci:∑ j:J,(dK j:U)•P.root j.1=P.root α:=(by rw[<-xu,hK];have tU:(∑ j:J,(dK j:U)•P.root j.1)=∑ j:J,if h:j.1∈K then (cK ⟨j.1,h⟩:U)•P.root j.1 else 0:= bJ rfl fun j _=>(by dsimp only[dK];split_ifs<;>simp);rw[tU];exact ok uM (fun x:K=>(cK x:U)•P.root x.1));have vQ:dI=dK:=iY P b hJ (zC.trans Ci.symm);have rp:P.root α=0:=(by rw[<-zC];refine d7 fun j _=>?_;have hj:=fi vQ j;by_cases hjI:j.1∈I;{have Tt:j.1∉K:=aD po.1 hjI;simp[dI,dK,hjI,Tt] at hj ⊢;rw[hj];simp};{simp[dI,hjI]});exact P.ne_zero α rp)
 have xl:gI P J=gI P I∪gI P K:=by
  apply dl
  ·
   have Tu:∀(h:ℕ) (α:ι),α∈gL P J->b.height α=(h:ℤ)→ P.root α∈gI P I∪gI P K:=by
    intro h;induction h using cO with | ind h ih=>
    intro α pT pb;have uI:1<=b.height α:=(mW P b hJ pT).2;by_cases hh1:h=1;{have zD:α∈J:=(lY P b hJ pT).mp (by omega);rw[<-pZ,bS] at zD;rcases zD with hI | hK;{exact cD _ (a7 ⟨α,oY P hI,rfl⟩)};{exact cW _ (a7 ⟨α,oY P hK,rfl⟩)}}
    ·
     rcases (mV P).mp (a0 pT).2 with⟨c,pg⟩;have Tv:0< P.RootForm (P.root α) (P.root α):=o7 P (P.ne_zero α);have xv:∃k:J,0< P.pairingIn ℤ α k.1:=(by by_contra hall;push Not at hall;have I5:P.RootForm (P.root α) (P.root α)<=0:=(by have Cj:P.RootForm (P.root α) (P.root α)=P.RootForm (P.root α) (∑ j:J,(c j:U)•P.root j.1):=(by rw[<-pg]);rw[Cj,fx];refine dT fun k _=>?_;rw[fy,fv];have qj:2*P.RootForm (P.root α) (P.root k.1)=(P.pairingIn ℤ α k.1:U)*P.RootForm (P.root k.1) (P.root k.1):=(by rw[p5,m2]);have Ck:0< P.RootForm (P.root k.1) (P.root k.1):=o7 P (P.ne_zero k.1);have zE:(P.pairingIn ℤ α k.1:U)<=0:=(by exact_mod_cast hall k);have h2:P.RootForm (P.root α) (P.root k.1)<=0:=(by nlinarith);exact g8 (ch _) h2);linarith);rcases xv with⟨k,zE⟩;have hne:α≠k.1:=fun pF=>(by subst pF;have:=b.height_one_of_mem_support (hJ k.2);omega);let β:=P.reflectionPerm k.1 α;have xw:β∈gL P J:=nj P b hJ pT k.2 hne;have Tw:b.height β=b.height α - P.pairingIn ℤ α k.1:=(by have pF:P.root β=P.root α+(-P.pairingIn ℤ α k.1)•P.root k.1:=(by rw[P.root_reflectionPerm,P.reflection_apply_root,<-P.algebraMap_pairingIn ℤ];simp[sub_eq_add_neg,<-dk U]);rw[b.height_add_zsmul pF,b.height_one_of_mem_support (hJ k.2)];ring);have Tx:1<=b.height β:=(mW P b hJ xw).2;have Ty:=ih (b.height β).toNat (by omega) β xw (bh (by omega)).symm;have I6:k.1∈I\/k.1∈K:=aC (pZ.symm▸k.2)
     have zF:β≠k.1:=fun h=>by
      have sC:α=P.reflectionPerm k.1 k.1:=(by have h1:=fh (P.reflectionPerm k.1) h;simpa[β] using h1);have xt:b.height (P.reflectionPerm k.1 k.1)=-b.height k.1:=b.height_reflectionPerm_self k.1;rw[<-sC] at xt
      have:=b.height_one_of_mem_support (hJ k.2);omega
     have wL:P.reflectionPerm k.1 β=α:=(by simp[β]);rcases aC Ty with I7 | wK
     ·
      rcases a6 I7 with⟨Tz,U0,Cl⟩;have I8:β∈gL P I:=P.root.injective Cl▸U0;rcases I6 with Cm | uN;{have wJ:=nj P b (pk.trans hJ) I8 Cm zF;rw[wL] at wJ;exact cD _ (a7 ⟨α,wJ,rfl⟩)};{rcases (mV P).mp (a0 I8).2 with⟨cI,zC⟩;have Cn:P.pairing β k.1=0:=(by change P.coroot' k.1 (P.root β)=0;rw[zC,fx];exact d7 fun i _=>(by rw[fy,show P.coroot' k.1 (P.root i.1)=P.pairing i.1 k.1 from rfl,po.2 i.1 i.2 k.1 uN,smul_zero]));have sC:P.root α=P.root β:=(by rw[<-wL,P.root_reflectionPerm,P.reflection_apply_root,Cn,g5,sub_zero]);rw[sC];exact cD _ I7}
     ·
      rcases a6 wK with⟨Tz,U1,Cl⟩;have I9:β∈gL P K:=P.root.injective Cl▸U1;rcases I6 with Cm | uN;{rcases (mV P).mp (a0 I9).2 with⟨cK,Ci⟩;have Cn:P.pairing β k.1=0:=(by change P.coroot' k.1 (P.root β)=0;rw[Ci,fx];exact d7 fun i _=>(by have hki:P.pairing i.1 k.1=0:= P.pairing_eq_zero_iff.mp (po.2 k.1 Cm i.1 i.2);rw[fy,show P.coroot' k.1 (P.root i.1)=P.pairing i.1 k.1 from rfl,hki,smul_zero]));have sC:P.root α=P.root β:=(by rw[<-wL,P.root_reflectionPerm,P.reflection_apply_root,Cn,g5,sub_zero]);rw[sC];exact cW _ wK};{have Ia:=nj P b (uM.trans hJ) I9 uN zF;rw[wL] at Ia;exact cW _ (a7 ⟨α,Ia,rfl⟩)}
   intro x hx;rcases a6 hx with⟨α,pT,rfl⟩;have h1:=(mW P b hJ pT).2;exact Tu (b.height α).toNat α pT (bh (by omega)).symm
  {exact Finset.union_subset (fun x hx=>by rw[nQ P pk] at hx;exact (a0 hx).1) (fun x hx=>by rw[nQ P uM] at hx;exact (a0 hx).1)}
 refine⟨Ts,xl,fun A=>?_⟩;have Ib:∀x∈gI P I,∀y∈gI P K,y-x∉gM P J/\x-y∉gM P J:=(by intro x rf y xx;rcases a6 rf with⟨α,wJ,rfl⟩;rcases a6 xx with⟨β,wK,rfl⟩;rcases (mV P).mp (a0 wJ).2 with⟨cI,hI⟩;rcases (mV P).mp (a0 wK).2 with⟨cK,hK⟩;have Ic:∀(tV tW:O ι),tV⊆J->tW⊆J->Disjoint tV tW->∀(γ:ι) (cA:tV->ℕ) (cB:tW->ℕ),P.root γ=∑ a:tV,(cA a:U)•P.root a.1->(∑ b':tW,(cB b':U)•P.root b'.1)-(∑ a:tV,(cA a:U)•P.root a.1)∉gM P J:=(by intro tV tW Ie zG vc γ cA cB vR pM;rcases (mV P).mp pM with⟨cJ,tv⟩;let d1:J->ℤ:=fun j=>(if h:j.1∈tW then (cB ⟨j.1,h⟩:ℤ) else 0)-(if h:j.1∈tV then (cA ⟨j.1,h⟩:ℤ) else 0);let d2:J->ℤ:=fun j=>(cJ j:ℤ);have h1:∑ j:J,(d1 j:U)•P.root j.1=(∑ b':tW,(cB b':U)•P.root b'.1)-(∑ a:tV,(cA a:U)•P.root a.1):=(by simp only[d1,d8,fw,br];congr 1;{exact (bJ rfl fun x _=>by split_ifs<;>simp).trans (ok zG (fun x:tW=>(cB x:U)•P.root x.1))};{exact (bJ rfl fun x _=>by split_ifs<;>simp).trans (ok Ie (fun x:tV=>(cA x:U)•P.root x.1))});have pF:=iY P b hJ (h1.trans tv);have rp:P.root γ=0:=(by rw[vR];refine d7 fun a _=>?_;have vS:=fi pF ⟨a.1,Ie a.2⟩;have U2:a.1∉tW:=aD vc a.2;dsimp only[d1,d2] at vS;simp only[U2,↓reduceDIte,a.2,zero_sub,Subtype.eta] at vS;have Co:cA a=0:=(by omega);simp[Co]);exact P.ne_zero γ rp);exact⟨hI▸hK▸Ic I K pk uM po.1 α cI cK hI,hI▸hK▸Ic K I uM pk po.1.symm β cK cI hK⟩);have zH:∀(S T:O ι),S∪T=J->Disjoint S T->∀x∈gI P S,∀y∈gI P S,y-x∈gM P J↔y-x∈gM P S:=(by intro S T qu qU x hx y hy;have sg:S⊆J:=qu▸cR;constructor;{intro pM;rcases a6 hx with⟨α,pT,rfl⟩;rcases a6 hy with⟨β,t5,rfl⟩;rcases (mV P).mp (a0 pT).2 with⟨cx,qz⟩;rcases (mV P).mp (a0 t5).2 with⟨cy,ql⟩;rcases (mV P).mp pM with⟨cJ,tv⟩;let d1:J->ℤ:=fun j=>if h:j.1∈S then (cy ⟨j.1,h⟩:ℤ)-(cx ⟨j.1,h⟩:ℤ) else 0;let d2:J->ℤ:=fun j=>(cJ j:ℤ);have xy:∑ j:J,(d1 j:U)•P.root j.1=P.root β - P.root α:=(by rw[qz,ql,<-br];have hc:(∑ j:J,(d1 j:U)•P.root j.1)=∑ j:J,if h:j.1∈S then ((cy ⟨j.1,h⟩:U)•P.root j.1-(cx ⟨j.1,h⟩:U)•P.root j.1) else 0:= bJ rfl fun j _=>(by dsimp only[d1];split_ifs<;>simp[fw]);rw[hc];exact ok sg (fun x:S=>(cy x:U)•P.root x.1-(cx x:U)•P.root x.1));have pF:=iY P b hJ (xy.trans tv);refine (mV P).mpr ⟨fun s=>cJ ⟨s.1,sg s.2⟩,?_⟩;rw[tv];have qa:(∑ j:J,(cJ j:U)•P.root j.1)=∑ j:J,if h:j.1∈S then (cJ ⟨j.1,sg h⟩:U)•P.root j.1 else 0:=(by refine bJ rfl fun j _=>?_;split_ifs with qx;{rfl};{have hj:=fi pF j;dsimp only[d1,d2] at hj;simp only[qx,↓reduceDIte] at hj;have xz:cJ j=0:=(by omega);simp[xz]});rw[qa];exact ok sg (fun s:S=>(cJ ⟨s.1,sg s.2⟩:U)•P.root s.1)};{exact fun h=>nO P sg h});constructor;{rintro⟨pK,pS⟩;refine⟨pK,⟨ce,fun x hx y hy hne pH=>?_⟩,⟨ce,fun x hx y hy hne pH=>?_⟩⟩;{exact pS (aL hx).1 (aL hy).1 hne ((zH I K pZ po.1 x (aL hx).2 y (aL hy).2).mpr pH)};{exact pS (aL hx).1 (aL hy).1 hne ((zH K I (dm I K▸pZ) po.1.symm x (aL hx).2 y (aL hy).2).mpr pH)}}
 ·
  rintro⟨pK,⟨_,U3⟩,⟨_,U4⟩⟩;refine⟨pK,fun x hx y hy hne pH=>?_⟩;have U5:x∈gI P I∪gI P K:=xl▸pK hx;have U6:y∈gI P I∪gI P K:=xl▸pK hy;rcases aC U5 with rf | vP<;>rcases aC U6 with sq | xx;{exact U3 (aN ⟨hx,rf⟩) (aN ⟨hy,sq⟩) hne ((zH I K pZ po.1 x rf y sq).mp pH)};{exact (Ib x rf y xx).1 pH};{exact (Ib y sq x vP).2 pH};{exact U4 (aN ⟨hx,vP⟩) (aN ⟨hy,xx⟩) hne ((zH K I (dm I K▸pZ) po.1.symm x vP y xx).mp pH)}
noncomputable def lv (pos:O M) (u x:M):M:=by
 classical
 let Φ:=pos∪pos.image (-·)
 exact if x=u then -u else if x=-u then u else
  let p:ℤ:=if x+(3:U)•u∈Φ then 3 else if x+(2:U)•u∈Φ then 2 else if x+u∈Φ then 1 else 0;let q:ℤ:=if x-(3:U)•u∈Φ then 3 else if x-(2:U)•u∈Φ then 2 else if x-u∈Φ then 1 else 0;x-((q-p:ℤ):U)•u
lemma lw {J:O ι} (hJ:J⊆b.support) {j:ι} (hj:j∈J) {x:M} (hx:x∈gI P J∪(gI P J).image (-·)): lv (gI P J) (P.root j) x=P.reflection j x:=by
 classical
 let Φ:=gI P J∪(gI P J).image (-·)
 have If:∀k:ι,(∃c:J->ℤ,P.root k=∑ a:J,(c a:U)•P.root a.1)→ P.root k∈Φ:=by
  intro k ⟨c,hc⟩;let f:ι->ℤ:=fun i=>if h:i∈J then c ⟨i,h⟩ else 0;have U7:P.root k=∑ i∈b.support,f i•P.root i:=(by rw[hc];have h1:∑ i∈b.support,f i•P.root i=∑ i∈J,f i•P.root i:= (cG hJ fun i _ tT=>by simp[f,tT]).symm;rw[h1,<-dO J];exact bJ rfl fun a _=>by simp[f,a.2,<-dk U]);have ue:f.support⊆(b.support:Set ι):=fun i hi=>(by by_contra hni;apply hi;have Cg:i∉J:=fun h=>hni (hJ h);simp[f,Cg])
  rcases b.pos_or_neg_of_sum_smul_root_mem f (U7▸fT k) ue with hpos | xt;{refine cD _ (a7 ⟨k,a3 ⟨bH _,(mV P).mpr ⟨fun a=>(c a).toNat,?_⟩⟩,rfl⟩);rw[hc];refine bJ rfl fun a _=>?_;have ha:0<=c a:=(by have pH:=(g3 hpos) a.1;simp[f,a.2] at pH;exact pH);rw[show ((c a).toNat:U)=(c a:U) by exact_mod_cast bh ha]};{refine cW _ (a5 ⟨-P.root k,a7 ⟨P.reflectionPerm k k,?_,by simp⟩,neg_neg _⟩);refine a3 ⟨bH _,(mV P).mpr ⟨fun a=>(-c a).toNat,?_⟩⟩;rw[P.root_reflectionPerm,P.reflection_apply_self,hc,<-dr];refine bJ rfl fun a _=>?_;have ha:0<=-c a:=(by have pH:=(g3 xt) a.1;simp[f,a.2] at pH;omega);rw[show ((-c a).toNat:U)=-(c a:U) by exact_mod_cast bh ha,neg_smul]}
 have U8:∃k:ι,x=P.root k/\∃c:J->ℤ,P.root k=∑ a:J,(c a:U)•P.root a.1:=by
  rcases aC hx with U9 | Ua;{rcases a6 U9 with⟨k,hk,rfl⟩;rcases (mV P).mp (a0 hk).2 with⟨c,hc⟩;exact⟨k,rfl,fun a=>(c a:ℤ),by simpa using hc⟩};{rcases a4 Ua with⟨y,hy,rfl⟩;rcases a6 hy with⟨k,hk,rfl⟩;rcases (mV P).mp (a0 hk).2 with⟨c,hc⟩;refine⟨P.reflectionPerm k k,by simp,fun a=>-(c a:ℤ),?_⟩;rw[P.root_reflectionPerm,P.reflection_apply_self,hc,<-dr];exact bJ rfl fun a _=>by simp[neg_smul]}
 rcases U8 with⟨k,rfl,c,hc⟩;dsimp only[lv];by_cases hkj:P.root k=P.root j;{rw[gB hkj,hkj,P.reflection_apply_self]}
 ·
  rw[gA hkj];by_cases hkn:P.root k=-P.root j;{rw[gB hkn,hkn,map_neg,P.reflection_apply_self,neg_neg]}
  ·
   rw[gA hkn]
   have tS:LinearIndependent U ![P.root j,P.root k]:=by
    rw[LinearIndependent.pair_iff];intro s t Cp;by_contra hne;push Not at hne
    have ht0:t≠0:=fun ht=>(by subst ht;simp at Cp;rcases Cp with rfl | h0;{exact hne rfl rfl};{exact P.ne_zero j h0})
    have sj:P.root k=(-s/t)•P.root j:=(by have:t•P.root k=(-s)•P.root j:=(by rw[neg_smul];exact eq_neg_of_add_eq_zero_right Cp);rw[<-inv_smul_smul₀ ht0 (P.root k),this,smul_smul,div_eq_inv_mul,mul_comm]);have hp1:P.pairing k j=(-s/t)*2:=(by change P.coroot' j (P.root k)=_;rw[sj,fy,fv];simp)
    have ry:(-s/t)^2=1:=by
     have qj:=fh (fun v=>P.RootForm v v) sj;simp only[fy,eL,fv] at qj;have ad8:=o7 P (P.ne_zero j);have ad9:=o7 P (P.ne_zero k);have h2:=P.four_smul_rootForm_sq_eq_coxeterWeight_smul k j;have Ub:P.RootForm (P.root k) (P.root j)=(-s/t)*P.RootForm (P.root j) (P.root j):=(by rw[sj,fy,eL,fv])
     have Uc:P.pairingIn ℤ k j*P.pairingIn ℤ j k=4:=by
      have h1:(P.pairingIn ℤ k j:U)*(P.pairingIn ℤ j k:U)=4:=by
       have h4:4*(P.RootForm (P.root k) (P.root j))^2=P.pairing k j*P.pairing j k*(P.RootForm (P.root k) (P.root k)*P.RootForm (P.root j) (P.root j)):=(by simpa[RootPairing.coxeterWeight,g4,fv] using h2);rw[Ub,qj] at h4;have:4*((-s/t)*P.RootForm (P.root j) (P.root j))^2=4*((-s/t)*((-s/t)*P.RootForm (P.root j) (P.root j))*P.RootForm (P.root j) (P.root j)):=(by ring);rw[this] at h4;have Ud:(-s/t)*((-s/t)*P.RootForm (P.root j) (P.root j))*P.RootForm (P.root j) (P.root j)≠0:=(by have sB:-s/t≠0:=fun hz=>P.ne_zero k (by rw[sj,hz,g5]);positivity)
       have h5:(P.pairing k j*P.pairing j k:U)=4:=by
        have:=mul_right_cancel₀ Ud (h4.symm);linarith
       rw[<-m2,<-m2] at h5;exact h5
      exact_mod_cast h1
     have Ig:=P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed k j;simp only[Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq] at Ig;have:(P.pairingIn ℤ k j=2/\P.pairingIn ℤ j k=2)\/(P.pairingIn ℤ k j=-2/\P.pairingIn ℤ j k=-2):=(by rcases Ig with⟨ha,hb⟩ |⟨ha,hb⟩ |⟨ha,hb⟩ |⟨ha,hb⟩ |⟨ha,hb⟩ |⟨ha,hb⟩ |⟨ha,hb⟩ |⟨ha,hb⟩ |⟨ha,hb⟩ |⟨ha,hb⟩ |⟨ha,hb⟩ |⟨ha,hb⟩ |⟨ha,hb⟩<;> first | (rw[ha,hb] at Uc;omega) | exact inl ⟨ha,hb⟩ | exact inr ⟨ha,hb⟩);rcases this with⟨Cq,_⟩ |⟨Cq,_⟩;{have:(-s/t)*2=2:=(by rw[<-hp1,<-P.algebraMap_pairingIn ℤ,Cq];norm_num);have pn:-s/t=1:=(by linarith);rw[pn];norm_num};{have:(-s/t)*2=-2:=(by rw[<-hp1,<-P.algebraMap_pairingIn ℤ,Cq];norm_num);have pn:-s/t=-1:=(by linarith);rw[pn];norm_num}
    rcases sq_eq_one_iff.mp ry with h1 | hm1;{rw[h1,one_smul] at sj;exact hkj sj};{rw[hm1,neg_one_smul] at sj;exact hkn sj}
   have Ih:∀x,x∈Φ->x∈Set.range P.root:=fun x hm=>(by rcases aC hm with h1 | h2;{rcases a6 h1 with⟨m,_,Ue⟩;exact⟨m,Ue⟩};{rcases a4 h2 with⟨y,hy,ql⟩;rcases a6 hy with⟨m,_,rfl⟩;exact⟨P.reflectionPerm m m,by simp[ql]⟩})
   have Ii:∀n:ℕ,(n:U)•P.root j=∑ a:J,(if a.1=j then (n:U) else 0)•P.root a.1:=fun n=>(by rw[bo ⟨j,hj⟩];{ simp };{ intro a _ ha;simp[show a.1≠j from fun h=>ha (bp h)] };{ intro h;exact ft (bH _) h })
   have Uf:∀n:ℕ,P.root k+(n:U)•P.root j∈Φ↔n<=P.chainTopCoeff j k:=fun n=>by
    rw[dj U n _,<-P.root_add_nsmul_mem_range_iff_le_chainTopCoeff tS]
    refine⟨Ih _,fun⟨m,hm⟩=>hm▸If m ⟨fun a=>c a+if a.1=j then (n:ℤ) else 0,by
     rw[hm,<-dj U,hc,Ii n,<-bi]
     exact bJ rfl fun a _=>by by_cases ha:a.1=j<;>simp[ha,Int.cast_add,add_smul]⟩⟩
   have Ug:∀n:ℕ,P.root k-(n:U)•P.root j∈Φ↔n<=P.chainBotCoeff j k:=fun n=>by
    rw[dj U n _,<-P.root_sub_nsmul_mem_range_iff_le_chainBotCoeff tS]
    refine⟨Ih _,fun⟨m,hm⟩=>hm▸If m ⟨fun a=>c a-if a.1=j then (n:ℤ) else 0,by
     rw[hm,<-dj U,hc,Ii n,<-br]
     exact bJ rfl fun a _=>by by_cases ha:a.1=j<;>simp[ha,d8,fw]⟩⟩
   have wl:P.chainBotCoeff j k+P.chainTopCoeff j k<=3:=P.chainBotCoeff_add_chainTopCoeff_le_three;have Ij:∀(f:ℕ->Prop) [DecidablePred f] (b₀:ℕ),b₀<=3->(∀n,f n↔n<=b₀)->(if f 3 then (3:ℤ) else if f 2 then 2 else if f 1 then 1 else 0)=(b₀:ℤ):=fun f _ b₀ hb hf=>(by simp only[hf];split_ifs<;>omega);have Ik:=Ij (fun n=>P.root k+(n:U)•P.root j∈Φ) (P.chainTopCoeff j k) (by omega) Uf;have Il:=Ij (fun n=>P.root k-(n:U)•P.root j∈Φ) (P.chainBotCoeff j k) (by omega) Ug;simp only[cu,one_smul,eV] at Ik Il;rw[Ik,Il,P.chainBotCoeff_sub_chainTopCoeff tS,P.reflection_apply_root,<-P.algebraMap_pairingIn ℤ];rfl
inductive gf (pos Δ:O M):M->M->Prop
 | refl (x:M):gf pos Δ x x
 | step {x y:M} (u:M) (hu:u∈Δ):gf pos Δ x y->gf pos Δ x (lv pos u y)
lemma gf.trans {pos Δ:O M} {x y z:M} (h1:gf pos Δ x y) (h2:gf pos Δ y z):gf pos Δ x z:=by
 induction h2 with
 | refl=>exact h1
 | step u hu _ ih=>exact .step u hu ih
end GeneralParabolic
section ConnectedParabolic
variable {ι M N:Type*} [Fintype ι] [AddCommGroup M] [Module U M] [AddCommGroup N] [Module U N]
variable (P:RootPairing ι U M N) [P.IsRootSystem] [P.IsReduced] [P.IsCrystallographic]
variable (b:P.Base)
lemma oa (T:DT): ∀(i j:Fin T.rank),(mq T).d i=(mq T).d j->ReflTransGen (fun a b:Fin T.rank=>T.cartan a b=-1/\T.cartan b a=-1) i j:=by
 have vK:∀{m:ℕ} (C:Matrix (Fin m) (Fin m) ℤ) (lo hi:ℕ),(∀t:ℕ,lo<=t->t+1<=hi->(ht:t+1< m)→ C ⟨t,by omega⟩ ⟨t+1,ht⟩=-1/\C ⟨t+1,ht⟩ ⟨t,by omega⟩=-1)→ ∀a b:Fin m,lo<=a.val->a.val<=hi->lo<=b.val->b.val<=hi->ReflTransGen (fun u v:Fin m=>C u v=-1/\C v u=-1) a b:=by
  intro m C lo hi pN a b x6 ha2 rd sa
  have Uh:∀(k:ℕ) (x:Fin m),lo<=x.val->x.val+k<=hi->(vT:x.val+k< m)→ ReflTransGen (fun u v:Fin m=>C u v=-1/\C v u=-1) x ⟨x.val+k,vT⟩:=by
   intro k;induction k with
   | zero=>intro x _ _ _;exact .refl
   | succ k ih=>
    intro x hx1 hx2 vT;refine .tail (ih x hx1 (by omega) (by omega)) ?_
    have:=pN (x.val+k) (by omega) (by omega) vT
    simpa[add_assoc] using this
  have Ui:∀(k:ℕ) (x:Fin m),lo<=x.val->x.val+k<=hi->(vT:x.val+k< m)→ ReflTransGen (fun u v:Fin m=>C u v=-1/\C v u=-1) ⟨x.val+k,vT⟩ x:=by
   intro k;induction k with
   | zero=>intro x _ _ _;exact .refl
   | succ k ih=>
    intro x hx1 hx2 vT;refine .head ?_ (ih x hx1 (by omega) (by omega))
    have:=pN (x.val+k) (by omega) (by omega) vT
    simpa[add_assoc] using And.symm this
  rcases fj a.val b.val with hab | hba
  ·
   have:=Uh (b.val-a.val) a x6 (by omega) (by have:=b.isLt;omega)
   convert this using 1;ext;dsimp;omega
  ·
   have:=Ui (a.val-b.val) b rd (by omega) (by have:=a.isLt;omega)
   convert this using 1;ext;dsimp;omega
 have zI:∀{m:ℕ} (C:Matrix (Fin m) (Fin m) ℤ) (b₀:Fin m),(hm:2<=m)→ b₀.val+1< m->(∀t:ℕ,(ht:t+2< m)→ C ⟨t,by omega⟩ ⟨t+1,by omega⟩=-1/\C ⟨t+1,by omega⟩ ⟨t,by omega⟩=-1)→ (C b₀ ⟨m-1,by omega⟩=-1/\C ⟨m-1,by omega⟩ b₀=-1)->∀a b:Fin m,ReflTransGen (fun u v:Fin m=>C u v=-1/\C v u=-1) a b:=(by intro m C b₀ hm hb₀ Uj Im a b;have qV:∀x y:Fin m,x.val<=m-2->y.val<=m-2->ReflTransGen (fun u v:Fin m=>C u v=-1/\C v u=-1) x y:= fun x y hx hy=>vK (m:=m) C 0 (m-2) (fun t _ ht1 _=>Uj t (by omega)) x y (bb _) hx (bb _) hy;have ha:=a.isLt;have hb:=b.isLt;by_cases h1:a.val=m-1<;>by_cases h2:b.val=m-1;{exact (bI (by omega):a=b)▸.refl};{exact (bI h1:a=⟨m-1,by omega⟩)▸.head Im.symm (qV b₀ b (by omega) (by omega))};{exact (bI h2:b=⟨m-1,by omega⟩)▸.tail (qV a b₀ (by omega) (by omega)) Im};{exact qV a b (by omega) (by omega)})
 cases T with
 | A n hn=>
  intro i j _;change Fin n at i j;let CA:Matrix (Fin n) (Fin n) ℤ:=DT.cartan (.A n hn)
  exact vK (m:=n) CA 0 (n-1) (fun t _ _ ht=>by
   simp only[CA,DT.cartan,Fin.ext_iff];constructor;{split_ifs with h1 h2;{omega};{rfl};{exact ft (inl trivial) h2}}
   ·
    split_ifs with h1 h2;{omega};{rfl}
    ·
     exact ft (inr trivial) h2)
   i j (bb _) (by have:=i.isLt;omega) (bb _) (by have:=j.isLt;omega)
 | B n hn=>
  intro i j hd;change Fin n at i j;change (if i.val+1=n then (1:ℕ) else 2)=(if j.val+1=n then 1 else 2) at hd;have hi:=i.isLt;have hj:=j.isLt;let CB:Matrix (Fin n) (Fin n) ℤ:=DT.cartan (.B n hn);by_cases hin:i.val+1=n;{have hjn:j.val+1=n:=(by by_contra h;simp[hin,h] at hd);exact (bI (by omega):i=j)▸.refl}
  ·
   have hjn:j.val+1≠n:=fun h=>by simp[hin,h] at hd
   exact vK (m:=n) CB 0 (n-2) (fun t _ ht1 ht=>by
    simp only[CB,DT.cartan,Fin.ext_iff];constructor<;>(split_ifs<;>omega))
    i j (bb _) (by omega) (bb _) (by omega)
 | C n hn=>
  intro i j hd;change Fin n at i j;change (if i.val+1=n then (2:ℕ) else 1)=(if j.val+1=n then 2 else 1) at hd;have hi:=i.isLt;have hj:=j.isLt;let CC:Matrix (Fin n) (Fin n) ℤ:=DT.cartan (.C n hn);by_cases hin:i.val+1=n;{have hjn:j.val+1=n:=(by by_contra h;simp[hin,h] at hd);exact (bI (by omega):i=j)▸.refl}
  ·
   have hjn:j.val+1≠n:=fun h=>by simp[hin,h] at hd
   exact vK (m:=n) CC 0 (n-2) (fun t _ ht1 ht=>by
    simp only[CC,DT.cartan,Fin.ext_iff];constructor<;>(split_ifs<;>omega))
    i j (bb _) (by omega) (bb _) (by omega)
 | D n hn=>
  intro i j _;change Fin n at i j;let CD:Matrix (Fin n) (Fin n) ℤ:=DT.cartan (.D n hn)
  exact zI (m:=n) CD ⟨n-3,by omega⟩ (by omega) (by dsimp;omega) (fun t ht=>by
    simp only[CD,DT.cartan,Fin.ext_iff];constructor;{split_ifs with h1 h2 h3;{omega};{rfl};{rfl};{exact ft (inl ⟨trivial,by omega⟩) h2}}
    ·
     split_ifs with h1 h2 h3;{omega};{rfl};{rfl}
     ·
      exact ft (inr ⟨trivial,by omega⟩) h2)
   (by simp only[CD,DT.cartan,Fin.ext_iff];constructor<;>(split_ifs<;>omega)) i j
 | G2=>
  intro i j hd;change Fin 2 at i j;change lP i=lP j at hd;fin_cases i<;>fin_cases j<;>first | exact .refl | (exfalso;revert hd;decide)
 | F4=>
  intro i j hd;change Fin 4 at i j;change ko i=ko j at hd;change ReflTransGen (fun u v:Fin 4=>h9 u v=-1/\h9 v u=-1) i j;have h01:h9 0 1=-1/\h9 1 0=-1:=(by rw[hF];decide);have h23:h9 2 3=-1/\h9 3 2=-1:=by rw[hF];decide
  fin_cases i<;>fin_cases j<;>first
   | exact .refl|exact .single h01|exact .single h01.symm
   | exact .single h23|exact .single h23.symm|(exfalso;revert hd;decide)
 | E6=>
  intro i j _;change Fin 6 at i j;exact zI (m:=6) gu 2 (by decide) (by decide) (fun t ht=>by rw[gv];have:t< 4:=(by omega);interval_cases t<;>exact⟨rfl,rfl⟩) (by rw[gv];decide) i j
 | E7=>
  intro i j _;change Fin 7 at i j;exact zI (m:=7) gw 2 (by decide) (by decide) (fun t ht=>by rw[gz];have:t< 5:=(by omega);interval_cases t<;>exact⟨rfl,rfl⟩) (by rw[gz];decide) i j
 | E8=>
  intro i j _;change Fin 8 at i j;exact zI (m:=8) h7 2 (by decide) (by decide) (fun t ht=>by rw[h8];have:t< 6:=(by omega);interval_cases t<;>exact⟨rfl,rfl⟩) (by rw[h8];decide) i j
lemma iT {J:O ι} (hJ:J⊆b.support) (T:DT) (e:Fin T.rank ≃ J) (φ:(Fin T.rank->ℤ)->M) (qt:U) (uO:0< qt) (uQ:gd T.cartan) (t6:∀v,P.RootForm (φ v) (φ v)=qt*(nR T.cartan (mq T).d v:U)) (wM:∀k:Fin T.rank,∀v:Fin T.rank->ℤ,φ (oI T.cartan k v)=P.reflection (e k).1 (φ v)) (zJ:∀v∈(mq T).pos,(∃k:Fin T.rank,v=kU k)\/∃k:Fin T.rank,oI T.cartan k v∈(mq T).pos/\1<=p6 (oI T.cartan k v)/\p6 (oI T.cartan k v)< p6 v) (rG:(mq T).pos.image φ=gI P J): ∀x∈gI P J,∀y∈gI P J,gf (gI P J) (J.map P.root) x y↔P.RootForm x x=P.RootForm y y:=by
 classical
 let pL:=mq T;have Io:∀{a:ι} {y:M},a∈J->y∈gI P J∪(gI P J).image (-·)->P.reflection a y∈gI P J∪(gI P J).image (-·):=(by intro a y ha zK;rcases aC zK with hP | hN;{rcases a6 hP with⟨γ,vR,rfl⟩;by_cases y0:γ=a;{subst y0;rw[P.reflection_apply_self];exact cW _ (bc _ hP)};{rw[<-P.root_reflectionPerm];exact cD _ (a7 ⟨_,nj P b hJ vR ha y0,rfl⟩)}};{rcases a4 hN with⟨z',z7,rfl⟩;rcases a6 z7 with⟨γ,vR,rfl⟩;rw[map_neg];by_cases y0:γ=a;{subst y0;rw[P.reflection_apply_self,neg_neg];exact cD _ z7};{rw[<-P.root_reflectionPerm];exact cW _ (bc _ (a7 ⟨_,nj P b hJ vR ha y0,rfl⟩))}});intro x hx y hy;constructor
 ·
  intro zi
  have Uk:∀z w,gf (gI P J) (J.map P.root) z w->z∈gI P J∪(gI P J).image (-·)->w∈gI P J∪(gI P J).image (-·)/\P.RootForm z z=P.RootForm w w:=by
   intro z w hr hz
   induction hr with
   | refl=>exact⟨hz,rfl⟩
   | step u hu _ ih=>
    rcases ih with⟨zK,qj⟩;rcases a6 hu with⟨a,ha,rfl⟩;rw[lw P b hJ ha zK];exact⟨Io ha zK,by rw[qj,P.rootForm_reflection_reflection_apply]⟩
  exact (Uk x y zi (cD _ hx)).2
 ·
  intro Ip;have Cr:∀(k:Fin T.rank) (v:Fin T.rank->ℤ),v∈pL.pos->gf (gI P J) (J.map P.root) (φ v) (φ (oI T.cartan k v)):=(by intro k v hv;have pM:φ v∈gI P J∪(gI P J).image (-·):= cD _ (by rw[<-rG];exact bc φ hv);have pN:=gf.step (pos:=gI P J) (Δ:=J.map P.root) (P.root (e k).1) (a7 ⟨(e k).1,(e k).2,rfl⟩) (gf.refl (φ v));rwa[lw P b hJ (e k).2 pM,<-wM] at pN)
  have Ul:∀z w,z∈gI P J∪(gI P J).image (-·)->gf (gI P J) (J.map P.root) z w->gf (gI P J) (J.map P.root) w z:=by
   have Um:∀{a b':M},a∈gI P J∪(gI P J).image (-·)->gf (gI P J) (J.map P.root) a b'->b'∈gI P J∪(gI P J).image (-·)/\gf (gI P J) (J.map P.root) b' a:=by
    intro a b' ha hr
    induction hr with
    | refl=>exact⟨ha,.refl _⟩
    | @step y_mid u hu _ ih=>
     rcases ih with⟨Iq,wL⟩;rcases a6 hu with⟨j',s3,rfl⟩;have Ir:=lw P b hJ s3 Iq;have It:=Io s3 Iq;refine⟨Ir.symm▸It,?_⟩;have h1:gf (gI P J) (J.map P.root) (lv (gI P J) (P.root j') y_mid) y_mid:=(by rw[Ir];have hs:=gf.step (pos:=gI P J) (Δ:=J.map P.root) (P.root j') hu (gf.refl (P.reflection j' y_mid));rwa[lw P b hJ s3 It,P.reflection_same] at hs);exact h1.trans wL
   intro z w hz hr;exact (Um hz hr).2
  have Iu:∀(h:ℕ) (v:Fin T.rank->ℤ),v∈pL.pos->p6 v=(h:ℤ)→ ∃k:Fin T.rank,nR T.cartan pL.d (kU k)=nR T.cartan pL.d v/\gf (gI P J) (J.map P.root) (φ v) (φ (kU k)):=by
   intro h;induction h using cO with | ind h ih=>
   intro v hv pb;rcases zJ v hv with⟨k,rfl⟩ |⟨k,wN,zb,Un⟩;{exact⟨k,rfl,.refl _⟩};{rcases ih (p6 (oI T.cartan k v)).toNat (by omega) _ wN (bh (by omega)).symm with⟨m,Uo,Uq⟩;exact⟨m,Uo.trans (nW uQ.diag pL.d_symm k v),(Cr k v hv).trans Uq⟩}
  rcases a4 (by rw[rG];exact hx) with⟨vx,Iv,rfl⟩;rcases a4 (by rw[rG];exact hy) with⟨vy,Iw,rfl⟩;have h1x:=pL.ht_pos vx Iv;have h1y:=pL.ht_pos vy Iw;rcases Iu (p6 vx).toNat vx Iv (bh (by omega)).symm with⟨kx,Ur,Us⟩;rcases Iu (p6 vy).toNat vy Iw (bh (by omega)).symm with⟨ky,Ut,Uu⟩;have Ck:pL.d kx=pL.d ky:=(by rw[t6 vx,t6 vy] at Ip;have Uv:nR T.cartan pL.d vx=nR T.cartan pL.d vy:=(by exact_mod_cast g7 (ne_of_gt uO) Ip);have Uw:nR T.cartan pL.d (kU kx)=nR T.cartan pL.d (kU ky):=Ur.trans (Uv.trans Ut.symm);rw[nS,nS,uQ.diag kx,uQ.diag ky] at Uw;omega)
  have Ux:∀a b':Fin T.rank,ReflTransGen (fun u v:Fin T.rank=>T.cartan u v=-1/\T.cartan v u=-1) a b'->gf (gI P J) (J.map P.root) (φ (kU a)) (φ (kU b')):=by
   intro a b' sh
   induction sh with
   | refl=>exact .refl _
   | @tail u v _ pN ih=>
    have Ix:u≠v:=fun h=>(by subst h;have:=uQ.diag u;omega);have h1:oI T.cartan v (kU u)=fun t=>kU u t+kU v t:=funext fun t=>(by dsimp only[oI,kU];rw[bo u (fun j _ hj=>by simp[hj]) (fun h=>ft (bH u) h)];have G6:v≠u:=Ix.symm;by_cases htv:t=v<;>by_cases htu:t=u<;>simp_all);have Uy:(fun t=>kU u t+kU v t)∈pL.pos:= h1▸pL.refl_closed (kU u) (pL.simple_mem u) v (fun h=>Ix (kV h));have h2:oI T.cartan u (fun t=>kU u t+kU v t)=kU v:=funext fun t=>(by dsimp only[oI,kU];have C7:∑ j:Fin T.rank,((if j=u then (1:ℤ) else 0)+(if j=v then 1 else 0))*T.cartan j u=1:=(by simp_rw[add_mul,bi];rw[bo u (fun j _ hj=>by simp[hj]) (fun h=>ft (bH _) h),bo v (fun j _ hj=>by simp[hj]) (fun h=>ft (bH _) h)];simp[uQ.diag u,pN.2]);rw[C7];by_cases htu:t=u<;>by_cases htv:t=v<;>simp_all);have hs1:=Cr v (kU u) (pL.simple_mem u);have hs2:=Cr u (fun t=>kU u t+kU v t) Uy;rw[h1] at hs1;rw[h2] at hs2;exact ih.trans (hs1.trans hs2)
  exact Us.trans ((Ux kx ky (oa T kx ky Ck)).trans (Ul (φ vy) (φ (kU ky)) (cD _ hy) Uu))
lemma iS {J:O ι} (hJ:J⊆b.support) (T:DT) (e:Fin T.rank ≃ J) (pL:gQ T.rank T.cartan) (φ:(Fin T.rank->ℤ)->M) (qt:U) (uO:0< qt) (Uz:∀v,φ v=∑ i:Fin T.rank,(v i:U)•P.root (e i).1) (t6:∀v,P.RootForm (φ v) (φ v)=qt*(nR T.cartan pL.d v:U)) (tX:Injective φ) (rG:pL.pos.image φ=gI P J) (uR:∀(α:ι) (v:Fin T.rank->ℤ),v∈pL.pos->φ v=P.root α->b.height α=p6 v) (wO:∀u∈pL.pos,∀v∈pL.pos,(φ v - φ u∈gM P J)↔(∀i:Fin T.rank,u i<=v i)) (tY:(oW T.rank).image φ=J.map P.root) (vU:∀k:ℤ,(mS pL.pos k).image φ=gP P b J k) (t7:∀(S:O (Fin T.rank->ℤ)) (s:U),gJ P (S.image φ) s=if h:∃q:ℤ,s=qt*(q:U) then nX T.cartan pL.d S h.choose else 0) (uS:∀(S:O (Fin T.rank->ℤ)) (q:ℤ),gJ P (S.image φ) (qt*(q:U))=nX T.cartan pL.d S q): (∀θ∈gL P J,(∀i∈gL P J,b.height i<=b.height θ)->1<=b.height θ/\∀k:ℤ,2<=k->k<=b.height θ->gK P J (gP P b J k)/\(∀a∈J,P.root a∉gP P b J k)/\(∀a∈J,¬gP P b J k⊆gI P (J.erase a))/\(∀s:U,gJ P (gP P b J k) s+gJ P (gP P b J (b.height θ+2-k)) s=gJ P (J.map P.root) s)/\(gP P b J k).card+(gP P b J (b.height θ+2-k)).card=J.card)/\(∀pO:U->ℕ,(∀s:U,pO s<=gJ P (J.map P.root) s)→ ((gI P J).powerset.filter (fun A=>gp (gK P J A/\∀s:U,gJ P A s=pO s))).card=((gI P J).powerset.filter (fun A=>gp (gK P J A/\∀s:U,gJ P A s=gJ P (J.map P.root) s-pO s))).card)/\(∀A,gK P J A->∀s:U,gJ P A s<=gJ P (J.map P.root) s):=by
 classical
 refine⟨?_,?_,?_⟩;{intro θ vV Cs;have ae0:b.height θ=(pL.hmax:ℤ):=(by have V0:P.root θ∈pL.pos.image φ:=(by rw[rG];exact a7 ⟨θ,vV,rfl⟩);rcases a4 V0 with⟨Iy,Iz,V1⟩;have xP:b.height θ<=(pL.hmax:ℤ):=(by rw[uR θ Iy Iz V1];exact pL.ht_le_hmax Iy Iz);rcases pL.exists_hmax with⟨vm,xb,V2⟩;rcases a6 (rG▸bc φ xb) with⟨J0,V3,V4⟩;have Mv:(pL.hmax:ℤ)<=b.height θ:=(by rw[<-V2,<-uR J0 vm xb V4.symm];exact Cs J0 V3);omega);refine⟨by have:=pL.hmax_pos;omega,fun k hk2 qG=>?_⟩;have hkn:k=((k.toNat:ℕ):ℤ):=(bh (by omega)).symm;have hkn2:2<=k.toNat:=(by omega);have Ct:k.toNat<=pL.hmax:=(by omega);refine⟨?_,?_,?_,?_,?_⟩;{refine⟨aa (bU _ _),fun x hx y hy hne pH=>?_⟩;rcases a6 hx with⟨α,pT,rfl⟩;rcases a6 hy with⟨β,t5,rfl⟩;have V5:=(a0 pT).2;have V6:=(a0 t5).2;have V7:P.root α∈pL.pos.image φ:=(by rw[rG];exact a7 ⟨α,(a0 pT).1,rfl⟩);have V8:P.root β∈pL.pos.image φ:=(by rw[rG];exact a7 ⟨β,(a0 t5).1,rfl⟩);rcases a4 V7 with⟨u,hu,Cu⟩;rcases a4 V8 with⟨v,hv,wP⟩;have huv:∀i:Fin T.rank,u i<=v i:=(wO u hu v hv).mp (by rw[Cu,wP];exact pH);have ss:∑ i:Fin T.rank,u i=∑ i:Fin T.rank,v i:=(by change p6 u=p6 v;rw[<-uR α u hu Cu,<-uR β v hv wP,V5,V6]);have pF:u=v:=funext fun i=>(by by_contra hlt;have V9:u i< v i:=g1 (huv i) hlt;have:∑ j:Fin T.rank,u j< ∑ j:Fin T.rank,v j:=Finset.sum_lt_sum (fun j _=>huv j) ⟨i,bH i,V9⟩;omega);exact hne (by rw[<-Cu,<-wP,pF])};{intro a ha pM;rcases a6 pM with⟨α,pT,sC⟩;have pF:=P.root.injective sC;subst pF;have h1:=b.height_one_of_mem_support (hJ ha);have h2:=(a0 pT).2;omega};{intro a ha pK;let pP:=e.symm ⟨a,ha⟩;rcases pL.layer_full_supp k.toNat hkn2 Ct pP with⟨v,Va,Vb⟩;have Vc:φ v∈gP P b J k:=(by rw[<-vU k,hkn];exact bc φ Va);have Vd:φ v∈gI P (J.erase a):=pK Vc;rcases a6 Vd with⟨γ,vR,Ve⟩;rcases (mV P).mp (a0 vR).2 with⟨c',Vf⟩;let d1:J->ℤ:=fun j=>v (e.symm j);let d2:J->ℤ:=fun j=>if h:j.1∈J.erase a then (c' ⟨j.1,h⟩:ℤ) else 0;have xy:∑ j:J,(d1 j:U)•P.root j.1=φ v:=(by rw[Uz,<-c8 e];exact bJ rfl fun i _=>by simp[d1]);have Vg:∑ j:J,(d2 j:U)•P.root j.1=φ v:=(by rw[<-Ve,Vf];have qa:(∑ j:J,(d2 j:U)•P.root j.1)=∑ j:J,if h:j.1∈J.erase a then (c' ⟨j.1,h⟩:U)•P.root j.1 else 0:= bJ rfl fun j _=>(by dsimp only[d2];split_ifs<;>simp);rw[qa];exact ok (bQ a J) (fun x:J.erase a=>(c' x:U)•P.root x.1));have pF:=fi (iY P b hJ (xy.trans Vg.symm)) ⟨a,ha⟩;dsimp only[d1,d2] at pF;dsimp only[pP] at Vb;simp only[eM,↓reduceDIte] at pF;omega};{intro s;rw[<-vU k,<-vU (b.height θ+2-k),<-tY,t7,t7,t7];split_ifs with hex;{rw[hkn,show b.height θ+2-((k.toNat:ℕ):ℤ)=((pL.hmax+2-k.toNat:ℕ):ℤ) by omega];exact pL.layer_len_symm k.toNat hkn2 Ct hex.choose};{rfl}};{have xO:∀(S:O M),S⊆gI P J∪J.map P.root->(∑ q∈(pL.pos∪oW T.rank).image (nR T.cartan pL.d),gJ P S (qt*(q:U)))=S.card:=(by intro S hS;dsimp only[gJ,lengthCount];rw[<-cw];{congr 1;ext x;simp only[cX,bM,bG];refine⟨fun⟨_,_,hx,_⟩=>hx,fun hx=>?_⟩;have Vh:x∈(pL.pos∪oW T.rank).image φ:=(by rw[Finset.image_union,rG,tY];exact hS hx);rcases a4 Vh with⟨v,hv,rfl⟩;exact⟨nR T.cartan pL.d v,⟨v,hv,rfl⟩,hx,t6 v⟩};{intro q5 _ qc _ hne;change Disjoint _ _;rw[bd];intro x h1 h2;have pF:=(a0 h1).2.symm.trans (a0 h2).2;have:(q5:U)=(qc:U):=g7 (ne_of_gt uO) pF;exact hne (by exact_mod_cast this)});have tc:gP P b J k⊆gI P J∪J.map P.root:= (aa (bU _ _)).trans cR;have wX:gP P b J (b.height θ+2-k)⊆gI P J∪J.map P.root:= (aa (bU _ _)).trans cR;rw[<-xO _ tc,<-xO _ wX,<-bi,<-et P.root,<-xO (J.map P.root) dQ];refine bJ rfl fun q _=>?_;rw[<-vU k,<-vU (b.height θ+2-k),<-tY,uS,uS,uS,hkn,show b.height θ+2-((k.toNat:ℕ):ℤ)=((pL.hmax+2-k.toNat:ℕ):ℤ) by omega];exact pL.layer_len_symm k.toNat hkn2 Ct q}}
 ·
  intro pO qg;let zL:ℤ->ℕ:=fun q=>pO (qt*(q:U));have Vi:∀q:ℤ,zL q<=nX T.cartan pL.d (oW T.rank) q:=fun q=>(by have h1:=qg (qt*(q:U));rwa[<-tY,uS] at h1)
  have sd:∀(f:U->ℕ),(∀s,f s<=gJ P (J.map P.root) s)->((gI P J).powerset.filter (fun A=>gp (gK P J A/\∀s:U,gJ P A s=f s))).card=(pL.pos.powerset.filter (fun B=>gp (m6 pL.pos B/\∀q:ℤ,nX T.cartan pL.d B q=f (qt*(q:U))))).card:=by
   intro f hf;symm;refine bR (fun B _=>B.image φ) ?_ (fun uE _ uF _ pF=>by ext v;simpa[tX.eq_iff] using ac pF (φ v)) ?_;{intro B hB;simp only[bG,bP,gp,fZ] at hB ⊢;rcases hB with⟨qq,⟨_,sx⟩,Vj⟩;have pK:B.image φ⊆gI P J:=rG▸dH qq;refine⟨pK,⟨pK,fun x hx y hy hne pH=>?_⟩,fun s=>?_⟩;{rcases a4 hx with⟨u,hu,rfl⟩;rcases a4 hy with⟨v,hv,rfl⟩;exact sx u hu v hv (fun h=>hne (by subst h;rfl)) ((wO u (qq hu) v (qq hv)).mp pH)};{rw[t7];split_ifs with hex;{rw[Vj hex.choose,<-hex.choose_spec]};{have pH:=hf s;rw[<-tY,t7,gD hex] at pH;omega}}}
   ·
    intro A hA;simp only[bG,bP,gp,fZ] at hA;rcases hA with⟨pf,⟨_,qh⟩,Az⟩;let B:O (Fin T.rank->ℤ):=pL.pos.filter (fun v=>φ v∈A);have qq:B⊆pL.pos:=bU _ _
    have qs:B.image φ=A:=by
     ext x;simp only[B,bM,bG]
     exact⟨fun⟨v,⟨_,hv⟩,hx⟩=>hx▸hv,fun hx=>by
      rcases a4 (by rw[rG];exact pf hx) with⟨v,hv,rfl⟩;exact⟨v,⟨hv,hx⟩,rfl⟩⟩
    refine⟨B,a3 ⟨aI qq,by
     simp only[gp,fZ];refine⟨⟨qq,fun u hu v hv hne pH=> qh (a0 hu).2 (a0 hv).2 (fun h=>hne (tX h)) ((wO u (qq hu) v (qq hv)).mpr pH)⟩,fun q=>?_⟩
     have h1:=Az (qt*(q:U));rwa[<-qs,uS] at h1⟩,qs⟩
  rw[sd pO qg,sd (fun s=>gJ P (J.map P.root) s-pO s) (fun s=>Nat.sub_le _ _)];simp_rw[show ∀q:ℤ,gJ P (J.map P.root) (qt*(q:U))-pO (qt*(q:U))=nX T.cartan pL.d (oW T.rank) q-zL q from fun q=>by dsimp only[zL];rw[<-tY,uS]];exact pL.antichain_sig_symm zL Vi
 ·
  intro A hA s;let B:O (Fin T.rank->ℤ):=pL.pos.filter (fun v=>φ v∈A);have qq:B⊆pL.pos:=bU _ _
  have qs:B.image φ=A:=by
   ext x;simp only[B,bM,bG]
   exact⟨fun⟨v,⟨_,hv⟩,hx⟩=>hx▸hv,fun hx=>by
    rcases a4 (by rw[rG];exact hA.1 hx) with⟨v,hv,rfl⟩;exact⟨v,⟨hv,hx⟩,rfl⟩⟩
  have sx:m6 pL.pos B:=⟨qq,fun u hu v hv hne pH=> hA.2 (a0 hu).2 (a0 hv).2 (fun h=>hne (tX h)) ((wO u (qq hu) v (qq hv)).mpr pH)⟩;rw[<-qs,<-tY,t7,t7];split_ifs with hex;{exact pL.antichain_sig_le B sx hex.choose};{exact le_rfl}
theorem iX {J:O ι} (hJ:J⊆b.support) (hconn:gO P J): (∀x∈gI P J,∀y∈gI P J,gf (gI P J) (J.map P.root) x y↔P.RootForm x x=P.RootForm y y)/\(∀θ∈gL P J,(∀i∈gL P J,b.height i<=b.height θ)->1<=b.height θ/\∀k:ℤ,2<=k->k<=b.height θ->gK P J (gP P b J k)/\(∀a∈J,P.root a∉gP P b J k)/\(∀a∈J,¬gP P b J k⊆gI P (J.erase a))/\(∀s:U,gJ P (gP P b J k) s+gJ P (gP P b J (b.height θ+2-k)) s=gJ P (J.map P.root) s)/\(gP P b J k).card+(gP P b J (b.height θ+2-k)).card=J.card)/\(∀pO:U->ℕ,(∀s:U,pO s<=gJ P (J.map P.root) s)→ ((gI P J).powerset.filter (fun A=>gp (gK P J A/\∀s:U,gJ P A s=pO s))).card=((gI P J).powerset.filter (fun A=>gp (gK P J A/\∀s:U,gJ P A s=gJ P (J.map P.root) s-pO s))).card)/\(∀A,gK P J A->∀s:U,gJ P A s<=gJ P (J.map P.root) s):=by
 classical
 let e0:Fin J.card ≃ J:=(Fintype.equivFinOfCardEq (fU J)).symm;let CJ:Matrix (Fin J.card) (Fin J.card) ℤ:=fun i j=>P.pairingIn ℤ (e0 i).1 (e0 j).1
 have sD:gd CJ:= {
   npos:=aG hconn.1
   diag:=fun i=>b.cartanMatrix_apply_same ⟨(e0 i).1,hJ (e0 i).2⟩
   off_mem:=fun i j pG=>by
    have hne:(⟨(e0 i).1,hJ (e0 i).2⟩:b.support)≠⟨(e0 j).1,hJ (e0 j).2⟩:= fun h=>pG (e0.injective (bp (fh (Subtype.val:b.support->ι) h)));have hm:=b.cartanMatrix_mem_of_ne hne;rw[RootPairing.Base.cartanMatrix,RootPairing.Base.cartanMatrixIn_def] at hm;change CJ i j∈({-3,-2,-1,0}:Set ℤ) at hm;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at hm;rcases hm with h | h | h | h<;>simp[h]
   symm_zero:=fun i j=> b.cartanMatrix_apply_eq_zero_iff_symm (i:=⟨(e0 i).1,hJ (e0 i).2⟩) (j:=⟨(e0 j).1,hJ (e0 j).2⟩)
   posDef:=(by refine⟨fun i=>P.RootForm (P.root (e0 i).1) (P.root (e0 i).1),fun i=>o7 P (P.ne_zero (e0 i).1),?_,?_⟩;{intro i j;have h1:=p5 P (e0 i).1 (e0 j).1;have h2:=p5 P (e0 j).1 (e0 i).1;rw[o6 P (P.root (e0 j).1) (P.root (e0 i).1)] at h2;simp only[CJ,show ((P.pairingIn ℤ (e0 i).1 (e0 j).1:ℤ):U)=P.pairing (e0 i).1 (e0 j).1 from P.algebraMap_pairingIn ℤ _ _,show ((P.pairingIn ℤ (e0 j).1 (e0 i).1:ℤ):U)=P.pairing (e0 j).1 (e0 i).1 from P.algebraMap_pairingIn ℤ _ _];linarith};{intro x hx;let v:M:=∑ i:Fin J.card,x i•P.root (e0 i).1;have Cv:v≠0:=(by intro qQ;apply hx;funext i;have tS:LinearIndependent U (fun k:Fin J.card=>P.root (e0 k).1):= (mQ P b hJ).comp e0 e0.injective;exact aj tS x qQ i);have Vk:∑ i:Fin J.card,∑ j:Fin J.card,x i*((CJ i j:U)*P.RootForm (P.root (e0 j).1) (P.root (e0 j).1))*x j=2*P.RootForm v v:=(by dsimp only[v];simp only[fx,fy,fV,eL,fv,bz];refine bJ rfl fun i _=>bJ rfl fun j _=>?_;have h1:=p5 P (e0 i).1 (e0 j).1;have xr:((CJ i j:ℤ):U)=P.pairing (e0 i).1 (e0 j).1:=m2 P (e0 i).1 (e0 j).1;rw[<-xr] at h1;have pn:P.RootForm (P.root (e0 j).1) (P.root (e0 i).1)=(CJ i j:U)*P.RootForm (P.root (e0 j).1) (P.root (e0 j).1)/2:=(by rw[o6 P (P.root (e0 j).1) (P.root (e0 i).1)];linarith);rw[pn];ring);rw[Vk];linarith [o7 P Cv]})
   conn:=fun S T qu qU rp=>by
    let I':O ι:=S.image (fun i=>(e0 i).1);let K':O ι:=T.image (fun i=>(e0 i).1);have pZ:I'∪K'=J:=(by ext a;simp only[I',K',bS,bM];constructor;{rintro (⟨i,_,rfl⟩ |⟨i,_,rfl⟩)<;>exact (e0 i).2};{intro ha;have hm:e0.symm ⟨a,ha⟩∈S∪T:=qu.symm▸bH _;rcases aC hm with hS | hT;{exact inl ⟨e0.symm ⟨a,ha⟩,hS,by simp⟩};{exact inr ⟨e0.symm ⟨a,ha⟩,hT,by simp⟩}})
    have po:gN P I' K':=(by refine⟨aE fun a vW y1=>?_,fun a vW c Vl=>?_⟩;{rcases a4 vW with⟨i,hi,rfl⟩;rcases a4 y1 with⟨k,hk,pF⟩;have r1:i=k:=e0.injective (bp pF.symm);exact aD qU hi (r1▸hk)};{rcases a4 vW with⟨i,hi,rfl⟩;rcases a4 Vl with⟨k,hk,rfl⟩;rw[<-P.algebraMap_pairingIn ℤ,show P.pairingIn ℤ (e0 i).1 (e0 k).1=CJ i k from rfl,rp i hi k hk];simp});rcases hconn.2 I' K' pZ po with hI0 | hK0;{left;exact b9 hI0}
    ·
     right;exact b9 hK0 }
 rcases iB sD with⟨T,e1,sN⟩;let e:Fin T.rank ≃ J:=e1.symm.trans e0;have sE:∀i j:Fin T.rank,P.pairingIn ℤ (e i).1 (e j).1=T.cartan i j:=(by intro i j;have h0:=sN (e1.symm i) (e1.symm j);simpa[CJ,e] using h0);let pL:=mq T;let φ:(Fin T.rank->ℤ)->M:=fun v=>∑ i:Fin T.rank,(v i:U)•P.root (e i).1;have tX:Injective φ:=(by intro v w hvw;have h1:∑ j:J,(v (e.symm j):U)•P.root j.1=∑ j:J,(w (e.symm j):U)•P.root j.1:=(by rw[<-c8 e,<-c8 e];simpa[φ] using hvw);have pF:=iY P b hJ h1;funext i;simpa using fi pF (e i));have uT:∀k:Fin T.rank,φ (kU k)=P.root (e k).1:=(by intro k;dsimp only[φ,kU];rw[bo k];{simp};{intro i _ hi;simp[hi]};{intro h;exact ft (bH k) h});have wM:∀(k:Fin T.rank) (v:Fin T.rank->ℤ),φ (oI T.cartan k v)=P.reflection (e k).1 (φ v):=(by intro k v;dsimp only[φ,oI];rw[P.reflection_apply,fx];have xr:∑ j:Fin T.rank,P.coroot' (e k).1 ((v j:U)•P.root (e j).1)=((∑ j:Fin T.rank,v j*T.cartan j k:ℤ):U):=(by push_cast;refine bJ rfl fun j _=>?_;rw[fy,fv,show P.coroot' (e k).1 (P.root (e j).1)=P.pairing (e j).1 (e k).1 from rfl,<-P.algebraMap_pairingIn ℤ,sE j k];rfl);rw[xr];have pK:((∑ j:Fin T.rank,v j*T.cartan j k:ℤ):U)•P.root (e k).1=∑ i:Fin T.rank,(if i=k then ((∑ j:Fin T.rank,v j*T.cartan j k:ℤ):U) else 0)•P.root (e i).1:=(by symm;rw[bo k];{simp};{intro i _ hi;simp[hi]};{intro h;exact ft (bH k) h});rw[pK,<-br];refine bJ rfl fun i _=>?_;split_ifs with r1;{subst r1;simp[fw]};{simp})
 have uQ:gd T.cartan:= {
   npos:=T.rank_pos
   diag:=fun i=>by rw[<-sE i i];exact b.cartanMatrix_apply_same ⟨(e i).1,hJ (e i).2⟩
   off_mem:=fun i j pG=>by rw[<-sE i j];exact sD.off_mem (e1.symm i) (e1.symm j) (fun h=>pG (e1.symm.injective h))
   symm_zero:=fun i j=>by rw[<-sE i j,<-sE j i];exact sD.symm_zero (e1.symm i) (e1.symm j)
   posDef:=(by rcases sD.posDef with⟨d0,uU,Vm,Vn⟩;refine⟨fun i=>d0 (e1.symm i),fun i=>uU _,fun i j=>by rw[<-sE i j,<-sE j i];exact Vm _ _,fun x hx=>?_⟩;have hne:(fun a=>x (e1 a))≠0:=fun h0=>hx (funext fun i=>by simpa using fi h0 (e1.symm i));have hpos:=Vn (fun a=>x (e1 a)) hne;have ss:(∑ a:Fin J.card,∑ b':Fin J.card,x (e1 a)*((CJ a b':U)*d0 b')*x (e1 b'))=∑ i:Fin T.rank,∑ j:Fin T.rank,x i*((T.cartan i j:U)*d0 (e1.symm j))*x j:=(by rw[<-c8 e1.symm];refine bJ rfl fun i _=>?_;rw[<-c8 e1.symm];refine bJ rfl fun j _=>?_;rw[eu,eu,<-sE i j];rfl);rwa[ss] at hpos)
   conn:=fun S T' qu qU rp=>by
    rcases sD.conn (S.map e1.symm.toEmbedding) (T'.map e1.symm.toEmbedding) (by ext a;simp only[bS,cf,bH,iff_true];rcases aC (qu.symm▸bH (e1 a)) with hS | hT;{ exact inl ⟨e1 a,hS,by simp⟩ };{ exact inr ⟨e1 a,hT,by simp⟩ }) (aE fun a qI Cw=>by
      rcases a6 qI with⟨x,hx,rfl⟩;rcases a6 Cw with⟨y,hy,pF⟩
      exact aD qU hx (e1.symm.injective pF▸hy))
     (fun a qI c Vo=>by
      rcases a6 qI with⟨x,hx,rfl⟩;rcases a6 Vo with⟨y,hy,rfl⟩
      have:=rp x hx y hy;rwa[<-sE x y] at this) with h1|h2
    {left;exact bA h1}
    ·
     right;exact bA h2 }
 have Vp:∃c:U,0< c/\∀v:Fin T.rank->ℤ,P.RootForm (φ v) (φ v)=c*(nR T.cartan pL.d v:U):=by
  let i0:Fin T.rank:=⟨0,T.rank_pos⟩;let c0:U:=P.RootForm (P.root (e i0).1) (P.root (e i0).1)/(pL.d i0:U);have ae1:0< c0:=div_pos (o7 P (P.ne_zero (e i0).1)) (Nat.cast_pos.mpr (pL.d_pos i0))
  have Vq:∀i:Fin T.rank,P.RootForm (P.root (e i).1) (P.root (e i).1)/(pL.d i:U)=c0:=by
   let S:O (Fin T.rank):=univ.filter (fun i=>P.RootForm (P.root (e i).1) (P.root (e i).1)/(pL.d i:U)=c0)
   have Vr:S=univ:=by
    apply iG uQ S ⟨i0,by simp[S,c0]⟩;intro u hu v huv;have qS:P.RootForm (P.root (e u).1) (P.root (e u).1)/(pL.d u:U)=c0:=(a0 hu).2;simp only[S,bG,bH,fc];have h1:(T.cartan u v:U)*(pL.d v:U)=(T.cartan v u:U)*(pL.d u:U):=(by exact_mod_cast pL.d_symm u v);have h2:(T.cartan u v:U)*P.RootForm (P.root (e v).1) (P.root (e v).1)=(T.cartan v u:U)*P.RootForm (P.root (e u).1) (P.root (e u).1):=(by have ha:=p5 P (e u).1 (e v).1;have hb:=p5 P (e v).1 (e u).1;rw[o6 P (P.root (e v).1) (P.root (e u).1)] at hb;rw[<-sE u v,<-sE v u,m2,m2];linarith);have Bt:(T.cartan u v:U)≠0:=Int.cast_ne_zero.mpr huv.2;have Vs:(pL.d u:U)≠0:=az (ev (pL.d_pos u));have Cx:(pL.d v:U)≠0:=az (ev (pL.d_pos v))
    have h3:(T.cartan u v:U)*(P.RootForm (P.root (e v).1) (P.root (e v).1)*(pL.d u:U))=(T.cartan u v:U)*(P.RootForm (P.root (e u).1) (P.root (e u).1)*(pL.d v:U)):=by
     calc (T.cartan u v:U)*(P.RootForm (P.root (e v).1) (P.root (e v).1)*(pL.d u:U))
      =((T.cartan u v:U)*P.RootForm (P.root (e v).1) (P.root (e v).1))*(pL.d u:U):=by ring
      _=((T.cartan v u:U)*P.RootForm (P.root (e u).1) (P.root (e u).1))*(pL.d u:U):=by rw[h2]
      _=P.RootForm (P.root (e u).1) (P.root (e u).1)*((T.cartan v u:U)*(pL.d u:U)):=by ring
      _=P.RootForm (P.root (e u).1) (P.root (e u).1)*((T.cartan u v:U)*(pL.d v:U)):=by rw[<-h1]
      _=(T.cartan u v:U)*(P.RootForm (P.root (e u).1) (P.root (e u).1)*(pL.d v:U)):=by ring
    have h4:=g7 Bt h3;rw[<-qS,div_eq_div_iff Cx Vs];exact h4
   intro i;have Vt:i∈S:=(by rw[Vr];exact bH i);exact (a0 Vt).2
  refine⟨c0/2,by linarith,fun v=>?_⟩;dsimp only[φ,nR];simp only[fx,fy,fV,eL,fv,Int.cast_sum,Int.cast_mul,dp,bz];refine bJ rfl fun i _=>bJ rfl fun j _=>?_;have h1:=p5 P (e i).1 (e j).1;have sI:=Vq j;have Cx:(pL.d j:U)≠0:=az (ev (pL.d_pos j));have Vu:P.RootForm (P.root (e j).1) (P.root (e j).1)=c0*(pL.d j:U):=(div_eq_iff Cx).mp sI;rw[Vu,<-P.algebraMap_pairingIn ℤ,sE i j] at h1;have pn:P.RootForm (P.root (e j).1) (P.root (e i).1)=c0/2*((T.cartan i j:U)*(pL.d j:U)):=(by rw[o6 P (P.root (e j).1) (P.root (e i).1)];change 2*P.RootForm (P.root (e i).1) (P.root (e j).1)=(T.cartan i j:U)*(c0*(pL.d j:U)) at h1;linarith);rw[pn];ring
 rcases Vp with⟨qt,uO,t6⟩;have zJ:∀v∈pL.pos,(∃k:Fin T.rank,v=kU k)\/(∃k:Fin T.rank,oI T.cartan k v∈pL.pos/\1<=p6 (oI T.cartan k v)/\p6 (oI T.cartan k v)< p6 v):=(by intro v hv;have h1:1<=p6 v:=pL.ht_pos v hv;have rX:∀i,0<=v i:=pL.nonneg v hv;by_cases hh1:p6 v=1;{left;have xy:∑ i:Fin T.rank,(v i).toNat=1:=(by have Vv:((∑ i:Fin T.rank,(v i).toNat:ℕ):ℤ)=1:=(by rw[du];rw[bJ rfl fun i _=>bh (rX i)];exact hh1);exact_mod_cast Vv);rcases oj xy with⟨k,hk1,hk0⟩;exact⟨k,funext fun i=>by dsimp only[kU];split_ifs with r1;{ subst r1;have:=bh (rX i);omega };{ have:=hk0 i r1;have:=bh (rX i);omega }⟩};{right;have Cv:v≠0:=fun h0=>(by rw[h0] at h1;simp[p6] at h1);have xN:0< nR T.cartan pL.d v:=(by have qj:=o7 P (fun(h0:φ v=0)=>Cv (tX (by rw[h0];simp[φ])));rw[t6 v] at qj;exact_mod_cast (show (0:U)< (nR T.cartan pL.d v:U) by nlinarith));have xv:∃k:Fin T.rank,0< ∑ j:Fin T.rank,v j*T.cartan j k:=(by by_contra hall;push Not at hall;have I5:nR T.cartan pL.d v<=0:=(by dsimp only[nR];rw[dF];refine dT fun k _=>?_;have uy:∑ i:Fin T.rank,v i*(T.cartan i k*(pL.d k:ℤ))*v k=(∑ i:Fin T.rank,v i*T.cartan i k)*((pL.d k:ℤ)*v k):=(by rw[eg];refine bJ rfl fun i _=>by ring);rw[uy];exact g9 (hall k) (mul_nonneg (fR _) (rX k)));omega);rcases xv with⟨k,zE⟩;have Vw:v≠kU k:=fun pF=>hh1 (by rw[pF,p7]);have wN:=pL.refl_closed v hv k Vw;have ae2:p6 (oI T.cartan k v)=p6 v-∑ j:Fin T.rank,v j*T.cartan j k:=(by dsimp only[p6,oI];have Ar:∀i:Fin T.rank,(if i=k then v k-∑ j:Fin T.rank,v j*T.cartan j k else v i)=v i-if i=k then ∑ j:Fin T.rank,v j*T.cartan j k else 0:=fun i=>(by split_ifs with hi<;>[subst hi;skip]<;>ring);simp only[Ar,br,Finset.sum_ite_eq',bH,↓reduceIte]);exact⟨k,wN,pL.ht_pos _ wN,by omega⟩})
 have rG:pL.pos.image φ=gI P J:=by
  apply dl
  ·
   have Vx:∀(h:ℕ) (v:Fin T.rank->ℤ),v∈pL.pos->p6 v=(h:ℤ)→ φ v∈gI P J:=by
    intro h;induction h using cO with | ind h ih=>
    intro v hv pb;rcases zJ v hv with⟨k,rfl⟩ |⟨k,wN,zb,Un⟩;{rw[uT];exact a7 ⟨(e k).1,oY P (e k).2,rfl⟩}
    ·
     have Vy:=ih (p6 (oI T.cartan k v)).toNat (by omega) _ wN (bh (by omega)).symm;rcases a6 Vy with⟨β,t5,J1⟩
     have zF:β≠(e k).1:=fun h=>by
      subst h;have Vz:oI T.cartan k v=kU k:=tX (J1.symm.trans (uT k).symm);have Fx:φ v=-P.root (e k).1:=(by have h2':=fh (P.reflection (e k).1) (wM k v);rw[P.reflection_same,Vz,uT,P.reflection_apply_self] at h2';exact h2'.symm);have W0:v=fun i=>-(kU k i):=tX (by rw[Fx,<-uT k];simp[φ,dr])
      have:=pL.nonneg v hv k;rw[W0] at this;simp[kU] at this
     exact a7 ⟨P.reflectionPerm (e k).1 β,nj P b hJ t5 (e k).2 zF,by rw[P.root_reflectionPerm,J1,wM k v,P.reflection_same]⟩
   intro x hx;rcases a4 hx with⟨v,hv,rfl⟩;have h1:=pL.ht_pos v hv;exact Vx (p6 v).toNat v hv (bh (by omega)).symm
  ·
   have W1:∀(h:ℕ) (α:ι),α∈gL P J->b.height α=(h:ℤ)→ P.root α∈pL.pos.image φ:=by
    intro h;induction h using cO with | ind h ih=>
    intro α pT pb;have h1:=(mW P b hJ pT).2;by_cases hh1:h=1;{have zD:α∈J:=(lY P b hJ pT).mp (by omega);exact a5 ⟨kU (e.symm ⟨α,zD⟩),pL.simple_mem _,by rw[uT];simp⟩}
    ·
     rcases (mV P).mp (a0 pT).2 with⟨c,pg⟩;have Tv:=o7 P (P.ne_zero α);have xv:∃k:Fin T.rank,0< P.pairingIn ℤ α (e k).1:=(by by_contra hall;push Not at hall;have I5:P.RootForm (P.root α) (P.root α)<=0:=(by have Cj:P.RootForm (P.root α) (P.root α)=P.RootForm (P.root α) (∑ k:Fin T.rank,(c (e k):U)•P.root (e k).1):=(by rw[c8 e (fun j:J=>(c j:U)•P.root j.1),<-pg]);rw[Cj,fx];refine dT fun k _=>?_;rw[fy,fv];have qj:2*P.RootForm (P.root α) (P.root (e k).1)=(P.pairingIn ℤ α (e k).1:U)*P.RootForm (P.root (e k).1) (P.root (e k).1):=(by rw[p5,m2]);have Ck:=o7 P (P.ne_zero (e k).1);have zE:(P.pairingIn ℤ α (e k).1:U)<=0:=(by exact_mod_cast hall k);have h2:P.RootForm (P.root α) (P.root (e k).1)<=0:=(by nlinarith);exact g8 (ch _) h2);linarith);rcases xv with⟨k,zE⟩;have hne:α≠(e k).1:=fun pF=>(by subst pF;have:=b.height_one_of_mem_support (hJ (e k).2);omega);let β:=P.reflectionPerm (e k).1 α;have xw:=nj P b hJ pT (e k).2 hne;have Tw:b.height β=b.height α - P.pairingIn ℤ α (e k).1:=(by have pF:P.root β=P.root α+(-P.pairingIn ℤ α (e k).1)•P.root (e k).1:=(by rw[P.root_reflectionPerm,P.reflection_apply_root,<-P.algebraMap_pairingIn ℤ];simp[sub_eq_add_neg,<-dk U]);rw[b.height_add_zsmul pF,b.height_one_of_mem_support (hJ (e k).2)];ring);have Tx:1<=b.height β:=(mW P b hJ xw).2;rcases a4 (ih (b.height β).toNat (by omega) β xw (bh (by omega)).symm) with⟨w,hw,J2⟩
     have W2:w≠kU k:=fun pF=>by
      have W3:P.root β=P.root (e k).1:=J2.symm.trans (pF▸uT k)
      have W4:P.root α=-P.root (e k).1:=by
       have:=fh (P.reflection (e k).1) W3
       rw[<-P.root_reflectionPerm,show P.reflectionPerm (e k).1 β=α by simp[β],P.reflection_apply_self] at this;exact this
      have W5:b.height (P.reflectionPerm (e k).1 (e k).1)=-b.height (e k).1:=b.height_reflectionPerm_self (e k).1;rw[show P.reflectionPerm (e k).1 (e k).1=α from P.root.injective (by simp[W4]),b.height_one_of_mem_support (hJ (e k).2)] at W5;omega
     refine a5 ⟨oI T.cartan k w,pL.refl_closed w hw k W2,?_⟩;rw[wM,J2,<-P.root_reflectionPerm];simp[β]
   intro x hx;rcases a6 hx with⟨α,pT,rfl⟩;have h1:=(mW P b hJ pT).2;exact W1 (b.height α).toNat α pT (bh (by omega)).symm
 have uR:∀(α:ι) (v:Fin T.rank->ℤ),v∈pL.pos->φ v=P.root α->b.height α=p6 v:=(by intro α v hv W6;have rX:=pL.nonneg v hv;have pg:P.root α=∑ j:J,((v (e.symm j)).toNat:U)•P.root j.1:=(by rw[<-W6,<-c8 e];dsimp only[φ];refine bJ rfl fun i _=>?_;simp only[d9];rw[show ((v i).toNat:U)=(v i:U) by exact_mod_cast bh (rX i)]);rw[(lX P b hJ pg).1,<-c8 e];dsimp only[p6];refine bJ rfl fun i _=>?_;simp only[d9,bh (rX i)]);have wO:∀u∈pL.pos,∀v∈pL.pos,(φ v - φ u∈gM P J)↔(∀i:Fin T.rank,u i<=v i):=(by intro u _ v _;constructor;{intro Ch;rcases (mV P).mp Ch with⟨c,hc⟩;have h1:∑ j:J,((v (e.symm j)-u (e.symm j):ℤ):U)•P.root j.1=∑ j:J,((c j:ℤ):U)•P.root j.1:=(by rw[<-c8 e];simp only[d9,d8,fw,br];simpa[φ] using hc);have pF:=iY P b hJ h1;intro i;have:=fi pF (e i);simp only[d9] at this;omega};{intro pH;refine (mV P).mpr ⟨fun j=>(v (e.symm j)-u (e.symm j)).toNat,?_⟩;rw[<-c8 e];dsimp only[φ];rw[<-br];refine bJ rfl fun i _=>?_;simp only[d9,<-fw];rw[show ((v i-u i).toNat:U)=(v i:U)-(u i:U) by exact_mod_cast bh (by have:=pH i;omega)]});have tY:(oW T.rank).image φ=J.map P.root:=(by ext x;simp only[oW,bM,bH,fc,cf];constructor;{rintro⟨_,⟨k,rfl⟩,rfl⟩;exact⟨(e k).1,(e k).2,(uT k).symm⟩};{rintro⟨a,ha,rfl⟩;exact⟨kU (e.symm ⟨a,ha⟩),⟨e.symm ⟨a,ha⟩,rfl⟩,by rw[uT];simp⟩});have vU:∀k:ℤ,(mS pL.pos k).image φ=gP P b J k:=(by intro k;ext x;simp only[mS,layer,bM,bG,cf];constructor;{rintro⟨v,⟨hv,pb⟩,rfl⟩;have pM:φ v∈gI P J:=rG▸bc φ hv;rcases a6 pM with⟨α,pT,sC⟩;exact⟨α,⟨pT,by rw[uR α v hv sC.symm,pb]⟩,sC⟩};{rintro⟨α,⟨pT,pb⟩,rfl⟩;have pM:P.root α∈pL.pos.image φ:=rG.symm▸a7 ⟨α,pT,rfl⟩;rcases a4 pM with⟨v,hv,wP⟩;exact⟨v,⟨hv,by rw[<-uR α v hv wP,pb]⟩,wP⟩});have t7:∀(S:O (Fin T.rank->ℤ)) (s:U),gJ P (S.image φ) s=if h:∃q:ℤ,s=qt*(q:U) then nX T.cartan pL.d S h.choose else 0:=(by intro S s;dsimp only[gJ,lengthCount,nX];rw[el,bg _ tX];split_ifs with hex;{congr 1;ext v;simp only[bG,t6 v];have hq:=hex.choose_spec;exact⟨fun⟨hv,h1⟩=>⟨hv,by have:(nR T.cartan pL.d v:U)=(hex.choose:U):=g7 (ne_of_gt uO) (h1.trans hq);exact_mod_cast this⟩,fun⟨hv,h2⟩=>⟨hv,by rw[h2,<-hq]⟩⟩};{rw[bm,d5];intro v _ qj;rw[t6 v] at qj;exact hex ⟨nR T.cartan pL.d v,qj.symm⟩});have uS:∀(S:O (Fin T.rank->ℤ)) (q:ℤ),gJ P (S.image φ) (qt*(q:U))=nX T.cartan pL.d S q:=fun S q=>(by rw[t7];have hex:∃q':ℤ,qt*(q:U)=qt*(q':U):=⟨q,rfl⟩;rw[gC hex];congr 1;exact_mod_cast (g7 (ne_of_gt uO) hex.choose_spec).symm);rcases iS P b hJ T e pL φ qt uO (fun _=>rfl) t6 tX rG uR wO tY vU t7 uS with⟨W7,W8,W9⟩;exact⟨iT P b hJ T e φ qt uO uQ t6 wM zJ rG,W7,W8,W9⟩
end ConnectedParabolic
end B
namespace F
open K B C OMA.S_mo_331431
open scoped Classical
section IntrinsicDef
universe u
variable {V:Type u} [AddCommGroup V] [Module U V]
def lm (Δ:O V):AddSubmonoid V:=AddSubmonoid.closure (Δ:Set V)
noncomputable def ly (pos S:O V):O V:=by
 classical
 exact pos.filter (fun x=>x∈lm S)
def lh (pos Δ A:O V):Prop:=A⊆pos/\IsAntichain (fun x y=>y-x∈lm Δ) (A:Set V)
def ld (pos Δ:O V) (u v:V):Prop:=u∈Δ/\v∈Δ/\u≠v/\u+v∈pos
noncomputable def li (pos Δ:O V) (u:V):O V:=by
 classical
 exact Δ.filter (fun v=>ReflTransGen (ld pos Δ) u v)
noncomputable def ln (Δ:O V) (x:V):ℤ:=by
 classical
 exact if h:∃c:Δ->ℕ,x=∑ u:Δ,(c u:U)•u.1 then ∑ u:Δ,(h.choose u:ℤ) else 0
noncomputable def ls (pos Δ:O V) (k:ℤ):O V:=by
 classical
 exact pos.filter (fun x=>ln Δ x=k)
noncomputable def lq (pos Δ:O V):ℤ:=by
 classical
 exact if h:pos.Nonempty then (pos.image (ln Δ)).max' (h.image _) else 0
noncomputable def lu (pos Δ:O V) (x:V):O V:=by
 classical
 exact pos.filter (fun y=>gf pos Δ x y)
noncomputable def lx (pos Δ A:O V):O V->ℕ:=by
 classical
 exact fun C=>(A.filter (fun x=>lu pos Δ x=C)).card
noncomputable def hQ {α:Type u} (X Y:O α) (h:X.card=Y.card): {x // x∈X} ≃ {y // y∈Y}:=Classical.choice (Fintype.card_eq.mp (by simpa only [fU] using h))
noncomputable def intrinsicDual (pos Δ A:O V):O V:=by
 classical
 exact if hΔ:Δ=∅ then ∅
  else if hred:∀u∈Δ,(li pos Δ u).card< Δ.card then
   Δ.attach.biUnion fun u=> have:(li pos Δ u.1).card< Δ.card:=hred u.1 u.2
    intrinsicDual (ly pos (li pos Δ u.1)) (li pos Δ u.1) (A∩ly pos (li pos Δ u.1))
  else if hadm:¬lh pos Δ A then ∅
  else if hB1:∃u∈Δ,u∈A then
   have hu:hB1.choose∈Δ:=hB1.choose_spec.1;have:(Δ.erase hB1.choose).card< Δ.card:=dR hu;intrinsicDual (ly pos (Δ.erase hB1.choose)) (Δ.erase hB1.choose) (A.erase hB1.choose)
  else if hB2:∃u∈Δ,A⊆ly pos (Δ.erase u) then
   have hu:hB2.choose∈Δ:=hB2.choose_spec.1;have:(Δ.erase hB2.choose).card< Δ.card:=dR hu;insert hB2.choose (intrinsicDual (ly pos (Δ.erase hB2.choose)) (Δ.erase hB2.choose) A)
  else if hL:∃k:ℤ,2<=k/\k<=lq pos Δ/\A=ls pos Δ k then
   ls pos Δ (lq pos Δ+2-hL.choose)
  else
   let F:=pos.powerset.filter fun X=>lh pos Δ X/\(∀u∈Δ,u∉X)/\(∀u∈Δ,¬X⊆ly pos (Δ.erase u))/\(∀k:ℤ,2<=k->k<=lq pos Δ->X≠ls pos Δ k);let Wa:=lx pos Δ Δ;let s:=lx pos Δ A;let s':O V->ℕ:=fun C=>Wa C-s C;let Bs:=F.filter fun X=>lx pos Δ X=s;let Cy:=F.filter fun X=>lx pos Δ X=s'
   if hself:s=s' then A
   else if hcard:Bs.card=Cy.card then
    if hA:A∈Bs then
     if WellOrderingRel s s' then
      (hQ Bs Cy hcard ⟨A,hA⟩).1
     else
      ((hQ Cy Bs hcard.symm).symm ⟨A,hA⟩).1
    else A
   else A
termination_by Δ.card
end IntrinsicDef
section ParabolicProof
variable {ι M N:Type*} [Fintype ι] [AddCommGroup M] [Module U M] [AddCommGroup N] [Module U N]
variable (P:RootPairing ι U M N) [P.IsRootSystem] [P.IsReduced] [P.IsCrystallographic]
variable (b:P.Base)
noncomputable abbrev ia (J:O ι) (A:O M):O M:=intrinsicDual (gI P J) (J.map P.root) A
def mH (J:O ι):Prop:=
 (∀A,gK P J A ->
  gK P J (ia P J A)/\ia P J (ia P J A)=A /\
  A.card+(ia P J A).card=J.card /\
  (∀s:U,gJ P A s+gJ P (ia P J A) s=gJ P (J.map P.root) s) /\
  (∀a∈J,(P.root a∈A ->
    ia P J A⊆gI P (J.erase a)/\ia P J A=ia P (J.erase a) (A.erase (P.root a))) /\
   (A⊆gI P (J.erase a)->ia P J A=insert (P.root a) (ia P (J.erase a) A)))) /\
 (∀I K,I∪K=J->gN P I K ->
  ∀A,gK P J A ->
   ia P J A=ia P I (A∩gI P I)∪ia P K (A∩gI P K)) /\
 (gO P J ->
  ∀θ∈gL P J,(∀i∈gL P J,b.height i<=b.height θ) ->
  ∀k:ℤ,1<=k->k<=b.height θ+1 ->
   ia P J (gP P b J k)=gP P b J (b.height θ+2-k))
lemma ka (J:O ι) (a:ι): (J.map P.root).erase (P.root a)=(J.erase a).map P.root:=by
 classical
 ext x;simp only[cZ,cf];constructor;{rintro⟨hne,i,hi,rfl⟩;exact⟨i,⟨fun h=>hne (h▸rfl),hi⟩,rfl⟩};{rintro⟨i,⟨hne,hi⟩,rfl⟩;exact⟨fun h=>hne (P.root.injective h),i,hi,rfl⟩}
lemma lz {I J:O ι} (pk:I⊆J): ly (gI P J) (I.map P.root)=gI P I:=by
 classical
 exact (nQ P pk).symm
lemma nC {I K:O ι} (h:gN P I K): gN P K I:=⟨h.1.symm,fun k hk i hi=>P.pairing_eq_zero_iff.mp (h.2 i hi k hk)⟩
lemma oZ {J:O ι} (hJ:J⊆b.support) {a:ι} (ha:a∈J): P.root a∉gI P (J.erase a):=by
 classical
 intro hm;rcases a6 hm with⟨α,pT,sC⟩;rcases (mV P).mp (a0 pT).2 with⟨c,hc⟩;let d1:J->ℤ:=fun j=>if j.1=a then 1 else 0;let d2:J->ℤ:=fun j=>if h:j.1∈J.erase a then (c ⟨j.1,h⟩:ℤ) else 0;have h1:∑ j:J,(d1 j:U)•P.root j.1=P.root a:=(by rw[bo ⟨a,ha⟩];{simp[d1]};{intro j _ hj;have:j.1≠a:=fun h=>hj (bp h);simp[d1,this]};{intro h;exact ft (bH _) h});have h2:∑ j:J,(d2 j:U)•P.root j.1=P.root a:=(by rw[<-sC,hc];exact (bJ rfl fun j _=>by dsimp only[d2];split_ifs<;>simp).trans (ok (bQ a J) (fun x:J.erase a=>(c x:U)•P.root x.1)));have pF:=fi (iY P b hJ (h1.trans h2.symm)) ⟨a,ha⟩;simp[d1,d2] at pF
lemma nP {J:O ι} (hJ:J⊆b.support) {a c:ι} {x:M} (hx1:x∈gI P (J.erase a)) (hx2:x∈gI P (J.erase c)): x∈gI P ((J.erase a).erase c):=by
 classical
 rcases a6 hx1 with⟨α,Cz,rfl⟩;rcases a6 hx2 with⟨β,D0,xu⟩;have Wb:β=α:=P.root.injective xu;subst β;rcases (mV P).mp (a0 Cz).2 with⟨c1,r5⟩;rcases (mV P).mp (a0 D0).2 with⟨c2,qa⟩;let d1:J->ℤ:=fun j=>if h:j.1∈J.erase a then (c1 ⟨j.1,h⟩:ℤ) else 0;let d2:J->ℤ:=fun j=>if h:j.1∈J.erase c then (c2 ⟨j.1,h⟩:ℤ) else 0;have hs1:∑ j:J,(d1 j:U)•P.root j.1=P.root α:=(by rw[r5];exact (bJ rfl fun j _=>by dsimp only[d1];split_ifs<;>simp).trans (ok (bQ a J) (fun x:J.erase a=>(c1 x:U)•P.root x.1)));have hs2:∑ j:J,(d2 j:U)•P.root j.1=P.root α:=(by rw[qa];exact (bJ rfl fun j _=>by dsimp only[d2];split_ifs<;>simp).trans (ok (bQ c J) (fun x:J.erase c=>(c2 x:U)•P.root x.1)));have pF:=iY P b hJ (hs1.trans hs2.symm);refine a7 ⟨α,a3 ⟨bH _,(mV P).mpr ⟨fun j=>c1 ⟨j.1,bQ c (J.erase a) j.2⟩,?_⟩⟩,rfl⟩;rw[r5];have tU:(∑ j:J.erase a,(c1 j:U)•P.root j.1)=∑ j:J.erase a,if h:j.1∈(J.erase a).erase c then (c1 ⟨j.1,bQ c (J.erase a) h⟩:U)•P.root j.1 else 0:=(by refine bJ rfl fun j _=>?_;split_ifs with hj2;{rfl};{have Wc:j.1=c:=(by by_contra hne;exact hj2 (aB ⟨hne,j.2⟩));have zM:j.1∈J:=bQ a J j.2;have sI:=fi pF ⟨j.1,zM⟩;dsimp only[d1,d2] at sI;rw[gC j.2] at sI;have Wd:j.1∉J.erase c:=Wc▸eM c J;rw[gD Wd] at sI;have xz:c1 j=0:=(by exact_mod_cast sI);simp[xz]});rw[tU];exact ok (bQ c (J.erase a)) (fun j:(J.erase a).erase c=>(c1 ⟨j.1,bQ c (J.erase a) j.2⟩:U)•P.root j.1)
lemma iQ {I J:O ι} (hJ:J⊆b.support) (pk:I⊆J) {x y:M} (hx:x∈gI P I) (hy:y∈gI P I): y-x∈gM P J↔y-x∈gM P I:=by
 classical
 constructor;{intro pM;rcases a6 hx with⟨α,pT,rfl⟩;rcases a6 hy with⟨β,t5,rfl⟩;rcases (mV P).mp (a0 pT).2 with⟨cx,rs⟩;rcases (mV P).mp (a0 t5).2 with⟨cy,vn⟩;rcases (mV P).mp pM with⟨cJ,wQ⟩;let d1:J->ℤ:=fun j=>if h:j.1∈I then (cy ⟨j.1,h⟩:ℤ)-(cx ⟨j.1,h⟩:ℤ) else 0;let d2:J->ℤ:=fun j=>(cJ j:ℤ);have hs1:∑ j:J,(d1 j:U)•P.root j.1=P.root β - P.root α:=(by rw[rs,vn,<-br];exact (bJ rfl fun j _=>by dsimp only[d1];split_ifs<;>simp[fw]).trans (ok pk (fun x:I=>(cy x:U)•P.root x.1-(cx x:U)•P.root x.1)));have pF:=iY P b hJ (hs1.trans wQ);refine (mV P).mpr ⟨fun i=>cJ ⟨i.1,pk i.2⟩,?_⟩;rw[wQ];have tU:(∑ j:J,(cJ j:U)•P.root j.1)=∑ j:J,if h:j.1∈I then (cJ ⟨j.1,pk h⟩:U)•P.root j.1 else 0:=(by refine bJ rfl fun j _=>?_;split_ifs with hjI;{rfl};{have hj:=fi pF j;dsimp only[d1,d2] at hj;simp only[hjI,↓reduceDIte] at hj;have xz:cJ j=0:=(by omega);simp[xz]});rw[tU];exact ok pk (fun i:I=>(cJ ⟨i.1,pk i.2⟩:U)•P.root i.1)};{exact fun h=>nO P pk h}
lemma gk {I J:O ι} (hJ:J⊆b.support) (pk:I⊆J) {A:O M} (pK:A⊆gI P I): gK P I A↔gK P J A:=by
 have We:A⊆gI P J:=pK.trans (fun x hx=>by
  rw[nQ P pk] at hx;exact (a0 hx).1)
 constructor;{rintro⟨_,pS⟩;refine⟨We,fun x hx y hy hne pH=>pS hx hy hne ((iQ P b hJ pk (pK hx) (pK hy)).mp pH)⟩};{rintro⟨_,pS⟩;refine⟨pK,fun x hx y hy hne pH=>pS hx hy hne ((iQ P b hJ pk (pK hx) (pK hy)).mpr pH)⟩}
lemma kb {J:O ι} (hJ:J⊆b.support) {A:O M} (hA:gK P J A) {a:ι} (ha:a∈J) (pM:P.root a∈A): A.erase (P.root a)⊆gI P (J.erase a)/\gK P (J.erase a) (A.erase (P.root a)):=by
 classical
 have pK:A.erase (P.root a)⊆gI P (J.erase a):=(by intro x hx;have hne:x≠P.root a:=(aA hx).1;have qM:x∈A:=bW hx;rcases a6 (hA.1 qM) with⟨α,pT,rfl⟩;rcases (mV P).mp (a0 pT).2 with⟨c,hc⟩;have Co:c ⟨a,ha⟩=0:=(by by_contra hpos;have Wf:1<=c ⟨a,ha⟩:=Nat.pos_of_ne_zero hpos;have pH:P.root α - P.root a∈gM P J:=(by refine (mV P).mpr ⟨fun j=>if j.1=a then c j-1 else c j,?_⟩;rw[hc];have Wg:P.root a=∑ j:J,(if j.1=a then (1:U) else 0)•P.root j.1:=(by symm;rw[bo ⟨a,ha⟩];{simp};{intro j _ hj;have:j.1≠a:=fun h=>hj (bp h);simp[this]};{intro h;exact ft (bH _) h});rw[Wg,<-br];refine bJ rfl fun j _=>?_;by_cases vS:j.1=a;{have yk:j=⟨a,ha⟩:=bp vS;subst yk;simp only[↓reduceIte,<-fw,Nat.cast_sub Wf,cu]};{simp[vS]});exact hA.2 pM qM hne.symm pH);refine a7 ⟨α,a3 ⟨bH _,(mV P).mpr ⟨fun j=>c ⟨j.1,bQ a J j.2⟩,?_⟩⟩,rfl⟩;rw[hc];have tU:(∑ j:J,(c j:U)•P.root j.1)=∑ j:J,if h:j.1∈J.erase a then (c ⟨j.1,bQ a J h⟩:U)•P.root j.1 else 0:=(by refine bJ rfl fun j _=>?_;split_ifs with Wh;{rfl};{have vS:j.1=a:=(by by_contra qk;exact Wh (aB ⟨qk,j.2⟩));have xE:j=⟨a,ha⟩:=bp vS;rw[xE,Co];simp});rw[tU];exact ok (bQ a J) (fun j:J.erase a=>(c ⟨j.1,bQ a J j.2⟩:U)•P.root j.1));have Wi:gK P J (A.erase (P.root a)):= ⟨(bQ _ _).trans hA.1,hA.2.subset (bQ _ _)⟩;exact⟨pK,(gk P b hJ (bQ a J) pK).mpr Wi⟩
lemma m0 {J:O ι} (hJ:J⊆b.support) {a:ι} (ha:a∈J) {B:O M} (hB:gK P (J.erase a) B): gK P J (insert (P.root a) B)/\P.root a∉B:=by
 classical
 have hnot:P.root a∉B:=fun h=>oZ P b hJ ha (hB.1 h);have zG:gK P J B:=(gk P b hJ (bQ a J) hB.1).mp hB;have F8:P.root a∈gI P J:=a7 ⟨a,oY P ha,rfl⟩;refine⟨⟨d4 F8 zG.1,fun x hx y hy hne pH=>?_⟩,hnot⟩;rcases aO hx with rfl | vk<;>rcases aO hy with rfl | vl;{exact hne rfl}
 {rcases a6 (hB.1 vl) with⟨β,t5,rfl⟩;rcases (mV P).mp (a0 t5).2 with⟨cy,vn⟩;rcases (mV P).mp pH with⟨cJ,wQ⟩;let d1:J->ℤ:=fun j=>(if h:j.1∈J.erase a then (cy ⟨j.1,h⟩:ℤ) else 0)-(if j.1=a then 1 else 0);have hs1:∑ j:J,(d1 j:U)•P.root j.1=P.root β - P.root a:=(by simp only[d1,d8,fw,br];congr 1;{rw[vn];exact (bJ rfl fun j _=>by split_ifs<;>simp).trans (ok (bQ a J) (fun x:J.erase a=>(cy x:U)•P.root x.1))};{rw[bo ⟨a,ha⟩];{simp};{intro j _ hj;have:j.1≠a:=fun h=>hj (bp h);simp[this]};{intro h;exact ft (bH _) h}});have pF:=fi (iY P b hJ (hs1.trans wQ)) ⟨a,ha⟩;dsimp only[d1] at pF;simp only[eM,↓reduceDIte,↓reduceIte] at pF;omega};{rcases a6 (hB.1 vk) with⟨α,pT,rfl⟩;rcases (mV P).mp (a0 pT).2 with⟨cx,rs⟩;rcases (mV P).mp pH with⟨cJ,wQ⟩;let d1:J->ℤ:=fun j=>(if j.1=a then 1 else 0)-(if h:j.1∈J.erase a then (cx ⟨j.1,h⟩:ℤ) else 0);have hs1:∑ j:J,(d1 j:U)•P.root j.1=P.root a-P.root α:=(by simp only[d1,d8,fw,br];congr 1;{rw[bo ⟨a,ha⟩];{simp};{intro j _ hj;have:j.1≠a:=fun h=>hj (bp h);simp[this]};{intro h;exact ft (bH _) h}};{rw[rs];exact (bJ rfl fun j _=>by split_ifs<;>simp).trans (ok (bQ a J) (fun x:J.erase a=>(cx x:U)•P.root x.1))});have pF:=iY P b hJ (hs1.trans wQ);have rp:P.root α=0:=(by rw[rs];refine d7 fun j _=>?_;have hj:=fi pF ⟨j.1,bQ a J j.2⟩;have qk:j.1≠a:=(aA j.2).1;dsimp only[d1] at hj;simp only[qk,↓reduceIte,j.2,↓reduceDIte,Subtype.eta] at hj;have:cx j=0:=(by omega);simp[this]);exact P.ne_zero α rp};{exact zG.2 vk vl hne pH}
lemma mL {A:O M} {x:M} (hx:x∉A) (s:U): gJ P (insert x A) s=gJ P A s+if P.RootForm x x=s then 1 else 0:=by
 classical
 dsimp only[gJ,lengthCount];rw[Finset.filter_insert];split_ifs with h;{rw[c4 (fun hm=>hx (a0 hm).1)]};{ring}
lemma mK {A:O M} {x:M} (hx:x∈A) (s:U): gJ P A s=gJ P (A.erase x) s+if P.RootForm x x=s then 1 else 0:=by
 classical
 have:=mL P (A:=A.erase x) (eM x A) s
 rwa[cF hx] at this
lemma mM {A B:O M} (qU:Disjoint A B) (s:U): gJ P (A∪B) s=gJ P A s+gJ P B s:=by
 classical
 dsimp only[gJ,lengthCount];rw[Finset.filter_union,be (qU.mono (bU _ _) (bU _ _))]
lemma hg {J:O ι} {A B:O M} (hA:A⊆gI P J) (hB:B⊆gI P J) (pg:∀s:U,gJ P A s+gJ P B s=gJ P (J.map P.root) s): A.card+B.card=J.card:=by
 classical
 let S:O U:=(gI P J).image (fun x=>P.RootForm x x);have D1:∀X:O M,X⊆gI P J->(∑ s∈S,gJ P X s)=X.card:=(by intro X hX;dsimp only[gJ,lengthCount];rw[<-cw];{congr 1;ext x;simp only[cX,bG,S,bM];exact⟨fun⟨_,_,hx,_⟩=>hx,fun hx=>⟨P.RootForm x x,⟨x,hX hx,rfl⟩,hx,rfl⟩⟩};{intro rE _ rF _ hne;change Disjoint _ _;rw[bd];intro x h1 h2;exact hne ((a0 h1).2.symm.trans (a0 h2).2)});have Wj:J.map P.root⊆gI P J:=fun x hx=>(by rcases a6 hx with⟨a,ha,rfl⟩;exact a7 ⟨a,oY P ha,rfl⟩);rw[<-D1 A hA,<-D1 B hB,<-bi,bJ rfl fun s _=>pg s,D1 (J.map P.root) Wj,et]
lemma lp {J:O ι} (hJ:J⊆b.support) {α:ι} (pT:α∈gL P J): ln (J.map P.root) (P.root α)=b.height α:=by
 classical
 rcases (mV P).mp (a0 pT).2 with⟨c,hc⟩;let Δ:O M:=J.map P.root
 let e:J ≃ Δ:= {
   toFun:=fun j=>⟨P.root j.1,a7 ⟨j.1,j.2,rfl⟩⟩
   invFun:=fun u=>⟨(a6 u.2).choose,(a6 u.2).choose_spec.1⟩
   left_inv:=fun j=>bp (P.root.injective ((a6 (a7 ⟨j.1,j.2,rfl⟩)).choose_spec.2))
   right_inv:=fun u=>bp ((a6 u.2).choose_spec.2) }
 have hex:∃c':Δ->ℕ,P.root α=∑ u:Δ,(c' u:U)•u.1:=(by refine⟨fun u=>c (e.symm u),?_⟩;rw[hc,<-c8 e];exact bJ rfl fun j _=>by dsimp only;rw[d9];rfl);change (if h:∃c':Δ->ℕ,P.root α=∑ u:Δ,(c' u:U)•u.1 then ∑ u:Δ,(h.choose u:ℤ) else 0)=b.height α;rw[gC hex];have Wk:P.root α=∑ j:J,(hex.choose (e j):U)•P.root j.1:=(by have wz:P.root α=∑ u:Δ,(hex.choose u:U)•u.1:=hex.choose_spec;exact wz.trans (c8 e (fun u:Δ=>(hex.choose u:U)•u.1)).symm);have pb:=(lX P b hJ Wk).1;rw[pb,<-c8 e]
lemma lt {J:O ι} (hJ:J⊆b.support) (k:ℤ): ls (gI P J) (J.map P.root) k=gP P b J k:=by
 classical
 ext x;simp only[ls,layer,positiveRoots,bG,cf];constructor;{rintro⟨⟨α,pT,rfl⟩,pb⟩;exact⟨α,⟨pT,by rw[<-lp P b hJ pT,pb]⟩,rfl⟩};{rintro⟨α,⟨pT,pb⟩,rfl⟩;exact⟨⟨α,pT,rfl⟩,by rw[lp P b hJ pT,pb]⟩}
lemma lr {J:O ι} (hJ:J⊆b.support) {θ:ι} (vV:θ∈gL P J) (hmax:∀i∈gL P J,b.height i<=b.height θ): lq (gI P J) (J.map P.root)=b.height θ:=by
 classical
 have hne:(gI P J).Nonempty:=⟨P.root θ,a7 ⟨θ,vV,rfl⟩⟩;dsimp only[lq];rw[gC hne];apply fk;{rw[Finset.max'_le_iff];intro y hy;rcases a4 hy with⟨x,hx,rfl⟩;rcases a6 hx with⟨α,pT,rfl⟩;rw[lp P b hJ pT];exact hmax α pT};{apply Finset.le_max';exact a5 ⟨P.root θ,a7 ⟨θ,vV,rfl⟩,lp P b hJ vV⟩}
lemma lf {J:O ι} (hJ:J⊆b.support) {a c:ι} (ha:a∈J) (hc:c∈J): ld (gI P J) (J.map P.root) (P.root a) (P.root c)↔a≠c/\P.pairing a c≠0:=by dsimp only[ld];constructor;{rintro⟨_,_,hne,Wl⟩;have qk:a≠c:=fun h=>hne (h▸rfl);exact⟨qk,(oX P b hJ ha hc qk).mp Wl⟩};{rintro⟨hne,hp⟩;exact⟨a7 ⟨a,ha,rfl⟩,a7 ⟨c,hc,rfl⟩,fun h=>hne (P.root.injective h),(oX P b hJ ha hc hne).mpr hp⟩}
lemma lj (J:O ι) (a:ι): li (gI P J) (J.map P.root) (P.root a)=(J.filter (fun c=>ReflTransGen (ld (gI P J) (J.map P.root)) (P.root a) (P.root c))).map P.root:=by
 classical
 ext x;simp only[li,bG,cf];exact⟨fun⟨⟨c,hc,rs⟩,sh⟩=>⟨c,⟨hc,rs▸sh⟩,rs⟩,fun⟨c,⟨hc,sh⟩,rs⟩=>⟨⟨c,hc,rs⟩,rs▸sh⟩⟩
lemma ll {J:O ι} (hJ:J⊆b.support) {a:ι} (ha:a∈J): (J.filter (fun c=>ReflTransGen (ld (gI P J) (J.map P.root)) (P.root a) (P.root c))) ∪ (J\J.filter (fun c=>ReflTransGen (ld (gI P J) (J.map P.root)) (P.root a) (P.root c)))=J/\gN P (J.filter (fun c=>ReflTransGen (ld (gI P J) (J.map P.root)) (P.root a) (P.root c))) (J\J.filter (fun c=>ReflTransGen (ld (gI P J) (J.map P.root)) (P.root a) (P.root c)))/\a∈J.filter (fun c=>ReflTransGen (ld (gI P J) (J.map P.root)) (P.root a) (P.root c)):=by
 classical
 set C:=J.filter (fun c=>ReflTransGen (ld (gI P J) (J.map P.root)) (P.root a) (P.root c));have sD:C⊆J:=bU _ _;refine⟨eR sD,⟨dw,fun i hi k hk=>?_⟩,a3 ⟨ha,.refl⟩⟩;by_contra qm;have r1:i≠k:=fun h=>aD dw hi (h▸hk);have tT:i∈J:=sD hi;have J3:k∈J:=(aR hk).1;have pm:ld (gI P J) (J.map P.root) (P.root i) (P.root k):= (lf P b hJ tT J3).mpr ⟨r1,qm⟩;have sh:ReflTransGen (ld (gI P J) (J.map P.root)) (P.root a) (P.root k):= (a0 hi).2.tail pm;exact (aR hk).2 (a3 ⟨J3,sh⟩)
lemma lg {J I K:O ι} (hJ:J⊆b.support) (pZ:I∪K=J) (po:gN P I K) {x y:M} (hx:x∈I.map P.root) (sh:ReflTransGen (ld (gI P J) (J.map P.root)) x y): y∈I.map P.root/\ReflTransGen (ld (gI P I) (I.map P.root)) x y:=by
 have pk:I⊆J:=pZ▸cR
 induction sh with
 | refl=>exact⟨hx,.refl⟩
 | tail _ pN ih=>
  rcases ih with⟨sq,D2⟩;rcases a6 sq with⟨i,sZ,rfl⟩;rcases a6 pN.2.1 with⟨j,zM,rfl⟩;have hjI:j∈I:=(by rcases aC (pZ.symm▸zM) with hI | hK;{exact hI};{exfalso;have hp:=((lf P b hJ (pk sZ) zM).mp pN).2;exact hp (po.2 i sZ j hK)});have Wm:P.root i+P.root j∈gI P I:=(by rw[nQ P pk];refine a3 ⟨pN.2.2.2,add_mem (dP (ag (a7 ⟨i,sZ,rfl⟩))) (dP (ag (a7 ⟨j,hjI,rfl⟩)))⟩);have Wn:ld (gI P I) (I.map P.root) (P.root i) (P.root j):= ⟨a7 ⟨i,sZ,rfl⟩,a7 ⟨j,hjI,rfl⟩,pN.2.2.1,Wm⟩;exact⟨a7 ⟨j,hjI,rfl⟩,D2.tail Wn⟩
lemma lk {J I K:O ι} (hJ:J⊆b.support) (pZ:I∪K=J) (po:gN P I K) {u:M} (hu:u∈I.map P.root): li (gI P J) (J.map P.root) u=li (gI P I) (I.map P.root) u:=by
 classical
 have pk:I⊆J:=pZ▸cR;ext v;simp only[li,bG];constructor;{rintro⟨_,sh⟩;exact lg P b hJ pZ po hu sh}
 ·
  rintro⟨J4,D2⟩;refine⟨aa pk J4,?_⟩;clear J4
  induction D2 with
  | refl=>exact .refl
  | tail _ hxy ih=>
   exact ih.tail ⟨aa pk hxy.1,aa pk hxy.2.1,hxy.2.2.1,by have h4:=hxy.2.2.2;rw[nQ P pk] at h4;exact (a0 h4).1⟩
lemma n9 {J:O ι} (hJ:J⊆b.support) (hne:J.Nonempty): ¬gO P J↔∀u∈J.map P.root,(li (gI P J) (J.map P.root) u).card< (J.map P.root).card:=by
 classical
 constructor
 ·
  intro q7 u hu;by_contra hge;have pF:li (gI P J) (J.map P.root) u=J.map P.root:= dy (bU _ _) (eh hge);apply q7;refine⟨hne,fun I K pZ po=>?_⟩;rcases a6 hu with⟨a,ha,rfl⟩;rcases aC (pZ.symm▸ha) with vW | y1
  {right;rw[di];intro k uN;have ts:P.root k∈li (gI P J) (J.map P.root) (P.root a):=(by rw[pF];exact a7 ⟨k,pZ▸cW I uN,rfl⟩);have D3:=(lg P b hJ pZ po (a7 ⟨a,vW,rfl⟩) (a0 ts).2).1;rcases a6 D3 with⟨i,sZ,r1⟩;exact aD po.1 sZ (P.root.injective r1▸uN)};{left;have D4:=nC P po;rw[di];intro i sZ;have Wo:P.root i∈li (gI P J) (J.map P.root) (P.root a):=(by rw[pF];exact a7 ⟨i,pZ▸cD K sZ,rfl⟩);have D3:=(lg P b hJ (dm I K▸pZ) D4 (a7 ⟨a,y1,rfl⟩) (a0 Wo).2).1;rcases a6 D3 with⟨k,uN,hki⟩;exact aD po.1 sZ (P.root.injective hki▸uN)}
 ·
  intro hall hconn;rcases hne with⟨a,ha⟩;have hlt:=hall (P.root a) (a7 ⟨a,ha,rfl⟩);rcases ll P b hJ ha with⟨pZ,po,D5⟩;let C:=J.filter (fun c=>ReflTransGen (ld (gI P J) (J.map P.root)) (P.root a) (P.root c));rcases hconn.2 C (J\C) pZ po with D6 | D7;{exact bf a (D6▸D5)};{have sD:C=J:=dl (bU _ _) (af D7);rw[lj P J a] at hlt;change (C.map P.root).card< (J.map P.root).card at hlt;rw[sD] at hlt;exact g0 _ hlt}
lemma iV {J:O ι} (hJ:J⊆b.support) (hconn:gO P J) {u:M} (hu:u∈J.map P.root): li (gI P J) (J.map P.root) u=J.map P.root:=by
 classical
 rcases a6 hu with⟨a,ha,rfl⟩;rcases ll P b hJ ha with⟨pZ,po,D5⟩;let C:=J.filter (fun c=>ReflTransGen (ld (gI P J) (J.map P.root)) (P.root a) (P.root c));rcases hconn.2 C (J\C) pZ po with D6 | D7;{exact ft (D6▸D5) (bf a)};{have sD:C=J:=dl (bU _ _) (af D7);rw[lj P J a];change C.map P.root=J.map P.root;rw[sD]}
lemma go {I:O ι} (hI:I⊆b.support) (uV:I.Nonempty) (B:O M) (hB:B⊆gI P I): ((I.map P.root).biUnion fun u=> intrinsicDual (ly (gI P I) (li (gI P I) (I.map P.root) u)) (li (gI P I) (I.map P.root) u) (B∩ly (gI P I) (li (gI P I) (I.map P.root) u)))=ia P I B:=by
 classical
 by_cases hconn:gO P I;{have Wp:(I.map P.root).Nonempty:=uV.map (f:=P.root);ext x;simp only[cX];constructor;{rintro⟨u,hu,hx⟩;rw[iV P b hI hconn hu,lz P le_rfl,aT hB] at hx;exact hx};{intro hx;rcases Wp with⟨u,hu⟩;refine⟨u,hu,?_⟩;rw[iV P b hI hconn hu,lz P le_rfl,aT hB];exact hx}};{have hred:=(n9 P b hI uV).mp hconn;have qm:I.map P.root≠∅:=aW (uV.map (f:=P.root));dsimp only[ia];rw[intrinsicDual,gD qm,gC hred];ext x;simp only[cX,ec,fc,ed];exact⟨fun⟨u,hu,hx⟩=>⟨u,hu,hx⟩,fun⟨u,hu,hx⟩=>⟨u,hu,hx⟩⟩}
lemma nf {J I K:O ι} (hJ:J⊆b.support) (pZ:I∪K=J) (po:gN P I K) {A:O M} (hA:A⊆gI P J): ia P J A=ia P I (A∩gI P I)∪ia P K (A∩gI P K):=by
 classical
 have pk:I⊆J:=pZ▸cR;have uM:K⊆J:=pZ▸dQ;by_cases hI0:I=∅;{subst hI0;rw[eK] at pZ;subst pZ;have uU:ia P ∅ (A∩gI P ∅)=∅:=(by dsimp only[ia];rw[intrinsicDual];simp);rw[uU,eK,aT hA]};{by_cases hK0:K=∅;{subst hK0;rw[eH] at pZ;subst pZ;have uU:ia P ∅ (A∩gI P ∅)=∅:=(by dsimp only[ia];rw[intrinsicDual];simp);rw[uU,eH,aT hA]};{have uV:I.Nonempty:=aX hI0;have D8:K.Nonempty:=aX hK0;have wR:J.Nonempty:=uV.mono pk;have q7:¬gO P J:=fun hc=>(hc.2 I K pZ po).elim hI0 hK0;have hred:=(n9 P b hJ wR).mp q7;have qm:J.map P.root≠∅:=aW (wR.map (f:=P.root));let fJ (u:M):O M:= intrinsicDual (ly (gI P J) (li (gI P J) (J.map P.root) u)) (li (gI P J) (J.map P.root) u) (A∩ly (gI P J) (li (gI P J) (J.map P.root) u));have tv:ia P J A=(J.map P.root).biUnion fJ:=(by dsimp only[ia];rw[intrinsicDual,gD qm,gC hred];ext x;simp only[fJ,cX,ec,fc,ed];exact⟨fun⟨a,ha,hx⟩=>⟨a,ha,hx⟩,fun⟨a,ha,hx⟩=>⟨a,ha,hx⟩⟩);have D9:J.map P.root=I.map P.root∪K.map P.root:=(by rw[<-pZ,fW]);rw[tv,D9,Finset.union_biUnion];have xV:∀(S T:O ι),S∪T=J->gN P S T->S.Nonempty->(S.map P.root).biUnion fJ=ia P S (A∩gI P S):=(by intro S T qu hO yQ;have sg:S⊆J:=qu▸cR;rw[<-go P b (sg.trans hJ) yQ (A∩gI P S) ce];refine Finset.biUnion_congr rfl fun u hu=>?_;dsimp only[fJ];have Wq:=lk P b hJ qu hO hu;rw[Wq];have Wr:li (gI P S) (S.map P.root) u⊆S.map P.root:=bU _ _;have Ws:ly (gI P J) (li (gI P S) (S.map P.root) u)=ly (gI P S) (li (gI P S) (S.map P.root) u):=(by ext x;simp only[ly,bG];have Wt:x∈gI P S↔x∈gI P J/\x∈gM P S:=(by rw[nQ P sg,bG]);have qo:lm (li (gI P S) (S.map P.root) u)<=gM P S:= fS (Finset.coe_subset.mpr Wr);rw[Wt];exact⟨fun⟨Da,zN⟩=>⟨⟨Da,qo zN⟩,zN⟩,fun⟨⟨Da,_⟩,zN⟩=>⟨Da,zN⟩⟩);rw[Ws];have xB:A∩ly (gI P S) (li (gI P S) (S.map P.root) u)=(A∩gI P S)∩ly (gI P S) (li (gI P S) (S.map P.root) u):=(by rw[Finset.inter_assoc,Finset.inter_eq_right.mpr (show ly _ _⊆gI P S from bU _ _)]);rw[xB]);rw[xV I K pZ po uV,xV K I (dm I K▸pZ) (nC P po) D8]}}
lemma nc {J:O ι} (hJ:J⊆b.support) (wR:J.Nonempty) (q7:¬gO P J) (rk:∀J',J'⊆b.support->J'.card< J.card->mH P b J'): mH P b J:=by
 classical
 rcases wR with⟨a₀,ha₀⟩;rcases ll P b hJ ha₀ with⟨pZ,po,ha₀I⟩;let I:=J.filter (fun c=>ReflTransGen (ld (gI P J) (J.map P.root)) (P.root a₀) (P.root c));let K:=J\I;have uV:I.Nonempty:=⟨a₀,ha₀I⟩;have D8:K.Nonempty:=(by by_contra hK0;rw[fX] at hK0;have pk:I=J:=dl (bU _ _) (af hK0);have hlt:=(n9 P b hJ ⟨a₀,ha₀⟩).mp q7 (P.root a₀) (a7 ⟨a₀,ha₀,rfl⟩);rw[lj P J a₀] at hlt;change (I.map P.root).card< (J.map P.root).card at hlt;rw[pk] at hlt;exact g0 _ hlt);have pk:I⊆J:=pZ▸cR;have uM:K⊆J:=pZ▸dQ;have ae3:I.card+K.card=J.card:=(by rw[<-be po.1,pZ]);have Db:I.card< J.card:=(by have:=aG D8;omega);have Dc:K.card< J.card:=(by have:=aG uV;omega);have Wu:=rk I (pk.trans hJ) Db;have Wv:=rk K (uM.trans hJ) Dc;rcases nB P b hJ pZ po with⟨zO,J5,J6⟩;refine⟨fun A hA=>?_,fun I' K' Ww D4 A hA=>nf P b hJ Ww D4 hA.1,fun hc=>ft hc q7⟩;rcases (J6 A).mp hA with⟨pf,Wx,xZ⟩;have vQ:=nf P b hJ pZ po pf;rcases Wu.1 (A∩gI P I) Wx with⟨y2,Wy,ae4,Wz,ae5⟩;rcases Wv.1 (A∩gI P K) xZ with⟨y3,X0,ae6,X1,ae7⟩;have J7:Disjoint (ia P I (A∩gI P I)) (ia P K (A∩gI P K)):= zO.mono y2.1 y3.1;have J8:Disjoint (A∩gI P I) (A∩gI P K):= zO.mono ce ce;have xm:A=(A∩gI P I)∪(A∩gI P K):=(by rw[<-eF,<-J5,aT pf]);have J9:ia P J A∩gI P I=ia P I (A∩gI P I):=(by rw[vQ,eG,aT y2.1,aZ (zO.symm.mono_left y3.1),eH]);have Ja:ia P J A∩gI P K=ia P K (A∩gI P K):=(by rw[vQ,eG,aT y3.1,aZ (zO.mono_left y2.1),eK])
 have Jb:ia P J A⊆gI P J:=by
  calc ia P J A=ia P I (A∩gI P I)∪ia P K (A∩gI P K):=vQ
   _⊆gI P I∪gI P K:=eo y2.1 y3.1
   _=gI P J:=J5.symm
 have rH:gK P J (ia P J A):= (J6 (ia P J A)).mpr ⟨Jb,J9.symm▸y2,Ja.symm▸y3⟩;have X2:ia P J (ia P J A)=A:=(by rw[nf P b hJ pZ po Jb,J9,Ja,Wy,X0,<-xm]);have vX:A.card+(ia P J A).card=J.card:=(by have rq:A.card=(A∩gI P I).card+(A∩gI P K).card:=(by rw[<-be J8,<-xm]);rw[vQ,rq,be J7];omega);have tZ:∀s:U,gJ P A s+gJ P (ia P J A) s=gJ P (J.map P.root) s:=(by intro s;have X3:Disjoint (I.map P.root) (K.map P.root):=(by rw[bd];intro x rf vP;rcases a6 rf with⟨i,hi,rfl⟩;rcases a6 vP with⟨k,hk,pF⟩;exact aD po.1 hi (P.root.injective pF▸hk));have X4:gJ P A s=gJ P (A∩gI P I) s+gJ P (A∩gI P K) s:=(by rw[<-mM P J8,<-xm]);have D9:J.map P.root=I.map P.root∪K.map P.root:=(by rw[<-pZ,fW]);have X5:gJ P (J.map P.root) s=gJ P (I.map P.root) s+gJ P (K.map P.root) s:=(by rw[D9,mM P X3]);rw[vQ,X4,mM P J7,X5];have h1:=Wz s;have h2:=X1 s;omega);refine⟨rH,X2,vX,tZ,fun a ha=>?_⟩
 have Jc:∀(S T:O ι),S∪T=J->gN P S T->S.card< J.card->T.card< J.card->a∈S->(P.root a∈A->ia P J A⊆gI P (J.erase a)/\ia P J A=ia P (J.erase a) (A.erase (P.root a)))/\(A⊆gI P (J.erase a)->ia P J A=insert (P.root a) (ia P (J.erase a) A)):=by
  intro S T qu hO X6 X7 qI;have sg:S⊆J:=qu▸cR;have X8:T⊆J:=qu▸dQ;have Cw:a∉T:=aD hO.1 qI;have Dd:S.erase a∪T=J.erase a:=(by ext x;simp only[bS,cZ];rw[<-qu,bS];exact⟨fun h=>h.elim (fun⟨h1,h2⟩=>⟨h1,inl h2⟩) (fun h2=>⟨fun pF=>Cw (pF▸h2),inr h2⟩),fun⟨h1,h2⟩=>h2.elim (fun h=>inl ⟨h1,h⟩) inr⟩);have De:gN P (S.erase a) T:= ⟨hO.1.mono_left (bQ a S),fun i hi k hk=>hO.2 i (bW hi) k hk⟩;rcases nB P b hJ qu hO with⟨Df,ae8,X9⟩;rcases nB P b ((bQ a J).trans hJ) Dd De with⟨_,Dg,_⟩;rcases (X9 A).mp hA with⟨_,Xa,Xb⟩;have Jd:=(rk S (sg.trans hJ) X6).1 (A∩gI P S) Xa;have Xc:=(rk T (X8.trans hJ) X7).1 (A∩gI P T) Xb;have Dh:=nf P b hJ qu hO pf;constructor
  ·
   intro qL;have Xd:P.root a∈A∩gI P S:= aN ⟨qL,a7 ⟨a,oY P qI,rfl⟩⟩;have Xe:P.root a∉gI P T:= aD Df (a7 ⟨a,oY P qI,rfl⟩);rcases (Jd.2.2.2.2 a qI).1 Xd with⟨Xf,Di⟩;refine⟨by rw[Dh,Dg];exact eo Xf Xc.1.1,?_⟩;have Je:=(kb P b hJ hA ha qL).1;rw[nf P b ((bQ a J).trans hJ) Dd De Je,Dh,Di]
   have h1:A.erase (P.root a)∩gI P (S.erase a)=(A∩gI P S).erase (P.root a):=by
    ext x;simp only[de,cZ];constructor;{rintro⟨⟨hne,qM⟩,Dj⟩;exact⟨hne,qM,(nQ P (bQ a S)▸Dj |> a0).1⟩};{rintro⟨hne,qM,Dk⟩;have y4:=Je (aB ⟨hne,qM⟩);rw[Dg,bS] at y4;exact⟨⟨hne,qM⟩,y4.resolve_right (fun uW=>aD Df Dk uW)⟩}
   have h2:A.erase (P.root a)∩gI P T=A∩gI P T:=(by ext x;simp only[de,cZ];exact⟨fun⟨⟨_,qM⟩,uW⟩=>⟨qM,uW⟩,fun⟨qM,uW⟩=>⟨⟨fun h=>Xe (h▸uW),qM⟩,uW⟩⟩);rw[h1,h2]
  ·
   intro Jf;have Jg:A∩gI P S⊆gI P (S.erase a):=fun x hx=>(by have y4:=Jf (aL hx).1;rw[Dg,bS] at y4;exact y4.resolve_right (fun uW=>aD Df (aL hx).2 uW));have Di:=(Jd.2.2.2.2 a qI).2 Jg;rw[nf P b ((bQ a J).trans hJ) Dd De Jf,Dh,Di,Finset.insert_union]
   have h1:A∩gI P (S.erase a)=A∩gI P S:=by
    ext x;simp only[de]
    exact⟨fun⟨qM,Dj⟩=>⟨qM,(nQ P (bQ a S)▸Dj |> a0).1⟩,fun⟨qM,Dk⟩=>⟨qM,Jg (aN ⟨qM,Dk⟩)⟩⟩
   rw[h1]
 rcases aC (pZ.symm▸ha) with vW | y1;{exact Jc I K pZ po Db Dc vW};{exact Jc K I (dm I K▸pZ) (nC P po) Dc Db y1}
lemma iR {J:O ι} (hJ:J⊆b.support) (hconn:gO P J) (rk:∀J',J'⊆b.support->J'.card< J.card->mH P b J'): ∀A,gK P J A->(∀a∈J,P.root a∈A->ia P J A=ia P (J.erase a) (A.erase (P.root a)))/\(∀a∈J,A⊆gI P (J.erase a)->ia P J A=insert (P.root a) (ia P (J.erase a) A))/\(((∃a∈J,P.root a∈A)\/(∃a∈J,A⊆gI P (J.erase a)))->gK P J (ia P J A)/\((∃a∈J,P.root a∈ia P J A)\/(∃a∈J,ia P J A⊆gI P (J.erase a)))/\A.card+(ia P J A).card=J.card/\(∀s:U,gJ P A s+gJ P (ia P J A) s=gJ P (J.map P.root) s)):=by
 classical
 have qm:J.map P.root≠∅:=aW (hconn.1.map (f:=P.root));have y5:¬∀u∈J.map P.root,(li (gI P J) (J.map P.root) u).card< (J.map P.root).card:= fun h=>(n9 P b hJ hconn.1).mpr h hconn;have uX:∀a∈J,mH P b (J.erase a):=fun a ha=> rk (J.erase a) ((bQ a J).trans hJ) (dR ha)
 have Xg:∀A,gK P J A->∀a∈J,∀c∈J,P.root a∈A->P.root c∈A->ia P (J.erase a) (A.erase (P.root a))=ia P (J.erase c) (A.erase (P.root c)):=by
  intro A hA a ha c hc qL rq;by_cases r4:a=c;{subst r4;rfl}
  {have t8:=kb P b hJ hA ha qL;have Xh:=kb P b hJ hA hc rq;have Xi:c∈J.erase a:=aB ⟨Ne.symm r4,hc⟩;have Xj:a∈J.erase c:=aB ⟨r4,ha⟩;have Xk:P.root c∈A.erase (P.root a):=aB ⟨fun h=>r4 (P.root.injective h).symm,rq⟩;have Xl:P.root a∈A.erase (P.root c):=aB ⟨fun h=>r4 (P.root.injective h),qL⟩;have h1:=((uX a ha).1 _ t8.2).2.2.2.2 c Xi |>.1 Xk |>.2;have h2:=((uX c hc).1 _ Xh.2).2.2.2.2 a Xj |>.1 Xl |>.2;rw[h1,h2,dn (s:=J) (a:=a) (b:=c),dn (s:=A) (a:=P.root a) (b:=P.root c)]}
 have Xm:∀A,gK P J A->∀a∈J,∀c∈J,A⊆gI P (J.erase a)->A⊆gI P (J.erase c)->insert (P.root a) (ia P (J.erase a) A)=insert (P.root c) (ia P (J.erase c) A):=by
  intro A hA a ha c hc qI uY;by_cases r4:a=c;{subst r4;rfl}
  {have u9:=(gk P b hJ (bQ a J) qI).mpr hA;have Dl:=(gk P b hJ (bQ c J) uY).mpr hA;have Jh:A⊆gI P ((J.erase a).erase c):=fun x hx=>nP P b hJ (qI hx) (uY hx);have Xn:A⊆gI P ((J.erase c).erase a):=(by rwa[dn] at Jh);have h1:=((uX a ha).1 A u9).2.2.2.2 c (aB ⟨Ne.symm r4,hc⟩) |>.2 Jh;have h2:=((uX c hc).1 A Dl).2.2.2.2 a (aB ⟨r4,ha⟩) |>.2 Xn;rw[h1,h2,Finset.insert_comm,dn (s:=J) (a:=a) (b:=c)]}
 have Xo:∀A,gK P J A->∀a∈J,∀c∈J,P.root a∈A->A⊆gI P (J.erase c)->ia P (J.erase a) (A.erase (P.root a))=insert (P.root c) (ia P (J.erase c) A):=by
  intro A hA a ha c hc qL uY;have r4:a≠c:=fun h=>oZ P b hJ hc (h▸uY qL);have t8:=kb P b hJ hA ha qL;have Dl:=(gk P b hJ (bQ c J) uY).mpr hA;have Xp:A.erase (P.root a)⊆gI P ((J.erase a).erase c):=fun x hx=> nP P b hJ (t8.1 hx) (uY (bW hx));have h1:=((uX a ha).1 _ t8.2).2.2.2.2 c (aB ⟨Ne.symm r4,hc⟩) |>.2 Xp;have h2:=((uX c hc).1 A Dl).2.2.2.2 a (aB ⟨r4,ha⟩) |>.1 qL |>.2;rw[h1,h2,dn (s:=J) (a:=a) (b:=c)]
 intro A hA;have Dm:∀a∈J,P.root a∈A->ia P J A=ia P (J.erase a) (A.erase (P.root a)):=(by intro a ha qL;have hB1:∃u∈J.map P.root,u∈A:=⟨P.root a,a7 ⟨a,ha,rfl⟩,qL⟩;have y6:ia P J A=intrinsicDual (ly (gI P J) ((J.map P.root).erase hB1.choose)) ((J.map P.root).erase hB1.choose) (A.erase hB1.choose):=(by have ro:lh (gI P J) (J.map P.root) A:=hA;dsimp only[ia];rw[intrinsicDual,gD qm,gD y5,gD (not_not.mpr ro),gC hB1]);rcases a6 hB1.choose_spec.1 with⟨c,hc,y7⟩;have rq:P.root c∈A:=y7▸hB1.choose_spec.2;rw[y6,<-y7,ka P J c,lz P (bQ c J)];exact Xg A hA c hc a ha rq qL)
 have Ji:∀a∈J,A⊆gI P (J.erase a)->ia P J A=insert (P.root a) (ia P (J.erase a) A):=by
  intro a ha qI;by_cases hB1:∃u∈J.map P.root,u∈A;{rcases hB1 with⟨_,hu,rU⟩;rcases a6 hu with⟨c,hc,rfl⟩;rw[Dm c hc rU];exact Xo A hA c hc a ha rU qI}
  ·
   have hB2:∃u∈J.map P.root,A⊆ly (gI P J) ((J.map P.root).erase u):= ⟨P.root a,a7 ⟨a,ha,rfl⟩,by rw[ka,lz P (bQ a J)];exact qI⟩;have y6:ia P J A=insert hB2.choose (intrinsicDual (ly (gI P J) ((J.map P.root).erase hB2.choose)) ((J.map P.root).erase hB2.choose) A):=(by have ro:lh (gI P J) (J.map P.root) A:=hA;dsimp only[ia];rw[intrinsicDual,gD qm,gD y5,gD (not_not.mpr ro),gD hB1,gC hB2]);rcases a6 hB2.choose_spec.1 with⟨c,hc,y7⟩
   have uY:A⊆gI P (J.erase c):=by
    have:=hB2.choose_spec.2;rw[<-y7,ka,lz P (bQ c J)] at this;exact this
   rw[y6,<-y7,ka P J c,lz P (bQ c J)];exact Xm A hA c hc a ha uY qI
 refine⟨Dm,Ji,?_⟩;rintro (⟨a,ha,qL⟩ |⟨a,ha,qI⟩);{rw[Dm a ha qL];have t8:=kb P b hJ hA ha qL;rcases (uX a ha).1 _ t8.2 with⟨rH,_,vX,tZ,_⟩;have Xq:=(gk P b hJ (bQ a J) rH.1).mp rH;refine⟨Xq,inr ⟨a,ha,rH.1⟩,?_,fun s=>?_⟩;{rw[bw qL,bw ha] at vX;have h1:1<=A.card:=aG ⟨_,qL⟩;have h2:1<=J.card:=aG ⟨_,ha⟩;omega};{have h1:=tZ s;rw[<-ka P J a] at h1;rw[mK P qL s];have Jj:=mK P (A:=J.map P.root) (x:=P.root a) (a7 ⟨a,ha,rfl⟩) s;omega}};{rw[Ji a ha qI];have u9:=(gk P b hJ (bQ a J) qI).mpr hA;rcases (uX a ha).1 A u9 with⟨rH,_,vX,tZ,_⟩;rcases m0 P b hJ ha rH with⟨Xr,hnot⟩;refine⟨Xr,inl ⟨a,ha,cY _ _⟩,?_,fun s=>?_⟩;{rw[c4 hnot];rw[bw ha] at vX;have h2:1<=J.card:=aG ⟨_,ha⟩;omega};{rw[mL P hnot s];have Jj:=mK P (A:=J.map P.root) (x:=P.root a) (a7 ⟨a,ha,rfl⟩) s;rw[ka P J a] at Jj;have h1:=tZ s;omega}}
lemma iU {J:O ι} (hJ:J⊆b.support) (pu:ι) (Dn:∀pO:U->ℕ,(∀s:U,pO s<=gJ P (J.map P.root) s)→ ((gI P J).powerset.filter (fun A=>gp (gK P J A/\∀s:U,gJ P A s=pO s))).card=((gI P J).powerset.filter (fun A=>gp (gK P J A/\∀s:U,gJ P A s=gJ P (J.map P.root) s-pO s))).card) (Xs:∀A,gK P J A->((∃a∈J,P.root a∈A)\/(∃a∈J,A⊆gI P (J.erase a)))->gK P J (ia P J A)/\((∃a∈J,P.root a∈ia P J A)\/(∃a∈J,ia P J A⊆gI P (J.erase a)))/\∀s:U,gJ P A s+gJ P (ia P J A) s=gJ P (J.map P.root) s) (wS:∀A,gK P J A->((∃a∈J,P.root a∈A)\/(∃a∈J,A⊆gI P (J.erase a)))->ia P J (ia P J A)=A) (uZ:lq (gI P J) (J.map P.root)=b.height pu) (Jk:∀k:ℤ,2<=k->k<=b.height pu->gK P J (gP P b J k)/\(∀a∈J,P.root a∉gP P b J k)/\(∀a∈J,¬gP P b J k⊆gI P (J.erase a))/\(∀s:U,gJ P (gP P b J k) s+gJ P (gP P b J (b.height pu+2-k)) s=gJ P (J.map P.root) s)) (si:∀k:ℤ,2<=k->k<=b.height pu->ia P J (gP P b J k)=gP P b J (b.height pu+2-k)) (sF:J.map P.root⊆gI P J) (wT:∀x∈gI P J,∀y∈gI P J,lu (gI P J) (J.map P.root) x=lu (gI P J) (J.map P.root) y ↔ P.RootForm x x=P.RootForm y y) (rl:∀X⊆gI P J,∀x∈gI P J,lx (gI P J) (J.map P.root) X (lu (gI P J) (J.map P.root) x)=gJ P X (P.RootForm x x)) (ua:∀X⊆gI P J,∀C:O M,(∀x∈gI P J,lu (gI P J) (J.map P.root) x≠C)->lx (gI P J) (J.map P.root) X C=0) (y8:∀X⊆gI P J,∀Y⊆gI P J,(∀C:O M,lx (gI P J) (J.map P.root) X C+lx (gI P J) (J.map P.root) Y C=lx (gI P J) (J.map P.root) (J.map P.root) C) ↔ (∀s:U,gJ P X s+gJ P Y s=gJ P (J.map P.root) s)) (s:O M->ℕ) (hs:∀C,s C<=lx (gI P J) (J.map P.root) (J.map P.root) C): let pos:=gI P J;let Δ:=J.map P.root
  let F:=pos.powerset.filter fun X=>lh pos Δ X /\
   (∀u∈Δ,u∉X)/\(∀u∈Δ,¬X⊆ly pos (Δ.erase u)) /\
   (∀k:ℤ,2<=k->k<=lq pos Δ->X≠ls pos Δ k)
  (F.filter fun X=>lx pos Δ X=s).card =
  (F.filter fun X=>lx pos Δ X=fun C=>lx pos Δ Δ C-s C).card:=by
 classical
 dsimp only;set pos:=gI P J;set Δ:=J.map P.root;let F:=pos.powerset.filter fun X=>lh pos Δ X/\(∀u∈Δ,u∉X)/\(∀u∈Δ,¬X⊆ly pos (Δ.erase u))/\(∀k:ℤ,2<=k->k<=lq pos Δ->X≠ls pos Δ k);let s':O M->ℕ:=fun C=>lx pos Δ Δ C-s C;have sG:∀C,s' C<=lx pos Δ Δ C:=fun C=>Nat.sub_le _ _;let qA (f:O M->ℕ):=pos.powerset.filter fun X=>gK P J X/\lx pos Δ X=f
 have ae9:(qA s).card=(qA s').card:=by
  let ub:U->ℕ:=fun r=>if h:∃x∈pos,P.RootForm x x=r then s (lu pos Δ h.choose) else 0;have Xt:∀r:U,ub r<=gJ P Δ r:=(by intro r;dsimp only[ub];split_ifs with hex;{have hx:=hex.choose_spec;have zP:=rl Δ sF hex.choose hx.1;rw[hx.2] at zP;rw[<-zP];exact hs _};{exact bb _});have Jl:∀(f:O M->ℕ) (g:U->ℕ),(∀C,f C<=lx pos Δ Δ C)->(∀x∈pos,f (lu pos Δ x)=g (P.RootForm x x))->(∀r,(∀x∈pos,P.RootForm x x≠r)->g r=0)->(qA f).card=(pos.powerset.filter fun A=>gp (gK P J A/\∀r:U,gJ P A r=g r)).card:=(by intro f g hf wU Xu;congr 1;ext A;simp only[qA,bG,bP,gp,fZ];refine⟨fun⟨pK,hadm,ta⟩=>⟨pK,hadm,fun r=>?_⟩,fun⟨pK,hadm,zP⟩=>⟨pK,hadm,funext fun C=>?_⟩⟩;{by_cases hex:∃x∈pos,P.RootForm x x=r;{rcases hex with⟨x,hx,rfl⟩;rw[<-rl A pK x hx,ta,wU x hx]};{dsimp only[gJ,lengthCount];rw[Xu r (fun x hx h=>hex ⟨x,hx,h⟩),bm,d5];intro z hz qj;exact hex ⟨z,pK hz,qj⟩}};{by_cases hex:∃x∈pos,lu pos Δ x=C;{rcases hex with⟨x,hx,rfl⟩;rw[rl A pK x hx,zP,<-wU x hx]};{have hno:∀x∈pos,lu pos Δ x≠C:=fun x hx h=>hex ⟨x,hx,h⟩;have Xv:=ua Δ sF C hno;have sb:f C=0:=Nat.eq_zero_of_le_zero (by rw[<-Xv];exact hf C);rw[ua A pK C hno,sb]}})
  rw[Jl s ub hs (fun x hx=>by
     have hex:∃y∈pos,P.RootForm y y=P.RootForm x x:=⟨x,hx,rfl⟩
     dsimp only[ub];rw[gC hex,(wT x hx hex.choose hex.choose_spec.1).mpr hex.choose_spec.2.symm])
    (fun r hno=>by dsimp only[ub];rw[gD (fun⟨x,hx,hr⟩=>hno x hx hr)]),
   Jl s' (fun r=>gJ P Δ r-ub r) sG (fun x hx=>by
     have hex:∃y∈pos,P.RootForm y y=P.RootForm x x:=⟨x,hx,rfl⟩;have Xw:lu pos Δ hex.choose=lu pos Δ x:= (wT hex.choose hex.choose_spec.1 x hx).mpr hex.choose_spec.2
     dsimp only[s',ub];rw[gC hex,Xw,<-rl Δ sF x hx])
    (fun r hno=>by
     have Xx:gJ P Δ r=0:=(by dsimp only[gJ,lengthCount];rw[bm,d5];intro z hz qj;exact hno z (sF hz) qj)
     rw[Xx];exact Nat.zero_sub _)]
  exact Dn ub Xt
 let r9 (X:O M):Prop:=(∃a∈J,P.root a∈X)\/(∃a∈J,X⊆gI P (J.erase a));let rm (X:O M):Prop:=¬r9 X/\∃k:ℤ,2<=k/\k<=b.height pu/\X=gP P b J k
 have Jm:∀f:O M->ℕ,(qA f).card=((qA f).filter r9).card+((qA f).filter rm).card+(F.filter fun X=>lx pos Δ X=f).card:=by
  intro f
  have Xy:F.filter (fun X=>lx pos Δ X=f)=(qA f).filter (fun X=>¬r9 X/\¬rm X):=by
   ext X;simp only[F,qA,r9,rm,bG,bP];constructor
   ·
    rintro⟨⟨pK,hadm,Xz,Y0,Dp⟩,ta⟩;have tb:¬((∃a∈J,P.root a∈X)\/(∃a∈J,X⊆gI P (J.erase a))):=(by rintro (⟨a,ha,hm⟩ |⟨a,ha,sG⟩);{exact Xz (P.root a) (a7 ⟨a,ha,rfl⟩) hm};{exact Y0 (P.root a) (a7 ⟨a,ha,rfl⟩) (by rw[ka,lz P (bQ a J)];exact sG)});refine⟨⟨pK,hadm,ta⟩,tb,fun⟨_,k,hk1,hk2,zQ⟩=> Dp k hk1 (uZ.symm▸hk2) (by rw[lt P b hJ];exact zQ)⟩
   {rintro⟨⟨pK,hadm,ta⟩,tb,y9⟩;refine⟨⟨pK,hadm,fun u hu hm=>?_,fun u hu sz=>?_,fun k hk1 hk2 zQ=>?_⟩,ta⟩;{rcases a6 hu with⟨a,ha,rfl⟩;exact tb (inl ⟨a,ha,hm⟩)};{rcases a6 hu with⟨a,ha,rfl⟩;rw[ka,lz P (bQ a J)] at sz;exact tb (inr ⟨a,ha,sz⟩)};{rw[lt P b hJ] at zQ;rw[uZ] at hk2;exact y9 ⟨tb,k,hk1,hk2,zQ⟩}}
  have h1:(qA f).card=((qA f).filter r9).card+((qA f).filter (fun X=>¬r9 X)).card:=(by convert (fY (s:=qA f) (p:=r9)).symm);have h2:((qA f).filter (fun X=>¬r9 X)).card=(((qA f).filter (fun X=>¬r9 X)).filter rm).card+(((qA f).filter (fun X=>¬r9 X)).filter (fun X=>¬rm X)).card:=(by convert (fY (s:=(qA f).filter (fun X=>¬r9 X)) (p:=rm)).symm);have Y1:(((qA f).filter (fun X=>¬r9 X)).filter rm).card=((qA f).filter rm).card:=(by congr 1;ext X;simp only[bG];exact⟨fun⟨⟨h,_⟩,hl⟩=>⟨h,hl⟩,fun⟨h,hl⟩=>⟨⟨h,hl.1⟩,hl⟩⟩);have Y2:(((qA f).filter (fun X=>¬r9 X)).filter (fun X=>¬rm X)).card=(F.filter fun X=>lx pos Δ X=f).card:=(by rw[Xy];congr 1;ext X;simp only[bG];exact⟨fun⟨⟨h,tb⟩,y9⟩=>⟨h,tb,y9⟩,fun⟨h,tb,y9⟩=>⟨⟨h,tb⟩,y9⟩⟩);rw[h1,h2,Y1,Y2,<-add_assoc]
 have af0:((qA s).filter r9).card=((qA s').filter r9).card:=(by have yA:∀(f g:O M->ℕ),(∀C,g C=lx pos Δ Δ C-f C)->(∀C,f C<=lx pos Δ Δ C)->∀A∈(qA f).filter r9,ia P J A∈(qA g).filter r9:=(by intro f g wU hf A hA;simp only[qA,bG,bP] at hA ⊢;rcases hA with⟨⟨pK,hadm,ta⟩,wd⟩;rcases Xs A hadm wd with⟨rH,Y3,tZ⟩;refine⟨⟨rH.1,rH,funext fun C=>?_⟩,Y3⟩;have Dq:=(y8 A pK (ia P J A) rH.1).mpr tZ C;rw[ta] at Dq;rw[wU C];omega);refine bR (fun A _=>ia P J A) (yA s s' (fun _=>rfl) hs) ?_ ?_;{intro px h1 q8 h2 pF;have pn:=a0 h1;have h2':=a0 h2;rw[<-wS px (a0 pn.1).2.1 pn.2,<-wS q8 (a0 h2'.1).2.1 h2'.2,pF]};{intro B hB;have te:=a0 hB;refine⟨ia P J B,yA s' s (fun C=>by dsimp only[s'];have:=hs C;omega) sG B hB,wS B (a0 te.1).2.1 te.2⟩})
 have af1:((qA s).filter rm).card=((qA s').filter rm).card:=by
  have yA:∀(f g:O M->ℕ),(∀C,g C=lx pos Δ Δ C-f C)->(∀C,f C<=lx pos Δ Δ C)->∀A∈(qA f).filter rm,ia P J A∈(qA g).filter rm:=by
   intro f g wU hf A hA;simp only[qA,bG,bP] at hA ⊢;rcases hA with⟨⟨pK,hadm,ta⟩,_,k,hk2,qG,rfl⟩;rw[si k hk2 qG];have yB:2<=b.height pu+2-k:=(by omega);have yC:b.height pu+2-k<=b.height pu:=(by omega);rcases Jk (b.height pu+2-k) yB yC with⟨yD,Y4,Y5,_⟩;have qv:=(Jk k hk2 qG).2.2.2;have Y6:¬r9 (gP P b J (b.height pu+2-k)):=(by rintro (⟨a,ha,hm⟩ |⟨a,ha,sz⟩);{exact Y4 a ha hm};{exact Y5 a ha sz});refine⟨⟨yD.1,yD,funext fun C=>?_⟩,Y6,b.height pu+2-k,yB,yC,rfl⟩;have Dq:=(y8 _ pK _ yD.1).mpr qv C;rw[ta] at Dq;rw[wU C];omega
  have Dr:∀A,rm A->ia P J (ia P J A)=A:=(by rintro A ⟨_,k,hk2,qG,rfl⟩;rw[si k hk2 qG,si (b.height pu+2-k) (by omega) (by omega)];congr 1;omega);refine bR (fun A _=>ia P J A) (yA s s' (fun _=>rfl) hs) ?_ ?_;{intro px h1 q8 h2 pF;rw[<-Dr px (a0 h1).2,<-Dr q8 (a0 h2).2,pF]};{intro B hB;refine⟨ia P J B,yA s' s (fun C=>by dsimp only[s'];have:=hs C;omega) sG B hB,Dr B (a0 hB).2⟩}
 have hp1:=Jm s;have hp2:=Jm s';change (F.filter fun X=>lx pos Δ X=s).card=(F.filter fun X=>lx pos Δ X=s').card;omega
lemma iW {J:O ι} (hJ:J⊆b.support) (hconn:gO P J) (rk:∀J',J'⊆b.support->J'.card< J.card->mH P b J'): mH P b J:=by
 classical
 let pos:=gI P J;let Δ:=J.map P.root;have qm:Δ≠∅:=aW (hconn.1.map (f:=P.root));have y5:¬∀u∈Δ,(li pos Δ u).card< Δ.card:= fun h=>(n9 P b hJ hconn.1).mpr h hconn;rcases iX P b hJ hconn with⟨yE,Y7,Dn,Y8⟩;have rZ:=iR P b hJ hconn rk;have Y9:(gL P J).Nonempty:=(by rcases hconn.1 with⟨a,ha⟩;exact⟨a,oY P ha⟩);rcases Finset.exists_max_image (gL P J) b.height Y9 with⟨pu,Ds,zR⟩;have uZ:lq pos Δ=b.height pu:=lr P b hJ Ds zR;have yF:=Y7 pu Ds zR;have sF:Δ⊆pos:=fun x hx=>(by rcases a6 hx with⟨a,ha,rfl⟩;exact a7 ⟨a,oY P ha,rfl⟩);have wT:∀x∈pos,∀y∈pos,lu pos Δ x=lu pos Δ y↔P.RootForm x x=P.RootForm y y:=(by intro x hx y hy;constructor;{intro pF;have Jn:y∈lu pos Δ y:=a3 ⟨hy,.refl y⟩;rw[<-pF] at Jn;exact (yE x hx y hy).mp (a0 Jn).2};{intro qj;ext z;simp only[lu,bG];exact⟨fun⟨hz,hr⟩=>⟨hz,(yE y hy z hz).mpr (qj.symm.trans ((yE x hx z hz).mp hr))⟩,fun⟨hz,hr⟩=>⟨hz,(yE x hx z hz).mpr (qj.trans ((yE y hy z hz).mp hr))⟩⟩});have rl:∀X⊆pos,∀x∈pos,lx pos Δ X (lu pos Δ x)=gJ P X (P.RootForm x x):=(by intro X hX x hx;dsimp only[lx,gJ,lengthCount];congr 1;ext y;simp only[bG];exact⟨fun⟨hy,hC⟩=>⟨hy,(wT y (hX hy) x hx).mp hC⟩,fun⟨hy,qj⟩=>⟨hy,(wT y (hX hy) x hx).mpr qj⟩⟩);have ua:∀X⊆pos,∀C:O M,(∀x∈pos,lu pos Δ x≠C)->lx pos Δ X C=0:=(by intro X hX C hno;dsimp only[lx];rw[bm,d5];intro x hx;exact hno x (hX hx));have y8:∀X⊆pos,∀Y⊆pos,(∀C:O M,lx pos Δ X C+lx pos Δ Y C=lx pos Δ Δ C) ↔ (∀s:U,gJ P X s+gJ P Y s=gJ P Δ s):=(by intro X hX Y hY;constructor;{intro hall s;by_cases hex:∃x∈pos,P.RootForm x x=s;{rcases hex with⟨x,hx,rfl⟩;rw[<-rl X hX x hx,<-rl Y hY x hx,<-rl Δ sF x hx];exact hall _};{have hz:∀Z⊆pos,gJ P Z s=0:=fun Z hZ=>(by dsimp only[gJ,lengthCount];rw[bm,d5];intro z hz qj;exact hex ⟨z,hZ hz,qj⟩);rw[hz X hX,hz Y hY,hz Δ sF]}};{intro hall C;by_cases hex:∃x∈pos,lu pos Δ x=C;{rcases hex with⟨x,hx,rfl⟩;rw[rl X hX x hx,rl Y hY x hx,rl Δ sF x hx];exact hall _};{rw[ua X hX C (fun x hx h=>hex ⟨x,hx,h⟩),ua Y hY C (fun x hx h=>hex ⟨x,hx,h⟩),ua Δ sF C (fun x hx h=>hex ⟨x,hx,h⟩)]}});have Ya:∀A,gK P J A->∀C:O M,lx pos Δ A C<=lx pos Δ Δ C:=(by intro A hA C;by_cases hex:∃x∈pos,lu pos Δ x=C;{rcases hex with⟨x,hx,rfl⟩;rw[rl A hA.1 x hx,rl Δ sF x hx];exact Y8 A hA _};{rw[ua A hA.1 C (fun x hx h=>hex ⟨x,hx,h⟩)];exact bb _});have Yb:∀vY wV:ℤ,2<=vY->vY<=b.height pu->2<=wV->wV<=b.height pu->gP P b J vY=gP P b J wV->vY=wV:=(by intro vY wV Yc Yd _ _ pF;rcases hconn.1 with⟨a,ha⟩;have Ye:=(yF.2 vY Yc Yd).2.2.1 a ha;have Yf:(gP P b J vY).Nonempty:=(by by_contra hempty;rw[fX] at hempty;exact Ye (hempty▸fP _));rcases Yf with⟨x,hx1⟩;have hx2:x∈gP P b J wV:=pF▸hx1;rcases a6 hx1 with⟨α,Cz,rfl⟩;rcases a6 hx2 with⟨β,D0,xu⟩;have Wb:β=α:=P.root.injective xu;subst β;exact (a0 Cz).2.symm.trans (a0 D0).2);have si:∀k:ℤ,2<=k->k<=b.height pu->ia P J (gP P b J k)=gP P b J (b.height pu+2-k):=(by intro k hk2 qG;rcases yF.2 k hk2 qG with⟨Yg,Yh,Yi,_,_⟩;have Dt:¬∃u∈Δ,u∈gP P b J k:=(by rintro⟨_,hu,hm⟩;rcases a6 hu with⟨a,ha,rfl⟩;exact Yh a ha hm);have Du:¬∃u∈Δ,gP P b J k⊆ly pos (Δ.erase u):=(by rintro⟨_,hu,pK⟩;rcases a6 hu with⟨a,ha,rfl⟩;rw[ka P J a,lz P (bQ a J)] at pK;exact Yi a ha pK);have wW:∃k':ℤ,2<=k'/\k'<=lq pos Δ/\gP P b J k=ls pos Δ k':= ⟨k,hk2,uZ.symm▸qG,(lt P b hJ k).symm⟩;have y6:ia P J (gP P b J k)=ls pos Δ (lq pos Δ+2-wW.choose):=(by have Yj:lh pos Δ (gP P b J k):=Yg;dsimp only[ia];rw[intrinsicDual,gD qm,gD y5,gD (not_not.mpr Yj),gD Dt,gD Du,gC wW]);have Yk:wW.choose=k:=(by rcases wW.choose_spec with⟨h1,h2,h3⟩;have h2':wW.choose<=b.height pu:=uZ▸h2;rw[lt P b hJ] at h3;exact (Yb k wW.choose hk2 qG h1 h2' h3).symm);rw[y6,Yk,uZ,lt P b hJ])
 have wS:∀A,gK P J A->((∃a∈J,P.root a∈A)\/(∃a∈J,A⊆gI P (J.erase a)))->ia P J (ia P J A)=A:=(by intro A hA hB;rcases hB with⟨a,ha,qL⟩ |⟨a,ha,qI⟩;{have h1:=(rZ A hA).1 a ha qL;have t8:=kb P b hJ hA ha qL;have yG:=(rk (J.erase a) ((bQ a J).trans hJ) (dR ha)).1 _ t8.2;have rH:gK P J (ia P J A):=((rZ A hA).2.2 (inl ⟨a,ha,qL⟩)).1;have h2:=(rZ (ia P J A) rH).2.1 a ha (h1▸yG.1.1);rw[h2,h1,yG.2.1,cF qL]};{have h1:=(rZ A hA).2.1 a ha qI;have u9:=(gk P b hJ (bQ a J) qI).mpr hA;have yG:=(rk (J.erase a) ((bQ a J).trans hJ) (dR ha)).1 A u9;have rH:gK P J (ia P J A):=((rZ A hA).2.2 (inr ⟨a,ha,qI⟩)).1;have h2:=(rZ (ia P J A) rH).1 a ha (h1▸cY _ _);have hnot:P.root a∉ia P (J.erase a) A:=(m0 P b hJ ha yG.1).2;rw[h2,h1,d3 hnot,yG.2.1]});let F:=pos.powerset.filter fun X=>lh pos Δ X/\(∀u∈Δ,u∉X)/\(∀u∈Δ,¬X⊆ly pos (Δ.erase u))/\(∀k:ℤ,2<=k->k<=lq pos Δ->X≠ls pos Δ k)
 have Yl:∀s:O M->ℕ,(∀C,s C<=lx pos Δ Δ C)->(F.filter fun X=>lx pos Δ X=s).card=(F.filter fun X=>lx pos Δ X=fun C=>lx pos Δ Δ C-s C).card:= fun s hs=>by
   convert iU P b hJ pu Dn (fun A hA hB=>let r:=(rZ A hA).2.2 hB;⟨r.1,r.2.1,r.2.2.2⟩)
    wS uZ
    (fun k hk1 hk2=>let r:=yF.2 k hk1 hk2;⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1⟩)
    si sF wT rl ua y8 s hs
 have Dv:∀A,gK P J A->gK P J (ia P J A)/\ia P J (ia P J A)=A/\A.card+(ia P J A).card=J.card/\(∀s:U,gJ P A s+gJ P (ia P J A) s=gJ P (J.map P.root) s)/\(∀a∈J,(P.root a∈A->ia P J A⊆gI P (J.erase a)/\ia P J A=ia P (J.erase a) (A.erase (P.root a)))/\(A⊆gI P (J.erase a)->ia P J A=insert (P.root a) (ia P (J.erase a) A))):=by
  intro A hA
  have Dw:∀a∈J,(P.root a∈A->ia P J A⊆gI P (J.erase a)/\ia P J A=ia P (J.erase a) (A.erase (P.root a)))/\(A⊆gI P (J.erase a)->ia P J A=insert (P.root a) (ia P (J.erase a) A)):=fun a ha=> ⟨fun qL=>⟨by
     rw[(rZ A hA).1 a ha qL];have t8:=kb P b hJ hA ha qL
     exact ((rk (J.erase a) ((bQ a J).trans hJ) (dR ha)).1 _ t8.2).1.1,
    (rZ A hA).1 a ha qL⟩,
    (rZ A hA).2.1 a ha⟩
  by_cases hB:(∃a∈J,P.root a∈A)\/(∃a∈J,A⊆gI P (J.erase a));{rcases (rZ A hA).2.2 hB with⟨rH,_,vX,tZ⟩;exact⟨rH,wS A hA hB,vX,tZ,Dw⟩}
  ·
   by_cases hL:∃k:ℤ,2<=k/\k<=b.height pu/\A=gP P b J k;{rcases hL with⟨k,hk2,qG,rfl⟩;have yB:2<=b.height pu+2-k:=(by omega);have yC:b.height pu+2-k<=b.height pu:=(by omega);rcases yF.2 k hk2 qG with⟨_,_,_,qv,Ym⟩;have yD:=(yF.2 (b.height pu+2-k) yB yC).1;refine⟨?_,?_,?_,?_,Dw⟩;{rw[si k hk2 qG];exact yD};{rw[si k hk2 qG,si (b.height pu+2-k) yB yC];congr 1;omega};{rw[si k hk2 qG];exact Ym};{rw[si k hk2 qG];exact qv}}
   ·
    have Dt:¬∃u∈Δ,u∈A:=fun⟨_,hu,hm⟩=>(by rcases a6 hu with⟨a,ha,rfl⟩;exact hB (inl ⟨a,ha,hm⟩));have Du:¬∃u∈Δ,A⊆ly pos (Δ.erase u):=fun⟨_,hu,sG⟩=>(by rcases a6 hu with⟨a,ha,rfl⟩;rw[ka,lz P (bQ a J)] at sG;exact hB (inr ⟨a,ha,sG⟩));have Dp:¬∃k:ℤ,2<=k/\k<=lq pos Δ/\A=ls pos Δ k:=fun⟨k,hk1,hk2,zS⟩=>(by rw[uZ] at hk2;rw[lt P b hJ] at zS;exact hL ⟨k,hk1,hk2,zS⟩);have Dx:A∈F:=(by simp only[F,bG,bP];exact⟨hA.1,hA,fun u hu hm=>Dt ⟨u,hu,hm⟩,fun u hu sG=>Du ⟨u,hu,sG⟩,fun k hk1 hk2 zS=>Dp ⟨k,hk1,hk2,zS⟩⟩)
    have Jo:∀(X:O M) (_hXF:X∈F) (sX zT:O M->ℕ) (_hsX:lx pos Δ X=sX) (_hsX':(fun C=>lx pos Δ Δ C-sX C)=zT) (zU:(F.filter fun Y=>lx pos Δ Y=sX).card=(F.filter fun Y=>lx pos Δ Y=zT).card) (zV:X∈F.filter fun Y=>lx pos Δ Y=sX),ia P J X=if sX=zT then X
       else if WellOrderingRel sX zT then (hQ _ _ zU ⟨X,zV⟩).1
       else ((hQ _ _ zU.symm).symm ⟨X,zV⟩).1:=by
     rintro X Yn _ _ rfl rfl zU zV;have zW:=a0 Yn;have Yo:lh pos Δ X:=zW.2.1;have Yp:¬∃u∈Δ,u∈X:=fun⟨u,hu,hm⟩=>zW.2.2.1 u hu hm;have Yq:¬∃u∈Δ,X⊆ly pos (Δ.erase u):=fun⟨u,hu,sG⟩=>zW.2.2.2.1 u hu sG;have Yr:¬∃k:ℤ,2<=k/\k<=lq pos Δ/\X=ls pos Δ k:=fun⟨k,h1,h2,h3⟩=>zW.2.2.2.2 k h1 h2 h3;dsimp only[ia];rw[intrinsicDual,gD qm,gD y5,gD (not_not.mpr Yo),gD Yp,gD Yq,gD Yr];by_cases hself:lx pos Δ X=fun C=>lx pos Δ Δ C-lx pos Δ X C;{rw[gC hself,gB hself]};{rw[gD hself,gA hself,gC zU,gC zV]}
    let sA:=lx pos Δ A;let sH:O M->ℕ:=fun C=>lx pos Δ Δ C-sA C;let BA:=F.filter fun Y=>lx pos Δ Y=sA;let t9:=F.filter fun Y=>lx pos Δ Y=sH;have Dy:∀C,sA C<=lx pos Δ Δ C:=Ya A hA;have r8:BA.card=t9.card:=Yl sA Dy;have yH:A∈BA:=a3 ⟨Dx,rfl⟩;have zX:=Jo A Dx sA sH rfl rfl r8 yH;have vZ:ia P J A∈t9:=(by rw[zX];by_cases hself:sA=sH;{rw[gB hself];exact a3 ⟨Dx,hself⟩};{rw[gA hself];split_ifs with hlt;{exact (hQ BA t9 r8 ⟨A,yH⟩).2};{exact ((hQ t9 BA r8.symm).symm ⟨A,yH⟩).2}});have Jp:ia P J A∈F:=(a0 vZ).1;have Jq:lx pos Δ (ia P J A)=sH:=(a0 vZ).2;have Dz:gK P J (ia P J A):=(a0 Jp).2.1;have Jr:∀r:U,gJ P A r+gJ P (ia P J A) r=gJ P Δ r:=(by rw[<-y8 A hA.1 (ia P J A) Dz.1];intro C;rw[Jq];have h1:=Dy C;dsimp only[sH,sA] at h1 ⊢;omega);have Ys:A.card+(ia P J A).card=J.card:= hg P hA.1 Dz.1 Jr
    have Yt:ia P J (ia P J A)=A:=by
     have Yu:(fun C=>lx pos Δ Δ C-sH C)=sA:=funext fun C=>(by have h1:=Dy C;dsimp only[sH,sA] at h1 ⊢;omega);have h2:=Jo (ia P J A) Jp sH sA Jq Yu r8.symm vZ;by_cases hself:sA=sH;{rw[h2,gB hself.symm,zX,gB hself]}
     ·
      rw[h2,gA (Ne.symm hself)];by_cases hlt:WellOrderingRel sA sH;{rw[gA (fun h=>asymm hlt h)];have sL:(⟨ia P J A,vZ⟩:{x // x∈t9})=hQ BA t9 r8 ⟨A,yH⟩:= bp (by dsimp only;rw[zX,gA hself,gB hlt]);change ((hQ BA t9 r8).symm ⟨ia P J A,vZ⟩).1=A;rw[sL,d9]};{have hgt:WellOrderingRel sH sA:= (trichotomous_of WellOrderingRel sA sH).resolve_left hlt |>.resolve_left hself;rw[gB hgt];have sL:(⟨ia P J A,vZ⟩:{x // x∈t9})=(hQ t9 BA r8.symm).symm ⟨A,yH⟩:= bp (by dsimp only;rw[zX,gA hself,gA hlt]);change ((hQ t9 BA r8.symm) ⟨ia P J A,vZ⟩).1=A;rw[sL,eu]}
    exact⟨Dz,Yt,Ys,Jr,Dw⟩
 refine⟨Dv,?_,?_⟩;{intro I K pZ po A hA;exact nf P b hJ pZ po hA.1};{intro _ θ vV Cs k hk1 qG;have Yv:b.height θ=b.height pu:=fk (zR θ vV) (Cs pu Ds);rw[Yv] at qG ⊢;have tc:gP P b J 1=Δ:=(by ext x;simp only[layer,Δ,cf,bG];constructor;{rintro⟨α,⟨pT,h1⟩,rfl⟩;exact⟨α,(lY P b hJ pT).mp h1,rfl⟩};{rintro⟨a,ha,rfl⟩;exact⟨a,⟨oY P ha,(lY P b hJ (oY P ha)).mpr ha⟩,rfl⟩});have Js:gP P b J (b.height pu+1)=∅:=(by rw[di];intro x hx;rcases a6 hx with⟨α,pT,_⟩;have h1:=(a0 pT).2;have h2:=zR α (a0 pT).1;omega);have Jt:gK P J Δ:=(by refine⟨sF,fun x hx y hy hne pH=>?_⟩;rcases a6 hx with⟨a,ha,rfl⟩;rcases a6 hy with⟨c,hc,rfl⟩;rcases (mV P).mp pH with⟨f,hf⟩;let d1:J->ℤ:=fun j=>(if j.1=c then 1 else 0)-(if j.1=a then 1 else 0);have hs1:∑ j:J,(d1 j:U)•P.root j.1=P.root c-P.root a:=(by simp only[d1,d8,fw,br];congr 1;{rw[bo ⟨c,hc⟩];{simp};{intro j _ hj;have:j.1≠c:=fun h=>hj (bp h);simp[this]};{intro h;exact ft (bH _) h}};{rw[bo ⟨a,ha⟩];{simp};{intro j _ hj;have:j.1≠a:=fun h=>hj (bp h);simp[this]};{intro h;exact ft (bH _) h}});have pF:=fi (iY P b hJ (hs1.trans hf)) ⟨a,ha⟩;have r4:a≠c:=fun h=>hne (h▸rfl);simp only[d1,r4,↓reduceIte] at pF;omega);have Ju:ia P J Δ=∅:=(by have hcard:=(Dv Δ Jt).2.2.1;rw[et] at hcard;exact ad (by omega));by_cases hk_one:k=1;{subst hk_one;rw[tc,Ju,show b.height pu+2-1=b.height pu+1 by omega,Js]};{by_cases hk_top:k=b.height pu+1;{subst hk_top;rw[Js,show b.height pu+2-(b.height pu+1)=1 by omega,tc,<-Ju];exact (Dv Δ Jt).2.1};{exact si k (by omega) (by omega)}}}
theorem m5:dualityLaws P b intrinsicDual:=by
 classical
 have Yw:∀(n:ℕ) (J:O ι),J⊆b.support->J.card=n->mH P b J:=by
  intro n;induction n using cO with | ind n ih=>
  intro J hJ hcard;by_cases hJ0:J=∅;{subst hJ0;have Yx:gI P ∅=∅:=(by rw[di];intro x hx;rcases a6 hx with⟨α,pT,rfl⟩;rcases (mV P).mp (a0 pT).2 with⟨c,hc⟩;simp only[Finset.univ_eq_empty,ek] at hc;exact P.ne_zero α hc);have uU:∀A,ia P ∅ A=∅:=fun A=>(by dsimp only[ia];rw[intrinsicDual];simp);refine⟨fun A hA=>?_,fun I K pZ _ A _=>?_,fun hc=>by rcases hc.1 with⟨a,ha⟩;exact ft ha (bf a)⟩;{have A2:A=∅:=au (Yx▸hA.1);subst A2;simp only[uU];refine⟨hA,trivial,by simp,fun s=>by simp[lengthCount],fun a ha=>ft ha (bf a)⟩};{have hI0:I=∅:=au (pZ▸cR);have hK0:K=∅:=au (pZ▸dQ);subst hI0 hK0;simp[uU]}};{have wR:J.Nonempty:=aX hJ0;have rk:∀J',J'⊆b.support->J'.card< J.card->mH P b J':= fun J' Yy hlt=>ih J'.card (hcard▸hlt) J' Yy rfl;by_cases hconn:gO P J;{exact iW P b hJ hconn rk};{exact nc P b hJ wR hconn rk}}
 intro J hJ;exact Yw J.card J hJ rfl
end ParabolicProof
theorem mo_331431_main:type_of% @OMA.S_mo_331431.main:=fun V _ _=>⟨intrinsicDual,fun I W _ _ _ P' _ _ _ b=>m5 P' b⟩
end F
theorem OMA.solution:type_of% @OMA.S_mo_331431.main:=F.mo_331431_main
