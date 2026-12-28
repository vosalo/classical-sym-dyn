import SFTDimension.PhysicalLoopCharts

/-! Read the old marked block from actual sparse-mark coefficient
conditions; the old algebraic chart is not separately assumed. -/
namespace SFTDimension.WeightedPresentation
open Whitehead PresentationModel Stream Rectangle MergeRouteAction UnitPhase PrivateUnit Bipartite Dim Retiming
open Stream.SeriesSlot DirectCut Recut Precision Shear Interpolate
open Lean.Grind AddCommMonoid AddCommGroup
noncomputable section

variable {d n k : Nat}
theorem coeff_multiple {x : M d} {h : Nat}
    (low : ∀ m j, m<h → x.atN m j=0) : Multiple h x := by
  let z : M d := ⟨fun m=>x.atN (m+h), by
    obtain ⟨k,hk⟩ := x.law
    refine ⟨k,fun m hm=>?_⟩
    change x.atN (m+1+h)=fun _=>0
    exact (show x.atN (m+h+1)=fun _=>0 from hk _ (by omega)) |> fun e=>by simpa only [Nat.add_right_comm] using e⟩
  refine ⟨z,?_⟩
  apply PresentationModel.ext; intro m; funext j
  rw [power_at]
  by_cases le:h≤m
  · rw [if_pos le]
    change x.atN m j=x.atN (m-h+h) j
    rw [Nat.sub_add_cancel le]
  · rw [if_neg le]
    exact low _ _ (by omega)

theorem factor_basis {d e h : Nat} (F : Hom (M d) (M e))
    (low : ∀ i j m, m<h → (F (WeightedPresentation.e i)).atN m j=0) :
    ∃ B : Hom (M d) (M e), F=((M e).power h).comp B := by
  let build (i : Fin d) := coeff_multiple (x:=F (WeightedPresentation.e i)) (h:=h) (fun m j hm=>low i j m hm)
  let B := extendBasis (basis (Z d)) (fun i=>Classical.choose (build i))
  refine ⟨B,?_⟩
  apply (basis (Z d)).unique; intro i
  change F (WeightedPresentation.e i)=(M e).power h (B (WeightedPresentation.e i))
  rw [show B (WeightedPresentation.e i)=Classical.choose (build i) from extendBasis_gen _ _ _]
  exact Classical.choose_spec (build i)

theorem pow_deep {d e h : Nat} (F : Hom (M d) (M e)) :
    Deep h (((M e).power h).comp F) := fun x=>⟨F x,rfl⟩

theorem scalar_eq : scalar=WeightedPresentation.e (0:Fin 1) := by
  apply PresentationModel.ext; intro m; funext j
  rw [show j=0 by omega,e_coeff]
  simp [scalar]

theorem old_unit (i : Fin d) : ins (.old i) scalar = ((WeightedPresentation.e i : M d),0,0) := by
  apply Stream.inj; funext j m
  rw [ins_unit]
  cases j
  · change LayerSymbol.Poly.unit (Idx.old i) Idx.a m=0
    simp [LayerSymbol.Poly.unit]
  · change LayerSymbol.Poly.unit (Idx.old i) Idx.b m=0
    simp [LayerSymbol.Poly.unit]
  · rename_i j
    change LayerSymbol.Poly.unit (Idx.old i) (Idx.old j) m=(WeightedPresentation.e i : M d).atN m j
    rw [e_coeff]; simp [LayerSymbol.Poly.unit,eq_comm]

theorem mark_unit : ins (Idx.a : Idx d) scalar = ((0:M d),scalar,0) := rfl
theorem dummy_unit : ins (Idx.b : Idx d) scalar = ((0:M d),0,scalar) := rfl

theorem pack_unit (i : Idx d) :
    pack d (ins i scalar)=WeightedPresentation.e (number i) := by
  apply PresentationModel.ext; intro m; funext j
  change code (ins i scalar) (SeriesSlot.position j) m=_
  rw [ins_unit,e_coeff]
  have h : number i=j ↔ i=SeriesSlot.position j := by
    constructor
    · intro he; simpa only [pos_number] using congrArg (SeriesSlot.position (d:=d)) he
    · intro he; rw [he,number_pos]
  simp [LayerSymbol.Poly.unit,h,eq_comm,and_comm]

theorem unpack_unit (i : Idx d) :
    unpack d (WeightedPresentation.e (number i))=ins i scalar := by
  rw [←pack_unit,unpackPack]

/-- A board map is determined by the single constant polynomial at
each of its coordinate positions. -/
theorem board_ext {W : Space} {f g : Hom (Board d) W}
    (h : ∀ i : Idx d, f (ins i scalar)=g (ins i scalar)) : f=g := by
  have E : f.comp (unpack d)=g.comp (unpack d) := by
    apply (basis (Z (d+2))).unique; intro i
    change f (unpack d (WeightedPresentation.e i))=g (unpack d (WeightedPresentation.e i))
    rw [←number_pos i,unpack_unit]
    exact h _
  apply Shear.ext; intro z
  have e := congrArg (fun (u : Hom (M (d+2)) W)=>u (pack d z)) E
  simpa only [Hom.comp_fn,unpackPack] using e

structure Order (d : Nat) where
  P : Auto (Board d)
  i : Idx d → Idx d
  j : Idx d → Idx d
  ij : ∀ l, i (j l)=l
  ji : ∀ l, j (i l)=l
  coord : Permutes P i

variable {W : Space} {A : Counts (d+2)} (G : Data (lab A))
    (I : Identification (limit G.graph) W) (O : Order d)

def localRel : Hom (Board d) (Board d) :=
  O.P.g.comp ((boardPresentation G I).F.comp O.P.f)

def index (i : Idx d) := number (O.i i)

theorem index_ne {i j : Idx d} (h : i≠j) : index O i≠index O j := by
  intro eq; apply h
  have eg := congrArg (SeriesSlot.position (d:=d)) eq
  unfold index at eg
  rw [pos_number,pos_number] at eg
  have h' := congrArg O.j eg
  simpa only [O.ji] using h'

theorem perm_unit (i : Idx d) : O.P.f (ins i scalar)=ins (O.i i) scalar := by
  apply Stream.inj
  funext j m
  rw [←O.ij j,O.coord,ins_unit,ins_unit]
  have he : O.i (O.j j)=O.i i ↔ O.j j=i := by
    constructor
    · intro h; simpa only [O.ji] using congrArg O.j h
    · exact congrArg O.i
  simp only [LayerSymbol.Poly.unit,he]

theorem local_coeff (good : Good A) (i j : Idx d) (m : Nat) :
    code (localRel G I O (ins i scalar)) j m =
      if m=0 then (if i=j then 1 else 0)
      else -A ⟨index O i,index O j,m-1⟩ := by
  have a : ∀ z, code (O.P.g z) j=code z (O.i j) := by
    intro z; rw [←O.coord (O.P.g z),O.P.right]
  change code (O.P.g (unpack d (relation G (pack d (O.P.f (ins i scalar)))))) j m=_
  rw [a,perm_unit,pack_unit]
  change code (unpackAt (relation G (WeightedPresentation.e (index O i)))) (O.i j) m=_
  rw [codeUnpack]
  cases m with
  | zero =>
    rw [if_pos rfl,weighted_coefficient_zero]
    change (if index O i=index O j then 1 else 0)=(if i=j then 1 else 0)
    by_cases h : i=j
    · subst j; rw [if_pos rfl,if_pos rfl]
    · rw [if_neg (index_ne O h),if_neg h]
  | succ m =>
    rw [if_neg (by omega),weighted_coefficient_positive G _ _ _ good]
    rfl

def corePart : Hom (M d) (M d) := (Recut.core (M d) T).comp ((localRel G I O).comp (insC (M d) T))
def exitPart : Hom T (M d) := ((Recut.core (M d) T).comp ((localRel G I O).comp (insM (M d) T))).minus
def entryPart : Hom (M d) T := ((Recut.mark (M d) T).comp ((localRel G I O).comp (insC (M d) T))).minus
def selfPart : Hom T T := (Hom.ident T).plus ((Recut.mark (M d) T).comp ((localRel G I O).comp (insM (M d) T))).minus

def selfTail (l : Nat) : Hom T T := (selfPart G I O).plus (T.power l).minus

/-- All short incident coefficients at the selected mark have the
required shape. The dummy coordinate is an unused vertex. -/
structure Sparse (A : Counts (d+2)) (O : Order d) (l k : Nat) : Prop where
  outLong : ∀ i : Fin d, ∀ m, m+1<k → A ⟨index O .a,index O (.old i),m⟩=0
  inLong : ∀ i : Fin d, ∀ m, m+1<l+k → A ⟨index O (.old i),index O .a,m⟩=0
  principal : A ⟨index O .a,index O .a,l-1⟩=1
  selfOther : ∀ m, m+1<2*l → m+1≠l → A ⟨index O .a,index O .a,m⟩=0
  dummyOut : ∀ i m, A ⟨index O .b,index O i,m⟩=0
  dummyIn : ∀ i m, A ⟨index O i,index O .b,m⟩=0

theorem core_norm : Delayed 1 (corePart G I O) := by
  intro c
  have P := (boardPresentation G I).normalized (O.P.f (insC (M d) T c))
  have X := map_cong O.P.g P
  rw [O.P.left] at X
  have Y := map_cong (Recut.core (M d) T) X
  exact Y

theorem exit_coeff (good : Good A) (i : Fin d) (m : Nat) :
    (exitPart G I O scalar).atN m i =
      if m=0 then 0 else A ⟨index O .a,index O (.old i),m-1⟩ := by
  have h := local_coeff G I O good .a (.old i) m
  rw [mark_unit] at h
  change -code (localRel G I O (0,scalar,0)) (.old i) m=_
  rw [h]
  split <;> simp

theorem entry_coeff (good : Good A) (i : Fin d) (m : Nat) :
    (entryPart G I O (WeightedPresentation.e i)).atN m 0 =
      if m=0 then 0 else A ⟨index O (.old i),index O .a,m-1⟩ := by
  have h := local_coeff G I O good (.old i) .a m
  rw [old_unit] at h
  change -code (localRel G I O (WeightedPresentation.e i,0,0)) .a m=_
  rw [h]
  split <;> simp

theorem self_coeff (good : Good A) (m : Nat) :
    (selfPart G I O scalar).atN m 0 =
      if m=0 then 0 else A ⟨index O .a,index O .a,m-1⟩ := by
  have h := local_coeff G I O good .a .a m
  rw [mark_unit] at h
  change scalar.atN m 0 + -code (localRel G I O (0,scalar,0)) .a m=_
  rw [h]
  by_cases t:m=0 <;> simp [scalar,t]

theorem tail_coeff (good : Good A) (l m : Nat) :
    (selfTail G I O l scalar).atN m 0 =
      (if m=0 then 0 else A ⟨index O .a,index O .a,m-1⟩) -
      (if m=l then 1 else 0) := by
  change (selfPart G I O scalar).atN m 0 + -((T.power l scalar).atN m 0)=_
  rw [self_coeff G I O good,power_at,sub_eq_add_neg]
  by_cases h:l≤m
  · rw [if_pos h]
    change _ + -(if m-l=0 then (1:Int) else 0)=_
    simp only [show m-l=0 ↔ m=l by omega]
  · rw [if_neg h,if_neg (show ¬m=l by omega)]

theorem exit_deep {l : Nat} (good : Good A) (sparse : Sparse A O l k) :
    Deep k (exitPart G I O) := by
  obtain ⟨F,hF⟩ := factor_basis (h:=k) (exitPart G I O) (by
    intro i j m hm
    rw [show i=0 by omega,←scalar_eq,exit_coeff G I O good]
    cases m with
    | zero => rfl
    | succ m => rw [if_neg (by omega)]; exact sparse.outLong j m hm)
  rw [hF]
  exact pow_deep _

theorem entry_factor {l : Nat} (good : Good A) (sparse : Sparse A O l k) :
    ∃ y : Hom (M d) T, Deep k y ∧
        entryPart G I O = (T.power l).comp y := by
  obtain ⟨F,hF⟩ := factor_basis (h:=l+k) (entryPart G I O) (by
    intro i j m hm
    rw [show j=0 by omega,entry_coeff G I O good]
    cases m with
    | zero => rfl
    | succ m => rw [if_neg (by omega)]; exact sparse.inLong i m hm)
  refine ⟨(T.power k).comp F,pow_deep _,?_⟩
  rw [hF]
  apply Shear.ext; intro x
  exact DirectCut.power_add T l k (F x)

theorem self_factor {l : Nat} (positive : 0<l) (good : Good A) (sparse : Sparse A O l k) :
    ∃ f : Hom T T, Delayed l f ∧ selfPart G I O = (T.power l).comp f := by
  obtain ⟨F,hF⟩ := factor_basis (h:=2*l) (selfTail G I O l) (by
    intro i j m hm
    rw [show i=0 by omega,show j=0 by omega,←scalar_eq,tail_coeff G I O good]
    by_cases eq:m=l
    · rw [eq,if_pos rfl,if_neg (by omega),sparse.principal]; omega
    · rw [if_neg eq]
      cases m with
      | zero => rfl
      | succ m =>
        rw [if_neg (by omega),show m+1-1=m by omega,sparse.selfOther m hm eq]
        rfl)
  let f := (Hom.ident T).plus ((T.power l).comp F)
  refine ⟨f,?_,?_⟩
  · intro z; refine ⟨F z,?_⟩
    change z + T.power l (F z) - z = _
    rw [add_comm z,add_sub_cancel]
  · apply Shear.ext; intro z
    have e := congrArg (fun (u : Hom T T)=>u z) hF
    change selfPart G I O z + -(T.power l z)=T.power (2*l) (F z) at e
    have X := congrArg (fun x:T=>x+T.power l z) e
    change (selfPart G I O z + -(T.power l z))+T.power l z =
      T.power (2*l) (F z)+T.power l z at X
    rw [add_assoc,neg_add_cancel,add_zero] at X
    change selfPart G I O z=T.power l (z+T.power l (F z))
    rw [Hom.add,←DirectCut.power_add,show l+l=2*l by omega,add_comm]
    exact X

theorem dummy_row {l : Nat} (good : Good A) (sparse : Sparse A O l k) (i : Idx d) :
    (localRel G I O (ins i scalar)).2.2=if i=.b then scalar else 0 := by
  apply PresentationModel.ext; intro m; funext j
  rw [show j=0 by omega]
  change code (localRel G I O (ins i scalar)) .b m=_
  rw [local_coeff G I O good]
  by_cases nz:m=0 <;> by_cases ib:i=.b
  · rw [if_pos ib,if_pos nz,if_pos ib]
    simp [scalar,nz]
  · rw [if_neg ib,if_pos nz,if_neg ib]; rfl
  · simp only [if_pos ib,sparse.dummyIn,Int.neg_zero,scalar,nz,if_false]
  · simp only [if_neg ib,if_neg nz,sparse.dummyIn,Int.neg_zero]; rfl

theorem dummy_column {l : Nat} (good : Good A) (sparse : Sparse A O l k) :
    localRel G I O (ins .b scalar)=ins .b scalar := by
  apply Stream.inj; funext j m
  rw [local_coeff G I O good,ins_unit]
  by_cases nz:m=0 <;> by_cases jb:j=.b
  · subst j; simp [LayerSymbol.Poly.unit,nz]
  · simp [LayerSymbol.Poly.unit,nz,jb,Ne.symm jb]
  · rw [if_neg nz,sparse.dummyOut,Int.neg_zero]; simp [LayerSymbol.Poly.unit,nz]
  · rw [if_neg nz,sparse.dummyOut,Int.neg_zero]; simp [LayerSymbol.Poly.unit,nz]

theorem old_matrix {l : Nat} (good : Good A) (sparse : Sparse A O l k)
    (y : Hom (M d) T) (f : Hom T T)
    (hy : entryPart G I O=(T.power l).comp y)
    (hf : selfPart G I O=(T.power l).comp f) :
    localRel G I O=DirectCut.src (corePart G I O) (exitPart G I O) y l f := by
  apply board_ext; intro i
  cases i with
  | old i =>
    have dummy := dummy_row G I O good sparse (.old i)
    rw [old_unit,if_neg (show (Idx.old i : Idx d) ≠ .b by intro h; contradiction)] at dummy
    rw [old_unit,DirectCut.src,eval_matrix,eval_q]
    simp only [Hom.zero,neg_zero,add_zero,zero_add]
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · change (localRel G I O (WeightedPresentation.e i,0,0)).2.1= -((T.power l).comp y (WeightedPresentation.e i))
        rw [←hy]
        change _= - -(localRel G I O (WeightedPresentation.e i,0,0)).2.1
        rw [neg_neg]
      · exact dummy
  | a =>
    have dummy := dummy_row G I O good sparse .a
    rw [mark_unit,if_neg (show (Idx.a : Idx d) ≠ .b by intro h; contradiction)] at dummy
    rw [mark_unit,DirectCut.src,eval_matrix,eval_q]
    simp only [Hom.zero,neg_zero,add_zero,zero_add]
    apply Prod.ext
    · change _= - -(localRel G I O (0,scalar,0)).1
      rw [neg_neg]
    · apply Prod.ext
      · change (localRel G I O (0,scalar,0)).2.1=scalar+ -T.power l (f scalar)
        rw [←show selfPart G I O scalar=T.power l (f scalar) from congrArg (fun (u : Hom T T)=>u scalar) hf]
        change (localRel G I O (0,scalar,0)).2.1 =
          scalar + -(scalar + -(localRel G I O (0,scalar,0)).2.1)
        rw [neg_add,neg_neg,←add_assoc,add_neg_cancel,zero_add]
      · exact dummy
  | b =>
    rw [dummy_column G I O good sparse,dummy_unit,DirectCut.src,eval_matrix,eval_q]
    simp only [Hom.zero,neg_zero,add_zero]

theorem index_surj : Function.Surjective (index O) := by
  intro i
  refine ⟨O.j (SeriesSlot.position i),?_⟩
  unfold index
  rw [O.ij,number_pos]

theorem sparse_entrance {l : Nat} (sparse : Sparse A O l k) :
    ∀ j : Edge (d+2), j.src≠index O .a → j.dst=index O .a →
      0<A j → l≤j.extra+1 := by
  intro j hs hd pos
  obtain ⟨i,hi⟩ := index_surj O j.src
  have he : j=⟨index O i,index O .a,j.extra⟩ := Edge.ext hi.symm hd rfl
  rw [he] at pos hs
  cases i with
  | a => exact False.elim (hs rfl)
  | b =>
    rw [sparse.dummyOut] at pos; omega
  | old i =>
    apply Nat.le_of_not_gt
    intro h
    rw [sparse.inLong i _ (by omega)] at pos
    omega

/-- A geometrically prepared mark supplies the exact old and new
charts of the low-layer cancellation theorem. All maps and all
relabelings occur at unit time. -/
theorem prepared_charts (good : Good A) (sparse : Sparse A O (n+2) k)
    (cover : ∀ (i : Fin (d+2)) (s : Nat),
      (∃ (x : Point G.graph) (b : Letter A), starts (toSeq G.V G.N x)
          s b ∧ b.edge.src=i) ∨ (∀ j n, A ⟨i,j,n⟩=0)) :
    ∃ (L : Loop d n k) (entrance : ∀ j : Edge (d+2), j.src≠number (L.i .a) →
      j.dst=number (L.i .a) → 0<A j → n+2≤j.extra+1),
      L.Charts (boardPresentation G I) (cutFamily G I L entrance) := by
  obtain ⟨y,dy,hy⟩ := entry_factor G I O good sparse
  obtain ⟨f,df,hf⟩ := self_factor G I O (by omega) good sparse
  let L : Loop d n k := {
    p := O.P
    i := O.i
    j := O.j
    ij := O.ij
    ji := O.ji
    coord := O.coord
    C := corePart G I O
    x := exitPart G I O
    y := y
    f := f
    core := core_norm G I O
    entrance := exit_deep G I O good sparse
    exitDelay := dy
    selfDelay := df }
  have old := old_matrix G I O good sparse y f hy hf
  have oldeq (z : Board d) : (boardPresentation G I).F (L.p.f z)=L.p.f (L.before z) := by
    have e := congrArg (fun (f : Hom (Board d) (Board d))=>L.p.f (f z)) old
    change O.P.f (O.P.g ((boardPresentation G I).F (O.P.f z)))=L.p.f (L.before z) at e
    simpa only [O.P.right] using e
  have ent : ∀ j : Edge (d+2), j.src≠number (L.i .a) →
      j.dst=number (L.i .a) → 0<A j → n+2≤j.extra+1 := sparse_entrance O sparse
  exact ⟨L,ent,physical_charts G I L ent good oldeq cover⟩

#print axioms prepared_charts
#print axioms self_factor
end
end SFTDimension.WeightedPresentation
