import SFTDimension.RotorBoardPhysical
import SFTDimension.EmbeddedPeriodicSG
import SFTDimension.PhysicalCountdownLow

/-! Rotation of a single isolated countdown chain while all other
components, including arbitrary parallel-edge shifts, remain fixed. -/
namespace SFTDimension.IsolatedRotorExtension
open Rectangle UnitPhase PrivateUnit Bipartite Signed Signed.Countdown PhysicalCountdown RotorBoardFactor
open PeriodBound Periodic PeriodicAction
noncomputable section
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000

private theorem unique_middle {e : Nat} {R S : Mat e e} {i j k : Fin e}
    (other : ∀ l,l≠k→mult R i l*mult S l j=0) : tiles R S i j=Bipartite.row R S i j k := by
  have empty (l : Fin e) (h:l≠k) : Bipartite.row R S i j l=[] := by
    apply List.length_eq_zero_iff.mp
    rw [row_size,other l h]
  unfold tiles
  have aux (L : List (Fin e)) (nd : L.Nodup) (hk:k∈L) : L.flatMap (Bipartite.row R S i j)=Bipartite.row R S i j k := by
    induction L with
    | nil=>simp at hk
    | cons l L ih=>
      obtain ⟨hl,hd⟩:=List.nodup_cons.mp nd
      by_cases q:l=k
      · subst l
        rw [List.flatMap_cons,show L.flatMap (Bipartite.row R S i j)=[] from by
            apply List.flatMap_eq_nil_iff.mpr
            intro i hi; exact empty i (fun q=>hl (q ▸ hi)),List.append_nil]
      · rw [List.flatMap_cons,empty l q,List.nil_append]
        exact ih hd ((List.mem_cons.mp hk).resolve_left (Ne.symm q))
  exact aux _ ((by rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]; simp; intros; omega)) (List.mem_finRange _)

private theorem unpack_left_copy {e : Nat} {R S A : Mat e e} (rs : R.thenM S=A)
    (x : Arrow A) (k : Fin e) (one : mult R x.src k=1)
    (other : ∀ l,l≠k→mult R x.src l*mult S l x.dst=0) :
    (unpack rs x).right.copy.val=x.copy.val := by
  have rows:=unique_middle other
  let r0 : Fin (mult R x.src k):=⟨0,by omega⟩
  have fr : List.finRange (mult R x.src k)=[r0] := by
    apply List.ext_getElem
    · simp [one]
    · intro i hi hi'
      have hz : i=0 := by simpa using hi'
      subst i
      apply Fin.ext; simp [r0]
  have roweq : Bipartite.row R S x.src x.dst k=(List.finRange (mult S k x.dst)).map (fixed R S x.src x.dst k r0) := by
    unfold Bipartite.row; rw [fr]; simp
  have len : x.copy.val<(List.finRange (mult S k x.dst)).length := by
    have e:=tiles_size rs x.src x.dst
    rw [rows,roweq,List.length_map] at e
    rw [e]; exact x.copy.isLt
  have h : unpack rs x=(fixed R S x.src x.dst k r0 ((List.finRange (mult S k x.dst))[x.copy.val])) := by
    unfold unpack
    simp only [rows,roweq,List.getElem_map]
  rw [h]; simp [fixed]

private theorem unpack_right_copy {e : Nat} {R S A : Mat e e} (rs : R.thenM S=A)
    (x : Arrow A) (k : Fin e) (one : mult S k x.dst=1)
    (other : ∀ l,l≠k→mult R x.src l*mult S l x.dst=0) :
    (unpack rs x).left.copy.val=x.copy.val := by
  have rows:=unique_middle other
  let s0 : Fin (mult S k x.dst):=⟨0,by omega⟩
  have fr : List.finRange (mult S k x.dst)=[s0] := by
    apply List.ext_getElem
    · simp [one]
    · intro i hi hi'
      have hz : i=0 := by simpa using hi'
      subst i
      apply Fin.ext; simp [s0]
  have roweq : Bipartite.row R S x.src x.dst k=(List.finRange (mult R x.src k)).map (fun r=>fixed R S x.src x.dst k r s0) := by
    unfold Bipartite.row; rw [fr]
    induction List.finRange (mult R x.src k) with
    | nil=>rfl
    | cons i l ih=>simp at ih; simp [ih]
  have len : x.copy.val<(List.finRange (mult R x.src k)).length := by
    have e:=tiles_size rs x.src x.dst
    rw [rows,roweq,List.length_map] at e
    rw [e]; exact x.copy.isLt
  have h : unpack rs x=(fixed R S x.src x.dst k ((List.finRange (mult R x.src k))[x.copy.val]) s0) := by
    unfold unpack
    simp only [rows,roweq,List.getElem_map]
  rw [h]; simp [fixed]

variable {d H : Nat} (pos : 0<H) (r : Fin d→Fin d→Fin H→Nat) (a : Fin d)

def Isolated (m : Nat) : Prop := ∀ i j h,i=a ∨ j=a→r i j h=if i=j ∧ h.val+1=m then 1 else 0
variable {m : Nat}

theorem row_support (iso : Isolated r a m) {u v : Index d H}
    (cross : (chain pos u=a ∧ chain pos v≠a) ∨ (chain pos u≠a ∧ chain pos v=a)) :
    A pos r (unitVec u) v=0 := by
  rw [←mult_cast,mult_graph,entries]
  have neq : chain pos u≠chain pos v := by
    intro eq
    rcases cross with ⟨x,y⟩|⟨x,y⟩
    · exact y (eq.symm.trans x)
    · exact x (eq.trans y)
  split
  · rw [iso _ _ _ (by rcases cross with ⟨h,_⟩|⟨_,h⟩; exact .inr h; exact .inl h)]
    simp [Ne.symm neq]
  · simp [neq]

theorem chain_iff (iso : Isolated r a m) (x : Arrow (A pos r)) :
    chain pos x.src=a ↔ chain pos x.dst=a := by
  have nz : A pos r (unitVec x.src) x.dst≠0 := by rw [←mult_cast]; have := x.copy.isLt; omega
  constructor
  · intro h; apply Classical.byContradiction; intro g; exact nz (row_support pos r a iso (.inl ⟨h,g⟩))
  · intro h; apply Classical.byContradiction; intro g; exact nz (row_support pos r a iso (.inr ⟨g,h⟩))

theorem rs_iso (iso : Isolated r a m) : (R pos r a).thenM (S pos r a)=A pos r := by
  apply Mat.ext;apply funext;apply Mat.by_rows
  intro u
  change S pos r a (R pos r a (unitVec u))=A pos r (unitVec u)
  rw [R_unit]
  by_cases q:chain pos u=a
  · rw [if_pos q]
    apply selectRows_identity
    intro v hv
    exact row_support pos r a iso (.inl ⟨q,by simpa [selected] using hv⟩)
  · rw [if_neg q,S_unit,if_neg q]

theorem sr_iso (iso : Isolated r a m) : (S pos r a).thenM (R pos r a)=A pos r := by
  apply Mat.ext;apply funext;apply Mat.by_rows
  intro u
  change R pos r a (S pos r a (unitVec u))=A pos r (unitVec u)
  rw [S_unit]
  by_cases q:chain pos u=a
  · rw [if_pos q,R_unit,if_pos q]
  · rw [if_neg q]
    apply selectRows_identity
    intro v hv
    exact row_support pos r a iso (.inr ⟨q,by simpa [selected] using hv⟩)
def rotation (iso : Isolated r a m) : BlockIso (A pos r) (A pos r) := elementary (rs_iso pos r a iso) (sr_iso pos r a iso)

theorem point_chain (iso : Isolated r a m) (x : Point (A pos r)) (i : Int) :
    chain pos (x.word i).src=a ↔ chain pos (x.word 0).src=a := by
  have step (i : Int) : chain pos (x.word (i+1)).src=a ↔ chain pos (x.word i).src=a := by
    rw [←x.next]; exact (chain_iff pos r a iso (x.word i)).symm
  have p (n:Nat) : chain pos (x.word (n:Int)).src=a ↔ chain pos (x.word 0).src=a := by
    induction n with
    | zero=>rfl
    | succ n ih=>rw [show ((n+1:Nat):Int)=(n:Int)+1 by omega,step,ih]
  have q (n:Nat) : chain pos (x.word (-(n:Int))).src=a ↔ chain pos (x.word 0).src=a := by
    induction n with
    | zero=>rfl
    | succ n ih=>
      have h:=step (-((n+1:Nat):Int))
      rw [show -((n+1:Nat):Int)+1=-(n:Int) by omega,ih] at h
      exact h.symm
  cases i with
  | ofNat n=>exact p n
  | negSucc n=>exact q (n+1)

private theorem R_iff (iso : Isolated r a m) (x : Arrow (R pos r a)) :
    chain pos x.src=a ↔ chain pos x.dst=a := by
  have nz := mult_cast (R pos r a) x.src x.dst
  rw [R_unit] at nz
  by_cases q:chain pos x.src=a
  · rw [if_pos q] at nz
    refine ⟨fun _=>?_,fun _=>q⟩
    apply Classical.byContradiction
    intro no
    rw [row_support pos r a iso (.inl ⟨q,no⟩)] at nz
    have := x.copy.isLt; omega
  · rw [if_neg q] at nz
    have e : x.src=x.dst := by
      apply Classical.byContradiction; intro no
      rw [unitVec,if_neg no] at nz
      have := x.copy.isLt;omega
    rw [e] at q ⊢

private theorem selected_arrow_eq (iso : Isolated r a m) (e f : Arrow (A pos r))
    (q:chain pos e.src=a) (src:e.src=f.src) (dst:e.dst=f.dst) : e=f := by
  apply arrow_ext pos r src dst
  have le : mult (A pos r) e.src e.dst≤1 := by
    rw [mult_graph,entries]
    split
    · rw [iso _ _ _ (.inr q)]; split <;> omega
    · split <;> omega
  have l:=e.copy.isLt
  have t : f.copy.val<mult (A pos r) e.src e.dst := Nat.lt_of_lt_of_eq f.copy.isLt (by rw [src,dst])
  omega

private theorem R_off (u v : Index d H) (q:chain pos u≠a) :
    mult (R pos r a) u v=if u=v then 1 else 0 := by
  unfold mult; rw [R_unit,if_neg q]; simp [unitVec]; split <;> rfl

private theorem S_off (iso : Isolated r a m) (u v : Index d H) (q:chain pos u≠a) (hv:chain pos v=a) :
    mult (S pos r a) u v=0 := by
  unfold mult; rw [S_unit,if_neg q,row_support pos r a iso (.inr ⟨q,hv⟩)]; rfl

theorem rotation_act (iso : Isolated r a m) (x : Point (A pos r)) :
    (rotation pos r a iso).act x=if chain pos (x.word 0).src=a then x.shift 1 else x := by
  apply Point.ext;funext i
  let rs0:=rs_iso pos r a iso
  let sr0:=sr_iso pos r a iso
  let u:=unpack rs0 (x.word i)
  let v:=unpack rs0 (x.word (i+1))
  have us:= (fields rs0 (x.word i)).1
  have ud:= (fields rs0 (x.word i)).2
  have vs:= (fields rs0 (x.word (i+1))).1
  have vd:= (fields rs0 (x.word (i+1))).2
  change u.left.src=(x.word i).src at us
  change u.right.dst=(x.word i).dst at ud
  change v.left.src=(x.word (i+1)).src at vs
  change v.right.dst=(x.word (i+1)).dst at vd
  let b : Tile (S pos r a) (R pos r a) := ⟨u.right,v.left,ud.trans ((x.next i).trans vs.symm)⟩
  have eq : ((rotation pos r a iso).act x).word i=pack sr0 b := rfl
  rw [eq]
  have src : (pack sr0 b).src=u.right.src := rfl
  have dst : (pack sr0 b).dst=v.left.dst := rfl
  have c1:=point_chain pos r a iso x i
  have c2:=point_chain pos r a iso x (i+1)
  by_cases q:chain pos (x.word 0).src=a
  · rw [if_pos q]
    have u1 : chain pos u.right.src=a := by rw [←u.ok]; apply (R_iff pos r a iso u.left).mp; rw [us];exact c1.mpr q
    have v1 : chain pos v.right.src=a := by rw [←v.ok]; apply (R_iff pos r a iso v.left).mp; rw [vs];exact c2.mpr q
    have u2:=S_is_identity pos r a u.right u1
    have v2:=S_is_identity pos r a v.right v1
    apply selected_arrow_eq pos r a iso _ _ (by rw [src]; exact u1)
    · rw [src,u2,ud,x.next];change (x.word (i+1)).src=(x.word (1+i)).src;rw [Int.add_comm]
    · rw [dst,v.ok,v2,vd];change (x.word (i+1)).dst=(x.word (1+i)).dst;rw [Int.add_comm]
  · rw [if_neg q]
    have x1 : chain pos (x.word i).src≠a:=fun h=>q (c1.mp h)
    have u1 : chain pos u.left.src≠a := by rw [us];exact x1
    have v1 : chain pos v.left.src≠a := by rw [vs];exact fun h=>q (c2.mp h)
    have u2:=R_is_identity pos r a u.left u1
    have v2:=R_is_identity pos r a v.left v1
    have hsrc : (pack sr0 b).src=(x.word i).src := by rw [src,←u.ok,←u2,us]
    have hdst : (pack sr0 b).dst=(x.word i).dst := by rw [dst,←v2,vs,←x.next]
    apply arrow_ext pos r hsrc hdst
    have h1 := unpack_left_copy rs0 (x.word i) (x.word i).src (by rw [R_off pos r a _ _ x1,if_pos rfl])
      (fun l hl=>by rw [R_off pos r a _ _ x1,if_neg (Ne.symm hl),Nat.zero_mul])
    change u.right.copy.val=(x.word i).copy.val at h1
    have h2 := unpack_right_copy sr0 (pack sr0 b) (pack sr0 b).dst (by
        rw [R_off pos r a _ _ (by rw [dst,←v2];exact v1),if_pos rfl])
      (fun l hl=>by
        by_cases c:chain pos l=a
        · rw [S_off pos r a iso _ _ (by rw [hsrc];exact x1) c,Nat.zero_mul]
        · rw [R_off pos r a _ _ c,if_neg hl,Nat.mul_zero])
    rw [unpack_pack] at h2
    exact h2.symm.trans h1

def onlyDuration (m : Nat) (i : Fin d) : Nat := if i=a then m else 0
abbrev G0 (m : Nat) := RotorBoard.G pos (onlyDuration a m)

def keep (x : Arrow (A pos r)) : Bool := decide (chain pos x.src=a ∨ level pos x.src≠0)

private theorem embed_exists (iso : Isolated r a m) :
    ∃ E : Embed (G0 pos a m) (A pos r), E.keep=keep pos r a := by
  apply submatrix
  intro i j
  rw [Signed.arrows,List.filter_map]
  change mult (G0 pos a m) i j=(((List.finRange (mult (A pos r) i j)).filter (fun _=>decide (chain pos i=a ∨ level pos i≠0))).map (fun c=>(⟨i,j,c⟩:Arrow (A pos r)))).length
  rw [List.length_map]
  by_cases q:chain pos i=a ∨ level pos i≠0
  · rw [List.filter_eq_self.mpr (by intro l hl; simp [q]),List.length_finRange]
    rw [mult_graph,mult_graph,entries,entries]
    by_cases h:level pos i=0
    · rw [if_pos h,if_pos h]
      have c : chain pos i=a := q.resolve_right (by simp [h])
      rw [iso _ _ _ (.inr c)]
      by_cases hj:chain pos j=chain pos i
      · simp [RotorBoard.r,onlyDuration,c,hj.trans c]
      · simp [RotorBoard.r,onlyDuration,hj]
    · rw [if_neg h,if_neg h]
  · rw [List.filter_eq_nil_iff.mpr (by intro l hl; simp [q]),List.length_nil]
    rw [mult_graph,entries,if_pos (by apply Classical.byContradiction; intro z; exact q (.inr z))]
    have no : chain pos i≠a:=fun h=>q (.inl h)
    simp [RotorBoard.r,onlyDuration,no]
    intro eq
    have he : chain pos j≠a:=fun h=>no (eq.symm.trans h)
    simp [he]

private theorem source_selected (x : Point (G0 pos a m)) : chain pos (x.word 0).src=a := by
  obtain ⟨nm,t,rfl⟩:=RotorBoard.classify pos (onlyDuration a m) x
  rw [RotorBoard.point_chain]
  have z := (RotorBoard.name_info (onlyDuration a m) nm).2.1
  unfold onlyDuration at z
  split at z
  · assumption
  · omega

private def indexEmbed {A B : Mat (d*H) (d*H)} (E : Embed A B) (n : Nat) (p : PeriodicAction.Index A n) : PeriodicAction.Index B n :=
  locate ((E.least_iff _).mpr (OrbitCount.decode A n p).property)

private theorem indexDecode {A B : Mat (d*H) (d*H)} (E : Embed A B) (n : Nat) (p : PeriodicAction.Index A n) :
    (OrbitCount.decode B n (indexEmbed E n p)).val=E.point (OrbitCount.decode A n p).val := located _

private theorem actionDecode {A : Mat (d*H) (d*H)} (F : BlockIso A A) (n : Nat) (p : PeriodicAction.Index A n) :
    (OrbitCount.decode A n ((action F n).act p)).val=F.act (OrbitCount.decode A n p).val := by
  have t := action_spec F n p
  have e : count_eq F n=rfl := Subsingleton.elim _ _
  rw [e] at t
  exact t

private theorem count0 {e : Nat} (A : Mat e e) : OrbitCount.count A 0=0 := by
  unfold OrbitCount.count OrbitCount.reps
  rw [show OrbitCount.points A 0=[] from List.eq_nil_iff_forall_not_mem.mpr (fun x hx=>by have := (OrbitCount.mem_points.mp hx).1;omega)]
  rfl

theorem rotor_sg (iso : Isolated r a m) (hm : 1<m) (fit : m≤H) (n : Nat) (hn : 0<n) :
    sg (action (rotation pos r a iso)) n=if n=m then 1 else 0 := by
  obtain ⟨E,keep_eq⟩:=embed_exists pos r a iso
  let D:=onlyDuration a m
  let G:=RotorBoard.G pos D
  let R0:=RotorBoard.rotate pos D a
  have unique : ∀ i j,0<D i→D i=D j→i=j := by
    intro i j p e
    have hi:i=a := by apply Classical.byContradiction; intro h; simp [D,onlyDuration,h] at p
    have hj:j=a := by apply Classical.byContradiction; intro h; simp [D,onlyDuration,hi,h] at e; omega
    exact hi.trans hj.symm
  have length : D a=m := by simp [D,onlyDuration]
  have inner : ∀ x : Point G, (rotation pos r a iso).act (E.point x)=E.point (R0.act x) := by
    intro x
    have h := source_selected pos a x
    rw [rotation_act,if_pos (show chain pos ((E.point x).word 0).src=a from by change chain pos (E.arrow (x.word 0)).src=a;rw [E.src]; exact h)]
    unfold R0
    rw [RotorBoard.rotate,RotorBoardFactor.rotation_act _ _ _ (RotorBoard.single D),if_pos h,E.shift]
  let incl := indexEmbed E
  have inj : ∀ j,Function.Injective (incl j) := by
    intro j p q e
    apply OrbitCount.decode_injective G j
    apply Subtype.ext; apply E.point_inj
    change indexEmbed E j p=indexEmbed E j q at e
    rw [←indexDecode E j p,←indexDecode E j q,e]
  have comm : ∀ j p,incl j (step p)=step (incl j p) := by
    intro j p
    apply OrbitCount.decode_injective (A pos r) j;apply Subtype.ext
    unfold incl
    rw [indexDecode,OrbitCount.decode_step,OrbitCount.decode_step,indexDecode,E.shift]
  have cost := extension_sg incl inj comm (by rw [count0,count0]; exact Nat.le_refl _) (action R0) (commutes _) (action (rotation pos r a iso)) hn
    (fun j hj _ p=>by
      apply OrbitCount.decode_injective (A pos r) j;apply Subtype.ext
      unfold incl
      rw [actionDecode,indexDecode,inner,indexDecode,actionDecode])
    (fun j hj _ p out=>by
      apply OrbitCount.decode_injective (A pos r) j;apply Subtype.ext
      rw [actionDecode,rotation_act,if_neg]
      intro yes
      let x:Point (A pos r):=(OrbitCount.decode (A pos r) j p).val
      have hx:Least x j:=(OrbitCount.decode (A pos r) j p).property
      have active : E.active j x=true := (E.active_iff hx).mpr (fun i=>by
        rw [keep_eq,keep,decide_eq_true_eq]
        exact .inl ((point_chain pos r a iso x i).mpr yes))
      have mem : x∈(OrbitCount.points (A pos r) j).filter (E.active j) := List.mem_filter.mpr ⟨OrbitCount.mem_points.mpr hx,active⟩
      rw [←E.points_map] at mem
      obtain ⟨y,hy,ey⟩:=List.mem_map.mp mem
      obtain ⟨q,hq⟩:=OrbitCount.decode_surjective G j ⟨y,OrbitCount.mem_points.mp hy⟩
      apply out q
      apply OrbitCount.decode_injective (A pos r) j;apply Subtype.ext
      unfold incl
      rw [indexDecode,show (OrbitCount.decode G j q).val=y from congrArg Subtype.val hq,ey])
  rw [RotorBoard.rotor_sg pos D unique a (by omega) (by omega) n hn,length] at cost
  exact cost
open Signed.RelationStrip Signed.Countdown.RotationStage Signed.Countdown.RotationStage.Family LayerSymbol LayerSymbol.Laws LayerSymbol.Poly RelativeRankDescent RelativeFiniteCover

private theorem base_row_iso (iso : Isolated r a m) (hm : 0<m) (fit : m≤H) :
    A pos r (unitVec (base pos a))=unitVec (coord a (⟨m-1,by omega⟩ : Fin H)) := by
  let h : Fin H := ⟨m-1,by omega⟩
  funext v
  rw [←mult_cast,mult_graph,entries,level_base,if_pos rfl,chain_base,iso _ _ _ (.inr rfl)]
  by_cases c:chain pos v=a
  · rw [c]
    have eq : ((TwoTailBoundary.second pos v).val+1=m) ↔ TwoTailBoundary.second pos v=h := by
      constructor
      · intro t;apply Fin.ext;dsimp [h];omega
      · intro t;rw [t];dsimp [h];omega
    simp only [true_and,eq]
    by_cases q:TwoTailBoundary.second pos v=h
    · rw [if_pos q,unitVec,if_pos]
      · rfl
      · exact equal_of_coords pos (by simp [c]) (by simp [show level pos v=h.val from congrArg Fin.val q,h])
    · have ne : coord a h≠v := by
        intro eq; apply q; rw [←eq];exact TwoTailBoundary.second_pair pos _ _
      rw [if_neg q,unitVec,if_neg ne];rfl
  · have ne : coord a h≠v := by intro q;apply c;rw [←q];simp
    rw [if_neg (fun x=>c x.1),unitVec,if_neg ne];rfl

private theorem dummy_row_iso (iso : Isolated r a 0) :
    A pos r (unitVec (base pos a))=fun _=>0 := by
  funext v
  rw [←mult_cast,mult_graph,entries,level_base,if_pos rfl,chain_base,iso _ _ _ (.inr rfl)]
  rw [if_neg (by intro h;omega)];rfl

private theorem base_cycle_iso (iso : Isolated r a m) (hm : 0<m) (fit : m≤H) :
    (A pos r).pow m (baseVec pos a)=baseVec pos a := by
  let h : Fin H:=⟨m-1,by omega⟩
  have t:=base_row_iso pos r a iso hm fit
  have k:=ticks_pow pos r a h h.val (Nat.le_refl _)
  have endeq : (coord a (⟨h.val-h.val,by omega⟩:Fin H))=base pos a := by
    congr 1;apply Fin.ext;exact Nat.sub_self _
  rw [endeq] at k
  rw [show m=1+h.val by dsimp [h];omega,Mat.pow_add]
  change (A pos r).pow h.val (A pos r (unitVec (base pos a)))=_
  rw [t,k]
  rfl

private def stepIso (iso : Isolated r a m) : SE (A pos r) (A pos r) (R pos r a) (S pos r a) 1 :=
  elementary_of_factors _ _ (rs_iso pos r a iso) (sr_iso pos r a iso)

/-- Genuine signed loop on an arbitrary board. Its isolated rotor has
charge one at exactly its own duration even when other components
have orbits of that same period. -/
def rotorWalk (Ts : Nat→Triple (Fin d)) (k : Nat)
    (iso : Isolated r (Ts k).a (k+2)) (fit : k+2≤H) :
    RotorWalk (clock pos (table r)) (baseVec pos) Ts k := by
  let a := (Ts k).a
  let w : Walk (integral (A pos r)) (integral (A pos r)) (integral (R pos r a)) 0 :=
    .edge (integral (R pos r a)) (integral (S pos r a)) (congrArg integral (rs_iso pos r a iso)) (congrArg integral (sr_iso pos r a iso))
  let W := castEnds (signed_clock pos r) (signed_clock pos r) w
  refine ⟨_,0,W,?_,?_⟩
  · intro i
    change StageEq (clock pos (table r)) 0 (R pos r a (baseVec pos i)) _ _
    rw [←signed_clock pos r]
    apply stageEq_of_dim
    simp only [baseVec]
    by_cases q:i=a
    · subst i
      rw [R_unit,if_pos (chain_base pos a),base_row_iso pos r a iso (by omega) fit]
      let h : Fin H := ⟨k+2-1,by omega⟩
      have t:=Dim.stage_move (A:=A pos r) 0 h.val (unitVec (coord a h))
      rw [ticks_pow pos r a h h.val (Nat.le_refl _),Nat.zero_add] at t
      have e : coord a (⟨h.val-h.val,by omega⟩:Fin H)=base pos a := by
        congr 1;apply Fin.ext;exact Nat.sub_self _
      rw [e] at t
      simpa [orbitImage,a,Expr.eval,stDelay,Nat.zero_add,baseVec,h] using t.symm
    · rw [R_unit,chain_base,if_neg q]
      simp [orbitImage,show i≠(Ts k).a from q,Expr.eval,baseVec]
  · intro n hn
    unfold W
    rw [cast_value]
    change cost (integral (R pos r a)) (integral (S pos r a)) n = _
    rw [slide_cost (stepIso pos r a iso) hn]
    exact rotor_sg pos r a iso (by omega) fit n hn

/-- Full isolated-rotor calibration on an arbitrary finite weighted
clock board, restricted only at declared rotor and dummy slots. -/
def clockRotors (Ts : Nat→Triple (Fin d)) (N : Nat)
    (iso : ∀ k,k<N→Isolated r (Ts k).a (k+2))
    (fit : ∀ k,k<N→k+2≤H)
    (dummy : ∀ k,k<N→Isolated r (Ts k).b 0) : ClockRotors pos (table r) Ts N where
  rotor k hk := rotorWalk pos r Ts k (iso k hk) (fit k hk)
  periodic k hk := by
    unfold same
    rw [←signed_clock pos r]
    apply stageEq_of_dim
    simp only [baseVec]
    have g:=Dim.stage_move (A:=A pos r) 0 (k+2) (baseVec pos (Ts k).a)
    rw [base_cycle_iso pos r _ (iso k hk) (by omega) (fit k hk),Nat.zero_add] at g
    exact g.symm
  dummy k hk := by
    unfold same
    rw [←signed_clock pos r]
    apply stageEq_of_dim
    simp only [baseVec]
    have t:=Dim.stage_move (A:=A pos r) 0 1 (baseVec pos (Ts k).b)
    rw [baseVec,Mat.pow_succ,Mat.pow_zero,dummy_row_iso pos r _ (dummy k hk),Dim.stage_zero] at t
    exact t.symm

#print axioms rotation_act
#print axioms rotor_sg
#print axioms rotorWalk
#print axioms clockRotors

end
end SFTDimension.IsolatedRotorExtension

namespace SFTDimension.IsolatedRotorExtension
open Signed Signed.Countdown PhysicalCountdown
open Signed.Countdown.RotationStage Signed.Countdown.RotationStage.Family LayerSymbol.Poly RelativeRankDescent
noncomputable section
variable {d H : Nat}

def IsolatedTable (M : Table d) (a : Fin d) (m : Nat) : Prop :=
  ∀ i j h,i=a ∨ j=a→M i j h=if i=j ∧ h+1=m then 1 else 0

def truncNat (M : Table d) : Fin d→Fin d→Fin H→Nat := fun i j h=>(M i j h.val).toNat

theorem table_exact (M : Table d) (nonneg : ∀ i j h,0≤M i j h)
    (bounded : TableBound M H) : table (truncNat (H:=H) M)=M := by
  funext i j h
  unfold table truncNat
  split
  · exact Int.toNat_of_nonneg (nonneg i j h)
  · symm; exact bounded i j h (by omega)

theorem isolated_nat (M : Table d) (a : Fin d) (m : Nat) (iso : IsolatedTable M a m) :
    Isolated (truncNat (H:=H) M) a m := by
  intro i j h ij
  unfold truncNat
  rw [iso i j h.val ij]
  split <;> rfl

/-- The generic integer-table interface; no supplied actual conjugacy
or dimension action on the non-calibration components is needed. -/
theorem clockRotors_of_table (pos : 0<H) (M : Table d) (nonneg : ∀ i j h,0≤M i j h)
    (bounded : TableBound M H) (Ts : Nat→Triple (Fin d)) (N : Nat)
    (iso : ∀ k,k<N→IsolatedTable M (Ts k).a (k+2))
    (dummy : ∀ k,k<N→IsolatedTable M (Ts k).b 0) :
    Nonempty (ClockRotors pos M Ts N) := by
  have fit (k : Nat) (hk:k<N) : k+2≤H := by
    apply Classical.byContradiction
    intro no
    have g := bounded (Ts k).a (Ts k).a (k+1) (by omega)
    rw [iso k hk _ _ _ (.inl rfl),if_pos ⟨rfl,by omega⟩] at g
    omega
  have q := clockRotors pos (truncNat M) Ts N
    (fun k hk=>isolated_nat M _ _ (iso k hk)) fit (fun k hk=>isolated_nat M _ _ (dummy k hk))
  rw [table_exact M nonneg bounded] at q
  exact ⟨q⟩

#print axioms clockRotors_of_table
end
end SFTDimension.IsolatedRotorExtension
