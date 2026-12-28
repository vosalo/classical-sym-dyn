import SFTDimension.GeneralCommonHub
import SFTDimension.PersistentRichPadding
import SFTDimension.RichMenuAlignment
import SFTDimension.RetimedSeedPermutation

/-! Join the actual common live unit charts to same-rank rich
extraction with a persistent window. -/
namespace SFTDimension.CommonHubMatching
open Bipartite ReturnRenewal Rectangle CoreSchedule IsolatedInventory
open HubPaddingSupply.ReturnPrefix HubPaddingSupply.DeletedGrowth
open MarkedBorder Retiming

variable {d e : Nat} {A : Mat d d} {B : Mat e e}

theorem primitive_exit {P : Mat d d} (hp : Primitive P) (o : Fin d)
    (other : ∃ v : Fin d,v≠o) :
    ∃ j,j≠o ∧ 0<mult P o j := by
  apply Classical.byContradiction
  intro no
  have zero (j : Fin d) (ne : j≠o) : mult P o j=0 := by
    have q : ¬0<mult P o j := fun h=>no ⟨j,ne,h⟩
    omega
  have z (n : Nat) (j : Fin d) (ne : j≠o) : mult (P.pow n) o j=0 := by
    induction n generalizing j with
    | zero=>simp [mult,Mat.pow,Mat.id,unitVec,Ne.symm ne]
    | succ n ih=>
      rw [show P.pow (n+1) = (P.pow n).thenM P from rfl,mul_sum]
      have eq (i : Fin d) : mult (P.pow n) o i * mult P i j=0 := by
        by_cases q:i=o
        · rw [q,zero j ne,Nat.mul_zero]
        · rw [ih _ q,Nat.zero_mul]
      have aux (l : List (Fin d)) : (l.map (fun i=>mult (P.pow n) o i * mult P i j)).sum=0 := by
        induction l <;> simp_all
      exact aux _
  obtain ⟨k,_,positive⟩ := BridgeGrowth.powers_positive hp
  obtain ⟨v,hv⟩ := other
  have w := positive k (Nat.le_refl _) o v
  rw [z k v hv] at w
  omega

theorem primitive_entry {P : Mat d d} (hp : Primitive P) (o : Fin d)
    (other : ∃ v : Fin d,v≠o) :
    ∃ j,j≠o ∧ 0<mult P j o := by
  obtain ⟨j,ne,q⟩ := primitive_exit (CommonHubPivotPreparation.transpose_primitive hp) o other
  rw [mult_tr] at q
  exact ⟨j,ne,q⟩

theorem UnitChart.seed_pair {G : Graph} {q r : Nat} (C : UnitChart G r) (σ : Fin q→Fin r)
    (hp : Primitive C.matrix) (hd : Primitive (C.deletion σ))
    (cover : ∀j,(∃i,σ i=j)↔j≠C.hub) :
    ∃ i j : Fin q,0<C.table ⟨C.hub,σ i,0⟩ ∧ 0<C.table ⟨σ j,C.hub,0⟩ := by
  let i : Fin q := ⟨0,hd.1⟩
  have other : ∃ j : Fin r,j≠C.hub := ⟨σ i,(cover _).mp ⟨i,rfl⟩⟩
  obtain ⟨u,un,up⟩ := primitive_exit hp C.hub other
  obtain ⟨v,vn,vp⟩ := primitive_entry hp C.hub other
  obtain ⟨i,ei⟩ := (cover u).mpr un
  obtain ⟨j,ej⟩ := (cover v).mpr vn
  rw [C.matrix_mult] at up vp
  refine ⟨i,j,?_,?_⟩
  · rw [show (C.table ⟨C.hub,σ i,0⟩)=(C.count C.hub (σ i):Int) by simp [UnitChart.table],ei]
    omega
  · rw [show (C.table ⟨σ j,C.hub,0⟩)=(C.count (σ j) C.hub:Int) by simp [UnitChart.table],ej]
    omega

def swapAct {n : Nat} (x y j : Fin n) : Fin n := if j=x then y else if j=y then x else j

theorem swap_twice {n : Nat} (x y j : Fin n) : swapAct x y (swapAct x y j)=j := by
  by_cases xy:x=y
  · subst y; by_cases q:j=x <;> simp [swapAct,q]
  · have yx := Ne.symm xy
    by_cases jx:j=x
    · subst j; simp [swapAct,yx]
    · by_cases jy:j=y
      · subst j; simp [swapAct,yx]
      · simp [swapAct,jx,jy]

def swapPerm {n : Nat} (x y : Fin n) : Periodic.Perm (Fin n) :=
    ⟨swapAct x y,swapAct x y,swap_twice x y,swap_twice x y⟩

theorem swap_at {n : Nat} (x y : Fin n) : (swapPerm x y).act x=y := by simp [swapPerm,swapAct]

/-- Relabel the retained hub, at the same actual time phase. -/
theorem move_hub {n : Nat} {T : Counts n} (g : Good T) (f : IsolateShort.FiniteTable T)
    (x y : Fin n) :
    ∃ (V : Counts n) (p : RankTiling.Iso (lab T) (lab V)),
      Good V ∧ IsolateShort.FiniteTable V ∧ RankTiling.Keeps x y p ∧
      (∀ j : Fin n,j≠y→∀k,
        V ⟨y,j,k⟩=T ⟨x,swapAct x y j,k⟩ ∧ V ⟨j,y,k⟩=T ⟨swapAct x y j,x,k⟩) := by
  let σ := swapPerm x y
  let p:=permCut σ
  have lg:=perm_legal (A:=T) σ
  have left : σ.undo y=x := by
    have atx:=swap_at x y
    rw [←atx,σ.left]
  refine ⟨p.table T,.ofSame (p.code lg),p.good g,perm_finite σ f,?_,?_⟩
  · intro V tv i
    have q:=p.visit lg V x i
    change Visit (σ.act x) ((p.code lg).act V) i ↔ Visit x V (i-0) at q
    have eq : σ.act x=y := swap_at x y
    rw [eq,Int.sub_zero] at q
    exact q
  · intro j ne k
    rw [perm_table,perm_table,left]
    exact ⟨rfl,rfl⟩

/-- The actual two live charts have uniform rich aligned preparation
with the same literal ordinary rank and hub label. First fix the
multiplicity and chosen common rank. Then E can be fixed; *only
afterwards* choose loop extraction h, higher precision n, window
width t and any finite menu cutoff N≤E. -/
theorem PreparedPair.aligned_rich (P : PreparedPair A B)
    {c : Nat} (ha : P.r≤c) (hb : P.s≤c) (o : Fin c) (m : Nat) :
    ∃ L, ∀ E≥L, ∀ h n t N : Nat, h≤n → N≤E →
      ∃ (Q : RichExtract.AlignedPair c o h n n E t E t N m P.f),
      (∃ f : RankTiling.Iso (lab P.C.table) (lab Q.Y.table), RankTiling.Keeps P.C.hub (Q.Y.hub o) f) ∧
      (∃ g : RankTiling.Iso (lab P.D.table) (lab Q.right), RankTiling.Keeps P.D.hub (Q.Y.hub o) g) := by
  obtain ⟨i,j,hi,hj⟩ := UnitChart.seed_pair P.C P.σ P.primA P.deleteA P.coverA
  obtain ⟨v,w,hv,hw⟩ := UnitChart.seed_pair P.D P.τ P.primB P.deleteB P.coverB
  obtain ⟨L,hL⟩ := primitive_padding_persistent_rich (σ:=P.σ) ha (m+1) P.C.good P.C.finite
    (fun _ _ h=>P.injA h) (fun i=>(P.coverA _).mp ⟨i,rfl⟩)
    (fun u ne=>(P.coverA u).mpr ne) P.deleteA P.branchA hi hj
  obtain ⟨R,hR⟩ := primitive_padding_persistent_rich (σ:=P.τ) hb (m+1) P.D.good P.D.finite
    (fun _ _ h=>P.injB h) (fun i=>(P.coverB _).mp ⟨i,rfl⟩)
    (fun u ne=>(P.coverB u).mpr ne) P.deleteB P.branchB hv hw
  refine ⟨max L R,fun E e h n t N hn safe=>?_⟩
  obtain ⟨U,p,ug,uf,pk,_,uconn,_⟩ := hL E (by omega) t
  obtain ⟨V,q,vg,vf,qk,_,vconn,_⟩ := hR E (by omega) t
  let x := Rectangle.inc ha P.C.hub
  let y := Rectangle.inc hb P.D.hub
  obtain ⟨U',p',ug',uf',pk',u'⟩ := move_hub ug uf x o
  obtain ⟨V',q',vg',vf',qk',v'⟩ := move_hub vg vf y o
  let X : State c := ⟨c,Nat.le_refl _,U',ug',uf'⟩
  let Z : State c := ⟨c,Nat.le_refl _,V',vg',vf'⟩
  have av : CoreExtract.AvoidCounts X Z o h := by
    intro k kp _
    obtain ⟨a,ca,cb⟩ := P.sameAvoiding k kp
    exact ⟨a,avoid_transport (p.comp p') (pk.comp pk') ca,
      avoid_transport (q.comp q') (qk.comp qk') cb⟩
  have bs : CoreExtract.CommonBased X Z o N P.f := by
    intro k kp _
    obtain ⟨ca,cb⟩ := P.sameReturns k kp
    exact ⟨based_transport (p.comp p') (pk.comp pk') ca,
      based_transport (q.comp q') (qk.comp qk') cb⟩
  have uc : RichExtract.Invariant X o h n E t m := by
    apply RichExtract.initial
    intro j ne k kt
    have mapped : swapAct x o j≠x := by
      intro eq
      have r := congrArg (swapAct x o) eq
      rw [swap_twice] at r
      exact ne (r.trans (swap_at x o))
    obtain ⟨a,b⟩ := uconn _ mapped k kt
    change ((m+1:Nat):Int)≤U ⟨x,swapAct x o j,E+k⟩ at a
    change ((m+1:Nat):Int)≤U ⟨swapAct x o j,x,E+k⟩ at b
    rw [(u' j ne (E+k)).1,(u' j ne (E+k)).2]
    omega
  have vc : RichExtract.Invariant Z o h n E t m := by
    apply RichExtract.initial
    intro j ne k kt
    have mapped : swapAct y o j≠y := by
      intro eq
      have r := congrArg (swapAct y o) eq
      rw [swap_twice] at r
      exact ne (r.trans (swap_at y o))
    obtain ⟨a,b⟩ := vconn _ mapped k kt
    change ((m+1:Nat):Int)≤V ⟨y,swapAct y o j,E+k⟩ at a
    change ((m+1:Nat):Int)≤V ⟨swapAct y o j,y,E+k⟩ at b
    rw [(v' j ne (E+k)).1,(v' j ne (E+k)).2]
    omega
  obtain ⟨Q,⟨f,fk⟩,⟨g,gk⟩⟩ := RichExtract.prepare_aligned_pair av bs hn hn safe safe uc vc
  exact ⟨Q,⟨(p.comp p').comp f,(pk.comp pk').comp fk⟩,
    ⟨(q.comp q').comp g,(qk.comp qk').comp gk⟩⟩

#print axioms PreparedPair.aligned_rich
#print axioms primitive_exit
#print axioms UnitChart.seed_pair
#print axioms move_hub
end SFTDimension.CommonHubMatching
