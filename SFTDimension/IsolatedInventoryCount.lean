import SFTDimension.IsolatedInventory
import SFTDimension.CommonHubPeriodicCount

/-! A matching of isolated loop inventories from exact avoiding
periodic point counts, rather than a preexisting conjugacy. -/
namespace SFTDimension.IsolatedInventory
open Rectangle Retiming ReturnRenewal

variable {d e : Nat} {A : Counts d} {B : Counts e}
  {o : Fin d} {p : Fin e} {D : Fin d → Nat} {J : Fin e → Nat} {h q : Nat}

def AvoidFixed (A : Counts d) (o : Fin d) (q : Nat) :=
  {X : Words A // Tiled (lab A) X ∧ Avoids o X ∧ shift X q=X}

theorem orbit_move (x : Letter A) (t s : Int) :
    shift (orbit x t) s=orbit x (t+s) := by
  funext i y
  simp only [shift,orbit,show i+s+t=i+(t+s) by omega]

theorem orbit_fixed_iff (x : Letter A) (t : Int) (q : Nat) :
    shift (orbit x t) q=orbit x t ↔ x.edge.len.toNat ∣ q := by
  rw [orbit_move, orbit_phase,Int.emod_eq_emod_iff_emod_sub_eq_zero,
    show t+(q:Int)-t=q by omega]
  have pos := x.edge.pos
  have cast : (x.edge.len.toNat:Int)=x.edge.len := Int.toNat_of_nonneg (by omega)
  have he : ((q%x.edge.len.toNat:Nat):Int)=q%x.edge.len := by
    rw [Int.natCast_emod,cast]
  rw [←he,Nat.dvd_iff_mod_eq_zero]
  omega

def FixedPieces (D : Fin d → Nat) (q : Nat) :=
  Σ i : Fin q, {_u : Fin (Basis.count D (i.val+1)) × Fin (i.val+1) // i.val+1∣q}

variable (g : Normal A o D h)

theorem base_toNat (v : Fin d) (hv : 0<D v) :
    (g.base v hv).edge.len.toNat=D v := by rw [g.base_len]; simp

def fixedGlue (x : FixedPieces D q) : AvoidFixed A o q := by
  let v := Basis.label D (x.1.val+1) x.2.val.1
  have pos : 0<D v := by rw [Basis.duration x.2.val.1]; omega
  refine ⟨orbit (g.base v pos) x.2.val.2.val,orbit_tiled rfl _,g.avoids v pos _,?_⟩
  apply (orbit_fixed_iff _ _ _).mpr
  rw [base_toNat g v pos]
  exact (Basis.duration x.2.val.1).symm ▸ x.2.property

theorem fixedGlue_inj : Function.Injective (fixedGlue g (q:=q)) := by
  rintro ⟨i,⟨⟨a,t⟩,dv⟩⟩ ⟨j,⟨⟨b,s⟩,dw⟩⟩ eq
  let v := Basis.label D (i.val+1) a
  let w := Basis.label D (j.val+1) b
  have hv : 0<D v := by rw [Basis.duration a]; omega
  have hw : 0<D w := by rw [Basis.duration b]; omega
  let x := g.base v hv
  let y := g.base w hw
  have he : orbit x t.val=orbit y s.val := congrArg Subtype.val eq
  have has : orbit x t.val (-((t.val:Int))) x := by simp [orbit,show -((t.val:Int))+t.val=0 by omega]
  rw [he] at has
  have vweq : v=w := congrArg (fun z : Letter A => z.edge.src) has.1
  have leq : i.val+1=j.val+1 := by rw [←Basis.duration a,←Basis.duration b]; exact congrArg D vweq
  have ij : i=j := Fin.ext (by omega)
  subst j
  have ab : a=b := by
    have H := congrArg (fun z : Fin d => (Basis.vertices D (i.val+1)).idxOf z) vweq
    have ea := congrArg Fin.val (Basis.rank_label a (Basis.duration a) (Basis.positive a))
    have eb := congrArg Fin.val (Basis.rank_label b (Basis.duration b) (Basis.positive b))
    exact Fin.ext (ea.symm.trans (H.trans eb))
  subst b
  have xy : x=y := has.1
  rw [←xy,orbit_phase] at he
  have len : x.edge.len=(i.val+1:Nat) := by
    rw [g.base_len,Basis.duration a]
  rw [len,Int.emod_eq_of_lt (by omega) (by have := t.isLt; omega),
    Int.emod_eq_of_lt (by omega) (by have := s.isLt; omega)] at he
  have ts : t=s := Fin.ext (by omega)
  subst s
  rfl

theorem fixedGlue_surj (pos : 0<q) (small : q≤h) :
    Function.Surjective (fixedGlue g (q:=q)) := by
  intro X
  obtain ⟨v,hv,t,ht⟩ := g.classify X.property.1 X.property.2.1 pos small X.property.2.2
  have dv : D v∣q := by
    have fix := X.property.2.2
    rw [ht,orbit_fixed_iff,base_toNat g v hv] at fix
    exact fix
  have le : D v≤q := Nat.le_of_dvd pos dv
  let i : Fin q := ⟨D v-1,by omega⟩
  have ei : D v=i.val+1 := by change D v=D v-1+1; omega
  let a := Basis.rank D (i.val+1) v ei (by omega)
  have bd := Int.emod_lt_of_pos t (show 0<(i.val+1:Int) by omega)
  have nn := Int.emod_nonneg t (show (i.val+1:Int)≠0 by omega)
  let s : Fin (i.val+1) := ⟨(t%(i.val+1:Int)).toNat,by omega⟩
  refine ⟨⟨i,⟨⟨a,s⟩,ei ▸ dv⟩⟩,Subtype.ext ?_⟩
  rw [ht]
  have hv' : 0<D (Basis.label D (i.val+1) a) := by rw [Basis.duration a]; omega
  change orbit (g.base (Basis.label D (i.val+1) a) hv') s.val=orbit (g.base v hv) t
  have va : Basis.label D (i.val+1) a=v := Basis.label_rank _ _ _
  have be : g.base (Basis.label D (i.val+1) a) hv'=g.base v hv := by
    apply Letter.ext
    · change arc (Basis.label D (i.val+1) a) _ _=arc v v (D v)
      rw [va]
    · rfl
  rw [be,orbit_phase,g.base_len,ei]
  have cast : (s.val:Int)=t%(i.val+1:Int) := Int.toNat_of_nonneg nn
  rw [cast,Int.natCast_add,Int.natCast_one,Int.emod_emod]

def fixedSize (D : Fin d → Nat) (q : Nat) :=
  ((List.finRange q).map fun i => if i.val+1∣q then
    Basis.count D (i.val+1)*(i.val+1) else 0).sum

include g in
theorem fixed_card (pos : 0<q) (small : q≤h) :
    Card (AvoidFixed A o q) (fixedSize D q) := by
  apply Card.transport _ (fixedGlue g) (fixedGlue_inj g) (fixedGlue_surj g pos small)
  apply Card.sigma q
  intro i
  split
  next dvd =>
    exact Card.transport (Card.product (Card.fin _) (Card.fin _))
      (fun x => ⟨x,dvd⟩) (fun _ _ h=>congrArg Subtype.val h) (fun x=>⟨x.val,rfl⟩)
  next ndvd =>
    exact ⟨Fin.elim0,fun i=>Fin.elim0 i,fun x=>False.elim (ndvd x.property)⟩

private theorem sum_append (a b : List Nat) : (a++b).sum=a.sum+b.sum := by
  induction a with
  | nil => simp
  | cons x a ih => simp [ih,Nat.add_assoc]

include g in
/-- The diagonal contribution at period q is q times the number of
primitive isolated loops of duration q. Equal lower counts remove
every other contribution. -/
theorem count_determined {q : Nat} (pos : 0<q) (small : q≤h)
    (g' : Normal B p J h)
    (cards : ∀ k, 0<k → k≤q → ∃ n, Card (AvoidFixed A o k) n ∧ Card (AvoidFixed B p k) n) :
    Basis.count D q=Basis.count J q := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    obtain ⟨n,ca,cb⟩ := cards q pos (by omega)
    have full := (Card.unique (fixed_card g pos small) ca).trans
      (Card.unique cb (fixed_card g' pos small))
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q≠0)
    have lower (i : Fin k) : Basis.count D (i.val+1)=Basis.count J (i.val+1) :=
      ih (i.val+1) (by have := i.isLt; omega) (by omega) (by have := i.isLt; omega)
        (fun m mp ml=>cards m mp (by have := i.isLt; omega))
    have lowereq :
        ((List.finRange k).map fun i =>
          if i.val+1∣k+1 then Basis.count D (i.val+1)*(i.val+1) else 0).sum =
        ((List.finRange k).map fun i =>
          if i.val+1∣k+1 then Basis.count J (i.val+1)*(i.val+1) else 0).sum := by
      congr 1
      apply List.map_congr_left
      intro i _
      rw [lower i]
    unfold fixedSize at full
    rw [List.finRange_succ_last] at full
    simp only [List.map_append,List.map_map,sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Nat.add_zero,
      Fin.val_last,Nat.dvd_refl,if_true] at full
    change ((List.finRange k).map fun i =>
          if i.val+1∣k+1 then Basis.count D (i.val+1)*(i.val+1) else 0).sum +
      Basis.count D (k+1)*(k+1) =
        ((List.finRange k).map fun i =>
          if i.val+1∣k+1 then Basis.count J (i.val+1)*(i.val+1) else 0).sum +
      Basis.count J (k+1)*(k+1) at full
    rw [lowereq] at full
    exact Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_left_cancel full)

section Transport
variable (f : RankTiling.Iso (lab A) (lab B)) (keep : RankTiling.Keeps o p f)

def avoidMap (keep : RankTiling.Keeps o p f) (X : AvoidFixed A o q) : AvoidFixed B p q :=
  ⟨f.act X.val,f.good X.property.1,
    fun i h=>X.property.2.1 i ((keep _ X.property.1 i).mp h),
    by rw [←shift_code f.forward,X.property.2.2]⟩

theorem avoidMap_inj : Function.Injective (avoidMap f keep (q:=q)) := by
  intro X Y eq
  apply Subtype.ext
  have he := congrArg (fun z : AvoidFixed B p q => f.inv z.val) eq
  change f.inv (f.act X.val)=f.inv (f.act Y.val) at he
  rwa [f.left X.property.1,f.left Y.property.1] at he

theorem avoidMap_surj : Function.Surjective (avoidMap f keep (q:=q)) := by
  intro Y
  let X := avoidMap f.flip (RankTiling_inv_keeps keep) Y
  refine ⟨X,Subtype.ext ?_⟩
  exact f.right Y.property.1

include f keep in
theorem avoid_transport {a : Nat} (card : Card (AvoidFixed A o q) a) :
    Card (AvoidFixed B p q) a :=
  Card.transport card (avoidMap f keep) (avoidMap_inj f keep) (avoidMap_surj f keep)

end Transport

def CyclePieces (D : Fin d → Nat) (h : Nat) :=
  Σ i : Fin h, Fin (Basis.count D (i.val+1))

def cycleGlue (x : CyclePieces D h) : Cycle D :=
  ⟨Basis.label D (x.1.val+1) x.2,by rw [Basis.duration x.2]; omega⟩

theorem cycleGlue_inj : Function.Injective (cycleGlue (D:=D) (h:=h)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ eq
  have he := congrArg Subtype.val eq
  change Basis.label D (i.val+1) a=Basis.label D (j.val+1) b at he
  have e := congrArg D he
  rw [Basis.duration a,Basis.duration b] at e
  have ij : i=j := Fin.ext (by omega)
  subst j
  have e := congrArg (fun v => (Basis.vertices D (i.val+1)).idxOf v) he
  have ea := congrArg Fin.val (Basis.rank_label a (Basis.duration a) (Basis.positive a))
  have eb := congrArg Fin.val (Basis.rank_label b (Basis.duration b) (Basis.positive b))
  have ab : a=b := Fin.ext (ea.symm.trans (e.trans eb))
  subst b; rfl

theorem cycleGlue_surj (bound : ∀ v, D v≤h) :
    Function.Surjective (cycleGlue (D:=D) (h:=h)) := by
  intro v
  have pos := v.property
  have le := bound v.val
  let i : Fin h := ⟨D v.val-1,by omega⟩
  have ei : D v.val=i.val+1 := by change D v.val=D v.val-1+1; omega
  exact ⟨⟨i,Basis.rank D (i.val+1) v.val ei (by omega)⟩,
    Subtype.ext (Basis.label_rank v.val ei (by omega))⟩

theorem cycle_card (bound : ∀ v, D v≤h) :
    Card (Cycle D) ((List.finRange h).map fun i=>Basis.count D (i.val+1)).sum :=
  Card.transport (Card.sigma h (fun i=>Fin (Basis.count D (i.val+1))) _
    (fun _=>Card.fin _)) cycleGlue cycleGlue_inj (cycleGlue_surj bound)

theorem marked_card (c : Nat) (cd : c≤d) (core : ∀ v, 0<D v ↔ c≤v.val) :
    Card (Cycle D) (d-c) := by
  let f (i : Fin (d-c)) : Cycle D :=
    ⟨⟨c+i.val,by have := i.isLt; omega⟩,(core _).mpr (by simp)⟩
  refine ⟨f,?_,?_⟩
  · intro i j eq
    have e := congrArg (fun v : Cycle D=>v.val.val) eq
    change c+i.val=c+j.val at e
    exact Fin.ext (by omega)
  · intro v
    have lo := (core _).mp v.property
    have hi := v.val.isLt
    refine ⟨⟨v.val.val-c,by omega⟩,Subtype.ext (Fin.ext ?_)⟩
    change c+(v.val.val-c)=v.val.val
    omega

/-- Equal finite avoiding counts determine the whole extracted rank
when only isolated marks may sit outside a common ordinary core. -/
theorem rank_from_counts (g : Normal A o D h) (g' : Normal B p J h)
    (c : Nat) (cd : c≤d) (ce : c≤e)
    (md : ∀ v, 0<D v ↔ c≤v.val) (me : ∀ v, 0<J v ↔ c≤v.val)
    (cards : ∀ k, 0<k → k≤h → ∃ n, Card (AvoidFixed A o k) n ∧ Card (AvoidFixed B p k) n) :
    d=e := by
  have a := Card.unique (marked_card c cd md) (cycle_card g.bound)
  have b := Card.unique (marked_card c ce me) (cycle_card g'.bound)
  have eq : ((List.finRange h).map fun i=>Basis.count D (i.val+1)).sum=
      ((List.finRange h).map fun i=>Basis.count J (i.val+1)).sum := by
    congr 1
    apply List.map_congr_left
    intro i _
    exact count_determined g (by omega) (by have := i.isLt; omega) g'
      (fun k hp hb=>cards k hp (by have := i.isLt; omega))
  omega

end SFTDimension.IsolatedInventory
