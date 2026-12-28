import SFTDimension.RankTiling
import SFTDimension.RetimingSystem

/-! For arbitrary-rank weighted preparations with the same marked hub,
the isolated short cycles are intrinsically determined by the
hub-avoiding periodic orbits. This proves cutoff-independent rank
control once the ordinary vertices are kept fixed. -/
namespace SFTDimension.IsolatedInventory
open Rectangle Retiming
variable {d e : Nat} {A : Counts d} {B : Counts e}
  {o : Fin d} {p : Fin e} {D : Fin d → Nat} {J : Fin e → Nat} {h : Nat}

structure Normal (A : Counts d) (o : Fin d) (D : Fin d → Nat) (h : Nat) : Prop where
  hub : D o=0
  bound : ∀ v, D v≤h
  principal : ∀ v, 0<D v → A (arc v v (D v))=1
  sparse : ∀ i, 0<A i → i.src≠o → i.dst≠o → i.len≤h →
    i.src=i.dst ∧ i.len=D i.src

def Avoids (o : Fin d) (X : Words A) : Prop :=
  ∀ i, ¬ HubVisits.Visit (lab A) X o i

def Normal.base (g : Normal A o D h) (v : Fin d) (pos : 0<D v) : Letter A :=
  ⟨arc v v (D v),0,by rw [g.principal _ pos]; decide⟩

theorem Normal.base_len (g : Normal A o D h) (v : Fin d) (pos : 0<D v) :
    (g.base v pos).edge.len=D v := arc_len pos _ _

theorem Normal.avoids (g : Normal A o D h) (v : Fin d) (pos : 0<D v) (t : Int) :
    Avoids o (orbit (g.base v pos) t) := by
  rintro i ⟨x,⟨rfl,_⟩,hv⟩
  change v=o at hv
  rw [hv,g.hub] at pos
  omega

theorem Normal.classify (g : Normal A o D h) {X : Words A} (til : Tiled (lab A) X)
    (avoids : Avoids o X) {q : Nat} (pos : 0<q) (small : q≤h)
    (per : shift X q=X) :
    ∃ v, ∃ hv : 0<D v, ∃ t, X=orbit (g.base v hv) t := by
  have short (i : Int) (x : Letter A) (hx : X i x) : ∃ v, ∃ hv : 0<D v, x=g.base v hv := by
    have a : 0<A x.edge := by have := x.ok; omega
    have ns : x.edge.src≠o := fun z => avoids i ⟨x,hx,z⟩
    obtain ⟨y,hy,eq⟩ := til.next hx
    have nd : x.edge.dst≠o := fun z => avoids _ ⟨y,hy,eq.symm.trans z⟩
    have len := periodic_short til pos per hx
    obtain ⟨l,u⟩ := g.sparse x.edge a ns nd (by omega)
    have hv : 0<D x.edge.src := by have := x.edge.pos; omega
    have edge : x.edge=arc x.edge.src x.edge.src (D x.edge.src) := by
      have r := arc_of_len u
      rw [←l] at r
      exact r
    refine ⟨x.edge.src,hv,Letter.ext edge ?_⟩
    have ok := x.ok
    rw [edge,g.principal _ hv] at ok
    change x.idx=0
    omega
  have diag : Diagonal X := by
    intro i x hx
    obtain ⟨v,hv,rfl⟩ := short i x hx
    rfl
  obtain ⟨i,x,hx,_,_⟩ := til.cover 0
  obtain ⟨v,hv,rfl⟩ := short i x hx
  refine ⟨v,hv,pure_of_constant til rfl ?_⟩
  intro j y hy
  have same := propagate til (fun _ z => z.edge.src=v)
    (by intro k a b ha hb; have e := til.join ha hb rfl; dsimp only; rw [diag k a ha,e]) hx hy
  obtain ⟨w,hw,rfl⟩ := short j y hy
  have eq : w=v := same.mp rfl
  subst w
  rfl

theorem RankTiling_inv_keeps {f : RankTiling.Iso (lab A) (lab B)}
    (keep : RankTiling.Keeps o p f) : RankTiling.Keeps p o f.flip := by
  intro Y til t
  have eq := keep (f.inv Y) (f.back til) t
  rw [f.right til] at eq
  exact eq.symm

def Cycle (D : Fin d → Nat) := {v : Fin d // 0<D v}
variable (g : Normal A o D h) (g' : Normal B p J h)
    (f : RankTiling.Iso (lab A) (lab B))

def Match (v : Cycle D) (w : Cycle J) : Prop :=
  ∃ t : Int, f.act (orbit (g.base v.val v.property) 0)=orbit (g'.base w.val w.property) t

theorem exists_match (keep : RankTiling.Keeps o p f) (v : Cycle D) :
    ∃ w, Match g g' f v w := by
  let X := orbit (g.base v.val v.property) 0
  have tile : Tiled (lab A) X := orbit_tiled rfl _
  have avoid : Avoids p (f.act X) := fun i z => g.avoids _ v.property 0 i ((keep X tile i).mp z)
  have periodic : shift (f.act X) (D v.val)=f.act X := by
    rw [←shift_code f.forward]
    have eq := (orbit_least (g.base v.val v.property) 0).1
    rw [g.base_len _ _] at eq
    exact congrArg f.act eq
  obtain ⟨w,hw,t,eq⟩ := g'.classify (f.good tile) avoid v.property (g.bound _) periodic
  exact ⟨⟨w,hw⟩,t,eq⟩

theorem match_length (v : Cycle D) (w : Cycle J) (m : Match g g' f v w) :
    D v.val=J w.val := by
  obtain ⟨t,mt⟩ := m
  let x := g.base v.val v.property
  let y := g'.base w.val w.property
  obtain ⟨px,lx⟩ := orbit_least x 0
  obtain ⟨py,ly⟩ := orbit_least y t
  have ex : x.edge.len=D v.val := g.base_len _ _
  have ey : y.edge.len=J w.val := g'.base_len _ _
  change f.act (orbit x 0)=orbit y t at mt
  have sx : ¬ D v.val < J w.val := by
    intro lt
    apply ly x.edge.len x.edge.pos (by omega)
    rw [←mt,←shift_code f.forward,px]
  have sy : ¬ J w.val < D v.val := by
    intro lt
    apply lx y.edge.len y.edge.pos (by omega)
    have z := congrArg f.inv (show f.act (shift (orbit x 0) y.edge.len)=f.act (orbit x 0) by
      rw [shift_code f.forward,mt,py])
    have tx : Tiled (lab A) (orbit x 0) := orbit_tiled rfl _
    have ty : Tiled (lab A) (shift (orbit x 0) y.edge.len) := by
      rw [←orbit_shift]
      exact orbit_tiled rfl _
    rw [f.left ty,f.left tx] at z
    exact z
  omega

theorem match_unique {v : Cycle D} {w z : Cycle J} (a : Match g g' f v w)
    (b : Match g g' f v z) : w=z := by
  obtain ⟨s,a⟩ := a
  obtain ⟨t,b⟩ := b
  have eq := a.symm.trans b
  have u : orbit (g'.base w.val w.property) s (-s) (g'.base w.val w.property) := by
    simp [orbit,show -s+s=0 by omega]
  rw [eq] at u
  exact Subtype.ext (congrArg (fun x : Letter B => x.edge.src) u.1)

theorem inverse_match (v : Cycle D) (w : Cycle J) (m : Match g g' f v w) :
    Match g' g f.flip w v := by
  obtain ⟨t,mt⟩ := m
  refine ⟨-t,?_⟩
  let x := g.base v.val v.property
  let y := g'.base w.val w.property
  change f.act (orbit x 0)=orbit y t at mt
  have eq : f.inv (orbit y t)=orbit x 0 := by
    rw [←mt,f.left (orbit_tiled rfl _)]
  change f.inv (orbit y 0)=orbit x (-t)
  rw [orbit_shift x (-t),←eq,←shift_code f.backward]
  have he : shift (orbit y t) (-t)=orbit y 0 := by
    funext j z
    simp only [shift,orbit,show j + -t + t=j+0 by omega]
  rw [he]

include g g' in
theorem cycle_bijection (keep : RankTiling.Keeps o p f) :
    ∃ (a : Cycle D → Cycle J) (b : Cycle J → Cycle D),
      (∀ v, b (a v)=v) ∧ (∀ w, a (b w)=w) ∧ (∀ v, D v.val=J (a v).val) := by
  classical
  let a := fun v => (exists_match g g' f keep v).choose
  let b := fun w => (exists_match g' g f.flip (RankTiling_inv_keeps keep) w).choose
  have ha (v) : Match g g' f v (a v) := (exists_match g g' f keep v).choose_spec
  have hb (w) : Match g' g f.flip w (b w) :=
    (exists_match g' g f.flip (RankTiling_inv_keeps keep) w).choose_spec
  refine ⟨a,b,?_,?_,fun v => match_length g g' f v (a v) (ha v)⟩
  · intro v
    exact match_unique g' g f.flip (hb (a v)) (inverse_match g g' f v _ (ha v))
  · intro w
    exact match_unique g g' f (ha (b w)) (inverse_match g' g f.flip w _ (hb w))

private theorem fit {a b : Nat} (f : Fin a → Fin b) (h : Function.Injective f) : a ≤ b := by
  have aux : ∀ L : List (Fin b), (∀ i, f i ∈ L) → a ≤ L.length := by
    induction a with
    | zero => intro L _; omega
    | succ a ih =>
      intro L mem
      let z : Fin (a+1) := ⟨a,by omega⟩
      let q := fun i : Fin a => f i.castSucc
      have inj : Function.Injective q := fun _ _ e => Fin.castSucc_inj.mp (h e)
      have good (i : Fin a) : q i ∈ L.erase (f z) := by
        have ne : f i.castSucc ≠ f z := fun e => Nat.ne_of_lt i.isLt (congrArg Fin.val (h e))
        exact (List.mem_erase_of_ne ne).mpr (mem _)
      have k := ih q inj _ good
      rw [List.length_erase_of_mem (mem z)] at k
      have := List.length_pos_of_mem (mem z)
      omega
  simpa using aux (List.finRange b) (fun i => List.mem_finRange _)

include g g' in
theorem count_le (keep : RankTiling.Keeps o p f) (k : Nat) :
    Basis.count D k≤Basis.count J k := by
  obtain ⟨a,b,left,right,len⟩ := cycle_bijection g g' f keep
  let v (i : Fin (Basis.count D k)) : Cycle D :=
    ⟨Basis.label D k i,by rw [Basis.duration i]; exact Basis.positive i⟩
  let w (i : Fin (Basis.count D k)) := a (v i)
  have dur (i : Fin (Basis.count D k)) : J (w i).val=k :=
    (len (v i)).symm.trans (Basis.duration i)
  let t (i : Fin (Basis.count D k)) :=
    Basis.rank J k (w i).val (dur i) (Basis.positive i)
  apply fit t
  intro i j he
  have eq : (w i).val=(w j).val := by
    have H := congrArg (Basis.label J k) he
    simpa only [t,Basis.label_rank] using H
  have eqv : v i=v j := by
    have z := congrArg b (Subtype.ext eq : w i=w j)
    simpa only [w,left] using z
  have z := congrArg Subtype.val eqv
  have u := congrArg (fun x => (Basis.vertices D k).idxOf x) z
  have s1 := congrArg Fin.val (Basis.rank_label i (Basis.duration i) (Basis.positive i))
  have s2 := congrArg Fin.val (Basis.rank_label j (Basis.duration j) (Basis.positive j))
  exact Fin.ext (s1.symm.trans (u.trans s2))

include g g' in
/-- The number of each isolated short loop is forced by the
hub-relative dynamics, independently of the size and coefficients of
long arrows in the prepared graph. -/
theorem counts_eq (keep : RankTiling.Keeps o p f) (k : Nat) :
    Basis.count D k=Basis.count J k :=
  Nat.le_antisymm (count_le g g' f keep k)
    (count_le g' g f.flip (RankTiling_inv_keeps keep) k)


include g g' in
/-- When all vertices outside a fixed-size ordinary core are marked,
the total rank is intrinsic at the extraction cutoff. -/
theorem rank_eq (keep : RankTiling.Keeps o p f) (c : Nat) (cd : c≤d) (ce : c≤e)
    (md : ∀ v, 0<D v ↔ c≤v.val) (me : ∀ v, 0<J v ↔ c≤v.val) : d=e := by
  obtain ⟨a,b,left,right,_⟩ := cycle_bijection g g' f keep
  let x (i : Fin (d-c)) : Cycle D := ⟨⟨c+i.val,by have := i.isLt; omega⟩,(md _).mpr (by simp)⟩
  let y (i : Fin (e-c)) : Cycle J := ⟨⟨c+i.val,by have := i.isLt; omega⟩,(me _).mpr (by simp)⟩
  let s (i : Fin (d-c)) : Fin (e-c) := ⟨(a (x i)).val.val-c,by
    have := (a (x i)).val.isLt; have := (me _).mp (a (x i)).property; omega⟩
  let t (i : Fin (e-c)) : Fin (d-c) := ⟨(b (y i)).val.val-c,by
    have := (b (y i)).val.isLt; have := (md _).mp (b (y i)).property; omega⟩
  have si : Function.Injective s := by
    intro i j eq
    have z := congrArg Fin.val eq
    change (a (x i)).val.val-c=(a (x j)).val.val-c at z
    have a1 := (me _).mp (a (x i)).property
    have a2 := (me _).mp (a (x j)).property
    have he : a (x i)=a (x j) := Subtype.ext (Fin.ext (by omega))
    have he' : x i=x j := by simpa only [left] using congrArg b he
    have z' := congrArg (fun q : Cycle D => q.val.val) he'
    change c+i.val=c+j.val at z'
    exact Fin.ext (by omega)
  have ti : Function.Injective t := by
    intro i j eq
    have z := congrArg Fin.val eq
    change (b (y i)).val.val-c=(b (y j)).val.val-c at z
    have a1 := (md _).mp (b (y i)).property
    have a2 := (md _).mp (b (y j)).property
    have he : b (y i)=b (y j) := Subtype.ext (Fin.ext (by omega))
    have he' : y i=y j := by simpa only [right] using congrArg a he
    have z' := congrArg (fun q : Cycle J => q.val.val) he'
    change c+i.val=c+j.val at z'
    exact Fin.ext (by omega)
  have p := fit s si
  have q := fit t ti
  omega

end SFTDimension.IsolatedInventory
