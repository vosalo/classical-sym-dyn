import SFTDimension.CommonHubResetPeriods
import SFTDimension.HubPaddingSupply
import SFTDimension.IsolatedInventoryCount

/-! Literal finite named reset graph as a table of duration-one
arrows. The construction is existence-level (uses choice in finite
enumerations), not an executable decision procedure. -/
namespace SFTDimension.ReturnRenewal
namespace Card
variable {α β : Type} {a b : Nat}

theorem option (h : Card α a) : Card (Option α) (a+1) :=
  transport (sum_card h (fin 1))
    (fun z => match z with | .inl x=>some x | .inr _=>none)
    (by intro x y he; cases x with
        | inl x => cases y with
          | inl y => exact congrArg Sum.inl (Option.some.inj he)
          | inr _ => contradiction
        | inr x => cases y with
          | inl _ => contradiction
          | inr y => exact congrArg Sum.inr (Fin.ext (by have := x.isLt; have := y.isLt; omega)))
    (by intro x; cases x with
        | some x => exact ⟨.inl x,rfl⟩
        | none => exact ⟨.inr 0,rfl⟩)

theorem function_fin (h : Card α a) (H : Nat) : Card (Fin H → α) (a^H) := by
  induction H with
  | zero =>
    exact ⟨fun _ => Fin.elim0,fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; simp at *),
      fun f=>⟨0,funext (fun i=>Fin.elim0 i)⟩⟩
  | succ H ih =>
    rw [Nat.pow_succ]
    apply transport (product ih h) (fun x i => if e : i.val<H then x.1 ⟨i.val,e⟩ else x.2)
    · intro x y he
      apply Prod.ext
      · funext i
        have eq := congrFun he i.castSucc
        simpa [i.isLt] using eq
      · have eq := congrFun he (Fin.last H)
        simpa using eq
    · intro f
      refine ⟨(fun i=>f i.castSucc,f (Fin.last H)),funext ?_⟩
      intro i
      dsimp only
      split
      next h => rfl
      next h =>
        congr 1
        exact Fin.ext (by have := i.isLt; simp; omega)

end Card

open Bipartite SuffixMatchReset

theorem arrow_finite (A : Mat d d) : ∃ n, Card (Arrow A) n := by
  let h (i : Fin d) := Card.sigma d (fun j => Fin (mult A i j)) _ (fun j=>Card.fin (mult A i j))
  refine ⟨_,Card.transport (Card.sigma d _ _ h) (fun x => ⟨x.1,x.2.1,x.2.2⟩) ?_ ?_⟩
  · rintro ⟨v,j,i⟩ ⟨w,k,l⟩ he
    have e : v=w := congrArg Arrow.src he
    subst w
    have e : j=k := congrArg Arrow.dst he
    subst k
    have e : i=l := Fin.ext (congrArg (fun z : Arrow A=>z.copy.val) he)
    subst l; rfl
  · intro x
    exact ⟨⟨x.src,x.dst,x.copy⟩,by cases x; rfl⟩

theorem state_finite (A : Mat d d) (H : Nat) : ∃ n, Card (Spec.State A H) n := by
  obtain ⟨a,h⟩ := arrow_finite A
  have b : Card Bool 2 :=
    ⟨fun i=>decide (i.val=1),fun i j e=>by
      have := i.isLt; have := j.isLt
      apply Fin.ext
      by_cases hi : i.val=1
      · have hj : j.val=1 := of_decide_eq_true (e.symm.trans (decide_eq_true hi))
        omega
      · have hj : j.val≠1 := of_decide_eq_false (e.symm.trans (decide_eq_false hi))
        omega,
      fun x=>by cases x; exact ⟨0,rfl⟩; exact ⟨1,rfl⟩⟩
  refine ⟨_,Card.transport (Card.product (Card.product (Card.fin d) (Card.function_fin (Card.option h) H)) b)
    (fun x=>⟨x.1.1,x.1.2,x.2⟩) ?_ ?_⟩
  · rintro ⟨⟨v,m⟩,b⟩ ⟨⟨w,n⟩,c⟩ he
    have e : v=w := congrArg Spec.State.vertex he
    subst w
    have e : m=n := congrArg Spec.State.mem he
    subst n
    have e : b=c := congrArg Spec.State.matched he
    subst c; rfl
  · intro x
    exact ⟨((x.vertex,x.mem),x.matched),by cases x; rfl⟩

open Rectangle

structure UnitChart (G : Graph) (r : Nat) where
  vertex : Fin r → G.Vertex
  vertex_inj : Function.Injective vertex
  vertex_surj : Function.Surjective vertex
  hub : Fin r
  hub_eq : vertex hub=G.hub
  count : Fin r → Fin r → Nat
  name : ∀ i j, Fin (count i j) → {a : G.Label // G.step (vertex i) a (vertex j)}
  name_inj : ∀ i j, Function.Injective (name i j)
  name_surj : ∀ i j, Function.Surjective (name i j)

theorem chart_exists {G : Graph} {r b : Nat} (v : Card G.Vertex r) (l : Card G.Label b) :
    Nonempty (UnitChart G r) := by
  obtain ⟨f,fi,fs⟩ := v
  obtain ⟨hub,hubeq⟩ := fs G.hub
  let h (i j : Fin r) := Card.subtype_exists l (fun a=>G.step (f i) a (f j))
  let count (i j : Fin r) := Classical.choose (h i j)
  let c (i j : Fin r) := Classical.choose_spec (h i j)
  exact ⟨⟨f,fi,fs,hub,hubeq,count,fun i j=>Classical.choose (c i j),
    fun i j=>(Classical.choose_spec (c i j)).1,
    fun i j=>(Classical.choose_spec (c i j)).2⟩⟩

theorem resetChart_exists (S : Spec A H) : ∃ r, Nonempty (UnitChart (resetGraph S) r) := by
  obtain ⟨r,v⟩ := state_finite A H
  obtain ⟨b,l⟩ := arrow_finite A
  exact ⟨r,chart_exists v l⟩

namespace UnitChart
variable {G : Graph} {r : Nat} (C : UnitChart G r)

def table : Counts r :=
  fun i => if i.extra=0 then C.count i.src i.dst else 0

theorem good : Good C.table := by
  intro i
  unfold table
  split <;> omega

theorem finite : IsolateShort.FiniteTable C.table := by
  refine ⟨1,?_⟩
  intro i hi
  unfold table; rw [if_neg (by omega)]

theorem letter_unit (x : Letter C.table) : x.edge.extra=0 := by
  have h := x.ok
  unfold table at h
  split at h
  next e => exact e
  next _ => omega

theorem letter_len (x : Letter C.table) : x.edge.len=1 := by
  unfold Edge.len; rw [C.letter_unit]; rfl

def read (x : Letter C.table) :
    {a : G.Label // G.step (C.vertex x.edge.src) a (C.vertex x.edge.dst)} :=
  C.name _ _ ⟨x.idx,by
    have h := x.ok
    unfold table at h
    rw [if_pos (C.letter_unit x)] at h
    omega⟩

noncomputable def index (v : G.Vertex) : Fin r := Classical.choose (C.vertex_surj v)

theorem at_index (v : G.Vertex) : C.vertex (C.index v)=v :=
  Classical.choose_spec (C.vertex_surj v)

theorem index_vertex (i : Fin r) : C.index (C.vertex i)=i := C.vertex_inj (C.at_index _)

theorem index_hub : C.index G.hub=C.hub := by rw [←C.hub_eq,C.index_vertex]

noncomputable def write {v w : G.Vertex} {a : G.Label} (h : G.step v a w) :
    Letter C.table := by
  let b : {a : G.Label // G.step (C.vertex (C.index v)) a (C.vertex (C.index w))} :=
    ⟨a,by rw [C.at_index,C.at_index]; exact h⟩
  let i := Classical.choose (C.name_surj (C.index v) (C.index w) b)
  refine ⟨⟨C.index v,C.index w,0⟩,i.val,?_⟩
  unfold table; rw [if_pos rfl]; exact Int.ofNat_lt.mpr i.isLt

theorem write_src {v w : G.Vertex} {a : G.Label} (h : G.step v a w) :
    (C.write h).edge.src=C.index v := rfl
theorem write_dst {v w : G.Vertex} {a : G.Label} (h : G.step v a w) :
    (C.write h).edge.dst=C.index w := rfl

theorem read_write {v w : G.Vertex} {a : G.Label} (h : G.step v a w) :
    (C.read (C.write h)).val=a := by
  unfold read write
  exact congrArg Subtype.val (Classical.choose_spec (C.name_surj (C.index v) (C.index w) _))

theorem read_inj (x y : Letter C.table) (src : x.edge.src=y.edge.src)
    (dst : x.edge.dst=y.edge.dst) (label : (C.read x).val=(C.read y).val) : x=y := by
  have e : x.edge=y.edge := Edge.ext src dst ((C.letter_unit x).trans (C.letter_unit y).symm)
  obtain ⟨ex,ix,okx⟩ := x
  obtain ⟨ey,iy,oky⟩ := y
  change ex=ey at e
  subst ey
  have e : ix=iy := congrArg Fin.val (C.name_inj ex.src ex.dst (Subtype.ext label))
  subst iy; rfl

theorem write_read (x : Letter C.table) : C.write (C.read x).property=x := by
  apply C.read_inj
  · rw [C.write_src,C.index_vertex]
  · rw [C.write_dst,C.index_vertex]
  · rw [C.read_write]

open Retiming IsolatedInventory
variable {n : Nat}

noncomputable def letterAt (pos : 0<n) (p : Cyclic G n) (i : Int) : Letter C.table :=
  C.write (p.next (modIndex n pos i))

theorem letterAt_src (pos : 0<n) (p : Cyclic G n) (i : Int) :
    (C.letterAt pos p i).edge.src=C.index (p.vertex (modIndex n pos i)) := rfl

theorem letterAt_dst (pos : 0<n) (p : Cyclic G n) (i : Int) :
    (C.letterAt pos p i).edge.dst=C.index (p.vertex (modIndex n pos (i+1))) := by
  rw [modIndex_next]; rfl

theorem letterAt_read (pos : 0<n) (p : Cyclic G n) (i : Int) :
    (C.read (C.letterAt pos p i)).val=p.word (modIndex n pos i) := C.read_write _

theorem letterAt_period (pos : 0<n) (p : Cyclic G n) (i : Int) :
    C.letterAt pos p (i+n)=C.letterAt pos p i := by
  unfold letterAt
  have eq := modIndex_period n pos i
  rw [Int.add_comm] at eq
  exact congrArg (fun k : Fin n=>C.write (p.next k)) eq

noncomputable def tiling (pos : 0<n) (p : Cyclic G n) : Words C.table :=
  fun i x=>x=C.letterAt pos p i

theorem tiled (pos : 0<n) (p : Cyclic G n) : Tiled (lab C.table) (C.tiling pos p) where
  cover i := ⟨i,C.letterAt pos p i,rfl,by omega,by
    change i<i+(C.letterAt pos p i).edge.len
    rw [C.letter_len]; omega⟩
  sep := by
    intro i x j y hx hy
    change x=C.letterAt pos p i at hx
    change y=C.letterAt pos p j at hy
    subst x; subst y
    by_cases eq : i=j
    · exact .inl ⟨eq,congrArg (C.letterAt pos p) eq⟩
    · change _ ∨ i+(C.letterAt pos p i).edge.len≤j ∨ j+(C.letterAt pos p j).edge.len≤i
      rw [C.letter_len,C.letter_len]
      omega
  join := by
    intro i x j y hx hy he
    change x=C.letterAt pos p i at hx
    change y=C.letterAt pos p j at hy
    subst x; subst y
    change i+(C.letterAt pos p i).edge.len=j at he
    rw [C.letter_len] at he
    subst j
    exact (C.letterAt_dst pos p i).trans (C.letterAt_src pos p (i+1)).symm

theorem tiling_period (pos : 0<n) (p : Cyclic G n) :
    shift (C.tiling pos p) n=C.tiling pos p := by
  funext i x; simp only [shift,tiling,C.letterAt_period]

theorem tiling_visit (pos : 0<n) (p : Cyclic G n) (i : Int) :
    HubVisits.Visit (lab C.table) (C.tiling pos p) C.hub i ↔
      p.vertex (modIndex n pos i)=G.hub := by
  constructor
  · rintro ⟨x,hx,hs⟩
    change x=C.letterAt pos p i at hx
    subst x
    change (C.letterAt pos p i).edge.src=C.hub at hs
    rw [C.letterAt_src] at hs
    exact (C.at_index _).symm.trans ((congrArg C.vertex hs).trans C.hub_eq)
  · intro eq
    refine ⟨C.letterAt pos p i,rfl,?_⟩
    change (C.letterAt pos p i).edge.src=C.hub
    rw [C.letterAt_src,eq,C.index_hub]

theorem tiling_inj (pos : 0<n) : Function.Injective (C.tiling pos) := by
  intro p q eq
  have l (i : Fin n) : C.letterAt pos p i.val=C.letterAt pos q i.val := by
    have H : C.tiling pos p i.val (C.letterAt pos p i.val) := rfl
    rwa [eq] at H
  apply Cyclic.ext
  · intro i
    have e := congrArg (fun x : Letter C.table=>x.edge.src) (l i)
    change (C.letterAt pos p i.val).edge.src=(C.letterAt pos q i.val).edge.src at e
    rw [C.letterAt_src,C.letterAt_src,modIndex_nat] at e
    simpa only [C.at_index] using congrArg C.vertex e
  · intro i
    have e := congrArg (fun x : Letter C.table=>(C.read x).val) (l i)
    change (C.read (C.letterAt pos p i.val)).val=(C.read (C.letterAt pos q i.val)).val at e
    rwa [C.letterAt_read,C.letterAt_read,modIndex_nat] at e

theorem tileAt_exists {X : Words C.table} (tile : Tiled (lab C.table) X) (i : Int) :
    ∃ x, X i x := by
  obtain ⟨j,x,h,lo,hi⟩ := tile.cover i
  change i<j+x.edge.len at hi
  rw [C.letter_len] at hi
  have eq : j=i := by omega
  exact ⟨x,eq ▸ h⟩

noncomputable def tileAt {X : Words C.table} (tile : Tiled (lab C.table) X) (i : Int) :
    Letter C.table := Classical.choose (C.tileAt_exists tile i)

theorem tileAt_has {X : Words C.table} (tile : Tiled (lab C.table) X) (i : Int) :
    X i (C.tileAt tile i) := Classical.choose_spec (C.tileAt_exists tile i)

theorem tileAt_unique {X : Words C.table} (tile : Tiled (lab C.table) X) (i : Int)
    {x : Letter C.table} (hx : X i x) : x=C.tileAt tile i := by
  rcases tile.sep hx (C.tileAt_has tile i) with e|e|e
  · exact e.2
  · change i+x.edge.len≤i at e
    have := x.edge.pos
    omega
  · change i+(C.tileAt tile i).edge.len≤i at e
    have := (C.tileAt tile i).edge.pos
    omega

theorem tileAt_next {X : Words C.table} (tile : Tiled (lab C.table) X) (i : Int) :
    (C.tileAt tile i).edge.dst=(C.tileAt tile (i+1)).edge.src :=
  tile.join (C.tileAt_has tile i) (C.tileAt_has tile (i+1)) (by
    change i+(C.tileAt tile i).edge.len=i+1
    rw [C.letter_len])

theorem tileAt_period {X : Words C.table} (tile : Tiled (lab C.table) X) (per : shift X n=X) (i : Int) :
    C.tileAt tile (i+n)=C.tileAt tile i := by
  apply C.tileAt_unique tile i
  have has := C.tileAt_has tile (i+n)
  change shift X n i (C.tileAt tile (i+n)) at has
  rwa [per] at has

noncomputable def readTiling {X : Words C.table} (tile : Tiled (lab C.table) X)
    (per : shift X n=X) : Cyclic G n where
  vertex i := C.vertex (C.tileAt tile i.val).edge.src
  word i := (C.read (C.tileAt tile i.val)).val
  next i := by
    change G.step (C.vertex (C.tileAt tile i.val).edge.src) (C.read (C.tileAt tile i.val)).val
      (C.vertex (C.tileAt tile (↑((i.val+1)%n):Int)).edge.src)
    have nx := C.tileAt_next tile (i.val:Int)
    have st := Eq.mp (congrArg (fun z=>G.step (C.vertex (C.tileAt tile i.val).edge.src)
      (C.read (C.tileAt tile i.val)).val (C.vertex z)) nx) (C.read (C.tileAt tile i.val)).property
    by_cases last : i.val+1=n
    · rw [last,Nat.mod_self,Int.natCast_zero]
      have e : (i.val:Int)+1=n+0 := by omega
      rw [e,Int.add_zero,←Int.zero_add (n:Int),C.tileAt_period tile per] at st
      exact st
    · rw [Nat.mod_eq_of_lt (by omega),Int.natCast_add,Int.natCast_one]
      exact st

theorem tileAt_reduce {X : Words C.table} (tile : Tiled (lab C.table) X)
    (per : shift X n=X) (i : Int) :
    C.tileAt tile (i%n)=C.tileAt tile i := by
  have add (k : Nat) (j : Int) : C.tileAt tile (j+(n:Int)*k)=C.tileAt tile j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Int.natCast_succ,Int.mul_add,Int.mul_one,←Int.add_assoc,C.tileAt_period tile per,ih]
  have mul (k : Int) (j : Int) : C.tileAt tile (j+(n:Int)*k)=C.tileAt tile j := by
    cases k with
    | ofNat k => exact add k j
    | negSucc k =>
      have e := add (k+1) (j+(n:Int)*Int.negSucc k)
      rw [Int.add_assoc,←Int.mul_add,show Int.negSucc k+((k+1:Nat):Int)=0 by omega,Int.mul_zero,Int.add_zero] at e
      exact e.symm
  have e := mul (i/n) (i%n)
  rw [Int.add_comm,Int.mul_ediv_add_emod] at e
  exact e.symm

theorem readTiling_round {X : Words C.table} (tile : Tiled (lab C.table) X)
    (per : shift X n=X) (pos : 0<n) :
    C.tiling pos (C.readTiling tile per)=X := by
  funext i x; apply propext
  have mi : ((modIndex n pos i).val:Int)=i%n := Int.toNat_of_nonneg (Int.emod_nonneg i (by omega))
  have mi' : ((modIndex n pos (i+1)).val:Int)=(i+1)%n := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have l : C.letterAt pos (C.readTiling tile per) i=C.tileAt tile i := by
    apply C.read_inj
    · rw [C.letterAt_src]
      change C.index (C.vertex (C.tileAt tile (modIndex n pos i).val).edge.src)=_
      rw [C.index_vertex,mi,C.tileAt_reduce tile per]
    · rw [C.letterAt_dst]
      change C.index (C.vertex (C.tileAt tile (modIndex n pos (i+1)).val).edge.src)=_
      rw [C.index_vertex,mi',C.tileAt_reduce tile per,C.tileAt_next]
    · rw [C.letterAt_read]
      change (C.read (C.tileAt tile (modIndex n pos i).val)).val=_
      rw [mi,C.tileAt_reduce tile per]
  change x=C.letterAt pos (C.readTiling tile per) i ↔ X i x
  rw [l]
  exact ⟨fun e=>e ▸ C.tileAt_has tile i, C.tileAt_unique tile i⟩

noncomputable def avoidEncode (pos : 0<n) (x : Cyclic.Avoid G n) :
    AvoidFixed C.table C.hub n :=
  ⟨C.tiling pos x.val,C.tiled pos x.val,
    fun i h=>x.property _ ((C.tiling_visit pos x.val i).mp h),C.tiling_period pos x.val⟩

theorem avoidEncode_inj (pos : 0<n) :
    Function.Injective (C.avoidEncode pos) :=
  fun _ _ e=>Subtype.ext (C.tiling_inj pos (congrArg Subtype.val e))

theorem avoidEncode_surj (pos : 0<n) :
    Function.Surjective (C.avoidEncode pos) := by
  intro X
  let p := C.readTiling X.property.1 X.property.2.2
  have eq := C.readTiling_round X.property.1 X.property.2.2 pos
  have avoid (i : Fin n) : p.vertex i≠G.hub := by
    intro h
    apply X.property.2.1 i.val
    rw [←eq]
    apply (C.tiling_visit pos p i.val).mpr
    rwa [modIndex_nat]
  exact ⟨⟨p,avoid⟩,Subtype.ext eq⟩

theorem avoid_card (pos : 0<n) {b : Nat} (h : Card (Cyclic.Avoid G n) b) :
    Card (AvoidFixed C.table C.hub n) b :=
  Card.transport h (C.avoidEncode pos) (C.avoidEncode_inj pos) (C.avoidEncode_surj pos)

theorem index_zero_iff (pos : 0<n) (i : Int) :
    modIndex n pos i=⟨0,pos⟩ ↔ i%(n:Int)=0 := by
  constructor
  · intro e
    have e' := congrArg Fin.val e
    change (i%(n:Int)).toNat=0 at e'
    have := Int.emod_nonneg i (by omega : (n:Int)≠0)
    omega
  · intro e
    apply Fin.ext
    change (i%(n:Int)).toNat=0
    rw [e]; rfl

theorem first_hub_iff (p : First G n) (i : Fin n) :
    (Cyclic.ofLoop p.val).vertex i=G.hub ↔ i.val=0 := by
  constructor
  · intro e
    by_cases zero : i.val=0
    · exact zero
    · exact False.elim (p.property.2 ⟨i.val,by have := i.isLt; omega⟩ (by change 0<i.val; omega) i.isLt e)
  · intro e
    have j : (⟨i.val,by have := i.isLt; omega⟩ : Fin (n+1))=0 := Fin.ext e
    change p.val.vertex ⟨i.val,by omega⟩=G.hub
    rw [j,p.val.start]

open HubPaddingSupply.ReturnPrefix

noncomputable def firstEncode (pos : 0<n) (p : First G n) :
    HubPaddingSupply.ReturnPrefix.Based C.table C.hub n := by
  let q := Cyclic.ofLoop p.val
  refine ⟨C.tiling pos q,C.tiled pos q,C.tiling_period pos q,?_⟩
  intro i
  rw [C.tiling_visit,first_hub_iff]
  exact (⟨fun h=>Fin.ext h,fun h=>congrArg Fin.val h⟩ :
    (modIndex n pos i).val=0 ↔ modIndex n pos i=⟨0,pos⟩).trans (index_zero_iff pos i)

theorem firstEncode_inj (pos : 0<n) : Function.Injective (C.firstEncode pos) :=
  fun _ _ e=>Subtype.ext (Cyclic.ofLoop_inj (C.tiling_inj pos (congrArg Subtype.val e)))

theorem firstEncode_surj (pos : 0<n) : Function.Surjective (C.firstEncode pos) := by
  intro X
  let p := C.readTiling X.property.1 X.property.2.1
  have eq := C.readTiling_round X.property.1 X.property.2.1 pos
  have visits (i : Fin n) : p.vertex i=G.hub ↔ i.val=0 := by
    have h := X.property.2.2 (i.val:Int)
    rw [←eq,C.tiling_visit,modIndex_nat] at h
    rw [Int.emod_eq_of_lt (by omega) (by have := i.isLt; omega)] at h
    exact h.trans ⟨fun e=>by omega,fun e=>by omega⟩
  let q := Cyclic.toLoop p pos ((visits ⟨0,pos⟩).mpr rfl)
  have no (j : Fin (n+1)) (h : 0<j.val) (lt : j.val<n) : q.vertex j≠G.hub := by
    change (if a : j.val<n then p.vertex ⟨j.val,a⟩ else G.hub)≠G.hub
    rw [dif_pos lt]
    intro e
    have eq := (visits ⟨j.val,lt⟩).mp e
    change j.val=0 at eq
    omega
  refine ⟨⟨q,pos,no⟩,Subtype.ext ?_⟩
  change C.tiling pos (Cyclic.ofLoop q)=X.val
  have round : Cyclic.ofLoop q=p := by
    apply Cyclic.ext
    · intro i
      change (if a : i.val<n then p.vertex ⟨i.val,a⟩ else G.hub)=p.vertex i
      rw [dif_pos i.isLt]
    · intro i; rfl
  rw [round,eq]

theorem first_card (pos : 0<n) {b : Nat} (h : Card (First G n) b) :
    Card (HubPaddingSupply.ReturnPrefix.Based C.table C.hub n) b :=
  Card.transport h (C.firstEncode pos) (C.firstEncode_inj pos) (C.firstEncode_surj pos)

end UnitChart
end SFTDimension.ReturnRenewal
