import SFTDimension.IsolateShort
import SFTDimension.ShortWindow

/-! From the phase-separating window presentation to its isolated short
cycle subtable. The protected edge table is defined using short points;
no period enumeration is used in the proof. -/
namespace SFTDimension.ShortCycleTable
open Rectangle Bipartite ShortWindow IsolateShort
variable {d m : Nat} {A : Mat d d}
noncomputable section
open Classical

def unit (A : Mat d d) : Counts d := fun j =>
  if j.extra=0 then (mult A j.src j.dst : Int) else 0

def support (A : Mat d d) (m : Nat) (j : Edge d) : Prop :=
  j.extra=0 ∧ ∃ x : Point A, Short m x ∧ (x.word 0).src=j.src ∧ (x.word 0).dst=j.dst

def protect (A : Mat d d) (m : Nat) : Counts d := fun j => if support A m j then 1 else 0

theorem protect_good (A : Mat d d) (m : Nat) : Good (protect A m) := by
  intro j; unfold protect; split <;> omega

theorem unit_good (A : Mat d d) : Good (unit A) := by
  intro j; unfold unit; split <;> omega

theorem unit_finite (A : Mat d d) : FiniteTable (unit A) := by
  exact ⟨0,fun j h => by simp [unit,show j.extra≠0 by omega]⟩

theorem lower_protect (A : Mat d d) (m : Nat) : ∀ j, protect A m j≤unit A j := by
  intro j
  unfold protect
  split
  next h =>
    obtain ⟨z,x,_,s,t⟩ := h
    rw [unit,if_pos z,←s,←t]
    have := (x.word 0).copy.isLt
    omega
  next => exact unit_good A j

theorem positive_unit {j : Edge d} (h : 0 < unit A j) :
    j.extra=0 ∧ 0 < mult A j.src j.dst := by
  unfold unit at h
  split at h <;> omega

def arrowOf (j : Edge d) (h : 0 < unit A j) : Arrow A :=
  ⟨j.src,j.dst,⟨0,(positive_unit h).2⟩⟩

/-- Read a unit-table walk as an ordinary named path, using a specified
final dummy edge to record the endpoint. -/
theorem read_walk {u v : Fin d} {n : Nat} (w : IsolateShort.Walk (unit A) u v n)
    (a : Arrow A) (ha : a.src=v) : Nonempty (PeriodBound.Walk A u v n) := by
  induction w with
  | nil => exact ⟨⟨fun _ => a,ha,ha,by intro i h; omega⟩⟩
  | @cons j v n pos tail ih =>
    obtain ⟨p⟩ := ih ha
    have z := (positive_unit pos).1
    let b := arrowOf j pos
    have bdst : b.dst=j.dst := rfl
    rw [z, Nat.zero_add,Nat.add_comm]
    exact ⟨p.cons b bdst⟩

theorem clean (h : Simple A) : Clean (protect A m) (unit A) m := by
  intro j n res w len
  have pos : 0 < unit A j := Int.lt_of_le_of_lt (protect_good A m j) res
  have z := (positive_unit pos).1
  let a := arrowOf j pos
  obtain ⟨p⟩ := read_walk w a rfl
  let q := p.cons a rfl
  let x := q.repeatPoint (by omega : 0<n+1)
  have xa : x.word 0=a := by
    change (q.repeatPoint _).word (0:Nat)=a
    rw [PeriodBound.Walk.symbol q (by omega : 0<n+1) 0 (by omega)]
    rfl
  have sp : support A m j := ⟨z,x,⟨n+1,by omega,by omega,q.shift_repeat (by omega)⟩,
    by rw [xa]; rfl,by rw [xa]; rfl⟩
  rw [protect,if_pos sp,unit,if_pos z] at res
  have := h j.src j.dst
  omega

theorem supported {j : Edge d} (h : 0<protect A m j) : support A m j := by
  unfold protect at h
  split at h
  · assumption
  · omega

theorem unique_out (sep : VertexSeparates m A) {i j : Edge d}
    (hi : 0<protect A m i) (hj : 0<protect A m j) (eq : i.src=j.src) : i=j := by
  obtain ⟨zi,x,hx,sx,tx⟩ := supported hi
  obtain ⟨zj,y,hy,sy,ty⟩ := supported hj
  have same := sep x y hx hy (sx.trans (eq.trans sy.symm))
  have dt : i.dst=j.dst := by rw [←tx,←ty,same]
  cases i; cases j; simp_all

theorem shifted {x : Point A} (h : Short m x) (t : Int) : Short m (x.shift t) := by
  obtain ⟨p,hp,pm,per⟩ := h
  exact ⟨p,hp,pm,OrbitCount.shift_period per t⟩

theorem unique_in (sep : VertexSeparates m A) {i j : Edge d}
    (hi : 0<protect A m i) (hj : 0<protect A m j) (eq : i.dst=j.dst) : i=j := by
  obtain ⟨zi,x,hx,sx,tx⟩ := supported hi
  obtain ⟨zj,y,hy,sy,ty⟩ := supported hj
  have s : ((x.shift 1).word 0).src=((y.shift 1).word 0).src := by
    change (x.word (1+0)).src=(y.word (1+0)).src
    simpa only [Int.add_zero,Int.zero_add] using (x.next 0).symm.trans (tx.trans (eq.trans (ty.symm.trans (y.next 0))))
  have same := sep (x.shift 1) (y.shift 1) (shifted hx 1) (shifted hy 1) s
  have xy : x=y := by
    simpa [OrbitCount.shift_add,OrbitCount.shift_zero] using congrArg (fun z : Point A => z.shift (-1)) same
  have st : i.src=j.src := by rw [←sx,←sy,xy]
  cases i; cases j; simp_all


section UnitName
open PrivateUnit UnitPhase PeriodicAction

def unitSubdivision (A : Mat d d) : Subdivision (unit A) :=
  ⟨0,fun j h => by simp [unit,show j.extra≠0 by omega]⟩

theorem letter_extra (a : Letter (unit A)) : a.edge.extra=0 := by
  have h := a.ok
  unfold unit at h
  split at h
  · assumption
  · omega

def asLetter (a : Arrow A) : Letter (unit A) :=
  ⟨⟨a.src,a.dst,0⟩,a.copy.val,by simp [unit]⟩

def asArrow (a : Letter (unit A)) : Arrow A :=
  ⟨a.edge.src,a.edge.dst,⟨a.idx,by have h := a.ok; rw [unit,if_pos (letter_extra a)] at h; omega⟩⟩

@[simp] theorem arrow_letter (a : Arrow A) : asArrow (asLetter a)=a := by cases a; rfl

@[simp] theorem letter_arrow (a : Letter (unit A)) : asLetter (asArrow a)=a := by
  have e := letter_extra a
  obtain ⟨⟨i,j,k⟩,n,h⟩ := a
  change k=0 at e
  subst k; rfl

def asPhase (a : Arrow A) : Phase (@Letter.edge d (unit A)) := first _ (asLetter a)

def fromPhase (p : Phase (@Letter.edge d (unit A))) : Arrow A := asArrow p.letter

@[simp] theorem from_asPhase (a : Arrow A) : fromPhase (asPhase a)=a := arrow_letter a

@[simp] theorem as_fromPhase (p : Phase (@Letter.edge d (unit A))) : asPhase (fromPhase p)=p := by
  have e := letter_extra p.letter
  apply Phase.ext
  · exact letter_arrow p.letter
  · change 0=p.offset
    have := p.bound
    omega

theorem unit_adj (p q : Phase (@Letter.edge d (unit A))) :
    Adj p q ↔ (fromPhase p).dst=(fromPhase q).src := by
  have ep : p.offset=0 := by have := p.bound; have := letter_extra p.letter; omega
  have eq : q.offset=0 := by have := q.bound; have := letter_extra q.letter; omega
  simp [Adj,ep,eq,letter_extra,fromPhase,asArrow]

def toSequence (x : Point A) : Seq (@Letter.edge d (unit A)) where
  word i := asPhase (x.word i)
  next i := (unit_adj _ _).mpr (by simpa only [from_asPhase] using x.next i)

def ofSequence (x : Seq (@Letter.edge d (unit A))) : Point A where
  word i := fromPhase (x.word i)
  next i := (unit_adj _ _).mp (x.next i)

/-- The private subdivision of a unit table is just a one-block
renaming of the original ordinary graph. -/
def unitIso (A : Mat d d) : BlockIso A (unitSubdivision A).matrix where
  act x := PrivateUnit.toPoint (unitSubdivision A).vertices (unitSubdivision A).names (toSequence x)
  inv x := ofSequence (PrivateUnit.toSeq (unitSubdivision A).vertices (unitSubdivision A).names x)
  left x := by
    rw [seq_point]
    apply Point.ext; funext i; exact from_asPhase (x.word i)
  right x := by
    have e : toSequence (ofSequence (PrivateUnit.toSeq (unitSubdivision A).vertices (unitSubdivision A).names x)) =
        PrivateUnit.toSeq (unitSubdivision A).vertices (unitSubdivision A).names x := by
      apply Seq.ext; funext i; exact as_fromPhase _
    rw [e,point_seq]
  m := 0
  n := 0
  forward x y i j h := by
    have eq := h 0 (by omega) (by omega)
    simp only [Int.add_zero] at eq
    change PrivateUnit.unitArrow _ _ (asPhase (x.word i)) = PrivateUnit.unitArrow _ _ (asPhase (y.word j))
    rw [eq]
  backward x y i j h := by
    have eq := h 0 (by omega) (by omega)
    simp only [Int.add_zero] at eq
    change fromPhase (PrivateUnit.phase _ _ (x.word i)) = fromPhase (PrivateUnit.phase _ _ (y.word j))
    rw [eq]

end UnitName

open PrivateUnit UnitPhase PeriodicAction

def preparedIso {e : Nat} {B : Mat e e} {C : Counts e}
    (F : BlockIso A B) (b : Subdivision C) (f : Conj (unit B) C) : BlockIso A b.matrix :=
  (F.thenIso (unitIso B)).thenIso
    (privateIso (unitSubdivision B).vertices (unitSubdivision B).names b.vertices b.names
      f 0 b.cutoff (letter_bound (unitSubdivision B).finite) (letter_bound b.finite))

/-- Every primitive graph admits a finite weighted presentation whose
edges of duration at most m are precisely the separated short cycles.
The resulting time-one conjugacy is tracked by ordinary named SSE. -/
theorem primitive (h : Primitive A) (m : Nat) :
    ∃ (e : Nat) (B : Mat e e) (C : Counts e) (b : Subdivision C)
      (F : BlockIso A B) (f : Conj (unit B) C) (U : Iso A b.matrix),
      VertexSeparates m B ∧ Simple B ∧ Good C ∧
      (∀ j : Edge e, j.extra<m → C j = protect B m j) ∧
      Tracks U.act (preparedIso F b f).act := by
  obtain ⟨e,B,F,_,_,sep,simple⟩ := exists_window h m
  obtain ⟨C,_,⟨k,hk⟩,g,⟨f⟩,eq⟩ := prepare_finite (protect_good B m)
    (clean simple) (lower_protect B m) (unit_finite B)
  let b : Subdivision C := ⟨k,hk⟩
  obtain ⟨U,hu⟩ := TrackedWindows.all_traversal (preparedIso F b f)
  exact ⟨e,B,C,b,F,f,U,sep,simple,g,eq,hu⟩

end
end SFTDimension.ShortCycleTable
