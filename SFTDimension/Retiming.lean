import SFTDimension.Flexible

/-!
## Simultaneous changes of cuts on count tables

An offset on each vertex and a permutation of vertex names act on a
weighted multigraph. We construct the new count table, including the zero
entries with no positive-length preimage, and the bijection on its full
labelled alphabet. The block code has both radii bounded by the largest
absolute offset. Our phase convention is left shift in unit time.
-/

namespace SFTDimension.Rectangle.Retiming
open Periodic
variable {d : Nat} {A B : Counts d}

/-- A visit to a vertex, specified in the original integer clock. -/
def Visit (o : Fin d) (X : Words A) (i : Int) : Prop :=
  ∃ x, X i x ∧ x.edge.src = o

/-- All starts are at loops. This includes arbitrary streams of direct
hub returns, as well as a point on any principal orbit. -/
def Diagonal (X : Words A) : Prop := ∀ i x, X i x → x.edge.src = x.edge.dst

def shift {α : Type} (X : Starts α) (t : Int) : Starts α := fun i => X (i+t)

theorem shift_code {α β : Type} {r : Nat} {f : Starts α → Starts β}
    (h : Window r f) (X : Starts α) (t : Int) : f (shift X t) = shift (f X) t := by
  funext i b
  apply propext
  apply h _ _ i (i+t)
  intro k _ _ x
  unfold shift
  rw [show i + k + t = i + t + k by omega]

/-- At phase t the start at zero in the base configuration has
moved to position -t. -/
def orbit (x : Letter A) (t : Int) : Words A :=
  fun i y => y = x ∧ (i+t) % x.edge.len = 0

theorem orbit_shift (x : Letter A) (t : Int) :
    orbit x t = shift (orbit x 0) t := by
  funext i y
  simp [shift, orbit]

theorem orbit_diag {x : Letter A} (h : x.edge.src = x.edge.dst) (t : Int) :
    Diagonal (orbit x t) := by
  rintro i y ⟨rfl,_⟩
  exact h

theorem orbit_tiled {x : Letter A} (h : x.edge.src = x.edge.dst) (t : Int) :
    Tiled (lab A) (orbit x t) where
  cover i := by
    have := x.edge.pos
    have := Int.emod_nonneg (i+t) (show x.edge.len ≠ 0 by omega)
    have := Int.emod_lt_of_pos (i+t) x.edge.pos
    refine ⟨i-(i+t)%x.edge.len,x,⟨rfl,?_⟩,by omega,by unfold lab; omega⟩
    rw [show i-(i+t)%x.edge.len+t = (i+t)-(i+t)%x.edge.len by omega]
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (Int.emod_emod _ _).symm
  sep := by
    rintro i y j z ⟨rfl,hi⟩ ⟨rfl,hj⟩
    unfold lab
    have small (a b : Int) (ha : (a+t) % z.edge.len = 0)
        (hb : (b+t) % z.edge.len = 0) (lo : a ≤ b) (hi : b < a + z.edge.len) :
        a = b := by
      have q := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (hb.trans ha.symm)
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at q
      omega
    by_cases e : i = j
    · exact .inl ⟨e,rfl⟩
    · right
      have := small i j hi hj
      have := small j i hj hi
      omega
  join := by
    rintro i y j z ⟨rfl,_⟩ ⟨rfl,_⟩ _
    exact h.symm

theorem orbit_phase {x : Letter A} {t s : Int} :
    orbit x t = orbit x s ↔ t % x.edge.len = s % x.edge.len := by
  constructor
  · intro eq
    have e : orbit x t (-s) x := by rw [eq]; simp [orbit,show -s+s = 0 by omega]
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    rw [show t-s = -s+t by omega]
    exact e.2
  · intro e
    funext i y
    simp only [orbit]
    rw [← Int.add_emod_emod i t, e, Int.add_emod_emod]

theorem orbit_least (x : Letter A) (t : Int) :
    shift (orbit x t) x.edge.len = orbit x t ∧
    ∀ q : Int, 0 < q → q < x.edge.len → shift (orbit x t) q ≠ orbit x t := by
  have move (q : Int) : shift (orbit x t) q = orbit x (t+q) := by
    funext i y
    simp only [shift,orbit,show i+q+t = i+(t+q) by omega]
  constructor
  · rw [move,orbit_phase, Int.add_emod_right]
  · intro q hq hlt eq
    rw [move,orbit_phase,Int.emod_eq_emod_iff_emod_sub_eq_zero,
      show t+q-t = q by omega,Int.emod_eq_of_lt (Int.le_of_lt hq) hlt] at eq
    omega

/-- The vertex names in the result are σ.act v. The displacement at
the old vertex v is u v. -/
structure Cut (d : Nat) where
  σ : Perm (Fin d)
  u : Fin d → Int
  radius : Nat
  bound : ∀ v, -(radius : Int) ≤ u v ∧ u v ≤ radius

namespace Cut

variable (p : Cut d)
def length (e : Edge d) : Int := e.len + p.u e.dst - p.u e.src

/-- Positivity is required only on occupied edges. -/
def Legal (A : Counts d) : Prop := ∀ e, 0 < A e → 0 < p.length e

def edge (e : Edge d) : Edge d :=
  ⟨p.σ.act e.src,p.σ.act e.dst,(p.length e - 1).toNat⟩

def backLength (j : Edge d) : Int :=
  j.len + p.u (p.σ.undo j.src) - p.u (p.σ.undo j.dst)

def pre (j : Edge d) : Edge d :=
  ⟨p.σ.undo j.src,p.σ.undo j.dst,(p.backLength j - 1).toNat⟩

def table (A : Counts d) : Counts d := fun j =>
  if 0 < p.backLength j then A (p.pre j) else 0

theorem good (g : Good A) : Good (p.table A) := by
  intro j
  unfold table
  split
  · apply g
  · omega

theorem len {e : Edge d} (he : 0 < p.length e) : (p.edge e).len = p.length e := by
  simp only [Edge.len,edge]
  omega

theorem back_len {j : Edge d} (hj : 0 < p.backLength j) :
    (p.pre j).len = p.backLength j := by
  simp only [Edge.len,pre]
  omega

theorem back_edge {e : Edge d} (he : 0 < p.length e) :
    p.backLength (p.edge e) = e.len := by
  rw [backLength,p.len he]
  simp only [edge,p.σ.left,length]
  omega

theorem length_pre {j : Edge d} (hj : 0 < p.backLength j) :
    p.length (p.pre j) = j.len := by
  rw [length,p.back_len hj]
  simp only [pre,backLength]
  omega

theorem pre_edge {e : Edge d} (he : 0 < p.length e) : p.pre (p.edge e) = e := by
  apply Edge.ext
  · exact p.σ.left _
  · exact p.σ.left _
  · simp [pre,p.back_edge he,Edge.len]

theorem edge_pre {j : Edge d} (hj : 0 < p.backLength j) : p.edge (p.pre j) = j := by
  apply Edge.ext
  · exact p.σ.right _
  · exact p.σ.right _
  · simp [edge,p.length_pre hj,Edge.len]

theorem count (A : Counts d) {e : Edge d} (he : 0 < p.length e) :
    p.table A (p.edge e) = A e := by
  rw [table,p.back_edge he,if_pos e.pos,p.pre_edge he]

theorem occupied {j : Edge d} (hj : 0 < p.table A j) :
    0 < p.backLength j ∧ 0 < A (p.pre j) ∧ p.table A j = A (p.pre j) := by
  unfold table at *
  split at hj
  next h => exact ⟨h,hj,if_pos h⟩
  next => omega

theorem pos (h : p.Legal A) (x : Letter A) : 0 < p.length x.edge :=
  h _ (by have := x.ok; omega)

def send (h : p.Legal A) (x : Letter A) : Letter (p.table A) :=
  ⟨p.edge x.edge,x.idx,by rw [p.count A (p.pos h x)]; exact x.ok⟩

def un (y : Letter (p.table A)) : Letter A :=
  ⟨p.pre y.edge,y.idx,by
    have e := p.occupied (A:=A) (j:=y.edge) (by have := y.ok; omega)
    rw [← e.2.2]
    exact y.ok⟩

theorem left (h : p.Legal A) (x : Letter A) : p.un (p.send h x) = x :=
  Letter.ext (p.pre_edge (p.pos h x)) rfl

theorem right (h : p.Legal A) (y : Letter (p.table A)) : p.send h (p.un y) = y :=
  Letter.ext (p.edge_pre (p.occupied (A:=A) (j:=y.edge) (by have := y.ok; omega)).1) rfl

def timed (A : Counts d) (x : Letter A) := p.edge x.edge

def timing (h : p.Legal A) : Timing (lab A) (p.timed A) where
  m x := p.u x.edge.src
  radius := p.radius
  bound _ := p.bound _
  adj x y := by
    change x.edge.dst = y.edge.src ↔ p.σ.act x.edge.dst = p.σ.act y.edge.src
    exact ⟨congrArg p.σ.act,fun e => by simpa only [p.σ.left] using congrArg p.σ.undo e⟩
  len x y xy := by
    change x.edge.dst = y.edge.src at xy
    rw [timed,p.len (p.pos h x),length, xy]

def code (h : p.Legal A) : Conj A (p.table A) :=
  (p.timing h).iso.thenIso
    (.rename (p.send h) p.un (p.left h) (p.right h) (fun _ => rfl))

theorem move (h : p.Legal A) : Move (lab A) (lab (p.table A)) :=
  .trans (.time (p.timing h)) (.rename (p.send h) p.un (p.left h) (p.right h) (fun _ => rfl))

theorem radii (h : p.Legal A) :
    (p.code h).m = p.radius ∧ (p.code h).n = p.radius := by
  simp [code,TilingIso.thenIso,TilingIso.rename,timing,Timing.iso]

theorem bounded (h : p.Legal A) {N : Nat} (b : Bounded (lab A) N) :
    Bounded (lab (p.table A)) (N+2*p.radius) := by
  intro y
  rw [← p.right h y]
  let x := p.un y
  change (p.edge x.edge).len ≤ _
  rw [p.len (p.pos h x),length]
  have z : x.edge.len ≤ N := b x
  have := p.bound x.edge.src
  have := p.bound x.edge.dst
  omega

theorem start (h : p.Legal A) (X : Words A) (i : Int) (x : Letter A) :
    (p.code h).act X i (p.send h x) ↔ X (i - p.u x.edge.src) x := by
  change X (i - p.u (p.un (p.send h x)).edge.src) (p.un (p.send h x)) ↔ _
  rw [p.left h x]

theorem visit (h : p.Legal A) (X : Words A) (o : Fin d) (i : Int) :
    Visit (p.σ.act o) ((p.code h).act X) i ↔ Visit o X (i - p.u o) := by
  constructor
  · rintro ⟨y,hy,hs⟩
    rw [← p.right h y] at hs hy
    rw [p.start] at hy
    have eq : (p.un y).edge.src = o := by
      change p.σ.act (p.un y).edge.src = p.σ.act o at hs
      simpa only [p.σ.left] using congrArg p.σ.undo hs
    rw [eq] at hy
    exact ⟨_,hy,eq⟩
  · rintro ⟨x,hx,hs⟩
    refine ⟨p.send h x,(p.start h X i x).mpr ?_,congrArg p.σ.act hs⟩
    rwa [hs]

theorem loop_len {e : Edge d} (he : e.src = e.dst) : p.length e = e.len := by
  rw [length,he]
  omega

theorem phase (h : p.Legal A) {x : Letter A} (he : x.edge.src = x.edge.dst) (t : Int) :
    (p.code h).act (orbit x t) = orbit (p.send h x) (t - p.u x.edge.src) := by
  funext i y
  rw [← p.right h y]
  generalize p.un y = z
  apply propext
  rw [p.start]
  have l : (p.send h x).edge.len = x.edge.len :=
    (p.len (p.pos h x)).trans (p.loop_len he)
  have e : p.send h z = p.send h x ↔ z = x :=
    ⟨fun a => by simpa only [p.left h] using congrArg p.un a,congrArg (p.send h)⟩
  simp only [orbit,e,l]
  by_cases a : z = x
  · subst z
    rw [show i-p.u x.edge.src+t = i+(t-p.u x.edge.src) by omega]
  · simp [a]

end Cut
end SFTDimension.Rectangle.Retiming
