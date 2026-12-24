import SFTDimension.PeriodicAction
import SFTDimension.Transpositions

/-!
Ordinary and twisted periodic points of a graph with a parallel-edge
involution. Alternating the edge names on successive blocks of length r
gives a bijection. It preserves the first r symbols and restricts to the
points moved by the involution.
-/
namespace SFTDimension.TranspositionGraph
open Bipartite OrbitCount PeriodBound

variable {d r : Nat} {A : Mat d d}

/-- An involution on edge names that fixes both endpoints. -/
structure Parallel (A : Mat d d) where
  edge : Arrow A → Arrow A
  src : ∀ a, (edge a).src = a.src
  dst : ∀ a, (edge a).dst = a.dst
  twice : ∀ a, edge (edge a) = a

/-- Exchange two copies of a parallel arrow and fix every other arrow. -/
def swap (a b : Arrow A) (hs : a.src = b.src) (ht : a.dst = b.dst) : Parallel A where
  edge e := if e = a then b else if e = b then a else e
  src e := by
    split
    · subst e
      exact hs.symm
    · split
      · subst e
        exact hs
      · rfl
  dst e := by
    split
    · subst e
      exact ht.symm
    · split
      · subst e
        exact ht
      · rfl
  twice e := by
    by_cases h : a = b
    · subst b
      by_cases g : e = a <;> simp [g]
    · by_cases g : e = a
      · subst e
        simp [Ne.symm h]
      · by_cases k : e = b <;> simp [g,k,Ne.symm h]

variable (τ : Parallel A)

/-- Renaming at every time is a radius-zero block automorphism. -/
def rename (x : Point A) : Point A where
  word i := τ.edge (x.word i)
  next i := by rw [τ.dst,τ.src,x.next]

theorem rename_twice (x : Point A) : rename τ (rename τ x) = x := by
  apply Point.ext
  funext i
  exact τ.twice _

theorem rename_local : Local 0 (rename τ) := by
  intro x y i j agree
  apply congrArg τ.edge
  simpa using agree 0 (by omega) (by omega)

def block : BlockIso A A :=
  ⟨rename τ, rename τ, rename_twice τ, rename_twice τ, 0, 0, rename_local τ, rename_local τ⟩

/-! ### Alternating blocks on the entire two-sided sequence -/

/-- Euclidean division numbers the block immediately before time zero by
−1, so that odd blocks alternate correctly on both sides. -/
def letter (r : Nat) (i : Int) (a : Arrow A) : Arrow A :=
  if (i / (r:Int)) % 2 = 0 then a else τ.edge a

theorem letter_src (r : Nat) (i : Int) (a : Arrow A) :
    (letter τ r i a).src = a.src := by
  unfold letter
  split
  · rfl
  · exact τ.src _

theorem letter_dst (r : Nat) (i : Int) (a : Arrow A) :
    (letter τ r i a).dst = a.dst := by
  unfold letter
  split
  · rfl
  · exact τ.dst _

def twist (r : Nat) (x : Point A) : Point A where
  word i := letter τ r i (x.word i)
  next i := by rw [letter_dst,letter_src,x.next]

theorem twist_twice (r : Nat) (x : Point A) : twist τ r (twist τ r x) = x := by
  apply Point.ext
  funext i
  simp only [twist,letter]
  split
  · rfl
  · exact τ.twice _

theorem twist_inj (r : Nat) : Function.Injective (twist τ r) := by
  intro x y h
  rw [← twist_twice τ r x,← twist_twice τ r y,h]

theorem twist_rename (r : Nat) (x : Point A) :
    twist τ r (rename τ x) = rename τ (twist τ r x) := by
  apply Point.ext
  funext i
  simp only [twist,letter,rename]
  split <;> rfl

theorem twist_window (r : Nat) (x : Point A) : Window r (twist τ r x) x := by
  intro i
  have e : (i.val:Int) / (r:Int) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  simp [twist,letter,e]

theorem next_block (hr : 0 < r) (i : Int) (a : Arrow A) :
    letter τ r ((r:Int)+i) a = τ.edge (letter τ r i a) := by
  have e : ((r:Int)+i) / (r:Int) = 1 + i/(r:Int) := by
    rw [Int.add_ediv_of_dvd_left (Int.dvd_refl _),Int.ediv_self (by omega)]
  unfold letter
  rw [e]
  by_cases h : (i/(r:Int)) % 2 = 0
  · rw [if_neg (by omega),if_pos h]
  · rw [if_pos (by omega),if_neg h,τ.twice]

/-- Passing one full block interchanges the two edge namings. -/
theorem twist_shift (hr : 0 < r) (x : Point A) :
    (twist τ r x).shift r = rename τ (twist τ r (x.shift r)) := by
  apply Point.ext
  funext i
  exact next_block τ hr i _

theorem twisted_of_fixed (hr : 0 < r) {x : Point A} (h : x.shift r = x) :
    (twist τ r x).shift r = rename τ (twist τ r x) := by
  rw [twist_shift τ hr,h]

theorem fixed_of_twisted (hr : 0 < r) {x : Point A} (h : x.shift r = rename τ x) :
    (twist τ r x).shift r = twist τ r x := by
  rw [twist_shift τ hr,h,twist_rename,rename_twice]

theorem twisted_period {x : Point A} (h : x.shift r = rename τ x) :
    x.shift (↑(2*r) : Int) = x := by
  rw [show (↑(2*r):Int) = (r:Int)+r by omega,← shift_add,h,← (rename_local τ).shift,
    h,rename_twice]

/-! ### Bijection of points and unique extension of closed walks -/

abbrev Ordinary (A : Mat d d) (r : Nat) := {x : Point A // x.shift r = x}

abbrev Twisted (r : Nat) := {x : Point A // x.shift r = rename τ x}

def toTwisted (hr : 0 < r) (x : Ordinary A r) : Twisted τ r :=
  ⟨twist τ r x.val,twisted_of_fixed τ hr x.property⟩

def toOrdinary (hr : 0 < r) (x : Twisted τ r) : Ordinary A r :=
  ⟨twist τ r x.val,fixed_of_twisted τ hr x.property⟩

theorem left (hr : 0 < r) (x : Ordinary A r) :
    toOrdinary τ hr (toTwisted τ hr x) = x :=
  Subtype.ext (twist_twice τ r _)

theorem right (hr : 0 < r) (x : Twisted τ r) :
    toTwisted τ hr (toOrdinary τ hr x) = x :=
  Subtype.ext (twist_twice τ r _)

theorem bijection (hr : 0 < r) :
    Function.Injective (toTwisted τ hr) ∧ Function.Surjective (toTwisted τ hr) := by
  constructor
  · intro x y e
    rw [← left τ hr x,← left τ hr y,e]
  · exact fun y => ⟨toOrdinary τ hr y,right τ hr y⟩

theorem twisted_window_eq (hr : 0 < r) {x y : Point A}
    (hx : x.shift r = rename τ x) (hy : y.shift r = rename τ y)
    (w : Window r x y) : x = y := by
  apply twist_inj τ r
  apply window_eq hr (fixed_of_twisted τ hr hx) (fixed_of_twisted τ hr hy)
  intro i
  rw [twist_window τ r x i,twist_window τ r y i,w i]

/-- Every length-r closed walk has a unique twisted extension. -/
theorem closed_extension {v : Fin d} (hr : 0 < r) (p : Walk A v v r) :
    ∃ x : Twisted τ r, (∀ i : Fin r, x.val.word i.val = p.edge i.val) ∧
      ∀ y : Twisted τ r, (∀ i : Fin r, y.val.word i.val = p.edge i.val) → y = x := by
  let x := toTwisted τ hr ⟨p.repeatPoint hr,p.shift_repeat hr⟩
  have e (i : Fin r) : x.val.word i.val = p.edge i.val :=
    (twist_window τ r _ i).trans (p.symbol hr i.val i.isLt)
  exact ⟨x,e,fun y h => Subtype.ext (twisted_window_eq τ hr y.property x.property
    (fun i => (h i).trans (e i).symm))⟩

/-- Conversely the first r symbols of a twisted point close up, because
the renaming preserves the endpoints of the next arrow. -/
theorem first_closed (hr : 0 < r) (x : Twisted τ r) :
    Closed r (fun i => x.val.word i) := by
  refine ⟨hr,fun i => ?_⟩
  rw [x.val.next]
  by_cases e : i.val + 1 = r
  · have eq := congrArg (fun y : Point A => y.word 0) x.property
    simp only [Point.shift,Int.add_zero,rename] at eq
    rw [e,Nat.mod_self,show (i.val:Int)+1 = r by omega,eq,τ.src]
    rfl
  · simp only [Nat.mod_eq_of_lt (by omega : i.val+1 < r),Int.natCast_succ]

/-- Reuse the closed-word enumeration of ordinary periodic points. -/
def twistedList (r : Nat) : List (Point A) :=
  (OrbitCount.fixed A r).map (twist τ r)

theorem mem_twistedList (hr : 0 < r) (x : Point A) :
    x ∈ twistedList τ r ↔ x.shift r = rename τ x := by
  rw [twistedList,List.mem_map]
  constructor
  · rintro ⟨y,h,rfl⟩
    exact twisted_of_fixed τ hr (mem_fixed.mp h).2
  · intro h
    exact ⟨_,mem_fixed.mpr ⟨hr,fixed_of_twisted τ hr h⟩,twist_twice τ r x⟩

/-! ### Cancellation of pointwise fixed orbits -/

theorem moved_iff (r : Nat) (x : Point A) :
    rename τ (twist τ r x) ≠ twist τ r x ↔ rename τ x ≠ x := by
  rw [← twist_rename]
  exact ⟨fun h e => h (congrArg _ e),fun h e => h (twist_inj τ r e)⟩

def ordinaryMoved (r : Nat) (x : Point A) : Prop :=
  x.shift r = x ∧ rename τ x ≠ x

def twistedMoved (r : Nat) (x : Point A) : Prop :=
  x.shift r = rename τ x ∧ rename τ x ≠ x

theorem moved_twist (hr : 0 < r) (x : Point A) :
    twistedMoved τ r (twist τ r x) ↔ ordinaryMoved τ r x := by
  unfold twistedMoved ordinaryMoved
  rw [moved_iff]
  constructor
  · rintro ⟨h,m⟩
    have e := fixed_of_twisted τ hr h
    rw [twist_twice] at e
    exact ⟨e,m⟩
  · exact fun h => ⟨twisted_of_fixed τ hr h.1,h.2⟩

/-- Finite cardinality expressed using a duplicate-free enumeration. -/
def HasCount (P : Point A → Prop) (k : Nat) : Prop :=
  ∃ l : List (Point A), l.Nodup ∧ (∀ x, x ∈ l ↔ P x) ∧ l.length = k

theorem moved_count_eq {k l : Nat} (hr : 0 < r)
    (ord : HasCount (ordinaryMoved τ r) k) (twi : HasCount (twistedMoved τ r) l) :
    k = l := by
  classical
  obtain ⟨xs,nx,hx,rfl⟩ := ord
  obtain ⟨ys,ny,hy,rfl⟩ := twi
  have nm : (xs.map (twist τ r)).Nodup := by
    apply List.pairwise_map.mpr
    exact nx.imp (fun h e => h (twist_inj τ r e))
  have mem (z : Point A) : z ∈ xs.map (twist τ r) ↔ z ∈ ys := by
    rw [List.mem_map,hy]
    constructor
    · rintro ⟨x,h,rfl⟩
      exact (moved_twist τ hr x).mpr ((hx x).mp h)
    · intro h
      refine ⟨twist τ r z,(hx _).mpr ((moved_twist τ hr _).mp ?_),twist_twice τ r z⟩
      rwa [twist_twice]
  have p : (xs.map (twist τ r)).Perm ys := by
    apply List.perm_iff_count.mpr
    intro z
    simp only [nm.count,ny.count,mem]
  simpa using p.length_eq

/-- The outstanding orbit enumeration is a separate input. If the two
lists count the indicated moved points, the twist proves their balance. -/
theorem balance {t u : Nat → Nat}
    (ord : ∀ n, 0 < n → HasCount (ordinaryMoved τ n)
      (Transpositions.total (fun d => d * (2*t d + u d)) n))
    (twi : ∀ n, 0 < n → HasCount (twistedMoved τ n)
      (Transpositions.oddTotal (fun d => 2*d * u (2*d)) n)) :
    Transpositions.Balance t u :=
  fun n hn => moved_count_eq τ hn (ord n hn) (twi n hn)

end SFTDimension.TranspositionGraph
