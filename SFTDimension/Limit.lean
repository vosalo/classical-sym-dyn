import SFTDimension.Matrix
/-! Ordered direct limit. Representatives are coherent tails of row vectors.
Equality and positivity are eventual. -/
namespace SFTDimension
variable {d e : Nat}
structure Tail (A : Mat d d) where
  atN : Nat → Vec d
  law : ∃ k, ∀ n ≥ k, atN (n+1) = A (atN n)

namespace Tail
variable {A : Mat d d}
def eqv (A : Mat d d) : Setoid (Tail A) where
  r x y := ∃ k, ∀ n ≥ k, x.atN n = y.atN n
  iseqv := by
    constructor
    · exact fun _ => ⟨0,fun _ _ => rfl⟩
    · rintro x y ⟨k,h⟩
      exact ⟨k,fun n hn => (h n hn).symm⟩
    · rintro x y z ⟨k,h⟩ ⟨l,g⟩
      exact ⟨k+l,fun n hn => (h n (by omega)).trans (g n (by omega))⟩

def start (A : Mat d d) (k : Nat) (v : Vec d) : Tail A where
  atN n := A.pow (n-k) v
  law := ⟨k,fun n hn => by rw [show n+1-k=n-k+1 by omega, Mat.pow_succ]⟩

def plus (x y : Tail A) : Tail A where
  atN n i := x.atN n i + y.atN n i
  law := by
    obtain ⟨k,h⟩ := x.law
    obtain ⟨l,g⟩ := y.law
    refine ⟨k+l,fun n hn => ?_⟩
    funext j
    rw [h _ (by omega),g _ (by omega),Mat.add]

def minus (x : Tail A) : Tail A where
  atN n i := -x.atN n i
  law := by
    obtain ⟨k,h⟩ := x.law
    refine ⟨k,fun n hn => ?_⟩
    funext j
    rw [h _ hn,Mat.neg]

def delay (x : Tail A) : Tail A where
  atN n := x.atN (n-1)
  law := by
    obtain ⟨k,h⟩ := x.law
    refine ⟨k+1,fun n hn => ?_⟩
    rw [show n+1-1=n-1+1 by omega,h _ (by omega)]

def map {B : Mat e e} (R : Mat d e) (h : ∀ v, R (A v) = B (R v)) (x : Tail A) : Tail B where
  atN n := R (x.atN n)
  law := by
    obtain ⟨k,g⟩ := x.law
    exact ⟨k,fun n hn => by rw [g _ hn, h]⟩
end Tail

def Dim (A : Mat d d) := Quotient (Tail.eqv A)
namespace Dim
variable {A : Mat d d} {B : Mat e e}
def mk (x : Tail A) : Dim A := Quotient.mk _ x
def stage (A : Mat d d) (k : Nat) (v : Vec d) : Dim A := mk (Tail.start A k v)
theorem eq_mk {x y : Tail A} :
    mk x = mk y ↔ ∃ k, ∀ n ≥ k, x.atN n = y.atN n :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := Tail.eqv A) h⟩

instance : Add (Dim A) where
  add := Quotient.lift₂ (fun x y : Tail A => mk (x.plus y)) (by
    rintro x y x' y' ⟨k,h⟩ ⟨l,g⟩
    apply eq_mk.mpr
    refine ⟨k+l,fun n hn => ?_⟩
    simp only [Tail.plus,h n (by omega),g n (by omega)])

instance : Neg (Dim A) where
  neg := Quotient.lift (fun x : Tail A => mk x.minus) (by
    rintro x y ⟨k,h⟩
    exact eq_mk.mpr ⟨k,fun n hn => by simp only [Tail.minus,h _ hn]⟩)

instance : Zero (Dim A) where
  zero := stage A 0 (fun _ => 0)

def positive : Dim A → Prop :=
  Quotient.lift (fun x : Tail A => ∃ k, ∀ n ≥ k, Pos (x.atN n)) (by
    rintro x y ⟨k,h⟩
    apply propext
    constructor <;> rintro ⟨l,g⟩ <;> refine ⟨k+l, fun n hn => ?_⟩
    · rw [← h n (by omega)]; exact g n (by omega)
    · rw [h n (by omega)]; exact g n (by omega))

def delay : Dim A → Dim A :=
  Quotient.lift (fun x : Tail A => mk x.delay) (by
    rintro x y ⟨k,h⟩
    exact eq_mk.mpr ⟨k+1,fun n hn => h _ (by omega)⟩)

def map (R : Mat d e) (h : ∀ v, R (A v) = B (R v)) : Dim A → Dim B :=
  Quotient.lift (fun x : Tail A => mk (x.map R h)) (by
    rintro x y ⟨k,g⟩
    exact eq_mk.mpr ⟨k,fun n hn => congrArg R (g n hn)⟩)

def time (A : Mat d d) : Dim A → Dim A := map A (fun _ => rfl)

theorem eq_stage {k l} {x y : Vec d} :
    stage A k x = stage A l y ↔ ∃ t, ∀ n ≥ t, A.pow (n-k) x = A.pow (n-l) y :=
  eq_mk

theorem stage_move (k n : Nat) (x : Vec d) :
    stage A (k+n) (A.pow n x) = stage A k x := by
  apply eq_stage.mpr
  refine ⟨k+n, fun m hm => ?_⟩
  rw [← Mat.pow_add,show n + (m-(k+n)) = m-k by omega]

theorem represent {x : Tail A} {k} (h : ∀ n ≥ k, x.atN (n+1) = A (x.atN n)) :
    stage A k (x.atN k) = mk x := by
  apply eq_mk.mpr
  refine ⟨k,fun n hn => ?_⟩
  change A.pow (n-k) (x.atN k) = x.atN n
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  simp only [Nat.add_sub_cancel_left]
  clear hn
  induction j with
  | zero => rfl
  | succ j ih => rw [Mat.pow_succ, ih, Nat.add_succ, h _ (by omega)]

theorem stage_surj (x : Dim A) : ∃ k v, stage A k v = x := by
  refine Quotient.inductionOn x (fun y : Tail A => ?_)
  obtain ⟨k,h⟩ := y.law
  exact ⟨k,_,represent h⟩

theorem pos_surj (x : Dim A) (hx : positive x) :
    ∃ k, ∀ n ≥ k, ∃ v, Pos v ∧ stage A n v = x := by
  obtain ⟨k,v,rfl⟩ := stage_surj x
  obtain ⟨l,h⟩ := hx
  refine ⟨k+l,fun n hn => ⟨_,h n (by omega),?_⟩⟩
  change stage A n (A.pow (n-k) v) = _
  simpa only [Nat.add_sub_of_le (show k ≤ n by omega)] using stage_move (A := A) k (n-k) v

theorem stage_pos (k) {v : Vec d} (h : Pos v) : positive (stage A k v) :=
  ⟨0,fun n _ => (A.pow (n-k)).pos _ h⟩

@[simp] theorem stage_add (k) (v w : Vec d) :
    stage A k (fun i => v i + w i) = stage A k v + stage A k w := by
  apply eq_mk.mpr
  exact ⟨0,fun n _ => funext ((A.pow (n-k)).add v w)⟩

@[simp] theorem stage_neg (k) (v : Vec d) :
    stage A k (fun i => -v i) = -stage A k v := by
  apply eq_mk.mpr
  exact ⟨0,fun n _ => funext ((A.pow (n-k)).neg v)⟩

@[simp] theorem stage_zero (k) : stage A k (fun _ => 0) = 0 := by
  change stage A k _ = stage A 0 (fun _ => 0)
  apply eq_stage.mpr
  exact ⟨0,fun n _ => by simp⟩

theorem commute_pow (R : Mat d e) (h : ∀ v, R (A v) = B (R v)) (n) (v) :
    R (A.pow n v) = B.pow n (R v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Mat.pow_succ, h, ih, Mat.pow_succ]

@[simp] theorem map_stage (R : Mat d e) (h : ∀ v, R (A v) = B (R v)) (k v) :
    map R h (stage A k v) = stage B k (R v) := by
  apply eq_mk.mpr
  exact ⟨0,fun n _ => commute_pow R h (n-k) v⟩

@[simp] theorem time_stage (k v) : time A (stage A k v) = stage A k (A v) :=
  map_stage _ _ _ _

@[simp] theorem delay_stage (k v) : delay (stage A k v) = stage A (k+1) v := by
  apply eq_mk.mpr
  refine ⟨0,fun n _ => ?_⟩
  change A.pow (n-1-k) v = A.pow (n-(k+1)) v
  rw [show n-1-k=n-(k+1) by omega]

@[simp] theorem time_delay (x : Dim A) : time A (delay x) = x := by
  obtain ⟨k,v,rfl⟩ := stage_surj x
  rw [delay_stage,time_stage]
  exact stage_move k 1 v

@[simp] theorem delay_time (x : Dim A) : delay (time A x) = x := by
  obtain ⟨k,v,rfl⟩ := stage_surj x
  rw [time_stage,delay_stage]
  exact stage_move k 1 v

theorem same_stage (x y : Dim A) :
    ∃ k v w, x = stage A k v ∧ y = stage A k w := by
  obtain ⟨k,v,rfl⟩ := stage_surj x
  obtain ⟨l,w,rfl⟩ := stage_surj y
  refine ⟨k+l,A.pow l v,A.pow k w,(stage_move k l v).symm,?_⟩
  rw [Nat.add_comm,stage_move]

theorem add_cancel (x y z : Dim A) (h : x + z = y + z) : x = y := by
  revert h
  refine Quotient.inductionOn x (fun a : Tail A => ?_)
  refine Quotient.inductionOn y (fun b : Tail A => ?_)
  refine Quotient.inductionOn z (fun c : Tail A => ?_)
  intro h
  obtain ⟨k,hk⟩ := (eq_mk (x := a.plus c) (y := b.plus c)).mp h
  apply eq_mk.mpr
  refine ⟨k,fun n hn => ?_⟩
  funext i
  have he : a.atN n i + c.atN n i = b.atN n i + c.atN n i := congrFun (hk n hn) i
  omega

end Dim
end SFTDimension
