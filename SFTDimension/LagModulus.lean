import SFTDimension.UniformBox
import SFTDimension.BridgeLag

/-!
Two separate quantitative problems.  At a fixed dimension and entry cap:

* converting a given compatible lag to a length of positive SSE,
* bounding the first compatible lag without any prior witness.

The first admits a uniform algorithm from the unmarked sufficiency
proposition alone. No algorithm enumerating dimension-group generators
is needed for it. The second is equivalent to the decision problem under
that same proposition. The transformations below are Lean programs.
-/
namespace SFTDimension.LagModulus
open UniformBox ArithMixReduce Signed Signed.Effective Topology ConjugacyFront
variable {d e c n L : Nat} {A : Mat d d} {B : Mat e e}

theorem eventual (x : Primitive A) (y : Primitive B) :
    (∃ n, bounded A B n = true) ↔ ∃ U : Iso A B, Compatible U := by
  rw [exists_bounded_iff x y]
  apply exists_congr
  intro U
  exact periodicMatch_iff _ _ (fun n hn => chi_bound U (by omega))

theorem mono (x : Primitive A) (y : Primitive B) (h : bounded A B L = true) (le : L ≤ n) :
    bounded A B n = true := by
  obtain ⟨P,Q,k,l,u,v⟩ := (bounded_iff x y L).mp h
  exact (bounded_iff x y n).mpr ⟨P,Q,k,l,Nat.le_trans u le,v⟩

def compatibleAt (L : Nat) : UniformBox.Test := fun {_ _} X Y =>
  isPrimitive X && isPrimitive Y && bounded X Y L

theorem at_iff : compatibleAt L A B = true ↔
    (Primitive A ∧ Primitive B) ∧ bounded A B L = true := by
  simp only [compatibleAt,Bool.and_eq_true,isPrimitive_iff]

def positive : Stages := fun k {_ _} X Y => ArithMixLength.test k X Y

theorem lengths (x : Primitive A) (g : Conjugate A B) :
    ∃ k, ∀ n, k ≤ n → positive n A B = true := by
  obtain ⟨F⟩ := block_iff.mpr g
  obtain ⟨k,s,_⟩ := AllSFT.quantitative F
  exact ⟨k,fun _ le => (ArithMixLength.primitive_iff (.inl x)).mpr
    (ArithMixLength.pad s le)⟩

theorem enough (first : FirstOnPrimitive) (L : Nat) :
    Enough (compatibleAt L) positive := by
  intro i j X Y h
  obtain ⟨⟨x,y⟩,ok⟩ := at_iff.mp h
  exact lengths x (first X Y x y ((eventual x y).mp ⟨L,ok⟩))

/-- The check inside this statement is total, independent of sufficiency. -/
theorem first_iff :
    FirstOnPrimitive ↔ ∀ d e c L, ∃ n, UniformBox.covers (compatibleAt L) positive d e c n = true := by
  constructor
  · exact fun f d e c L => exists_cover (enough f L) d e c
  intro w d e X Y x y h
  obtain ⟨k,hk⟩ := (eventual x y).mpr h
  obtain ⟨n,ok⟩ := w d e (max (cap X) (cap Y)) k
  have g : positive n X Y = true := use_cover ok (Nat.le_max_left _ _)
    (Nat.le_max_right _ _) (at_iff.mpr ⟨⟨x,y⟩,hk⟩)
  exact (ArithMixLength.accepted g).1

def liftLength (first : FirstOnPrimitive) (d e c L : Nat) :=
  bound (compatibleAt L) positive (enough first L) d e c

theorem lift_works (first : FirstOnPrimitive) (x : Primitive A) (y : Primitive B)
    (a : cap A ≤ c) (b : cap B ≤ c) (pass : bounded A B L = true) :
    Steps A B (liftLength first d e c L) :=
  ArithMixLength.test_sound (bound_works (enough first L) a b (at_iff.mpr ⟨⟨x,y⟩,pass⟩))

theorem lift_optimal (first : FirstOnPrimitive)
    (p : UniformBox.covers (compatibleAt L) positive d e c n = true) :
    liftLength first d e c L ≤ n := optimal (enough first L) p

/-- Only need to cover conjugate pairs. -/
structure Limit where
  lag : Nat → Nat → Nat → Nat
  valid : ∀ {i j c : Nat} (X : Mat i i) (Y : Mat j j), Primitive X → Primitive Y →
    cap X ≤ c → cap Y ≤ c → Conjugate X Y → bounded X Y (lag i j c) = true

def Limit.solve (l : Limit) : Combine.Solver :=
  fun {i j} X Y _ _ => bounded X Y (l.lag i j (max (cap X) (cap Y)))

theorem Limit.reject (l : Limit) (x : Primitive A) (y : Primitive B)
    (h : l.solve A B x y = false) : ¬ Conjugate A B := by
  intro g
  exact Bool.noConfusion (h.symm.trans (l.valid A B x y (Nat.le_max_left _ _)
    (Nat.le_max_right _ _) g))

theorem Limit.correct (l : Limit) (first : FirstOnPrimitive) : Combine.Correct l.solve := by
  intro i j X Y x y
  exact ⟨fun h => first X Y x y ((eventual x y).mp ⟨_,h⟩),
    l.valid X Y x y (Nat.le_max_left _ _) (Nat.le_max_right _ _)⟩

def restrict (f : Combine.Solver) : UniformBox.Test := fun {_ _} X Y =>
  if x : isPrimitive X = true then
    if y : isPrimitive Y = true then f X Y (isPrimitive_iff.mp x) (isPrimitive_iff.mp y)
    else false
  else false

theorem restrict_iff {f : Combine.Solver} :
    restrict f A B = true ↔ ∃ (x : Primitive A) (y : Primitive B), f A B x y = true := by
  unfold restrict
  split
  next x =>
    split
    next y =>
      exact ⟨fun h => ⟨isPrimitive_iff.mp x,isPrimitive_iff.mp y,h⟩,fun ⟨_,_,h⟩ => h⟩
    next y =>
      exact ⟨fun h => by contradiction,fun ⟨_,b,_⟩ => (y (isPrimitive_iff.mpr b)).elim⟩
  next x =>
    exact ⟨fun h => by contradiction,fun ⟨a,_,_⟩ => (x (isPrimitive_iff.mpr a)).elim⟩

/-- An upper test can have false positives, if each of them admits
some compatible shift equivalence. -/
structure Upper where
  check : Combine.Solver
  necessary : ∀ {i j : Nat} (X : Mat i i) (Y : Mat j j) (x : Primitive X) (y : Primitive Y),
    Conjugate X Y → check X Y x y = true
  supported : ∀ {i j : Nat} (X : Mat i i) (Y : Mat j j) (x : Primitive X) (y : Primitive Y),
    check X Y x y = true → ∃ U : Iso X Y, Compatible U

theorem Upper.enough (u : Upper) : Enough (restrict u.check) compatibleAt := by
  intro i j X Y h
  obtain ⟨x,y,z⟩ := restrict_iff.mp h
  obtain ⟨k,s⟩ := (eventual x y).mpr (u.supported X Y x y z)
  exact ⟨k,fun n le => at_iff.mpr ⟨⟨x,y⟩,mono x y s le⟩⟩

def Upper.limit (u : Upper) : Limit where
  lag := bound (restrict u.check) compatibleAt u.enough
  valid X Y x y a b h := (at_iff.mp (bound_works u.enough a b
    (restrict_iff.mpr ⟨x,y,u.necessary X Y x y h⟩))).2

def ofSolver (f : Combine.Solver) (g : Combine.Correct f) : Upper where
  check := f
  necessary X Y x y := (g X Y x y).mpr
  supported X Y x y h := by
    obtain ⟨U,p⟩ := strong_iff_path.mp (AllSFT.conjugate_iff.mp ((g X Y x y).mp h))
    exact ⟨U,path_compatible (U:=U) p⟩

def ofArithmetic (r : Arithmetic) : Upper where
  check := mixing r
  necessary X Y x y c := by
    cases h : mixing r X Y x y with
    | true => rfl
    | false => exact (negative r x y h c).elim
  supported X Y x y := (periodic_iff x y (r.valid X Y x y)).mp

end SFTDimension.LagModulus

