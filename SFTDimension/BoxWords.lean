import SFTDimension.SignedBoxSize

/-!
Test whether any word in a signed network gives a periodically
compatible ordered isomorphism. The cutoff applies to word length.
There is no bound on the positive time shifts used for orientation.
-/
namespace SFTDimension.Signed.Network
open OrbitCount

/-- Test the empty word and recursively branch on the leading letter.
The length bound is strict, so a zero limit excludes the empty word too. -/
private def anyWord {G : Type} (l : List G) : Nat → (List G → Bool) → Bool
  | 0, _ => false
  | n+1, f => f [] || l.any fun a => anyWord l n (fun v => f (a :: v))

private theorem anyWord_iff {G : Type} (l : List G) (n : Nat) (f : List G → Bool) :
    anyWord l n f = true ↔ ∃ w, w ⊆ l ∧ w.length < n ∧ f w = true := by
  induction n generalizing f with
  | zero => simp [anyWord]
  | succ n ih =>
    rw [anyWord,Bool.or_eq_true,List.any_eq_true]
    constructor
    · rintro (yes|⟨a,ha,yes⟩)
      · exact ⟨[],by simp,by simp,yes⟩
      · obtain ⟨w,hw,hb,ok⟩ := (ih _).mp yes
        exact ⟨a::w,List.cons_subset.mpr ⟨ha,hw⟩,Nat.succ_lt_succ hb,ok⟩
    · rintro ⟨_|⟨a,w⟩,hw,hb,ok⟩
      · exact .inl ok
      · obtain ⟨ha,h⟩ := List.cons_subset.mp hw
        exact .inr ⟨a,ha,(ih _).mpr ⟨w,h,Nat.lt_of_succ_lt_succ hb,ok⟩⟩

variable {d e : Nat} {X : Mat d d} {Y : Mat e e} {Q G : Type}
  [DecidableEq Q] (M : Network X Y Q G) (x : Primitive X) (y : Primitive Y)

private def acceptsWord (w : List G) : Bool :=
  if eq : M.sys.eval w = M.goal then CosetLag.pass ((M.finish w eq).ordinary x y)
  else false

private theorem acceptsWord_iff (w : List G) :
    M.acceptsWord x y w = true ↔
      ∃ eq : M.sys.eval w = M.goal, Compatible ((M.finish w eq).ordinary x y).iso := by
  unfold acceptsWord
  split
  next eq => exact ⟨fun h => ⟨eq,(CosetLag.pass_iff x y _).mp h⟩,
    fun ⟨_,h⟩ => (CosetLag.pass_iff x y _).mpr h⟩
  next ne => simp [ne]

def scanTo (n : Nat) : Bool :=
  anyWord M.sys.letters n (M.acceptsWord x y)

theorem scanTo_iff {n : Nat}
    (cap : M.vertices.length * (counts X).length ^ (counts X).length ≤ n) :
    M.scanTo x y n = true ↔
      ∃ w, w ⊆ M.sys.letters ∧
        ∃ eq : M.sys.eval w = M.goal, Compatible ((M.finish w eq).ordinary x y).iso := by
  rw [scanTo,anyWord_iff]
  constructor
  · rintro ⟨w,hw,_,ok⟩
    exact ⟨w,hw,(M.acceptsWord_iff x y w).mp ok⟩
  · rintro ⟨w,hw,eq,ok⟩
    obtain ⟨v,hv,b,g,c⟩ := M.compress x y (counts X).length w hw eq
    refine ⟨v,hv,Nat.lt_of_lt_of_le b cap,(M.acceptsWord_iff x y v).mpr ⟨g,?_⟩⟩
    refine JointSigned.same_compatible x y _ _ ?_ ok
    intro i hi
    have pi : 0 < i := by have := hi.1; omega
    exact (Transport.positiveData_val _ _ pi).trans
      ((c i pi hi.2.1).symm.trans (Transport.positiveData_val _ _ pi).symm)

end SFTDimension.Signed.Network

namespace SFTDimension.SignedBox
open Signed

variable {d e D H : Nat} {X : Mat d d} {Y : Mat e e}

/-- Decide existence of a compatible word inside the specified box. -/
def scan (X : Mat d d) (Y : Mat e e) (D H : Nat) (x : Primitive X) (y : Primitive Y) : Bool :=
  (network X Y D H).scanTo x y (lengthCap d D H)

theorem scan_iff (x : Primitive X) (y : Primitive Y) :
    scan X Y D H x y = true ↔
      let M := network X Y D H
      ∃ w, w ⊆ M.sys.letters ∧
        ∃ eq : M.sys.eval w = M.goal, Compatible ((M.finish w eq).ordinary x y).iso :=
  (network X Y D H).scanTo_iff x y (length_bound X Y D H)

end SFTDimension.SignedBox
