import SFTDimension.CommonHubMatching

/-! The reflected suffix reset is a unit-time local recoding of the
original (untransposed) matrix, not a conjugacy to its inverse shift.
Vertices reflect at -i; unit arrows reflect at -i-1. -/
namespace SFTDimension.CommonHubReverseCode
open Bipartite CommonHubMatching ReturnRenewal SuffixMatchReset
variable {d H : Nat} {B : Mat d d}

def revArrow (a : Arrow B) : Arrow (tr B) :=
  ⟨a.dst,a.src,⟨a.copy.val,by rw [mult_tr]; exact a.copy.isLt⟩⟩

def unrevArrow (a : Arrow (tr B)) : Arrow B :=
  ⟨a.dst,a.src,⟨a.copy.val,by exact Nat.lt_of_lt_of_eq a.copy.isLt (mult_tr B a.src a.dst)⟩⟩

theorem unrev_rev (a : Arrow B) : unrevArrow (revArrow a)=a := by cases a; rfl

theorem rev_unrev (a : Arrow (tr B)) : revArrow (unrevArrow a)=a := by cases a; rfl

def reversePoint (x : Point B) : Point (tr B) where
  word i := revArrow (x.word (-i-1))
  next i := by
    change (x.word (-i-1)).src=(x.word (-(i+1)-1)).dst
    have h := (x.next (-(i+1)-1)).symm
    rwa [show -(i+1)-1+1= -i-1 by omega] at h

def unreversedPoint (x : Point (tr B)) : Point B where
  word i := unrevArrow (x.word (-i-1))
  next i := by
    change (x.word (-i-1)).src=(x.word (-(i+1)-1)).dst
    have h := (x.next (-(i+1)-1)).symm
    rwa [show -(i+1)-1+1= -i-1 by omega] at h

theorem point_left (x : Point B) : unreversedPoint (reversePoint x)=x := by
  apply Point.ext; funext i
  change unrevArrow (revArrow (x.word (-(-i-1)-1)))=x.word i
  rw [show -(-i-1)-1=i by omega,unrev_rev]

theorem point_right (x : Point (tr B)) : reversePoint (unreversedPoint x)=x := by
  apply Point.ext; funext i
  change revArrow (unrevArrow (x.word (-(-i-1)-1)))=x.word i
  rw [show -(-i-1)-1=i by omega,rev_unrev]

theorem point_shift (x : Point B) (n : Int) : reversePoint (x.shift n)=(reversePoint x).shift (-n) := by
  apply Point.ext; funext i
  change revArrow (x.word (n+(-i-1)))=revArrow (x.word (-(-n+i)-1))
  congr 2; omega

variable (S : Spec (tr B) H)

/-- The actual two-sided route space of the reversed reset graph. -/
structure Reflected where
  state : Int → Spec.State (tr B) H
  edge : Int → Arrow (tr B)
  step : ∀ i, (Graph.reverse (resetGraph S)).step (state i) (edge i) (state (i+1))

def Reflected.shift {S : Spec (tr B) H} (r : Reflected S) (n : Int) : Reflected S where
  state i := r.state (n+i)
  edge i := r.edge (n+i)
  step i := by rw [←Int.add_assoc]; exact r.step _

theorem Reflected.ext {r t : Reflected S} (s : ∀ i, r.state i=t.state i)
    (a : ∀ i, r.edge i=t.edge i) : r=t := by
  cases r; cases t
  simp only at s a
  have ss := funext s
  have aa := funext a
  subst_vars
  rfl

def reflectRoute (r : Spec.Route S) : Reflected S where
  state i := r.state (-i)
  edge i := r.edge (-i-1)
  step i := by
    change S.Step (r.state (-(i+1))) (r.edge (-i-1)) (r.state (-i))
    have h := r.step (-i-1)
    rw [show -i-1+1= -i by omega] at h
    rwa [show -(i+1)= -i-1 by omega]

def unreflectRoute (r : Reflected S) : Spec.Route S where
  state i := r.state (-i)
  edge i := r.edge (-i-1)
  step i := by
    change S.Step (r.state (-i)) (r.edge (-i-1)) (r.state (-(i+1)))
    have h := r.step (-i-1)
    change S.Step (r.state (-i-1+1)) (r.edge (-i-1)) (r.state (-i-1)) at h
    rw [show -i-1+1= -i by omega] at h
    rwa [show -(i+1)= -i-1 by omega]

theorem route_left (r : Spec.Route S) : unreflectRoute S (reflectRoute S r)=r := by
  cases r with
  | mk s a h =>
    have aa : (fun i : Int => a (-(-i-1)-1))=a := funext (fun i => by rw [show -(-i-1)-1=i by omega])
    change (⟨_,_,_⟩ : Spec.Route S)=⟨s,a,h⟩
    simp [reflectRoute,aa]

theorem route_right (r : Reflected S) : reflectRoute S (unreflectRoute S r)=r := by
  apply Reflected.ext
  · intro i; change r.state (-(-i))=r.state i; rw [Int.neg_neg]
  · intro i; change r.edge (-(-i-1)-1)=r.edge i; rw [show -(-i-1)-1=i by omega]

theorem route_shift (r : Spec.Route S) (n : Int) :
    reflectRoute S (r.shift n)=(reflectRoute S r).shift (-n) := by
  apply Reflected.ext
  · intro i; change r.state (n+(-i))=r.state (-(-n+i)); congr 1; omega
  · intro i; change r.edge (n+(-i-1))=r.edge (-(-n+i)-1); congr 1; omega

/-- Double reversal restores the original unit-time shift convention. -/
def encode (x : Point B) : Reflected S := reflectRoute S (S.encode (reversePoint x))

def decode (r : Reflected S) : Point B := unreversedPoint (S.decode (unreflectRoute S r))

theorem decode_encode (x : Point B) : decode S (encode S x)=x := by
  unfold encode decode; rw [route_left,S.decode_encode,point_left]

theorem encode_decode (r : Reflected S) : encode S (decode S r)=r := by
  unfold encode decode; rw [point_right,S.encode_decode,route_right]

theorem encode_shift (x : Point B) (n : Int) : encode S (x.shift n)=(encode S x).shift n := by
  unfold encode
  rw [point_shift,S.encode_shift,route_shift,Int.neg_neg]

/-- Named edge of the reversed graph: its source and target are exchanged. -/
def edgeName (r : Reflected S) (i : Int) : Spec.NamedEdge (tr B) H :=
  (r.state i,r.edge i,r.state (i+1))

theorem encode_local (x y : Point B) (i j : Int)
    (eq : ∀ l : Int, -1 ≤ l → l ≤ (H:Int)+1 → x.word (i+l)=y.word (j+l)) :
    edgeName S (encode S x) i=edgeName S (encode S y) j := by
  have h := S.encodeEdge_local (reversePoint x) (reversePoint y) (-i-1) (-j-1) (fun l lo hi => by
    change revArrow (x.word (-(-i-1+l)-1))=revArrow (y.word (-(-j-1+l)-1))
    rw [show -(-i-1+l)-1=i+(-l) by omega,show -(-j-1+l)-1=j+(-l) by omega]
    rw [eq (-l) (by omega) (by omega)])
  have h2 := congrArg (fun e : Spec.NamedEdge (tr B) H => (e.2.2,e.2.1,e.1)) h
  change (S.stateAt (reversePoint x) (-i-1+1),(reversePoint x).word (-i-1),S.stateAt (reversePoint x) (-i-1))=
      (S.stateAt (reversePoint y) (-j-1+1),(reversePoint y).word (-j-1),S.stateAt (reversePoint y) (-j-1)) at h2
  rw [show -i-1+1= -i by omega,show -j-1+1= -j by omega] at h2
  change (S.stateAt (reversePoint x) (-i),(reversePoint x).word (-i-1),S.stateAt (reversePoint x) (-(i+1)))=
      (S.stateAt (reversePoint y) (-j),(reversePoint y).word (-j-1),S.stateAt (reversePoint y) (-(j+1)))
  rwa [show -(i+1)= -i-1 by omega,show -(j+1)= -j-1 by omega]

theorem decode_word (r : Reflected S) (i : Int) : (decode S r).word i=unrevArrow (r.edge i) := by
  change unrevArrow (r.edge (-(-i-1)-1))=unrevArrow (r.edge i)
  rw [show -(-i-1)-1=i by omega]

theorem decode_local (r t : Reflected S) (i j : Int) (h : edgeName S r i=edgeName S t j) :
    (decode S r).word i=(decode S t).word j := by
  rw [decode_word,decode_word]
  exact congrArg (fun a : Spec.NamedEdge (tr B) H => unrevArrow a.2.1) h

end SFTDimension.CommonHubReverseCode
