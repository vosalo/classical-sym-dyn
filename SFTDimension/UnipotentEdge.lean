import SFTDimension.TransportRangeAlgebra

/-!
For a nilpotent integral operator N commuting with T, the automorphism
I+N is the forward factor of an integral elementary self-equivalence of T.
Its inverse is the finite alternating geometric sum.
-/
namespace SFTDimension.Signed
variable {d t : Nat}

def plusId (N : ZMat d d) : ZMat d d where
  act x i := x i + N x i
  add x y i := by
    rw [N.add x y]
    dsimp only
    omega

theorem plusId_comm {N T : ZMat d d} (comm : ∀ x, N (T x) = T (N x)) (x : Vec d) :
    plusId N (T x) = T (plusId N x) := by
  funext i
  change T x i + N (T x) i = T (fun j => x j + N x j) i
  rw [T.add,comm]

/-- At stage t take the sum of (-N)^j for 0 ≤ j < t. -/
def alternating (N : ZMat d d) : Nat → ZMat d d
  | 0 => ⟨fun _ _ => 0,fun _ _ _ => rfl⟩
  | t+1 => {
      act := fun x i => x i + -(alternating N t (N x) i)
      add := by
        intro x y i
        rw [funext (N.add x y),(alternating N t).add]
        dsimp only
        omega }

theorem alternating_comm (N : ZMat d d) (t : Nat) (x : Vec d) :
    N (alternating N t x) = alternating N t (N x) := by
  induction t generalizing x with
  | zero => exact N.zero
  | succ t ih =>
    funext i
    change N (fun j => x j + -(alternating N t (N x) j)) i =
      N x i + -(alternating N t (N (N x)) i)
    rw [N.add,N.neg,ih]

theorem alternating_left (N : ZMat d d) (x : Vec d) (nil : N.iter t x = fun _ => 0) :
    alternating N t (plusId N x) = x := by
  induction t generalizing x with
  | zero => exact nil.symm
  | succ t ih =>
    have prev : N.iter t (N x) = fun _ => 0 := (N.turn t x).trans nil
    have exchange : N (plusId N x) = plusId N (N x) :=
      (plusId_comm (N:=N) (T:=N) (fun _ => rfl) x).symm
    funext i
    change x i + N x i + -(alternating N t (N (plusId N x)) i) = x i
    rw [exchange,ih (N x) prev]
    omega

theorem alternating_right (N : ZMat d d) (x : Vec d) (nil : N.iter t x = fun _ => 0) :
    plusId N (alternating N t x) = x :=
  (plusId_comm (alternating_comm N t) x).trans (alternating_left N x nil)

theorem unipotent_edge (N T : ZMat d d) (nil : ∀ x, N.iter t x = fun _ => 0)
    (comm : ∀ x, N (T x) = T (N x)) :
    ∃ G : ZMat d d, (plusId N).mul G = T ∧ G.mul (plusId N) = T := by
  refine ⟨(alternating N t).mul T,?_,?_⟩
  · exact ZMat.ext (funext fun x => congrArg T.act (alternating_left N x (nil x)))
  · exact ZMat.ext (funext fun x => (plusId_comm comm _).trans
      (congrArg T.act (alternating_right N x (nil x))))

end SFTDimension.Signed
