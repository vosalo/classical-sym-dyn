import SFTDimension.Associator
import SFTDimension.SGAction

/-!
The positive RS triangle in the labelled periodic bases.

The two-edge path and the diagonal put different parentheses on the
three arrow labels. Inserting a parallel-arrow relabelling at each of
the three vertices makes the actual codes equal. Those relabellings
contribute zero sign–gyration.
-/

namespace SFTDimension.TriangleSG
open Bipartite Periodic PeriodicAction RenameSG Associator

variable {a b c : Nat} {A : Mat a a} {B : Mat b b} {C : Mat c c}
variable {R : Mat a b} {T : Mat b c} {W : Mat c a}
variable {S : Mat b a} {X : Mat c b} {Z : Mat a c}

private theorem read_left (rs : R.thenM S = A) (sr : S.thenM R = B)
    (x : Point A) (i : Int) :
    (unpack sr (((elementary rs sr).act x).word i)).left =
    (unpack rs (x.word i)).right := by
  simp only [elementary, Bipartite.slide, unpack_pack]

private theorem read_right (rs : R.thenM S = A) (sr : S.thenM R = B)
    (x : Point A) (i : Int) :
    (unpack sr (((elementary rs sr).act x).word i)).right =
    (unpack rs (x.word (i+1))).left := by
  simp only [elementary, Bipartite.slide, unpack_pack]

private theorem read_name (g : Relabel A) (x : Point A) (i : Int) :
    ((code g).act x).word i = g.p.act (x.word i) := rfl

variable (rt : R.thenM T = Z) (tw : T.thenM W = S) (wr : W.thenM R = X)
variable (rs : R.thenM S = A) (sr : S.thenM R = B)
variable (tx : T.thenM X = B) (xt : X.thenM T = C)
variable (zw : Z.thenM W = A) (wz : W.thenM Z = C)

/-- Reassociate at A, slide R, reassociate at B, slide T, reassociate at C. -/
def twoStep : BlockIso A C :=
  ((((code (assoc rt tw zw rs)).thenIso (elementary rs sr)).thenIso
     (code (assoc tw wr sr tx))).thenIso (elementary tx xt)).thenIso
     (code (assoc wr rt xt wz))

/-- Both routes give w at the current position and the pair (r,t) at
the next position. All three are actual arrow labels, including copies. -/
theorem code_eq (x : Point A) :
    (twoStep rt tw wr rs sr tx xt zw wz).act x = (elementary zw wz).act x := by
  apply Point.ext
  funext i
  simp only [twoStep, BlockIso.thenIso, Function.comp_apply]
  apply unpack_ext wz
  · simp only [read_name, assoc_left, assoc_middle, assoc_right, read_left]
  · apply unpack_ext rt <;>
      simp only [read_name, assoc_left, assoc_middle, assoc_right, read_left, read_right]

include rt tw wr in
/-- Additivity for a positive RS triangle in every positive degree.
There are no primitivity or irreducibility assumptions. -/
theorem triangle (n : Nat) (hn : 0 < n) :
    sg (action (elementary zw wz)) n =
      (sg (action (elementary rs sr)) n + sg (action (elementary tx xt)) n) % n := by
  rw [← action_ext _ _ (code_eq rt tw wr rs sr tx xt zw wz)]
  unfold twoStep
  rw [sg_then _ _ n hn, sg_then _ _ n hn, sg_then _ _ n hn, sg_then _ _ n hn,
      RenameSG.vanishes _ n hn, RenameSG.vanishes _ n hn, RenameSG.vanishes _ n hn]
  simp only [Nat.add_zero, Nat.zero_add, Nat.mod_mod, Nat.mod_add_mod]

end SFTDimension.TriangleSG
