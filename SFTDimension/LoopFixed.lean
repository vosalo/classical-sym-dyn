import SFTDimension.LoopPeel
import SFTDimension.WanderExtraOrbits

/-! Periodicity on triangular presentations and transport of marked
realization through two separately supplied recodings. -/
namespace SFTDimension.LoopTransfer
open Bipartite

theorem fixed_of_tri {d : Nat} {A : Mat d d} (a : UnitTri A) :
    WanderExtra.PeriodicFixed A := by
  rintro x ⟨n,hn,eq⟩
  have monotone (i : Int) : (x.word i).src ≤ (x.word (i+1)).src := by
    rw [←x.next]
    have h := Nat.zero_lt_of_lt (x.word i).copy.isLt
    by_cases b : (x.word i).dst < (x.word i).src
    · rw [a.2 _ _ b] at h; omega
    omega
  have later (i : Int) (k : Nat) : (x.word i).src ≤ (x.word (i+k)).src := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Int.natCast_succ,←Int.add_assoc]
      have := monotone (i+k)
      omega
  have stay (i : Int) : (x.word i).src = (x.word (i+1)).src := by
    have e : x.word (n+i) = x.word i := congrArg (fun z : Point A => z.word i) eq
    have l := later (i+1) (n-1)
    rw [show i+1+((n-1:Nat):Int) = n+i by omega,e] at l
    exact Fin.le_antisymm (monotone i) l
  have unique (v w : Arrow A) (s : v.src = w.src) (l : v.src = v.dst)
      (r : w.src = w.dst) : v = w := by
    obtain ⟨i,j,k⟩ := v
    obtain ⟨u,t,m⟩ := w
    change i = u at s
    change i = j at l
    change u = t at r
    subst j; subst t; subst u
    have := a.1 i
    exact congrArg (fun b => Arrow.mk (R:=A) i i b) (Fin.ext (by omega))
  have loop (i : Int) : (x.word i).src = (x.word i).dst := (stay i).trans (x.next i).symm
  apply Point.ext
  funext i
  change x.word (1+i) = x.word i
  rw [Int.add_comm]
  exact unique _ _ (stay i).symm (loop _) (loop _)

theorem transfer_path {d e f g : Nat} {A : Mat d d} {B : Mat e e}
    {X : Mat f f} {Y : Mat g g} (s : Strong X A) (t : Strong Y B)
    (all : ∀ U : Iso X Y, Path X Y U.act) (U : Iso A B) : Path A B U.act := by
  obtain ⟨S,hs⟩ := strong_iff_path.mp s
  obtain ⟨T,ht⟩ := strong_iff_path.mp t
  let V := (S.thenIso U).thenIso T.flip
  have p := (hs.reverse.append (all V)).append ht
  have eq : T.act ∘ (V.act ∘ S.inv) = U.act := by
    funext x
    change T.act (T.inv (U.act (S.act (S.inv x)))) = _
    rw [T.right,S.right]
  rwa [eq] at p

#print axioms fixed_of_tri
#print axioms transfer_path
end SFTDimension.LoopTransfer
