import SFTDimension.ParallelSG
import SFTDimension.SGAction

/-!
Sign–gyration for arbitrary permutations of parallel edges.
Each transposition corrects one arrow without disturbing a previously
fixed arrow. The list of edges therefore bounds the induction.
-/

namespace SFTDimension.RenameSG
open Bipartite Periodic PeriodicAction TranspositionGraph

structure Relabel {d : Nat} (A : Mat d d) where
  p : Perm (Arrow A)
  src : ∀ a, (p.act a).src = a.src
  dst : ∀ a, (p.act a).dst = a.dst

variable {d : Nat} {A : Mat d d}

def Relabel.inverse (g : Relabel A) : Relabel A where
  p := reverse g.p
  src a := by
    have e := g.src (g.p.undo a)
    rw [g.p.right] at e
    exact e.symm
  dst a := by
    have e := g.dst (g.p.undo a)
    rw [g.p.right] at e
    exact e.symm

def relabel (g : Relabel A) (x : Point A) : Point A where
  word i := g.p.act (x.word i)
  next i := by rw [g.dst,g.src,x.next]

theorem local_relabel (g : Relabel A) : Local 0 (relabel g) := by
  intro x y i j agree
  apply congrArg g.p.act
  simpa using agree 0 (by omega) (by omega)

/-- The one-symbol block code induced by a permutation of edge names. -/
def code (g : Relabel A) : BlockIso A A where
  act := relabel g
  inv := relabel g.inverse
  left x := Point.ext (funext fun i => g.p.left (x.word i))
  right x := Point.ext (funext fun i => g.p.right (x.word i))
  m := 0
  n := 0
  forward := local_relabel g
  backward := local_relabel g.inverse

/-- Postcompose with the exchange of the current image of a and a itself. -/
private def correction (g : Relabel A) (a : Arrow A) : Parallel A :=
  swap (g.p.act a) a (g.src a) (g.dst a)

private def fixOne (g : Relabel A) (a : Arrow A) : Relabel A where
  p := composePerm g.p ⟨(correction g a).edge,(correction g a).edge,
    (correction g a).twice,(correction g a).twice⟩
  src e := ((correction g a).src _).trans (g.src e)
  dst e := ((correction g a).dst _).trans (g.dst e)

private theorem fixes (g : Relabel A) (a : Arrow A) :
    (fixOne g a).p.act a = a := by
  simp [fixOne,correction,composePerm,swap]

private theorem keeps {g : Relabel A} {a e : Arrow A}
    (ne : e ≠ a) (he : g.p.act e = e) : (fixOne g a).p.act e = e := by
  have neq : g.p.act e ≠ g.p.act a := by
    intro eq
    apply ne
    rw [← g.p.left e,← g.p.left a,eq]
  change (correction g a).edge (g.p.act e) = _
  rw [correction,swap]
  rw [he] at neq
  simp only [he,if_neg neq,if_neg ne]

/-- It suffices that the list covers the moved arrows. No order or
distinctness of the names in the list is needed. -/
private theorem vanishes_on (l : List (Arrow A)) (g : Relabel A)
    (support : ∀ a, a ∉ l → g.p.act a = a) (n : Nat) (hn : 0 < n) :
    sg (action (code g)) n = 0 := by
  induction l generalizing g with
  | nil =>
    have e : ∀ x, (code g).act x = (BlockIso.ident A).act x :=
      fun x => Point.ext (funext fun i => support (x.word i) (by simp))
    rw [action_ext _ _ e,sg_ident A n hn]
  | cons a l ih =>
    have smaller (e : Arrow A) (he : e ∉ l) : (fixOne g a).p.act e = e := by
      by_cases eq : e = a
      · subst e
        exact fixes g a
      · exact keeps eq (support e (by simp [eq,he]))
    have eq (x : Point A) :
        (code g).act x = ((code (fixOne g a)).thenIso (block (correction g a))).act x :=
      Point.ext (funext fun i => ((correction g a).twice (g.p.act (x.word i))).symm)
    rw [action_ext _ _ eq,sg_then _ _ n hn,ih _ smaller,ParallelSG.vanishes,
      Nat.add_zero,Nat.zero_mod]

/-- Relabelling parallel arrows has zero sign–gyration in every positive
degree, for every graph. -/
theorem vanishes (g : Relabel A) (n : Nat) (hn : 0 < n) :
    sg (action (code g)) n = 0 :=
  vanishes_on (OrbitCount.alphabet A) g
    (fun a ha => (ha (OrbitCount.mem_alphabet a)).elim) n hn

end SFTDimension.RenameSG
