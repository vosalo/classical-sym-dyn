import SFTDimension.WatchGraph
import SFTDimension.WatchError
import SFTDimension.WatchRead

namespace SFTDimension.Shear.Watch
open Signed Signed.Effective Bridge FlagTriangle
variable {d e f n : Nat} {A : Mat d d} {B : Mat e e} {C : Mat f f}

abbrev Twin (A : Mat d d) (n : Nat) := twice (A.pow n)
abbrev Pairing (A : Mat d d) (B : Mat e e) (n : Nat) := Arrow (Twin A n) (Twin B n)
variable {u : Pairing A B n}

theorem zlast_double (R : ZMat d e) : dst (zdouble R) = R := by
  apply ZMat.ext; funext x
  change bot (zdouble R (cat (fun _ : Fin d => 0) x)) = _
  rw [zdouble_apply,bot_cat,bot_cat]

theorem decode_eq (h : Across (graphFlags A B) u.R) :
    u.R = zdouble (dst u.R) ∧ ∀ x, dst u.R (A x) = B (dst u.R x) := by
  obtain ⟨R,a,b⟩ := (graph_across _ _ _).mp h
  rw [a,zlast_double]
  exact ⟨rfl,b⟩

theorem back_eq (h : Back (graphFlags A B) u.S) :
    u.S = zdouble (dst u.S) ∧ ∀ x, dst u.S (B x) = A (dst u.S x) := by
  obtain ⟨R,a,b⟩ := (graph_back _ _ _).mp h
  rw [a,zlast_double]
  exact ⟨rfl,b⟩

theorem projection (h : OK (graphFlags A B) u) : Preserves u := by
  constructor
  · rw [(decode_eq (u:=u) h.1).1]; exact zdouble_tri _
  · rw [(back_eq (u:=u) h.2).1]; exact zdouble_tri _

def decode (u : Pairing A B n) (h : OK (graphFlags A B) u) : Arrow A B where
  R := dst u.R
  S := dst u.S
  k := u.k*n
  l := u.l*n
  se := by
    have s := (projection h).sink.se
    refine ⟨(decode_eq (u:=u) h.1).2,(back_eq (u:=u) h.2).2,?_,?_⟩
    · intro x
      rw [←Nat.add_mul]
      have a := s.rs x
      rw [ZMat.iter_integral,CycleFire.pow_mul] at a
      rw [ZMat.iter_integral]
      exact a
    · intro x
      rw [←Nat.add_mul]
      have a := s.sr x
      rw [ZMat.iter_integral,CycleFire.pow_mul] at a
      rw [ZMat.iter_integral]
      exact a

theorem ok_power {J : ZMat d d} (h : Good (integral A) J) (n : Nat) :
    Good (integral (A.pow n)) J := by
  refine ⟨h.1,?_⟩
  induction n with
  | zero => exact h.1
  | succ n ih =>
    let T := J.mul (integral (A.pow n))
    change (T.mul (integral A)).mul J = T.mul (integral A)
    have i : T.mul J = T := ih
    rw [←i]
    exact congrArg (fun M => T.mul M) h.2

variable {L : List (ZMat d d × ZMat e e)}

def constraints (A : Mat d d) (B : Mat e e) (L : List (ZMat d d × ZMat e e)) :=
  graphFlags A B ++ nest d e L

theorem good (g : GoodList (integral A) (integral B) L) (n : Nat) :
    GoodList (integral (Twin A n)) (integral (Twin B n)) (constraints A B L) := by
  intro i hi
  rcases List.mem_append.mp hi with a|a
  · exact graph_good A B n i a
  · exact nest_good (A.pow n) (zero d d) (B.pow n) (zero e e)
      (H:=A.pow n) (G:=B.pow n) (L:=L)
      (fun j k => ⟨ok_power (g j k).1 n,ok_power (g j k).2 n⟩) i a

theorem flags (h : OK (constraints A B L) u) :
    OK L (decode u (OK.concat.mp h).1) :=
  ⟨((nest_across _ _).mp (OK.concat.mp h).2.1).2,((nest_back _ _).mp (OK.concat.mp h).2.2).2⟩

theorem tequal {a b : Arrow A B} (r : a.R=b.R) (s : a.S=b.S) (k : a.k=b.k) (l : a.l=b.l) :
    a = b := by
  cases a; cases b; simp_all

theorem triple {a b : Pairing A B n}
    (i : OK (graphFlags A B) a) (j : OK (graphFlags A B) b)
    (k : OK (graphFlags A B) u) (l : OK (graphFlags A B) ((a.comp b.flip).comp u)) :
    decode _ l = ((decode a i).comp (decode b j).flip).comp (decode u k) := by
  have x := projection i
  have y := projection j
  have z := projection k
  apply tequal
  · exact (dst_mul (x.comp y.flip).1 u.R).trans (congrArg (fun M => M.mul (dst u.R)) (dst_mul x.1 b.S))
  · exact (dst_mul z.2 (b.R.mul a.S)).trans (congrArg (fun M => (dst u.S).mul M) (dst_mul y.1 a.S))
  · simp only [decode,Transport.comp,Transport.flip,Nat.add_mul]
  · simp only [decode,Transport.comp,Transport.flip,Nat.add_mul]

theorem nil {v : Pairing A B n} (i : OK (graphFlags A B) u) (j : OK (graphFlags A B) v)
    (h : (u.comp v.flip).NilError) : ((decode u i).comp (decode v j).flip).NilError := by
  apply error_down (u.comp v.flip) _ _ ((projection i).comp (projection j).flip).1 _ h
  · intro x
    change top (u.R.mul v.S (cat x (fun _ : Fin d => 0))) = (dst u.R).mul (dst v.S) x
    rw [(decode_eq (u:=u) i.1).1,(back_eq (u:=v) j.2).1,zlast_double,zlast_double,zdouble_mul]
    exact congrArg (fun M : ZMat d d => M x) (zfirst_double _)
  · exact (Nat.add_mul _ _ _).symm

end SFTDimension.Shear.Watch
