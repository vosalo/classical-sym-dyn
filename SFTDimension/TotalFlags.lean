import SFTDimension.RecurRange

namespace SFTDimension.Shear.Full
open Bridge Signed Signed.Effective FlagTriangle MultiBridgeImage
variable {d e r f n : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f}

def above (e : Nat) (J : ZMat d d) : ZMat (d+e) (d+e) where
  act x := cat (J (top x)) (bot x)
  add x y i := by
    cases i using Fin.addCases with
    | left i => simpa [cat,top] using J.add (top x) (top y) i
    | right i => simp [cat,bot]

theorem fixed (J : ZMat d d) (x : Vec (d+e)) :
    above e J x = x ↔ J (top x) = top x := by
  constructor
  · intro h
    simpa [above] using congrArg (top (d:=d) (e:=e)) h
  · intro h
    change cat (J (top x)) (bot x) = x
    rw [h]
    funext j
    cases j using Fin.addCases <;> simp [cat,top,bot]

theorem above_eq (R : ZMat (d+e) (r+f)) (tr : Tri R) (J : ZMat d d) (K : ZMat r r) :
    ((above e J).mul R).mul (above f K) = (above e J).mul R ↔
      (J.mul (src R)).mul K = J.mul (src R) := by
  have t (x : Vec (d+e)) :
      above f K (R (above e J x)) = R (above e J x) ↔
        K (src R (J (top x))) = src R (J (top x)) := by
    rw [fixed,tr.upstream]; simp [above]
  constructor
  · intro h
    apply ZMat.ext; funext x
    have a := (t (up d e x)).mp (congrArg (fun M => M (up d e x)) h)
    rw [top_up] at a
    exact a
  · intro h
    apply ZMat.ext; funext x
    exact (t x).mpr (congrArg (fun M => M (top x)) h)

theorem above_good {J : ZMat d d} (h : Good (integral P) J) :
    Good (integral (upper P X H)) (above e J) := by
  constructor
  · apply ZMat.ext; funext x
    apply (fixed J (above e J x)).mpr
    simp only [above,top_cat]
    exact congrArg (fun M => M (top x)) h.1
  · apply (above_eq _ (tri_upper _ _ _) _ _).mpr
    rw [src_upper]; exact h.2

variable {L : List (ZMat d d × ZMat r r)} {M : List (ZMat e e × ZMat f f)}
def combined (L : List (ZMat d d × ZMat r r)) (M : List (ZMat e e × ZMat f f)) :=
  nest d r M ++ L.map fun p => (above e p.1,above f p.2)

theorem combined_good (a : GoodList (integral (P.pow n)) (integral (Q.pow n)) L)
    (b : GoodList (integral (H.pow n)) (integral (G.pow n)) M) :
    GoodList (integral ((upper P X H).pow n)) (integral ((upper Q Y G).pow n)) (combined L M) := by
  rw [power_upper,power_upper]
  intro j hj
  rcases List.mem_append.mp hj with k|k
  · exact nest_good _ _ _ _ b j k
  obtain ⟨i,u,rfl⟩ := List.mem_map.mp k
  exact ⟨above_good (a i u).1,above_good (a i u).2⟩

theorem combined_ok {u : Arrow (upper P X H) (upper Q Y G)} :
    OK (combined L M) u ↔ ∃ z : Preserves u, OK L z.source ∧ OK M z.sink := by
  rw [combined,OK.concat]
  constructor
  · rintro ⟨⟨a,b⟩,c,g⟩
    obtain ⟨x,y⟩ := (nest_across _ _).mp a
    obtain ⟨i,j⟩ := (nest_back _ _).mp b
    exact ⟨⟨x,i⟩,⟨fun p t => (above_eq _ x _ _).mp (c _ (List.mem_map.mpr ⟨p,t,rfl⟩)),
      fun p t => (above_eq _ i _ _).mp (g _ (List.mem_map.mpr ⟨p,t,rfl⟩))⟩,y,j⟩
  · rintro ⟨z,⟨a,b⟩,c,g⟩
    refine ⟨⟨(nest_across _ _).mpr ⟨z.1,c⟩,(nest_back _ _).mpr ⟨z.2,g⟩⟩,?_,?_⟩
    · intro j hj
      obtain ⟨p,t,rfl⟩ := List.mem_map.mp hj
      exact (above_eq _ z.1 _ _).mpr (a p t)
    · intro j hj
      obtain ⟨p,t,rfl⟩ := List.mem_map.mp hj
      exact (above_eq _ z.2 _ _).mpr (b p t)
end SFTDimension.Shear.Full
