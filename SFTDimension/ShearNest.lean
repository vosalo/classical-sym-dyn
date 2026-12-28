import SFTDimension.ShearAcross
import SFTDimension.ShearMarked

/-! Extend a list of simultaneous invariant-subspace conditions at
the downstream block by one new cut. -/
namespace SFTDimension.Shear
open Bridge Signed FlagTriangle
variable {d e r f : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f}

def raised (d : Nat) (J : ZMat e e) := ((FlagTriangle.snd d e).mul J).mul (dn d e)

def nest (d r : Nat) (L : List (ZMat e e × ZMat f f)) :
    List (ZMat (d+e) (d+e) × ZMat (r+f) (r+f)) :=
  (projDn d e,projDn r f) :: L.map (fun p => (raised d p.1,raised r p.2))

theorem raised_idem (d : Nat) (J : ZMat e e) (h : J.mul J = J) :
    (raised d J).mul (raised d J) = raised d J := by
  apply ZMat.ext; funext x
  change dn d e (J (bot (dn d e (J (bot x))))) = dn d e (J (bot x))
  rw [bot_dn,show J (J (bot x)) = J (bot x) from congrArg (fun M => M (bot x)) h]

theorem raised_eq (R : ZMat (d+e) (r+f)) (tr : Tri R) (J : ZMat e e) (K : ZMat f f) :
    ((raised d J).mul R).mul (raised r K) = (raised d J).mul R ↔
      (J.mul (dst R)).mul K = J.mul (dst R) := by
  constructor
  · intro h
    apply ZMat.ext; funext x
    have eq := congrArg (fun M => M (dn d e x)) h
    change dn r f (K (bot (R (dn d e (J (bot (dn d e x))))))) =
      R (dn d e (J (bot (dn d e x)))) at eq
    rw [bot_dn,tr.downstream,bot_dn] at eq
    have h' := congrArg (bot (d:=r) (e:=f)) eq
    rw [bot_dn,bot_dn] at h'
    exact h'
  · intro h
    apply ZMat.ext; funext x
    change dn r f (K (bot (R (dn d e (J (bot x)))))) = R (dn d e (J (bot x)))
    rw [tr.downstream,bot_dn]
    exact congrArg (dn r f).act (congrArg (fun M => M (bot x)) h)

theorem projDn_mul (R : ZMat (d+e) (r+f)) :
    ((projDn d e).mul R).mul (projDn r f) = (projDn d e).mul R ↔ Tri R := by
  rw [tri_proj]
  exact ⟨fun h x => congrArg (fun M => M x) h, fun h => ZMat.ext (funext h)⟩

theorem projDn_good (P : Mat d d) (X : Mat d e) (H : Mat e e) :
    Good (integral (upper P X H)) (projDn d e) :=
  ⟨ZMat.ext (funext proj_id),(projDn_mul _).mpr (tri_upper _ _ _)⟩

theorem raised_good (P : Mat d d) (X : Mat d e) {J : ZMat e e}
    (h : Good (integral H) J) : Good (integral (upper P X H)) (raised d J) := by
  refine ⟨raised_idem _ _ h.1,(raised_eq _ (tri_upper _ _ _) _ _).mpr ?_⟩
  rw [dst_upper]
  exact h.2

theorem nest_good (P : Mat d d) (X : Mat d e) (Q : Mat r r) (Y : Mat r f)
    {L : List (ZMat e e × ZMat f f)} (s : GoodList (integral H) (integral G) L) :
    GoodList (integral (upper P X H)) (integral (upper Q Y G)) (nest d r L) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|u
  · exact ⟨projDn_good _ _ _,projDn_good _ _ _⟩
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp u
  exact ⟨raised_good P X (s p hp).1,raised_good Q Y (s p hp).2⟩

theorem nest_across (L : List (ZMat e e × ZMat f f)) (R : ZMat (d+e) (r+f)) :
    Across (nest d r L) R ↔ Tri R ∧ Across L (dst R) := by
  constructor
  · intro h
    have tr := (projDn_mul R).mp (h _ List.mem_cons_self)
    exact ⟨tr,fun j hj => (raised_eq R tr _ _).mp
      (h _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,hj,rfl⟩)))⟩
  · rintro ⟨tr,a⟩ j hj
    rcases List.mem_cons.mp hj with rfl|u
    · exact (projDn_mul R).mpr tr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp u
    exact (raised_eq R tr _ _).mpr (a p hp)

theorem nest_back (L : List (ZMat e e × ZMat f f)) (S : ZMat (r+f) (d+e)) :
    Back (nest d r L) S ↔ Tri S ∧ Back L (dst S) := by
  constructor
  · intro h
    have tr := (projDn_mul S).mp (h _ List.mem_cons_self)
    exact ⟨tr,fun j hj => (raised_eq S tr _ _).mp
      (h _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,hj,rfl⟩)))⟩
  · rintro ⟨tr,a⟩ j hj
    rcases List.mem_cons.mp hj with rfl|u
    · exact (projDn_mul S).mpr tr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp u
    exact (raised_eq S tr _ _).mpr (a p hp)

#print axioms nest_good
#print axioms nest_across
#print axioms nest_back
end SFTDimension.Shear
