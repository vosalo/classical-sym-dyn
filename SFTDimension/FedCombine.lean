import SFTDimension.FedHit
import SFTDimension.FedWalk
import SFTDimension.FedFibre

namespace SFTDimension.CycleFire
open Bridge Bipartite Signed Signed.Effective MultiBridgeImage BridgeDecompose JointSigned
open TerminalReadout ArithMixMod Signed.DenseImage

variable {d r f m z : Nat} {P : Mat d d} {Q : Mat r r} {G : Mat f f}
 {X : Mat d f} {Y : Mat r f}

theorem delta_recover (s w : Data P Q) (h : Hit P G X Y s.P s.k) :
    Hit P G X Y (comp (delta s w) w).P (comp (delta s w) w).k := by
  have t := advance (Q:=Q) (Mat.ext (funext s.h.forward)) h (w.k+w.l)
  have f : w.Q.thenM w.P = Q.pow (w.k+w.l) := Mat.ext (funext w.h.sr)
  change Hit P G X Y (s.P.thenM (w.Q.thenM w.P)) (s.k+w.l+w.k)
  rwa [f,show s.k+w.l+w.k=s.k+(w.k+w.l) by omega]

theorem delta_agree (s w : Data P Q) :
    Agree s.iso (comp (delta s w) w).iso := by
  have e : (comp (delta s w) w).iso.act = s.iso.act := by
    funext x
    rw [comp_act,delta]
    change w.iso.act ((comp s (reverse w)).iso.act x) = _
    rw [comp_act]
    exact w.iso.right _
  exact fun _ g => chi_ext _ _ e.symm (by have := g.1; omega)

theorem power_residue (gc : G.pow m = Mat.id f) (n : Nat) :
    G.pow n = G.pow (n%m) := by
  conv => lhs; rw [←Nat.mod_add_div n m,Nat.mul_comm m,powers,repeats gc,times_id]

theorem comp_pad (w : Data P Q) (s : Data P P) (a : Nat) :
    (comp s w).P.thenM (Q.pow a) = (s.P.thenM (P.pow a)).thenM w.P := by
  have g : (P.pow a).thenM w.P = w.P.thenM (Q.pow a) :=
    Mat.ext (funext (Dim.commute_pow w.P w.h.forward a))
  change s.P.thenM (w.P.thenM (Q.pow a)) = s.P.thenM ((P.pow a).thenM w.P)
  rw [g]

def Respects (P : Mat d d) (Q : Mat r r) (Y : Mat r f) (G : Mat f f) (z : Nat) :=
  ∀ A B : Mat d r, P.thenM A = A.thenM Q → P.thenM B = B.thenM Q →
    EqM z A B → Same P G (A.thenM Y) (B.thenM Y)

theorem padded_fw (s : Data P Q) (a : Nat) :
    P.thenM (s.P.thenM (Q.pow a)) = (s.P.thenM (Q.pow a)).thenM Q := by
  apply Mat.ext
  funext x
  change Q.pow a (s.P (P x)) = Q (Q.pow a (s.P x))
  rw [s.h.forward,Q.pow_turn]

theorem replace_hit (hm : 0 < m) (gc : G.pow m = Mat.id f)
    (ann : Respects P Q Y G z)
    {w v : Data P Q} {s t : Data P P} {a b : Nat}
    (h : Hit P G X Y (comp s w).P (comp s w).k)
    (e : s.k+a=t.k+b) (g : EqM z (s.P.thenM (P.pow a)) (t.P.thenM (P.pow b)))
    (u : EqM z w.P v.P) (j : w.k%m=v.k%m) :
    Hit P G X Y (comp t v).P (comp t v).k := by
  have ev : G.pow ((comp s w).k+a) = G.pow ((comp t v).k+b) := by
    change G.pow (s.k+w.k+a) = G.pow (t.k+v.k+b)
    rw [Nat.add_right_comm s.k,Nat.add_right_comm t.k,e,powers,powers G (t.k+b),
      power_residue gc w.k,power_residue gc v.k,j]
  have sub := ann _ _ (padded_fw (comp s w) a) (padded_fw (comp t v) b) (by
    rw [comp_pad,comp_pad]; exact g.mul u)
  have r := advance (Q:=Q) (Mat.ext (funext (comp s w).h.forward)) h a
  unfold Hit at r
  rw [ev] at r
  exact unadvance (a:=b) hm gc (Mat.ext (funext (comp t v).h.forward)) (r.trans sub)

theorem comp_agree {w v : Data P Q} {s t : Data P P}
    (a : Agree s.iso t.iso) (b : Agree w.iso v.iso) :
    Agree (comp s w).iso (comp t v).iso := by
  intro i g
  have hi : 0 < i := by have := g.1; omega
  rw [chi_ext _ _ (comp_act _ _) hi,chi_ext (comp t v).iso _ (comp_act _ _) hi,
    chi_comp _ _ hi,chi_comp _ _ hi,a i g,b i g]

end SFTDimension.CycleFire
