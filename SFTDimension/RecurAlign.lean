import SFTDimension.WatchFinal

/-! Transport a chosen irreducible source through a nonnegative shift equivalence.
Recurrence of the target suffices for the matched source to be irreducible. -/
namespace SFTDimension.Shear.Recur
open Bridge Signed Signed.Effective BridgeGrowth Components
open MultiBridgeImage BridgeTransport BridgeEnds Bipartite VertexRelabel LoopTransfer
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

theorem irreducible_of_recurrent_se {D : Mat d e} {F : Mat e d} {m : Nat}
    (p : Components.Irreducible A) (recB : ∀ i, Reach B i i) (a : SE A B D F m) :
    Components.Irreducible B := by
  constructor
  · obtain ⟨j,_⟩ := se_row a (fun i => p.2 i i) ⟨0,p.1⟩
    exact Nat.zero_lt_of_lt j.isLt
  · intro i j
    obtain ⟨u,hu⟩ := se_row a.flip recB i
    obtain ⟨v,hv⟩ := se_column a recB j
    obtain ⟨n,hn,z⟩ := (p.2 u v).pow
    have eq : (F.thenM (A.pow n)).thenM D = B.pow (m+n) := by
      apply Mat.ext
      funext x
      change D (A.pow n (F x)) = B.pow (m+n) x
      rw [Dim.commute_pow D a.forward,a.sr,B.pow_add]
    have pos := then_pos (then_pos hu z) hv
    rw [eq] at pos
    exact positive_power_reach (by omega) pos

theorem split_both (src : ∃ (m n : Nat) (a : Names (m+n) d)
    (P : Mat m m) (X : Mat m n) (H : Mat n n),
    back a A = upper P X H ∧ Components.Irreducible P)
    (y : ∀ j, Reach B j j) (v : Data A B) :
    ∃ (m n r f : Nat) (a : Names (m+n) d) (b : Names (r+f) e)
        (P : Mat m m) (X : Mat m n) (H : Mat n n) (Q : Mat r r) (Y : Mat r f) (G : Mat f f)
        (w : Data (back a A) (back b B)),
      back a A = upper P X H ∧ back b B = upper Q Y G ∧
      Components.Irreducible P ∧ Components.Irreducible Q ∧
      w.P = (duplication a).thenM (v.P.thenM (duplication (flipped b))) ∧
      w.Q = (duplication b).thenM (v.Q.thenM (duplication (flipped a))) ∧
      Carries (down m n) (down r f) w.P ∧ Carries (down r f) (down m n) w.Q := by
  obtain ⟨m,n,a,P,X,H,h,p⟩ := src
  have cl : Closed (down m n) (back a A) := by rw [h]; exact down_closed P X H
  have c := compose_se (rename_zero a A) v.h
  obtain ⟨r,f,b,Q,Y,G,g,t⟩ := split_closed (closed_push cl c.forward)
  obtain ⟨left,right⟩ := rename_carries b t
  have s := compose_se c (rename_zero b B).flip
  rw [Nat.zero_add,Nat.add_zero] at s
  let w : Data (back a A) (back b B) := ⟨_,_,v.k,v.l,s⟩
  have fw : Carries (down m n) (down r f) w.P := (carries_push _ _).thenM right
  have bw : Carries (down r f) (down m n) w.Q := left.thenM (carries_se cl c)
  refine ⟨m,n,r,f,a,b,P,X,H,Q,Y,G,w,h,g,p,?_,rfl,rfl,fw,bw⟩
  have u : SE (upper P X H) (upper Q Y G) w.P w.Q (v.k+v.l) := by
    rw [←h,←g]; exact w.h
  obtain ⟨_,_,_,_,_,_,_,_,z,_⟩ := aligned_parts u fw bw
  apply irreducible_of_recurrent_se p _ z
  intro i
  obtain ⟨l,hl,k⟩ := (y (b.sigma (i.castAdd f))).pow
  rw [←read_back b,←pow_back,g,power_upper,upper_ll] at k
  exact positive_power_reach hl k

#print axioms irreducible_of_recurrent_se
#print axioms split_both
end SFTDimension.Shear.Recur
