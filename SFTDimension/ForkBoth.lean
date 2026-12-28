import SFTDimension.ForkSplit
import SFTDimension.ForkAlign

/-! Any nonnegative comparison admits an alignment at a primitive source.
Both changes of vertex names use zero delay. -/
namespace SFTDimension.Shear
open Bridge Signed Signed.Effective BridgeGrowth Components
open MultiBridgeImage BridgeTransport BridgeEnds Bipartite VertexRelabel LoopTransfer
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

theorem rename_zero (a : Names d e) (B : Mat e e) :
    SE (back a B) B (duplication a) (duplication (flipped a)) 0 := by
  constructor
  · intro x
    exact congrArg (fun M => M (B (duplication a x))) (cancelNames (flipped a))
  · intro y
    exact (congrArg (fun M => duplication (flipped a) (B (M y))) (cancelNames (flipped a))).symm
  · intro x
    exact congrArg (fun M => M x) (cancelNames a)
  · intro y
    exact congrArg (fun M => M y) (cancelNames (flipped a))

theorem rename_carries {p : Fin d → Bool} {q : Fin e → Bool} (a : Names d e)
    (t : ∀ i, q (a.sigma i) = p i) :
    Carries p q (duplication a) ∧ Carries q p (duplication (flipped a)) := by
  constructor
  · intro i j h w
    have e : i = a.rho j := by
      by_cases z : i = a.rho j
      · exact z
      simp [mult,duplication,unitVec,z] at w
    rw [←t,e,a.right] at h; exact h
  · intro i j h w
    have e : i = a.sigma j := by
      by_cases z : i = a.sigma j
      · exact z
      simp [mult,duplication,flipped,unitVec,z] at w
    rwa [e,t] at h

theorem split_both (x : ∀ i, ∃ t, ∀ k ≥ t, 0 < mult (A.pow k) i i)
    (y : ∀ i, ∃ t, ∀ k ≥ t, 0 < mult (B.pow k) i i) (pos : 0 < d) (v : Data A B) :
    ∃ (m n r f : Nat) (a : Names (m+n) d) (b : Names (r+f) e)
        (P : Mat m m) (X : Mat m n) (H : Mat n n) (Q : Mat r r) (Y : Mat r f) (G : Mat f f)
        (w : Data (back a A) (back b B)),
      back a A = upper P X H ∧ back b B = upper Q Y G ∧ Primitive P ∧ Primitive Q ∧
      w.P = (duplication a).thenM (v.P.thenM (duplication (flipped b))) ∧
      w.Q = (duplication b).thenM (v.Q.thenM (duplication (flipped a))) ∧
      Carries (down m n) (down r f) w.P ∧ Carries (down r f) (down m n) w.Q := by
  obtain ⟨m,n,a,P,X,H,h,p⟩ := split_source pos x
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
  refine align_primitive p ?_ u fw bw
  intro i
  obtain ⟨l,z⟩ := y (b.sigma i)
  exact ⟨l,fun k hk => by rw [←g,pow_back,read_back]; exact z k hk⟩

#print axioms split_both
end SFTDimension.Shear
