import SFTDimension.PairStrip
import SFTDimension.PairWidth
import SFTDimension.PairRestrict

/-! Crop a positive-length split from both ends simultaneously. -/
namespace SFTDimension.ExactPair
open Bipartite ArithMixDescent ArithMixReduce ArithMixMod
variable {d e f m n k : Nat} {A : Mat d d} {C : Mat f f} {B : Mat e e}
  {R : Mat d e} {S : Mat e d}

theorem sub_self (R : Mat d e) : sub id id R = R := by
  apply (matrix_eq _ _).mp
  simp [at_sub]

theorem compress {U : Mat d f} {V : Mat f d} {G : Mat f e} {H : Mat e f}
    (l : PairedProduct A C U V m) (t : PairedProduct C B G H n) (hm : 0 < m) (hn : 0 < n) :
    ∃ (r : Nat) (P : Mat d r) (Q : Mat r d) (X : Mat r e) (Y : Mat e r) (D : Mat r r),
      P.thenM X = U.thenM G ∧ Y.thenM Q = H.thenM V ∧
      PairedProduct A D P Q m ∧ PairedProduct D B X Y n ∧ Active P Q X Y := by
  classical
  let Z := both (next (whole d) U V) (next (whole e) H G)
  have a : Links (whole d) (whole d) A := by simp [Links,whole]
  have b : Links (whole e) (whole e) B := by simp [Links,whole]
  have c : Links Z Z C := both_links (next_links a l.se) (next_links b t.se.flip)
  have u : Links (whole d) Z U := fun i _ pos => ⟨fun _ => Or.inl ⟨i,trivial,pos⟩,fun _ => trivial⟩
  have v : Links Z (whole d) V := fun _ j pos => ⟨fun _ => trivial,fun _ => Or.inl ⟨j,trivial,pos⟩⟩
  have g : Links Z (whole e) G := fun _ j pos => ⟨fun _ => trivial,fun _ => Or.inr ⟨j,trivial,pos⟩⟩
  have h : Links (whole e) Z H := fun i _ pos => ⟨fun _ => Or.inr ⟨i,trivial,pos⟩,fun _ => trivial⟩
  let p : Fin f → Bool := fun i => decide (Z.src i ∧ Z.dst i)
  have eq : ∀ i, p i = true ↔ Z.src i ∧ Z.dst i := fun i => decide_eq_true_iff
  have z := Listing.kept p eq
  have left := restrict_both l hm a c u v (Listing.whole d) z
  have right := restrict_both t hn c b g h z (Listing.whole e)
  rw [sub_id] at left right
  refine ⟨_,_,_,_,_,_,((Listing.whole d).mul z (Listing.whole e) u g).trans (sub_self _),
    ((Listing.whole e).mul z (Listing.whole d) h v).trans (sub_self _),left,right,?_⟩
  intro i
  have mem := (eq _).mp (mem_kept.mp (List.get_mem (kept p) i))
  simpa only [at_sub,id_eq,Z,both,next,whole,true_and] using mem

def limit (A : Mat d d) (B : Mat e e) (R : Mat d e) (S : Mat e d) (n : Nat) :=
  mass A + mass R + mass S + mass (B.pow n)

theorem bounded_peel (h : PairedProduct A B R S (k+2)) :
    let b := limit A B R S (k+1)
    ∃ (f : Nat) (U : Mat d f) (V : Mat f d) (G : Mat f e) (H : Mat e f),
      f < b+1 ∧ U ∈ candidates (b+1) d f ∧ V ∈ candidates (b+1) f d ∧
      G ∈ candidates (b+1) f e ∧ H ∈ candidates (b+1) e f ∧
      U.thenM V = A ∧ U.thenM G = R ∧ H.thenM V = S ∧ PairedProduct (V.thenM U) B G H (k+1) := by
  obtain ⟨f,U,V,G,H,rfl,rfl,rfl,t⟩ := peel h
  obtain ⟨r,P,Q,X,Y,D,ug,hv,l,w,act⟩ := compress
    (.edge (elementary_of_factors U V rfl rfl)) t (by decide) (Nat.succ_pos _)
  have left : P.thenM Q = U.thenM V := Mat.ext (funext l.se.rs)
  have mid : Q.thenM P = D := Mat.ext (funext l.se.sr)
  have right : Y.thenM X = B.pow (k+1) := Mat.ext (funext w.se.sr)
  have hb := bounds act
  dsimp only at hb
  rw [left,ug,hv,right] at hb
  obtain ⟨size,p,q,x,y⟩ := hb
  exact ⟨r,P,Q,X,Y,Nat.lt_succ_of_le size,mem_box p,mem_box q,mem_box x,mem_box y,
    left,ug,hv,mid.symm ▸ w⟩

#print axioms bounded_peel
end SFTDimension.ExactPair
