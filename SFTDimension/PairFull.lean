import SFTDimension.PairCompress

/-! A full prescribed forward product allows full forward factors,
even when the two endpoint matrices have zeros in whole rows or columns. -/
namespace SFTDimension.ExactPair
open Bipartite BridgeTransport MultiBridgeImage

variable {d e k : Nat} {A : Mat d d} {B : Mat e e} {R : Mat d e} {S : Mat e d}

def Full (R : Mat d e) := (∀ i, ∃ j, 0 < mult R i j) ∧ (∀ j, ∃ i, 0 < mult R i j)

theorem full_peel_exact (h : PairedProduct A B R S (k+1)) (hr : Full R) :
    ∃ (f : Nat) (U : Mat d f) (V : Mat f d) (G : Mat f e) (H : Mat e f),
      U.thenM V = A ∧ U.thenM G = R ∧ H.thenM V = S ∧ PairedProduct (V.thenM U) B G H k ∧ Full U ∧ Full G := by
  cases k with
  | zero =>
    have p : R.thenM S = A := Mat.ext (funext h.se.rs)
    have q : S.thenM R = B := Mat.ext (funext h.se.sr)
    subst B
    have unit (i : Fin e) : 0 < mult (Mat.id e) i i := by simp [mult,Mat.id,unitVec]
    exact ⟨_,R,S,_,_,p,rfl,rfl,.nil _,hr,fun i => ⟨i,unit i⟩,fun i => ⟨i,unit i⟩⟩
  | succ k =>
    obtain ⟨f,U,V,G,H,rfl,rfl,rfl,t⟩ := peel h
    obtain ⟨r,P,Q,X,Y,D,ug,hv,l,w,act⟩ := compress
      (.edge (elementary_of_factors U V rfl rfl)) t (by decide) (Nat.succ_pos _)
    have left : P.thenM Q = U.thenM V := Mat.ext (funext l.se.rs)
    have mid : Q.thenM P = D := Mat.ext (funext l.se.sr)
    subst D
    rw [← ug] at hr
    refine ⟨_,P,Q,X,Y,left,ug,hv,w,⟨?_,?_⟩,⟨?_,?_⟩⟩
    · intro i
      obtain ⟨j,u⟩ := hr.1 i
      obtain ⟨z,p,_⟩ := split_pos u
      exact ⟨z,p⟩
    · intro z
      rcases (act z).1 with u | ⟨j,y⟩
      · exact u
      obtain ⟨i,v⟩ := hr.2 j
      have u := then_pos v y
      have m : X.thenM Y = (Q.thenM P).pow (k+1) := Mat.ext (funext w.se.rs)
      change 0 < mult (P.thenM (X.thenM Y)) i z at u
      rw [m] at u
      change 0 < mult (((P.thenM ((Q.thenM P).pow k)).thenM Q).thenM P) i z at u
      obtain ⟨i',_,p⟩ := split_pos u
      exact ⟨i',p⟩
    · intro z
      rcases (act z).2 with ⟨i,q⟩ | y
      · obtain ⟨j,v⟩ := hr.1 i
        have u := then_pos q v
        have m : (Q.thenM P).thenM X = X.thenM B := Mat.ext (funext w.se.forward)
        change 0 < mult ((Q.thenM P).thenM X) z j at u
        rw [m] at u
        obtain ⟨j',x,_⟩ := split_pos u
        exact ⟨j',x⟩
      · exact y
    · intro j
      obtain ⟨i,u⟩ := hr.2 j
      obtain ⟨z,_,x⟩ := split_pos u
      exact ⟨z,x⟩

theorem full_peel (h : PairedProduct A B R S (k+1)) (hr : Full R) :
    ∃ (f : Nat) (U : Mat d f) (V : Mat f d) (G : Mat f e) (H : Mat e f),
      U.thenM V = A ∧ U.thenM G = R ∧ PairedProduct (V.thenM U) B G H k ∧ Full U ∧ Full G := by
  obtain ⟨f,U,V,G,H,l,r,_,w⟩ := full_peel_exact h hr
  exact ⟨f,U,V,G,H,l,r,w⟩

#print axioms full_peel_exact
#print axioms full_peel
end SFTDimension.ExactPair
