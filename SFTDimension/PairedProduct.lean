import SFTDimension.BridgeTransport
import SFTDimension.Path

/-! A common positive elementary factorization for the two prescribed
rectangles, with independent eventual padding and exact length. -/
namespace SFTDimension
inductive PairedProduct : {d e : Nat} → Mat d d → Mat e e → Mat d e → Mat e d → Nat → Prop where
  | nil {d} (A : Mat d d) : PairedProduct A A (Mat.id d) (Mat.id d) 0
  | edge {d e} {A : Mat d d} {B : Mat e e} {P : Mat d e} {Q : Mat e d}
      (h : SE A B P Q 1) : PairedProduct A B P Q 1
  | append {d e f} {A : Mat d d} {B : Mat e e} {C : Mat f f} {P : Mat d e} {Q : Mat e d}
      {R : Mat e f} {S : Mat f e} {m n : Nat}
      (p : PairedProduct A B P Q m) (q : PairedProduct B C R S n) :
      PairedProduct A C (P.thenM R) (S.thenM Q) (m+n)

namespace PairedProduct
variable {d e k l m : Nat} {A : Mat d d} {B : Mat e e} {P : Mat d e} {Q : Mat e d}

theorem se (p : PairedProduct A B P Q m) : SE A B P Q m := by
  induction p with
  | nil A => exact ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  | edge h => exact h
  | append _ _ ih jh => exact BridgeTransport.compose_se ih jh

theorem forget (p : PairedProduct A B P Q m) : Product A B P := by
  induction p with
  | nil A => exact .nil A
  | edge h => exact .edge h
  | append _ _ ih jh => exact ih.append jh

theorem enrich (p : Product A B P) : ∃ Q m, PairedProduct A B P Q m := by
  induction p with
  | nil A => exact ⟨_,_,.nil A⟩
  | edge h => exact ⟨_,_,.edge h⟩
  | append _ _ ih jh =>
    obtain ⟨_,_,p⟩ := ih
    obtain ⟨_,_,q⟩ := jh
    exact ⟨_,_,p.append q⟩

theorem padR (p : PairedProduct A B P Q m) (n : Nat) :
    PairedProduct A B (P.thenM (B.pow n)) Q (m+n) := by
  induction n with
  | zero => exact p
  | succ n ih => exact ih.append (.edge (.tick B))

theorem padL (p : PairedProduct A B P Q m) (n : Nat) :
    PairedProduct A B P (Q.thenM (A.pow n)) (m+n) := by
  induction n with
  | zero => exact p
  | succ n ih =>
    rw [show m+n.succ=1+(m+n) by omega]
    exact (edge (SE.tick A).flip).append ih

/-- No cancellation of a singular matrix. The unknown reverse product
is corrected by exactly the original lag plus the forward padding. -/
theorem synchronize (h : SE A B P Q (k+l)) {t : Nat} {R : Mat e d}
    (p : PairedProduct A B (P.thenM (B.pow t)) R m) :
    PairedProduct A B (P.thenM (B.pow t)) (Q.thenM (A.pow m)) (k+l+t+m) := by
  have eq : R.thenM (A.pow (k+l+t)) = Q.thenM (A.pow m) := by
    apply Mat.ext
    funext y
    change A.pow (k+l+t) (R y) = A.pow m (Q y)
    rw [A.pow_add,←h.rs,←Dim.commute_pow Q h.backward]
    have z := p.se.sr y
    change B.pow t (P (R y))=B.pow m y at z
    rw [z,Dim.commute_pow Q h.backward]
  rw [←eq,Nat.add_comm (k+l+t) m]
  exact p.padL _

theorem eventual (h : SE A B P Q (k+l)) :
    Path A B h.iso.act ↔ ∃ N, ∀ i j, N≤i → N≤j →
      PairedProduct A B (P.thenM (B.pow i)) (Q.thenM (A.pow j)) (k+l+i+j) := by
  have rep : Represents h.iso.act P k := map_rep _ h.forward k
  rw [path_iff_product rep]
  constructor
  · rintro ⟨t,z⟩
    obtain ⟨R,m,p⟩ := enrich z
    refine ⟨max t m,fun i j hi hj => ?_⟩
    have q := ((synchronize h p).padR (i-t)).padL (j-m)
    have a : (P.thenM (B.pow t)).thenM (B.pow (i-t)) = P.thenM (B.pow i) := by
      apply Mat.ext
      funext x
      exact (B.pow_add t (i-t) (P x)).symm.trans (by rw [Nat.add_sub_of_le (by omega)];rfl)
    have b : (Q.thenM (A.pow m)).thenM (A.pow (j-m)) = Q.thenM (A.pow j) := by
      apply Mat.ext
      funext x
      exact (A.pow_add m (j-m) (Q x)).symm.trans (by rw [Nat.add_sub_of_le (by omega)];rfl)
    rw [a,b,show k+l+t+m+(i-t)+(j-m)=k+l+i+j by omega] at q
    exact q
  · rintro ⟨N,p⟩
    exact ⟨N,(p N N (Nat.le_refl _) (Nat.le_refl _)).forget⟩

#print axioms synchronize
#print axioms eventual
end PairedProduct
end SFTDimension
