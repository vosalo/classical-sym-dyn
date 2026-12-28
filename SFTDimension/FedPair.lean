import SFTDimension.FedFinite
import SFTDimension.FedOrder
import SFTDimension.FedTorsion

namespace SFTDimension.CycleFire
open Bridge Signed Signed.Effective ArithMixMod

variable {d e r f n m z : Nat} {P : Mat d d} {Q : Mat r r} {G : Mat f f} {H : Mat e e}
 {X : Mat d e} {Y : Mat r f}

def adv (s : Data P Q) (a : Nat) := s.P.thenM (Q.pow a)
theorem adv_add (s : Data P Q) (a b : Nat) :
    adv s (a+b) = (adv s a).thenM (Q.pow b) := by rw [adv,powers]; rfl

def PairedAt (X : Mat d e) (Y : Mat r f) (s : Data P Q) (t : Data H G) (a b : Nat) :=
  Same P G (X.thenM (adv t b)) ((adv s a).thenM Y)

def Fits (X : Mat d e) (Y : Mat r f) (s : Data P Q) (t : Data H G) :=
  ∃ a b, s.k+a=t.k+b ∧ PairedAt X Y s t a b

variable {s u : Data P Q} {t v : Data H G} {a b : Nat}

theorem PairedAt.later (h : PairedAt X Y s t a b) (i : Nat) :
    PairedAt X Y s t (a+i) (b+i) := by
  have p := Same.right h (turn G i)
  have fwd : (P.pow i).thenM (adv s a) = (adv s a).thenM (Q.pow i) :=
    Mat.ext (funext (Dim.commute_pow (adv s a) (A:=P) (B:=Q)
      (fun x => congrArg (fun M => M x) (padded_fw s a)) i))
  have g := p.trans (roll P G ((adv s a).thenM Y) i)
  rw [PairedAt,adv_add,adv_add,←fwd]
  exact g

theorem PairedAt.offset (h : PairedAt X Y s t a b) (eq : s.k+a=t.k+b)
    {c l : Nat} (e : s.k+c=t.k+l) (le : a ≤ c) :
    PairedAt X Y s t c l := by
  have g := h.later (c-a)
  rwa [Nat.add_sub_of_le le,show b+(c-a)=l by omega] at g

theorem fit_products (p : Primitive P) (h : Primitive H) (q : Primitive Q) (g : Primitive G) :
    (∃ D E, Product P Q D ∧ Product H G E ∧ Same P G (X.thenM E) (D.thenM Y)) ↔
      ∃ s : Data P Q, ∃ t : Data H G, Compatible s.iso ∧ Compatible t.iso ∧ Fits X Y s t := by
  constructor
  · rintro ⟨D,E,r,l,v⟩
    obtain ⟨V,k,i⟩ := BridgeProducts.shift_equivalence r
    obtain ⟨W,j,w⟩ := BridgeProducts.shift_equivalence l
    let s : Data P Q := ⟨D,V,0,k,by rw [Nat.zero_add]; exact i⟩
    let t : Data H G := ⟨E,W,0,j,by rw [Nat.zero_add]; exact w⟩
    exact ⟨s,t,path_compatible (U:=s.iso) (r.realizes (map_rep _ s.h.forward 0)),
      path_compatible (U:=t.iso) (l.realizes (map_rep _ t.h.forward 0)),0,0,rfl,v⟩
  · rintro ⟨s,t,x,y,a,b,_,v⟩
    have path (u : Data P Q) (w : Compatible u.iso) :=
      (PreparedActualExistence.realizes_iff_path u.iso).mp
        ((ExactRange.canonical_range p q u.iso).mpr w)
    have path' := (PreparedActualExistence.realizes_iff_path t.iso).mp
        ((ExactRange.canonical_range h g t.iso).mpr y)
    obtain ⟨i,r⟩ := (path_iff_eventual (u:=s.iso.act) (map_rep _ s.h.forward s.k)).mp (path s x)
    obtain ⟨j,l⟩ := (path_iff_eventual (u:=t.iso.act) (map_rep _ t.h.forward t.k)).mp path'
    exact ⟨_,_,r (a+(i+j)) (by omega),l (b+(i+j)) (by omega),v.later (i+j)⟩

theorem repeat_mod {Q : Mat r r} (hz : 0 < z) {k : Nat} (large : z^r ≤ k) :
    ∃ p, 0 < p ∧ ∀ j, EqM z (Q.pow k) (Q.pow (k+p*j)) := by
  obtain ⟨p,hp,u⟩ := periodic hz Q large
  refine ⟨p,hp,fun j => ?_⟩
  induction j with
  | zero => simp [EqM]
  | succ j ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,powers Q (k+p*j) p]
    rw [powers] at u
    exact u.trans (ih.mul (EqM.refl z (Q.pow p)))

end SFTDimension.CycleFire
