import SFTDimension.FedCriterion

namespace SFTDimension.CycleFire
open Bridge Bipartite Signed Signed.Effective MultiBridgeImage BridgeDecompose JointSigned

variable {d e r f n m a b : Nat} {P : Mat d d} {Q : Mat r r} {G : Mat f f} {H : Mat e e}
 {X : Mat d f} {Y : Mat r f} {D : Mat d r} {E : Mat e f}

theorem powers (G : Mat f f) (n m : Nat) :
    G.pow (n+m) = (G.pow n).thenM (G.pow m) := Mat.ext (funext (G.pow_add n m))

theorem turn (G : Mat f f) (n : Nat) : G.thenM (G.pow n) = (G.pow n).thenM G :=
  Mat.ext (funext (G.pow_turn n))

theorem roll (P : Mat d d) (G : Mat f f) (X : Mat d f) (a : Nat) :
    Same P G (X.thenM (G.pow a)) ((P.pow a).thenM X) := by
  refine ⟨bridgePower P X G a,zero d f,balance_of_forward (P':=P) (Q:=G) ?_⟩
  rw [←power_upper]
  exact turn (upper P X G) a

def Hit (P : Mat d d) (G : Mat f f) (X : Mat d f) (Y : Mat r f)
    (D : Mat d r) (k : Nat) := Same P G (X.thenM (G.pow k)) (D.thenM Y)

theorem advance (c : P.thenM D = D.thenM Q) (h : Hit P G X Y D n) (a : Nat) :
    Hit P G X Y (D.thenM (Q.pow a)) (n+a) := by
  have t := Same.trans (Same.right h (turn G a)) (roll P G (D.thenM Y) a)
  have fw : (P.pow a).thenM D = D.thenM (Q.pow a) :=
    Mat.ext (funext (Dim.commute_pow D (A:=P) (B:=Q) (fun x => congrArg (fun M => M x) c) a))
  unfold Hit
  rw [powers,←fw]
  exact t

theorem unadvance (hm : 0 < m) (gc : G.pow m = Mat.id f)
    (c : P.thenM D = D.thenM Q) (h : Hit P G X Y (D.thenM (Q.pow a)) (n+a)) :
    Hit P G X Y D n := by
  have fw : (P.pow a).thenM D = D.thenM (Q.pow a) :=
    Mat.ext (funext (Dim.commute_pow D (A:=P) (B:=Q) (fun x => congrArg (fun M => M x) c) a))
  unfold Hit at h
  rw [powers,←fw] at h
  have t := Same.trans h (roll P G (D.thenM Y) a).symm
  have z := t.right (turn G (a*m-a))
  have g : (G.pow a).thenM (G.pow (a*m-a)) = Mat.id f := by
    rw [←powers,Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ hm),repeats gc]
  change Same P G ((X.thenM (G.pow n)).thenM ((G.pow a).thenM (G.pow (a*m-a))))
      ((D.thenM Y).thenM ((G.pow a).thenM (G.pow (a*m-a)))) at z
  rw [g] at z
  exact z

theorem hit_iff (p : Primitive P) (q : Primitive Q)
    (hm : 0 < m) (gc : G.pow m = Mat.id f) :
    (∃ D, Product P Q D ∧ Same P G X (D.thenM Y)) ↔
      ∃ s : Data P Q, Compatible s.iso ∧ Hit P G X Y s.P s.k := by
  constructor
  · rintro ⟨D,pd,z⟩
    obtain ⟨V,l,h⟩ := BridgeProducts.shift_equivalence pd
    let s : Data P Q := ⟨D,V,0,l,by rw [Nat.zero_add]; exact h⟩
    refine ⟨s,path_compatible ?_,z⟩
    exact pd.realizes (map_rep _ s.h.forward 0)
  · rintro ⟨s,t,u⟩
    have path := (PreparedActualExistence.realizes_iff_path s.iso).mp
      ((ExactRange.canonical_range p q s.iso).mpr t)
    have rep : Represents s.iso.act s.P s.k := map_rep _ s.h.forward _
    obtain ⟨i,w⟩ := (path_iff_eventual rep).mp path
    have b := Nat.le_mul_of_pos_right (s.k+i) hm
    have step := advance (Q:=Q) (Mat.ext (funext s.h.forward)) u ((s.k+i)*m-s.k)
    unfold Hit at step
    rw [Nat.add_sub_of_le (by omega),repeats gc] at step
    exact ⟨_,w ((s.k+i)*m-s.k) (by omega),step⟩

def works (G : Mat f f) (X : Mat d f) (Y : Mat r f) (s : Data P Q) :=
  decide (screen P Q s.P s.Q s.k s.l = some true) &&
    sameTest P G (X.thenM (G.pow s.k)) (s.P.thenM Y)

theorem works_iff (p : Primitive P) (q : Primitive Q) (s : Data P Q) :
    works G X Y s = true ↔ Compatible s.iso ∧ Hit P G X Y s.P s.k := by
  rw [works,Bool.and_eq_true,decide_eq_true_eq,sameTest_iff,ExactRange.screen_realization p q]
  exact and_congr_left' (Iff.trans
    (show (∃ (h : SE P Q s.P s.Q (s.k+s.l)) (F : BlockIso P Q), PlaqueAction.canonical F = h.iso.act) ↔
      ∃ F : BlockIso P Q, PlaqueAction.canonical F = s.iso.act from
        ⟨fun ⟨_,g⟩ => g,fun g => ⟨s.h,g⟩⟩) (ExactRange.canonical_range p q s.iso))

end SFTDimension.CycleFire
