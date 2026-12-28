import SFTDimension.FedPair
import SFTDimension.FedRight
import SFTDimension.FedCongruence

namespace SFTDimension.CycleFire
open Bridge Signed Signed.Effective ArithMixMod

variable {d e r f z : Nat} {P : Mat d d} {Q : Mat r r} {G : Mat f f} {H : Mat e e}
 {X : Mat d e} {Y : Mat r f}
 {s u : Data P Q} {t v : Data H G} {a b c l : Nat}

theorem PairedAt.change (h : PairedAt X Y s t a b)
    (hz : 0 < z) (x : Torsion P X H z) (y : Torsion Q Y G z)
    (i : EqM z (adv s a) (adv u c)) (j : EqM z (adv t b) (adv v l)) :
    PairedAt X Y u v c l :=
  ((torsion_right hz x (padded_fw t b) (padded_fw v l) j).symm.trans h).trans
    (torsion_transfer hz y (padded_fw s a) (padded_fw u c) i)

theorem later_eq (i : EqM z (adv s a) (adv u b)) (n : Nat) :
    EqM z (adv s (a+n)) (adv u (b+n)) := by
  rw [adv_add,adv_add]
  exact i.mul (EqM.refl z _)

theorem Fits.change (h : Fits X Y s t)
    (hz : 0 < z) (x : Torsion P X H z) (y : Torsion Q Y G z)
    (e₁ : s.k+a=u.k+b) (i : EqM z (adv s a) (adv u b))
    (e₂ : t.k+c=v.k+l) (j : EqM z (adv t c) (adv v l)) :
    Fits X Y u v := by
  obtain ⟨k,m,eq,g⟩ := h
  have t₁ := later_eq i (k+c)
  have t₂ := later_eq j (m+a)
  have r := g.offset eq (c:=a+(k+c)) (l:=c+(m+a)) (by omega) (by omega)
  exact ⟨b+(k+c),l+(m+a),by omega,r.change hz x y t₁ t₂⟩

theorem fixed_iff (hz : 0 < z) (x : Torsion P X H z) (y : Torsion Q Y G z)
    (s : Data P Q) (t : Data H G) :
    Fits X Y s t ↔ PairedAt X Y s t (t.k+(z^r+z^f)) (s.k+(z^r+z^f)) := by
  constructor
  · rintro ⟨i,j,e,h⟩
    let a := t.k+(z^r+z^f)
    let b := s.k+(z^r+z^f)
    obtain ⟨k,hk,p⟩ := repeat_mod (Q:=Q) hz (show z^r ≤ a by unfold a; omega)
    obtain ⟨m,hm,q⟩ := repeat_mod (Q:=G) hz (show z^f ≤ b by unfold b; omega)
    have le : i ≤ k*(m*i) := Nat.le_trans (Nat.le_mul_of_pos_left i hm)
      (Nat.le_mul_of_pos_left _ hk)
    have fwd := h.offset e (c:=a+k*(m*i)) (l:=b+m*(k*i))
      (by rw [Nat.mul_left_comm k m i]; unfold a b; omega) (by omega)
    exact fwd.change hz x y ((EqM.refl z s.P).mul (p (m*i))).symm
      ((EqM.refl z t.P).mul (q (k*i))).symm
  · exact fun h => ⟨_,_,by omega,h⟩

def readyMap (s : Data P Q) := decide (screen P Q s.P s.Q s.k s.l = some true)

theorem readyMap_iff (p : Primitive P) (q : Primitive Q) (s : Data P Q) :
    readyMap s = true ↔ Compatible s.iso := by
  rw [readyMap,decide_eq_true_eq,ExactRange.screen_realization p q,
    ←ExactRange.canonical_range p q s.iso]
  exact ⟨fun ⟨_,g⟩ => g,fun g => ⟨s.h,g⟩⟩

def pairTest (X : Mat d e) (Y : Mat r f) (z : Nat) (s : Data P Q) (t : Data H G) :=
  readyMap s && readyMap t &&
    sameTest P G (X.thenM (adv t (s.k+(z^r+z^f)))) ((adv s (t.k+(z^r+z^f))).thenM Y)

def pairedDecision (p : Primitive P) (h : Primitive H) (q : Primitive Q) (g : Primitive G)
    (X : Mat d e) (Y : Mat r f) (z : Nat) (hz : 0 < z) :=
  (congruenceList p q z hz).any fun s =>
    (congruenceList h g z hz).any fun t => pairTest X Y z s t

theorem paired_iff (p : Primitive P) (h : Primitive H) (q : Primitive Q) (g : Primitive G)
    (hz : 0 < z) (x : Torsion P X H z) (y : Torsion Q Y G z) :
    pairedDecision p h q g X Y z hz = true ↔
      ∃ D E, Product P Q D ∧ Product H G E ∧ Same P G (X.thenM E) (D.thenM Y) := by
  rw [fit_products p h q g]
  simp only [pairedDecision,List.any_eq_true,pairTest,Bool.and_eq_true,readyMap_iff p q,
    readyMap_iff h g,sameTest_iff]
  constructor
  · rintro ⟨s,_,t,_,⟨a,b⟩,v⟩
    exact ⟨s,t,a,b,(fixed_iff hz x y s t).mpr v⟩
  · rintro ⟨s,t,a,b,v⟩
    obtain ⟨u,i,w,_,_,e₁,p₁⟩ := congruence_cover p q hz s
    obtain ⟨l,j,k,_,_,e₂,p₂⟩ := congruence_cover h g hz t
    exact ⟨u,i,l,j,⟨JointSigned.same_compatible p q s u w a,JointSigned.same_compatible h g t l k b⟩,
      (fixed_iff hz x y u l).mp (v.change hz x y e₁ p₁ e₂ p₂)⟩

#print axioms paired_iff
end SFTDimension.CycleFire
