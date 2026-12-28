import SFTDimension.NamedTraversal
import SFTDimension.RetimingPrepared

/-! Transport an arbitrary matching between charted periodic bases to the original shifts.
No conjugacy between the two shifts is assumed. The signed character transforms
with the actual tracked within-shift preparation, including all time offsets. -/
namespace SFTDimension.PeriodicAction
open Periodic OrbitCount
noncomputable section
variable {a b c d : Nat} {A : Mat a a} {B : Mat b b} {C : Mat c c} {D : Mat d d}
variable (F : BlockIso A C) (G : BlockIso B D) (eq : count C=count D) (p : System (count C))

def transportedMatch : System (count A) := fun j =>
  composePerm (composePerm (action F j) (pullSystem (funext (count_eq F)) p j))
    (pullSystem ((funext (count_eq F)).trans eq) (action G.flip) j)

theorem transportedMatch_commutes (hp : ∀j,Commutes (p j)) (j : Nat) :
    Commutes (transportedMatch F G eq p j) :=
  composePerm_commutes _ _ (composePerm_commutes _ _ (commutes F j) (pullSystem_commutes _ _ hp j))
    (pullSystem_commutes _ _ (commutes G.flip) j)

theorem transportedMatch_sg (hp : ∀j,Commutes (p j)) {j : Nat} (hj : 0<j) :
    sg (transportedMatch F G eq p) j = ((sg (action F) j+sg p j)%j+sg (action G.flip) j)%j := by
  unfold transportedMatch
  rw [sg_comp _ _ (fun j=>composePerm_commutes _ _ (commutes F j) (pullSystem_commutes _ _ hp j))
    (pullSystem_commutes _ _ (commutes G.flip)) j hj,sg_comp _ _ (commutes F) (pullSystem_commutes _ _ hp) j hj,
    pullSystem_sg,pullSystem_sg]

theorem transportedMatch_image (h : count A=count B) (j : Nat) (x : Index A j) :
    reindex (congrFun h j) ((transportedMatch F G eq p j).act x)=
      image G.flip j (reindex (congrFun eq j) ((p j).act (image F j x))) := by
  unfold transportedMatch composePerm
  dsimp only
  rw [pullSystem_act,pullSystem_act]
  change reindex _ (reindex _ (reindex _ (image G.flip j (reindex _ (reindex _ ((p j).act (reindex _ (reindex _ (image F j x)))))))))=_
  rw [reindex_back,reindex_trans,reindex_trans,reindex_trans]
  rfl

theorem transportedMatch_decode (h : count A=count B) (j : Nat) (x : Index A j) :
    G.act (decode B j (reindex (congrFun h j) ((transportedMatch F G eq p j).act x))).val =
      (decode D j (reindex (congrFun eq j) ((p j).act (image F j x)))).val := by
  rw [transportedMatch_image F G eq p h,decode_image]
  exact G.right _

private theorem inverse_sum {n a b c d k : Nat} (hk : k<n)
    (ab : (a+b)%n=0) (cd : (c+d)%n=0) :
    ((b+((a+k)%n+d)%n)%n+c)%n=k := by
  calc
    _ = (b+((a+k)%n+d)%n+c)%n := by rw [Nat.mod_add_mod]
    _ = (((a+k)%n+d)%n+(b+c))%n := by congr 1; omega
    _ = ((a+k)%n+d+(b+c))%n := by rw [Nat.mod_add_mod]
    _ = ((a+k)%n+(d+(b+c)))%n := by rw [Nat.add_assoc]
    _ = (a+k+(d+(b+c)))%n := by rw [Nat.mod_add_mod]
    _ = ((a+b)+(c+d)+k)%n := by congr 1; omega
    _ = (((a+b)+(c+d))%n+k)%n := by rw [Nat.mod_add_mod]
    _ = k := by rw [Nat.add_mod (a+b) (c+d),ab,cd,Nat.zero_add,Nat.zero_mod,Nat.zero_add,Nat.mod_eq_of_lt hk]

theorem transportedMatch_cost (U : Iso A B) (I : Iso A C) (J : Iso B D)
    (tf : Tracks I.act F.act) (tg : Tracks J.act G.act) (hp : ∀j,Commutes (p j)) {j : Nat} (hj : 0<j) :
    sg (transportedMatch F G eq p) j=Signed.chi U j ↔ sg p j=Signed.chi ((I.flip.thenIso U).thenIso J) j := by
  rw [transportedMatch_sg F G eq p hp hj,Signed.chi_comp _ _ hj,Signed.chi_comp _ _ hj,
    ←Tracks.readout (U:=I.flip) (F:=F.flip) tf.reverse hj,←Tracks.readout tg hj]
  have ab := sg_flip F j hj
  have cd := sg_flip G j hj
  have ba : (sg (action F.flip) j+sg (action F) j)%j=0 := by rw [Nat.add_comm,ab]
  have dc : (sg (action G.flip) j+sg (action G) j)%j=0 := by rw [Nat.add_comm,cd]
  constructor
  · intro h
    have e := inverse_sum (k:=sg p j) (Nat.mod_lt _ hj) ab cd
    rw [h] at e
    exact e.symm
  · intro h
    have e := inverse_sum (k:=Signed.chi U j) (Signed.chi_bound U hj) ba dc
    rw [←h] at e
    exact e

variable {r : Nat→Nat}
def afterInverse (base actual : System r) : System r := fun j=>composePerm (actual j) (reverse (base j))

theorem afterInverse_commutes (base actual : System r) (hb : ∀j,Commutes (base j)) (ha : ∀j,Commutes (actual j)) (j : Nat) :
    Commutes (afterInverse base actual j) := composePerm_commutes _ _ (ha j) (reverse_commutes _ (hb j))
theorem afterInverse_apply (base actual : System r) (j : Nat) (x : Points (r j) j) :
    (base j).act ((afterInverse base actual j).act x)=(actual j).act x := (base j).right _

theorem afterInverse_sg_eq (base actual target : System r) (hb : ∀j,Commutes (base j)) (ha : ∀j,Commutes (actual j))
    (ht : ∀j,Commutes (target j)) {j : Nat} (hj : 0<j)
    (h : sg (afterInverse base actual) j=sg (afterInverse base target) j) : sg actual j=sg target j := by
  have ea : (fun k=>composePerm (afterInverse base actual k) (base k))=actual := by
    funext k
    unfold afterInverse composePerm reverse
    dsimp only
    congr 1 <;> funext x <;> simp only [(base k).right]
  have et : (fun k=>composePerm (afterInverse base target k) (base k))=target := by
    funext k
    unfold afterInverse composePerm reverse
    dsimp only
    congr 1 <;> funext x <;> simp only [(base k).right]
  rw [←ea,←et,sg_comp _ _ (afterInverse_commutes _ _ hb ha) hb j hj,
    sg_comp _ _ (afterInverse_commutes _ _ hb ht) hb j hj,h]

end
end SFTDimension.PeriodicAction
