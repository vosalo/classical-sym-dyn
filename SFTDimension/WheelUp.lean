import SFTDimension.WheelFold
import SFTDimension.WheelPower
import SFTDimension.WheelLift

namespace SFTDimension.Shear.Wheel
open Bipartite BridgeTransport Signed
variable {d e n : Nat} {A : Mat d d} {B : Mat e e}
variable (c : Layers A (n+1)) (t : Layers B (n+1))

theorem square (i : Fin (n+1)) : (J c i).thenM (A.pow i.val) = (A.pow i.val).thenM (J c 0) := by
  suffices h : ∀ k (l : k < n+1), (J c ⟨k,l⟩).thenM (A.pow k) = (A.pow k).thenM (J c 0) from
    h i.val i.isLt
  intro k
  induction k with
  | zero => intro l; rfl
  | succ k ih =>
    intro l
    have e := turn c ⟨k+1,l⟩
    rw [show prev (⟨k+1,l⟩ : Fin (n+1)) = ⟨k,by omega⟩ from Fin.ext (by simp [prev])] at e
    have g : A.pow (k+1) = A.thenM (A.pow k) := Mat.ext (funext fun x => (A.pow_turn k x).symm)
    rw [g]
    exact (congrArg (fun M => Mat.thenM M (A.pow k)) e).trans
      (congrArg (fun M => A.thenM M) (ih (by omega)))

theorem read_fold (x : Vec d) (i : Fin (n+1)) :
    read (foldMap c x) i = J c 0 (A.pow i.val x) := by
  rw [←show A.pow i.val (J c i x) = J c 0 (A.pow i.val x) from
    congrArg (fun M => M.act x) (square c i)]
  simp only [foldMap,Mat.thenM,read_D,read_scatter,doneAt]
  by_cases a : i.val = 0
  · rw [if_neg (show ¬ num i ≤ n by simp [num,a]),a]; rfl
  rw [if_pos (show num i ≤ n by simp only [num,if_neg a]; omega),jump,num,if_neg a]
  change A.pow i.val (J c i (J c i x)) = _
  apply congrArg; funext j; simp only [J,project]; split <;> rfl

theorem signed_up {L : ZMat d e} {M : ZMat d e}
    (h : ∀ x, L (A x) = B (L x))
    (match0 : ∀ x, M (J c 0 x) = J t 0 (L x))
    (a : Attains c.base t.base M) : Attains A B L := by
  obtain ⟨k,R,r,v⟩ := a.2
  have p := fold_product t
  obtain ⟨_,_,u⟩ := PairedProduct.enrich p
  apply Attains.cancel_right p h
  refine ⟨fun x => ?_,k*(n+1),_,(fold_product c).append (lift_product n r),?_⟩
  · change foldMap t (L (A x)) = _
    rw [h,u.se.forward]; rfl
  intro x
  rw [tower_pow]
  apply ext; intro i
  change read (D n (fun _ => t.base.pow k) (foldMap t (L x))) i =
    read (D n (fun _ => R) (foldMap c x)) i
  rw [read_D,read_D,read_fold,read_fold,←v,match0,commute h]

theorem slice_up {p : Nat} {R : Mat d e} (a : Layers A p) (b : Layers B p)
    (fw : ∀ i j, 0 < mult R i j → b.color j = a.color i)
    (h : ∀ x, R (A x) = B (R x)) (z : Attains a.base b.base (integral (a.slice b R))) :
    Attains A B (integral R) := by
  cases p with
  | zero => exact (Nat.not_lt_zero _ a.pos).elim
  | succ n =>
    apply signed_up a b h _ z
    have pass := through a b (R:=R) 0 0 (by
      intro i j w
      simp only [Fin.ext_iff,Fin.val_zero,idx_zero,fw i j w])
    intro x
    have g : R (J a 0 x) = J b 0 (R x) := congrArg (fun M => M.act x) pass
    have sq (i : Fin (n+1)) (y : Vec d) : J a i (J a i y) = J a i y := by
      funext j; simp only [J,project]; split <;> rfl
    change project b.phase0 true (R (project a.phase0 true (J a 0 x))) = J b 0 (R x)
    rw [←J0,←J0,sq,g]
    funext j; simp only [J,project]; split <;> rfl

#print axioms signed_up
#print axioms slice_up
end SFTDimension.Shear.Wheel
