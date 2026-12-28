import SFTDimension.ShearAlgebra
import SFTDimension.ShearAutomatic

namespace SFTDimension.Shear
open Bridge Signed FlagTriangle BridgeGrowth Bipartite
variable {d e r f : Nat} {P : Mat d d} {Q : Mat e e} {X Y : Mat d e}
  {T S : ZMat d e}

theorem Attains.inverse {L : ZMat d e} {M : ZMat e d}
    (a : Attains P Q L) (h : L.mul M = integral (Mat.id d))
    (k : M.mul L = integral (Mat.id e)) : Attains Q P M := by
  have l (x) : M (L x) = x := congrArg (fun N => N x) h
  have t (x) : L (M x) = x := congrArg (fun N => N x) k
  have c (x) : M (Q x) = P (M x) := by
    have := a.1 (M x)
    rw [t] at this
    rw [←this,l]
  obtain ⟨n,D,p,w⟩ := a.2
  apply Attains.cancel_left p c
  have eq : (integral D).mul M = integral (P.pow n) := by
    apply ZMat.ext; funext x
    change M (D x) = P.pow n x
    rw [←w,commute c,l]
  rw [eq]
  exact Attains.of_product (Product.power _ _)

theorem Moves.attains (a : Moves P Q X Y T) :
    Attains (upper P X Q) (upper P Y Q) (U T) := by
  induction a with
  | refl => rw [U_zero]; exact .of_product (.nil _)
  | plus C D =>
    rw [U_pos]
    exact .of_product (.edge (elementary_of_factors _ (upper P C Q)
      (by simp [product]) (by simp [product,commute_plus C])))
  | @symm _ _ T _ ih =>
    exact ih.inverse (U_inv T) (by simpa only [invol] using U_inv (zneg T))
  | trans _ _ a b => rw [U_add]; exact a.comp b

theorem Attains.cast {L M : ZMat d e} (a : Attains P Q L) (h : L = M) : Attains P Q M := h ▸ a

theorem unleft (h : Balanced P Q X Y T) (n : Nat)
    (a : Attains (upper P ((P.pow n).thenM X) Q) (upper P ((P.pow n).thenM Y) Q)
      (U ((integral (P.pow n)).mul T))) : Attains (upper P X Q) (upper P Y Q) (U T) := by
  apply Attains.cancel_left (pull (Product.power P n) X Q) h.fw
  have v := a.comp (.of_product (pull (Product.power P n) Y Q))
  apply v.cast
  apply ZMat.ext; funext x
  simp only [U,ZMat.mul,integral,upper,top_cat,bot_cat,zero,Mat.id,Int.zero_add]

theorem unright (h : Balanced P Q X Y T) (n : Nat)
    (a : Attains (upper P (X.thenM (Q.pow n)) Q) (upper P (Y.thenM (Q.pow n)) Q)
      (U (T.mul (integral (Q.pow n))))) : Attains (upper P X Q) (upper P Y Q) (U T) := by
  apply Attains.cancel_right (push (Product.power Q n) P Y) h.fw
  have v := (Attains.of_product (push (Product.power Q n) P X)).comp a
  apply v.cast
  apply ZMat.ext; funext x
  simp only [U,ZMat.mul,integral,upper,top_cat,bot_cat,zero,Mat.id,Int.zero_add,(Q.pow n).add]

theorem unspread (h : Balanced P Q X Y T) (n m : Nat)
    (a : Moves P Q (((P.pow n).thenM X).thenM (Q.pow m))
        (((P.pow n).thenM Y).thenM (Q.pow m))
        (((integral (P.pow n)).mul T).mul (integral (Q.pow m)))) :
    Attains (upper P X Q) (upper P Y Q) (U T) :=
  unleft h n (unright (h.left n) m a.attains)

theorem glue {A : Mat d d} {B : Mat e e} {C : Mat r r} {G : Mat f f}
    {X : Mat d e} {Y : Mat r f} {D : Mat d r} {E : Mat e f} {L : ZMat (d+e) (r+f)}
    (tr : Tri L) (fw : ∀ x, L (upper A X B x) = upper C Y G (L x))
    (a : src L = integral D) (b : dst L = integral E) (p : Product A C D) (q : Product B G E)
    (run : Balanced A G (X.thenM E) (D.thenM Y) (off L) →
      Attains (upper A (X.thenM E) G) (upper A (D.thenM Y) G) (U (off L))) :
    Attains (upper A X B) (upper C Y G) L := by
  obtain ⟨bal,eq⟩ := extract tr fw a b
  exact eq.symm ▸ ((Attains.of_product (push q A X)).comp (run bal)).comp
    (.of_product (pull p Y G))

#print axioms unspread
#print axioms glue
end SFTDimension.Shear
