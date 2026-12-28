import SFTDimension.ShearMoves

namespace SFTDimension.Shear
open Bridge Signed FlagTriangle BridgeGrowth Bipartite
variable {d e r f : Nat} {P : Mat d d} {Q : Mat e e} {X Y : Mat d e}
  {T S : ZMat d e}

def U (T : ZMat d e) : ZMat (d+e) (d+e) where
  act x := cat (top x) (fun j => T (top x) j + bot x j)
  add x y i := by
    cases i using Fin.addCases with
    | left i => simp [cat, top]
    | right i =>
      simp only [cat,Fin.addCases_right]
      rw [show top (d:=d) (e:=e) (fun j => x j + y j) = fun j => top x j + top y j by rfl,T.add]
      simp only [bot]; omega

theorem U_zero : U (integral (zero d e)) = integral (Mat.id (d+e)) := by
  apply ZMat.ext; funext x i
  cases i using Fin.addCases <;> simp [U,cat,top,bot,integral,zero,Mat.id]

theorem U_pos (T : Mat d e) :
    U (integral T) = integral (upper (Mat.id d) T (Mat.id e)) := rfl

theorem U_add (T S : ZMat d e) : U (zadd T S) = (U T).mul (U S) := by
  apply ZMat.ext; funext x i
  simp only [U,zadd,ZMat.mul,top_cat,bot_cat]
  cases i using Fin.addCases <;> simp only [cat,Fin.addCases_left,Fin.addCases_right] <;> omega

theorem invol (T : ZMat d e) : zneg (zneg T) = T := by
  apply ZMat.ext; funext x j; simp [zneg]

theorem U_inv (T : ZMat d e) : (U T).mul (U (zneg T)) = integral (Mat.id (d+e)) := by
  rw [← U_add,show zadd T (zneg T) = integral (zero d e) by
    apply ZMat.ext; funext x i; simp [zadd,zneg,integral,zero]; omega,U_zero]

def Balanced (P : Mat d d) (Q : Mat e e) (X Y : Mat d e) (T : ZMat d e) :=
  ∀ x j, Y x j = X x j + T (P x) j - Q (T x) j

theorem Balanced.fw (h : Balanced P Q X Y T) :
    ∀ x, U T (upper P X Q x) = upper P Y Q (U T x) := by
  intro x
  simp only [U,upper,top_cat,bot_cat]
  apply congrArg (cat _)
  funext j
  rw [Q.add,h]
  omega

theorem Balanced.left (h : Balanced P Q X Y T) (n : Nat) :
    Balanced P Q ((P.pow n).thenM X) ((P.pow n).thenM Y) ((integral (P.pow n)).mul T) := by
  intro x j
  change Y (P.pow n x) j = X (P.pow n x) j + T (P.pow n (P x)) j - Q (T (P.pow n x)) j
  rw [Mat.pow_turn]; exact h _ _

theorem Balanced.right (h : Balanced P Q X Y T) (n : Nat) :
    Balanced P Q (X.thenM (Q.pow n)) (Y.thenM (Q.pow n)) (T.mul (integral (Q.pow n))) := by
  intro x j
  have a : Y x = fun i => (X x i + T (P x) i) + - Q (T x) i := funext (h x)
  change Q.pow n (Y x) j = Q.pow n (X x) j + Q.pow n (T (P x)) j - Q (Q.pow n (T x)) j
  rw [a, (Q.pow n).add, (Q.pow n).add, (Q.pow n).neg,Mat.pow_turn]
  omega

theorem extract {A : Mat d d} {B : Mat e e} {C : Mat r r} {G : Mat f f}
    {X : Mat d e} {Y : Mat r f} {D : Mat d r} {E : Mat e f} {L : ZMat (d+e) (r+f)}
    (tr : Tri L) (fw : ∀ x, L (upper A X B x) = upper C Y G (L x))
    (a : src L = integral D) (b : dst L = integral E) :
    Balanced A G (X.thenM E) (D.thenM Y) (off L) ∧
      L = ((integral (upper (Mat.id d) (zero d f) E)).mul (U (off L))).mul
        (integral (upper D (zero d f) (Mat.id f))) := by
  constructor
  · intro x j
    have h := split_bot L (upper A X B (up d e x)) j
    rw [fw,b] at h
    have u : top (L (up d e x)) = D x := congrArg (fun M => M x) a
    have v : bot (L (up d e x)) = off L x := rfl
    simp only [upper,bot_cat,top_cat,bot_up,top_up,Mat.zero,Int.add_zero,integral,u,v] at h
    change Y (D x) j = E (X x) j + off L (A x) j - G (off L x) j
    change Y (D x) j + G (off L x) j = off L (A x) j + E (X x) j at h
    omega
  · apply ZMat.ext; funext x
    have w : L x = cat (top (L x)) (bot (L x)) := by
      funext i; cases i using Fin.addCases <;> simp [cat,top,bot]
    conv => lhs; rw [w,tr.upstream,a]
    simp only [ZMat.mul,integral,upper,top_cat,bot_cat,zero,Mat.id,U,Int.zero_add]
    apply congrArg (cat _)
    funext j; rw [split_bot,b]; rfl

end SFTDimension.Shear

namespace SFTDimension.Shear
open Bridge Signed FlagTriangle BridgeGrowth Bipartite
variable {d e : Nat} {P : Mat d d} {Q : Mat e e} {X Y : Mat d e}
  {T S : ZMat d e}

theorem one_token {X : Mat 1 1} (h : PositiveEntry X) (T : ZMat 1 1) :
    Moves (Mat.id 1) (Mat.id 1) X X T := by
  obtain ⟨i,j,h⟩ := h
  let C := matrix (fun _ _ : Fin 1 => mult X i j - 1)
  have he : plus C (Mat.id 1) = X := by
    apply AllSFT.by_mult
    intro a b
    have e : a = i := by omega
    have f : b = j := by omega
    have u : i = j := by omega
    rw [e,f,← Int.ofNat_inj, mult_cast, mult_cast]
    change C (unitVec i) j + unitVec i j = _
    rw [←mult_cast,←mult_cast,show mult C i j = _ from mult_matrix _ i j]
    simp only [unitVec, if_pos u]
    omega
  have one : Moves (Mat.id 1) (Mat.id 1) X X (integral (Mat.id 1)) := by
    have k := Moves.plus (P:=Mat.id 1) (Q:=Mat.id 1) C (Mat.id 1)
    simpa only [times_id,he] using k
  have many (n : Nat) : ∃ V, Moves (Mat.id 1) (Mat.id 1) X X V ∧ V.entry i j = (n:Int) := by
    induction n with
    | zero => exact ⟨_,Moves.refl _,rfl⟩
    | succ n ih =>
      obtain ⟨V,m,e⟩ := ih
      refine ⟨_,m.trans one,?_⟩
      change V.entry i j + unitVec i j = _
      rw [e]; simp [unitVec,show j=i by omega]
  have same (V W : ZMat 1 1) (eq : V.entry i j = W.entry i j) : V = W := by
    have a : V.entry = W.entry := by
      funext a b; rw [show a=i by omega,show b=j by omega,eq]
    exact V.expand.symm.trans ((congrArg ZMat.ofRows a).trans W.expand)
  obtain ⟨V,m,e⟩ := many (T.entry i j).natAbs
  by_cases a : 0 ≤ T.entry i j
  · rw [same T V (by omega)]; exact m
  rw [same T (zneg V) (by change _ = -V.entry i j; omega)]
  exact m.symm

end SFTDimension.Shear
