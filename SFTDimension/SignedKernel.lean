import SFTDimension.SignedStable
import SFTDimension.SignedLift

/-! Quotient a system over an ambient lattice by the common kernel of
its coordinate map and time, lowering the nilpotence exponent. -/
namespace SFTDimension.Signed
open LatticePath
variable {a b d e f n : Nat} {T : ZMat d d}

theorem zeq {P Q : ZMat a b} (h : ∀ x, P x = Q x) : P = Q := ZMat.ext (funext h)

def fee (n : Nat) [NeZero n] (P : ZMat a b) (Q : ZMat b a) : Fin n :=
  ⟨cost P Q n,cost_bound _ _ (Nat.pos_of_ne_zero (NeZero.ne _))⟩

theorem tri (n : Nat) [NeZero n] (U : ZMat a b) (V : ZMat b e) (W : ZMat e a) :
    fee n (U.mul V) W = fee n U (V.mul W) + fee n V (W.mul U) :=
  Fin.ext (triangle U V W (Nat.pos_of_ne_zero (NeZero.ne n)))

theorem factor (P : ZMat a b) (Q : ZMat a e) :
    ∃ (m : Nat) (U : ZMat a m) (V : ZMat m b) (W : ZMat m e),
    U.mul V = P ∧ U.mul W = Q ∧ Function.Surjective U.act ∧
    ∀ x y, V x = V y → W x = W y → x = y := by
  let H := fun x y => ∃ z, P z = x ∧ Q z = y
  have add : ∀ {x y u v}, H x y → H u v →
      H (fun i => x i + u i) (fun i => y i + v i) := by
    rintro _ _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,rfl⟩
    exact ⟨_,funext (P.add x y),funext (Q.add x y)⟩
  have neg : ∀ {x y}, H x y → H (fun i => -x i) (fun i => -y i) := by
    rintro _ _ ⟨x,rfl,rfl⟩; exact ⟨_,funext (P.neg x),funext (Q.neg x)⟩
  obtain ⟨m,V,W,inj,sp⟩ := pair_basis H ⟨_,P.zero,Q.zero⟩ add neg
  have aux (x) := (sp _ _).mp (show H (P x) (Q x) from ⟨x,rfl,rfl⟩)
  let u := fun x => Classical.choose (aux x)
  have he (x) : V (u x) = P x ∧ W (u x) = Q x := Classical.choose_spec (aux x)
  have ha (x y) : u (fun i => x i + y i) = fun i => u x i + u y i := by
    apply inj
    · rw [(he _).1,funext (V.add _ _),(he x).1,(he y).1,funext (P.add _ _)]
    · rw [(he _).2,funext (W.add _ _),(he x).2,(he y).2,funext (Q.add _ _)]
  let U : ZMat a m := ⟨u,fun x y i => congrFun (ha x y) i⟩
  refine ⟨m,U,V,W,zeq (fun x => (he x).1),zeq (fun x => (he x).2),?_,inj⟩
  intro z
  obtain ⟨x,hx,hy⟩ := (sp _ _).mpr ⟨z,rfl,rfl⟩
  exact ⟨x,inj _ _ ((he x).1.trans hx) ((he x).2.trans hy)⟩

theorem descend (U : ZMat a b) (P : ZMat a e) (sur : Function.Surjective U.act)
    (ker : ∀ x y, U x = U y → P x = P y) : ∃ V : ZMat b e, U.mul V = P := by
  let f := fun y => Classical.choose (sur y)
  have h (y) : U (f y) = y := Classical.choose_spec (sur y)
  have add (x y) : P (f (fun i => x i + y i)) = fun i => P (f x) i + P (f y) i := by
    rw [← funext (P.add _ _)]
    apply ker
    rw [h,funext (U.add _ _),h,h]
  exact ⟨⟨fun y => P (f y),fun x y i => congrFun (add x y) i⟩,zeq (fun x => ker _ _ (h _))⟩

structure Frame (T : ZMat d d) where
  r : Nat
  A : ZMat r r
  q : ZMat r d
  time : ∀ x, q (A x) = T (q x)

namespace Frame
variable (X Y : Frame T)

def lattice := Stable.image X.q (T:=T) (fun x => ⟨_,X.time x⟩)
def Kills (k : Nat) := ∀ x y, X.q x = X.q y → X.A.iter k x = X.A.iter k y

structure Cut where
  m : Nat
  U : ZMat X.r m
  V : ZMat m X.r
  W : ZMat m d
  uv : ∀ x, V (U x) = X.A x
  uw : ∀ x, W (U x) = X.q x
  sur : Function.Surjective U.act
  inj : ∀ x y, V x = V y → W x = W y → x = y

noncomputable def cut : X.Cut := Classical.choice (by
  obtain ⟨m,U,V,W,h,g,s,i⟩ := factor X.A X.q
  exact ⟨⟨m,U,V,W,fun x => congrArg (fun M => M.act x) h,
    fun x => congrArg (fun M => M.act x) g,s,i⟩⟩)

def next (c : X.Cut) : Frame T where
  r := c.m
  A := c.V.mul c.U
  q := c.W
  time y := by
    obtain ⟨x,rfl⟩ := c.sur y
    change c.W (c.U (c.V (c.U x))) = _
    rw [c.uv,c.uw,c.uw,X.time]

theorem same_lattice (c : X.Cut) : (X.next c).lattice = X.lattice := by
  apply Stable.equal
  · rintro _ ⟨x,rfl⟩
    obtain ⟨u,rfl⟩ := c.sur x
    exact ⟨u,(c.uw _).symm⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,c.uw x⟩

theorem kills_next (c : X.Cut) {k : Nat} (h : X.Kills (k+1)) :
    (X.next c).Kills k := by
  intro x y he
  obtain ⟨u,rfl⟩ := c.sur x
  obtain ⟨v,rfl⟩ := c.sur y
  change c.W (c.U u) = c.W (c.U v) at he
  rw [c.uw,c.uw] at he
  have turn (i x) : (X.next c).A.iter i (c.U x) = c.U (X.A.iter i x) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change c.U (c.V ((X.next c).A.iter i (c.U x))) = _
      rw [ih,c.uv]; rfl
  rw [turn,turn]
  apply c.inj
  · rw [c.uv,c.uv]
    exact h u v he
  · rw [c.uw,c.uw]
    have eq (i) : X.q (X.A.iter i u) = X.q (X.A.iter i v) := by
      induction i with
      | zero => exact he
      | succ i hi =>
        change X.q (X.A (X.A.iter i u)) = X.q (X.A (X.A.iter i v))
        rw [X.time,X.time,hi]
    exact eq _

end Frame
end SFTDimension.Signed
