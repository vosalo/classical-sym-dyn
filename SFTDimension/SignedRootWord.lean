import SFTDimension.SignedRootExpressions

/-! Actual signed countdown root steps, with finite expression
substitution and vanishing protected costs through composition. -/
namespace SFTDimension.Signed.Countdown
open LeftRoot LeftClock CutStrip
variable {d H a : Nat}

def baseVec (pos : 0<H) (i : Fin d) : Vec (d*H) := unitVec (base pos i)
def rootExpr (negated : Bool) (a : Nat) (i j k : Fin d) : Expr d :=
  if k=j then .plus (.base k)
    (if negated then .neg (.delay a (.base i)) else .delay a (.base i))
  else .base k

def identExpr (i : Fin d) : Expr d := .base i

theorem tick_expr (pos : 0<H) (fit : a<H) (M : Table d) (i : Fin d) :
    same (clock pos M) (0,unitVec (coord i (⟨a,fit⟩ : Fin H)))
      ((Expr.delay a (.base i)).eval (clock pos M) (baseVec pos)) := by
  refine ⟨a,Nat.zero_le _,by simp [Expr.eval,stDelay],?_⟩
  simpa [Expr.eval,stDelay,baseVec] using coordinate_countdown pos M i ⟨a,fit⟩

theorem root_expr (pos : 0<H) (fit : a<H) (M : Table d) (i j k : Fin d)
    (negated : Bool) :
    same (clock pos M)
      (0,fun u=>baseVec pos k u+
        if k=j then (if negated then -unitVec (coord i (⟨a,fit⟩ : Fin H)) u
           else unitVec (coord i (⟨a,fit⟩ : Fin H)) u) else 0)
      ((rootExpr negated a i j k).eval (clock pos M) (baseVec pos)) := by
  by_cases q:k=j
  · subst k
    have hb : same (clock pos M) (0,baseVec pos j) (0,baseVec pos j) := StageEq.refl (clock pos M) 0 (baseVec pos j)
    have ht := tick_expr pos fit M i
    cases negated
    · simpa [rootExpr,Expr.eval,stPlus,stDelay] using plus_congr hb ht
    · have hn : same (clock pos M) (stNeg (0,unitVec (coord i (⟨a,fit⟩ : Fin H))))
          (stNeg ((Expr.delay a (.base i)).eval (clock pos M) (baseVec pos))) := ht.neg
      simpa [rootExpr,Expr.eval,stPlus,stDelay,stNeg] using plus_congr hb hn
  · simp [rootExpr,q,Expr.eval]
    exact StageEq.refl _ _ _

structure Realizes (pos : 0<H) (M N : Table d) (b : Nat) (F : Fin d→Expr d) where
  product : ZMat (d*H) (d*H)
  lag : Nat
  walk : Walk (clock pos M) (clock pos N) product lag
  action : ∀ i,same (clock pos N) (push walk (0,baseVec pos i)) ((F i).eval (clock pos N) (baseVec pos))
  cost_zero : ∀ n : Nat,0<n → n<b → walk.value n=0

theorem realize_left (pos : 0<H) (fit : a<H) (ha : 0<a) {M : Table d}
    {i j : Fin d} (ne : i≠j) (b : bound M j (H-a)) :
    Nonempty (Realizes pos M (LeftRoot.update M i j a) a (rootExpr false a i j)) := by
  obtain ⟨P,w,hp,hc⟩:=left_root_full pos ha fit ne b
  refine ⟨⟨P,a,w,?_,hc⟩⟩
  intro k
  have eq:=hp (baseVec pos k) (base_retained pos j k (H-a) (by omega))
  simp only [same,push,Nat.zero_add]
  rw [eq]
  have h := StageEq.advance (A:=clock pos (LeftRoot.update M i j a)) 0 a
    (shear (move pos a i j) (baseVec pos k))
  simp only [Nat.zero_add] at h
  apply h.trans
  rw [baseVec,left_base_unit pos a fit]
  exact root_expr pos fit _ i j k false

theorem realize_left_inverse (pos : 0<H) (fit : a<H) (ha : 0<a) {M : Table d}
    {i j : Fin d} (ne : i≠j) (b : bound M j (H-a)) :
    Nonempty (Realizes pos (LeftRoot.update M i j a) M a (rootExpr true a i j)) := by
  obtain ⟨Q,l,v,act,vc⟩:=left_root_inverse pos ha fit ne b
  refine ⟨⟨Q,l,v,?_,vc⟩⟩
  intro k
  have z:=act k
  simp only [same,push,Nat.zero_add,baseVec]
  apply z.trans
  have t := root_expr pos fit M i j k true
  have eq : (fun u=>baseVec pos k u - if k=j then unitVec (coord i (⟨a,fit⟩ : Fin H)) u else 0)=
    (fun u=>baseVec pos k u + if k=j then -unitVec (coord i (⟨a,fit⟩ : Fin H)) u else 0) := by
    funext u; by_cases q:k=j <;> simp [q] <;> omega
  simp only [if_true] at t
  rw [←eq] at t
  exact t

theorem realize_right (pos : 0<H) (fit : a≤H) (ha : 0<a) {M : Table d}
    {i j : Fin d} (ne : i≠j) (b : WindowBound M H a) :
    Nonempty (Realizes pos M (RightRoot.update M i j a) a identExpr) := by
  obtain ⟨P,w,hp,hc⟩:=Pad.right_root_unpadded pos fit ha b ne
  refine ⟨⟨P,a+1,w,?_,hc⟩⟩
  intro k
  exact ⟨a+(a+1),by simp [push],by simp [identExpr,Expr.eval],by
    simpa [push,identExpr,Expr.eval,show a+(a+1)-(a+1)=a by omega] using hp (baseVec pos k)⟩

theorem realize_right_inverse (pos : 0<H) (fit : a≤H) (ha : 0<a) {M : Table d}
    {i j : Fin d} (ne : i≠j) (b : WindowBound M H a) :
    Nonempty (Realizes pos (RightRoot.update M i j a) M a identExpr) := by
  obtain ⟨Q,l,v,act,vc⟩:=right_root_inverse pos fit ha b ne
  exact ⟨⟨Q,l,v,fun k=>by simpa [same,push,identExpr,Expr.eval] using act (baseVec pos k),vc⟩⟩

def Realizes.then {pos : 0<H} {M N O : Table d} {b c : Nat} {F G : Fin d→Expr d}
    (p : Realizes pos M N b F) (q : Realizes pos N O c G) :
    Realizes pos M O (min b c) (fun i=>(F i).subst G) where
  product := p.product.mul q.product
  lag := p.lag+q.lag
  walk := p.walk.comp q.walk
  action := compose_base p.walk q.walk (baseVec pos) (baseVec pos) (baseVec pos) F G p.action q.action
  cost_zero n hn ht := by
    change (p.walk.value n+q.walk.value n)%n=0
    rw [p.cost_zero n hn (by omega),q.cost_zero n hn (by omega)]
    simp

#print axioms realize_left
#print axioms realize_left_inverse
#print axioms realize_right
#print axioms realize_right_inverse
#print axioms Realizes.then
end SFTDimension.Signed.Countdown
