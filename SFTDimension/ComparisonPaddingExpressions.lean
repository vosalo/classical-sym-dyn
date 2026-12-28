import SFTDimension.ComparisonPaddingAlgebra

/-! The exact staged expression of a padded word on the original
coordinates is the old expression with embedded variables. On every
appended coordinate it is precisely the identity expression. -/
namespace SFTDimension.Signed.Countdown.ComparisonPadding
open LayerSymbol.Poly RelativeRankDescent RelationTail
variable {d a b : Nat}

def mapExpr (f : Fin d→Fin a) : Expr d→Expr a
  | .base i=>.base (f i)
  | .zero=>.zero
  | .plus x y=>.plus (mapExpr f x) (mapExpr f y)
  | .neg x=>.neg (mapExpr f x)
  | .delay k x=>.delay k (mapExpr f x)

theorem mapExpr_subst (f : Fin d→Fin a) (x : Expr d) (g : Fin d→Expr d) (G : Fin a→Expr a)
    (eq : ∀ i,G (f i)=mapExpr f (g i)) : (mapExpr f x).subst G=mapExpr f (x.subst g) := by
  induction x <;> simp_all [mapExpr,Expr.subst]

theorem wordExpr_map_left (w : W (Fin d)) (i : Fin d) :
    wordExpr (mapWord (left (a:=a)) w) (left i)=mapExpr left (wordExpr w i) := by
  induction w generalizing i with
  | one=>rfl
  | e j k p s=>
    change (if left (a:=a) j=left k then identExpr else rootExpr s p (left j) (left k)) (left i)=_
    by_cases q:j=k
    · simp [q,wordExpr,identExpr,mapExpr]
    · simp only [left_inj,q,if_false,wordExpr,rootExpr]
      split <;> cases s <;> rfl
  | mul u v hu hv=>
    change (wordExpr (mapWord left v) (left i)).subst (wordExpr (mapWord left u))=mapExpr left ((wordExpr v i).subst (wordExpr u))
    rw [hv]
    exact mapExpr_subst left _ _ _ hu

theorem wordExpr_map_right (w : W (Fin d)) (i : Fin a) : wordExpr (mapWord (left (a:=a)) w) (right i)=.base (right i) := by
  induction w with
  | one=>rfl
  | e j k p s=>
    unfold mapWord wordExpr
    split <;> simp [rootExpr,identExpr]
  | mul u v hu hv=>
    change (wordExpr (mapWord left v) (right i)).subst (wordExpr (mapWord left u))= _
    rw [hv,Expr.subst,hu]

theorem wordExpr_pad_left (w : W (Fin d)) (i : Fin d) :
    wordExpr (padW w a) (left i)=mapExpr left (wordExpr w i) := by rw [padW_map,wordExpr_map_left]

theorem wordExpr_pad_right (w : W (Fin d)) (i : Fin a) :
    wordExpr (padW w a) (right i)=.base (right i) := by rw [padW_map,wordExpr_map_right]

open StationarySum

def embedVec (x : Vec d) : Vec (d+a) := join x (fun _=>0)

def embedStage (x : Staged d) : Staged (d+a) := (x.1,embedVec x.2)

theorem sumZ_embed (A : ZMat d d) (C : ZMat a a) (x : Vec d) :
    sumZ A C (embedVec x)=embedVec (A x) := by
  unfold sumZ embedVec
  simp [ZMat.zero]

theorem sumZ_iter_embed (A : ZMat d d) (C : ZMat a a) (k : Nat) (x : Vec d) :
    (sumZ A C).iter k (embedVec x)=embedVec (A.iter k x) := by
  induction k with
  | zero=>rfl
  | succ k ih=>change sumZ A C ((sumZ A C).iter k (embedVec x))=_; rw [ih,sumZ_embed]; rfl

theorem sumZ_same_embed (A : ZMat d d) (C : ZMat a a) {x y : Staged d} (h : same A x y) :
    same (sumZ A C) (embedStage x) (embedStage y) := by
  obtain ⟨t,hx,hy,e⟩:=h
  exact ⟨t,hx,hy,by change (sumZ A C).iter (t-x.1) (embedVec x.2)=(sumZ A C).iter (t-y.1) (embedVec y.2); rw [sumZ_iter_embed,sumZ_iter_embed,e]⟩

theorem embed_add (x y : Vec d) : embedVec (a:=a) (fun i=>x i+y i)=fun i=>embedVec x i+embedVec y i := by
  funext i; cases i using Fin.addCases <;> simp [embedVec]

theorem embed_neg (x : Vec d) : embedVec (a:=a) (fun i=>-x i)=fun i=>-embedVec x i := by
  funext i; cases i using Fin.addCases <;> simp [embedVec]

theorem embed_zero : embedVec (a:=a) (fun _ : Fin d=>0)=fun _=>0 := by
  funext i; cases i using Fin.addCases <;> simp [embedVec]

theorem eval_embed {s t : Nat} (f : Fin s→Fin t) (A : ZMat d d) (C : ZMat a a)
    (g : Fin s→Vec d) (G : Fin t→Vec (d+a))
    (eq : ∀ i,G (f i)=embedVec (g i)) (x : Expr s) :
    (mapExpr f x).eval (sumZ A C) G=embedStage (x.eval A g) := by
  induction x with
  | base i=>simp [Expr.eval,mapExpr,embedStage,eq]
  | zero=>simp [Expr.eval,mapExpr,embedStage,stZero,embed_zero]
  | plus x y hx hy=>
    simp only [mapExpr,Expr.eval,hx,hy,embedStage,stPlus,sumZ_iter_embed,embed_add]
  | neg x hx=>simp only [mapExpr,Expr.eval,hx,embedStage,stNeg,embed_neg]
  | delay k x hx=>simp only [mapExpr,Expr.eval,hx,embedStage,stDelay]

#print axioms wordExpr_pad_left
#print axioms wordExpr_pad_right
#print axioms eval_embed
end SFTDimension.Signed.Countdown.ComparisonPadding
