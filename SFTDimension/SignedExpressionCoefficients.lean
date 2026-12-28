import SFTDimension.SignedRootWord
import SFTDimension.SeriesInverse
import SFTDimension.LayerWords

/-! Free polynomial coefficients of staged delayed expressions. The
readout at a common future stage depends only on the full integral
coefficient array, with no bound on composite delays relative to the
countdown height. -/
namespace SFTDimension.Signed.Countdown
open IntegralRounding (sum sum_zero sum_add sum_pick)
open Lean.Grind Semiring Std
open LayerSymbol.Poly
variable {d e : Nat}

def coefficientBase (i : Fin d) : V (Fin d) :=
  fun j n=>if j=i ∧ n=0 then 1 else 0
def coefficientDelay (a : Nat) (c : V (Fin d)) : V (Fin d) :=
  fun j n=>if a≤n then c j (n-a) else 0

def Expr.coeff : Expr d → V (Fin d)
  | .base i=>coefficientBase i
  | .zero=>fun _ _=>0
  | .plus x y=>fun i n=>x.coeff i n+y.coeff i n
  | .neg x=>fun i n=>-x.coeff i n
  | .delay a x=>coefficientDelay a x.coeff

def coefficientLayer (g : Fin d→Vec e) (c : V (Fin d)) (n : Nat) : Vec e :=
  fun j=>sum d (fun i=>c i n*g i j)

/-- Polynomial evaluation at a common stage: each coefficient of
degree p contributes A^(T-p) applied to its base vector. -/
def coefficientEval (A : ZMat e e) (g : Fin d→Vec e) (c : V (Fin d)) : Nat→Vec e
  | 0=>coefficientLayer g c 0
  | T+1=>fun j=>A (coefficientEval A g c T) j+coefficientLayer g c (T+1) j

theorem layer_zero (g : Fin d→Vec e) {c : V (Fin d)} {n : Nat}
    (h : ∀ i,c i n=0) : coefficientLayer g c n=fun _=>0 := by
  funext j
  unfold coefficientLayer
  exact sum_zero _ (by intro i; rw [h,Int.zero_mul])

theorem layer_add (g : Fin d→Vec e) (c f : V (Fin d)) (n : Nat) :
    coefficientLayer g (fun i p=>c i p+f i p) n =
      fun j=>coefficientLayer g c n j+coefficientLayer g f n j := by
  funext j
  unfold coefficientLayer
  simp only [Int.add_mul,sum_add]

theorem layer_neg (g : Fin d→Vec e) (c : V (Fin d)) (n : Nat) :
    coefficientLayer g (fun i p=>-c i p) n = fun j=>-coefficientLayer g c n j := by
  have t := layer_add g c (fun i p=>-c i p) n
  have z : (fun i p=>c i p + -c i p)=(fun _ _=>0) := by funext i p;omega
  rw [z,layer_zero g (c:=fun _ _=>0) (n:=n) (fun _=>rfl)] at t
  funext j
  have t' := congrFun t j
  omega

theorem coefficientEval_zero (A : ZMat e e) (g : Fin d→Vec e) (c : V (Fin d))
    (T : Nat) (h : ∀ i n,n≤T→c i n=0) :
    coefficientEval A g c T=fun _=>0 := by
  induction T with
  | zero=>exact layer_zero g (fun i=>h i 0 (by omega))
  | succ T ih=>
    rw [coefficientEval,ih (fun i n hn=>h i n (by omega)),
      A.zero,layer_zero g (fun i=>h i (T+1) (by omega))]
    rfl

theorem coefficientEval_add (A : ZMat e e) (g : Fin d→Vec e) (c f : V (Fin d))
    (T : Nat) : coefficientEval A g (fun i p=>c i p+f i p) T =
      fun j=>coefficientEval A g c T j+coefficientEval A g f T j := by
  induction T with
  | zero=>exact layer_add g c f 0
  | succ T ih=>
    funext j
    simp only [coefficientEval,ih,A.add,layer_add]
    omega

theorem coefficientEval_neg (A : ZMat e e) (g : Fin d→Vec e) (c : V (Fin d))
    (T : Nat) : coefficientEval A g (fun i p=>-c i p) T =
      fun j=>-coefficientEval A g c T j := by
  induction T with
  | zero=>exact layer_neg g c 0
  | succ T ih=>
    funext j
    simp only [coefficientEval,ih,A.neg,layer_neg]
    omega

theorem layer_base (g : Fin d→Vec e) (i : Fin d) :
    coefficientLayer g (coefficientBase i) 0=g i := by
  funext j
  unfold coefficientLayer
  rw [←sum_pick i (g i j)]
  apply congrArg (sum d)
  funext k
  by_cases q:k=i <;> simp [coefficientBase,q]

theorem eval_base (A : ZMat e e) (g : Fin d→Vec e) (i : Fin d) (T : Nat) :
    coefficientEval A g (coefficientBase i) T=A.iter T (g i) := by
  induction T with
  | zero=>exact layer_base g i
  | succ T ih=>
    rw [coefficientEval,ih,layer_zero g (fun j=>by simp [coefficientBase])]
    funext j; simp only [Int.add_zero]; rfl

theorem layer_delay (g : Fin d→Vec e) (c : V (Fin d)) (a n : Nat) :
    coefficientLayer g (coefficientDelay a c) (a+n)=coefficientLayer g c n := by
  funext j
  unfold coefficientLayer
  apply congrArg (sum d)
  funext i
  simp [coefficientDelay]

theorem eval_delay (A : ZMat e e) (g : Fin d→Vec e) (c : V (Fin d)) (a T : Nat) :
    coefficientEval A g (coefficientDelay a c) (a+T)=coefficientEval A g c T := by
  induction T with
  | zero=>
    cases a with
    | zero=>rfl
    | succ a=>
      simp only [coefficientEval]
      have hz := coefficientEval_zero A g (coefficientDelay (a+1) c) a (fun i n hn=>if_neg (by omega))
      rw [hz,A.zero,show a+1=a+1+0 by omega,layer_delay]
      simp
  | succ T ih=>
    rw [Nat.add_succ,coefficientEval,ih,show a+T+1=a+(T+1) by omega,layer_delay]
    rfl

theorem Expr.eval_coeff (A : ZMat e e) (g : Fin d→Vec e) (X : Expr d) :
    ∀ T,(X.eval A g).1≤T→
      coefficientEval A g X.coeff T=A.iter (T-(X.eval A g).1) (X.eval A g).2 := by
  induction X with
  | base i=>intro T _; simpa [Expr.coeff,Expr.eval] using eval_base A g i T
  | zero=>intro T _; rw [Expr.coeff,coefficientEval_zero A g _ _ (by intros;rfl)]; simp [Expr.eval,stZero]
  | plus x y hx hy=>
    intro T ht
    let l := (x.eval A g).1
    let m := (y.eval A g).1
    have le : l+m≤T := ht
    rw [Expr.coeff,coefficientEval_add,hx T (by omega),hy T (by omega)]
    funext j
    change A.iter (T-l) (x.eval A g).2 j+A.iter (T-m) (y.eval A g).2 j =
      A.iter (T-(l+m)) (fun k=>A.iter m (x.eval A g).2 k+A.iter l (y.eval A g).2 k) j
    rw [(A.iter _).add,←Transport.iter_add,←Transport.iter_add,
      show m+(T-(l+m))=T-l by omega,show l+(T-(l+m))=T-m by omega]
  | neg x hx=>
    intro T ht
    rw [Expr.coeff,coefficientEval_neg,hx T ht]
    funext j
    exact ((A.iter _).neg (x.eval A g).2 j).symm
  | delay a x hx=>
    intro T ht
    have le : (x.eval A g).1+a≤T := ht
    rw [Expr.coeff,show T=a+(T-a) by omega,eval_delay,hx (T-a) (by omega)]
    change A.iter (T-a-(x.eval A g).1) (x.eval A g).2=
      A.iter (a+(T-a)-((x.eval A g).1+a)) (x.eval A g).2
    rw [show a+(T-a)-((x.eval A g).1+a)=T-a-(x.eval A g).1 by omega]

/-- Equality of literal full polynomial coefficients suffices for
normalized stage equality, including expressions of different
depths, delays and parenthesizations. -/
theorem Expr.same_of_coeff (A : ZMat e e) (g : Fin d→Vec e) {X Y : Expr d}
    (eq : X.coeff=Y.coeff) : same A (X.eval A g) (Y.eval A g) := by
  let T:=(X.eval A g).1+(Y.eval A g).1
  refine ⟨T,by dsimp[T];omega,by dsimp[T];omega,?_⟩
  rw [←X.eval_coeff A g T (by dsimp[T];omega),eq,Y.eval_coeff A g T (by dsimp[T];omega)]

#print axioms Expr.same_of_coeff
end SFTDimension.Signed.Countdown
