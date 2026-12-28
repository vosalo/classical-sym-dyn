import SFTDimension.SignedRootInverse

/-! Finite signed words act on delayed base expressions. The operation
on a stage vector advances both summands to a common stage; no
coordinate is silently truncated when a composite delay exceeds the
countdown height. -/
namespace SFTDimension.Signed.Countdown
open CutStrip

abbrev Staged (d : Nat) := Nat × Vec d
variable {d e f : Nat}
def same (A : ZMat d d) (x y : Staged d) : Prop :=
  StageEq A x.1 x.2 y.1 y.2
def stPlus (A : ZMat d d) (x y : Staged d) : Staged d :=
  (x.1+y.1,fun i=>A.iter y.1 x.2 i+A.iter x.1 y.2 i)
def stNeg (x : Staged d) : Staged d := (x.1,fun i=>-x.2 i)
def stDelay (a : Nat) (x : Staged d) : Staged d := (x.1+a,x.2)
def stZero (d : Nat) : Staged d := (0,fun _=>0)
def push {A : ZMat d d} {B : ZMat e e} {P : ZMat d e} {k : Nat}
    (_ : Walk A B P k) (x : Staged d) : Staged e := (x.1+k,P x.2)

theorem plus_congr {A : ZMat d d} {x y u v : Staged d}
    (h : same A x u) (g : same A y v) : same A (stPlus A x y) (stPlus A u v) := by
  obtain ⟨t,xt,ut,he⟩:=h.all_later
  obtain ⟨s,ys,vs,ge⟩:=g.all_later
  let n:=t+s+x.1+y.1+u.1+v.1
  have h1 : t≤n := by dsimp [n]; omega
  have h2 : s≤n := by dsimp [n]; omega
  have z1 : x.1+y.1≤n := by dsimp [n]; omega
  have z2 : u.1+v.1≤n := by dsimp [n]; omega
  refine ⟨n,z1,z2,?_⟩
  funext i
  change A.iter (n-(x.1+y.1)) (fun j=>A.iter y.1 x.2 j+A.iter x.1 y.2 j) i =
    A.iter (n-(u.1+v.1)) (fun j=>A.iter v.1 u.2 j+A.iter u.1 v.2 j) i
  rw [(A.iter _).add,(A.iter _).add,←Transport.iter_add,←Transport.iter_add,
    ←Transport.iter_add,←Transport.iter_add]
  rw [show y.1+(n-(x.1+y.1))=n-x.1 by omega,
      show x.1+(n-(x.1+y.1))=n-y.1 by omega,
      show v.1+(n-(u.1+v.1))=n-u.1 by omega,
      show u.1+(n-(u.1+v.1))=n-v.1 by omega,
      he n h1,ge n h2]

theorem push_plus {A : ZMat d d} {B : ZMat e e} {P : ZMat d e} {k : Nat}
    (p : Walk A B P k) (x y : Staged d) :
    same B (push p (stPlus A x y)) (stPlus B (push p x) (push p y)) := by
  let n:=x.1+y.1+k+k
  refine ⟨n,by dsimp[n,push,stPlus]; omega,by dsimp[n,push,stPlus];omega,?_⟩
  change B.iter (n-(x.1+y.1+k)) (P (fun i=>A.iter y.1 x.2 i+A.iter x.1 y.2 i)) =
    B.iter (n-((x.1+k)+(y.1+k))) (fun i=>B.iter (y.1+k) (P x.2) i+B.iter (x.1+k) (P y.2) i)
  rw [show n-(x.1+y.1+k)=k by dsimp[n]; omega,show n-((x.1+k)+(y.1+k))=0 by dsimp[n];omega]
  rw [show P (fun i=>A.iter y.1 x.2 i+A.iter x.1 y.2 i) = (fun i=>P (A.iter y.1 x.2) i+P (A.iter x.1 y.2) i) from funext (P.add _ _)]
  funext i
  rw [(B.iter k).add,walk_iter p,walk_iter p,←Transport.iter_add,←Transport.iter_add]
  rfl

theorem push_neg {A : ZMat d d} {B : ZMat e e} {P : ZMat d e} {k : Nat}
    (p : Walk A B P k) (x : Staged d) :
    same B (push p (stNeg x)) (stNeg (push p x)) := by
  change StageEq B (x.1+k) (P (fun i=>-x.2 i)) (x.1+k) (fun i=>-P x.2 i)
  rw [show P (fun i=>-x.2 i)=(fun i=>-P x.2 i) from funext (P.neg x.2)]
  exact StageEq.refl _ _ _

theorem push_zero {A : ZMat d d} {B : ZMat e e} {P : ZMat d e} {k : Nat}
    (p : Walk A B P k) : same B (push p (stZero d)) (stZero e) := by
  refine ⟨k,by simp [push,stZero],by simp [stZero],?_⟩
  simp [push,stZero,P.zero,(B.iter k).zero]

inductive Expr (d : Nat)
  | base : Fin d → Expr d
  | zero : Expr d
  | plus : Expr d → Expr d → Expr d
  | neg : Expr d → Expr d
  | delay : Nat → Expr d → Expr d

def Expr.subst (E : Expr d) (F : Fin d→Expr e) : Expr e :=
  match E with
  | .base i=>F i
  | .zero=>.zero
  | .plus x y=>.plus (x.subst F) (y.subst F)
  | .neg x=>.neg (x.subst F)
  | .delay a x=>.delay a (x.subst F)

def Expr.eval (A : ZMat e e) (g : Fin d→Vec e) : Expr d→Staged e
  | .base i=>(0,g i)
  | .zero=>stZero e
  | .plus x y=>stPlus A (x.eval A g) (y.eval A g)
  | .neg x=>stNeg (x.eval A g)
  | .delay a x=>stDelay a (x.eval A g)

/-- Once normalized base actions are prescribed, every finite
delayed expression is transported by substitution. -/
theorem Expr.transport {A : ZMat e e} {B : ZMat f f} {P : ZMat e f} {k : Nat}
    (p : Walk A B P k) (g : Fin d→Vec e) (h : Fin d→Vec f)
    (F : Fin d→Expr d) (base_eq : ∀ i,same B (push p (0,g i)) ((F i).eval B h))
    (X : Expr d) : same B (push p (X.eval A g)) ((X.subst F).eval B h) := by
  induction X with
  | base i=>exact base_eq i
  | zero=>exact push_zero p
  | plus x y hx hy=>exact (push_plus p _ _).trans (plus_congr hx hy)
  | neg x hx=>exact (push_neg p _).trans hx.neg
  | delay a x hx=>
    change StageEq B (((x.eval A g).1+a)+k) (P (x.eval A g).2)
      (((x.subst F).eval B h).1+a) ((x.subst F).eval B h).2
    rw [show (x.eval A g).1+a+k=(x.eval A g).1+k+a by omega]
    exact hx.delay a

/-- Composition accumulates the actual inverse delays and normalized
substitutions. This statement applies to each signed root step,
without needing a positive realization or assuming a conjugacy. -/
theorem compose_base {A : ZMat e e} {B : ZMat f f} {C : ZMat e e}
    {P : ZMat e f} {Q : ZMat f e} {k l : Nat}
    (p : Walk A B P k) (q : Walk B C Q l)
    (g : Fin d→Vec e) (h : Fin d→Vec f) (j : Fin d→Vec e)
    (F G : Fin d→Expr d)
    (hp : ∀ i,same B (push p (0,g i)) ((F i).eval B h))
    (hq : ∀ i,same C (push q (0,h i)) ((G i).eval C j)) :
    ∀ i,same C (push (p.comp q) (0,g i)) (((F i).subst G).eval C j) := by
  intro i
  have t := (hp i).walk q
  simpa only [same,push,Nat.zero_add] using t.trans (Expr.transport q h j G hq (F i))

#print axioms Expr.transport
#print axioms compose_base
end SFTDimension.Signed.Countdown
