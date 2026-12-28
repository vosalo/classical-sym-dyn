import SFTDimension.SteinbergLabels

/-! Equivalence of the monomial presentation with the ordinary
polynomial-label Steinberg presentation. The latter uses signed
monomial lists as representatives of arbitrary polynomial labels;
equality of such labels is coefficient-by-coefficient equality. -/
namespace SFTDimension.SteinbergPolynomialPresentation
open LayerSymbol LayerSymbol.Poly Laws Kernel StableSteinberg SteinbergLabels

variable {J : Type} [DecidableEq J] {cut : Option Nat} {b : Bool}

/-- A root label may represent an arbitrary integer polynomial. -/
inductive LWord (J : Type) where
  | one
  | e (i j : J) (l : List Atom)
  | mul (x y : LWord J)

instance : One (LWord J) := ⟨.one⟩
instance : Mul (LWord J) := ⟨.mul⟩

def expandList (i j : J) : List Atom → W J
  | [] => 1
  | a::l => .e i j a.1 a.2 * expandList i j l

def expand : LWord J → W J
  | .one => 1
  | .e i j l => expandList i j l
  | .mul x y => expand x * expand y

def compress : W J → LWord J
  | .one => 1
  | .e i j p s => .e i j [(p,s)]
  | .mul x y => compress x * compress y

def SameCoeff : Option Nat → List Atom → List Atom → Prop
  | none,l,r => ∀ p, coeff l p=coeff r p
  | some n,l,r => ∀ p, p≤n → coeff l p=coeff r p

/-- Classical Steinberg presentation with polynomial root labels.
An exact constant word represents part of the central constant kernel
and is killed only when the flag b is true. -/
inductive PR (cut : Option Nat) (b : Bool) : LWord J → LWord J → Prop where
  | r (x) : PR cut b x x
  | assoc (x y z : LWord J) : PR cut b ((x*y)*z) (x*(y*z))
  | one_mul (x : LWord J) : PR cut b (1*x) x
  | mul_one (x : LWord J) : PR cut b (x*1) x
  | zero (i j : J) : PR cut b (.e i j []) 1
  | diag (i : J) (l : List Atom) : PR cut b (.e i i l) 1
  | label (i j : J) {l r : List Atom} : SameCoeff cut l r → PR cut b (.e i j l) (.e i j r)
  | add (i j : J) (l r : List Atom) : PR cut b (.e i j l * .e i j r) (.e i j (l++r))
  | commute (i j k l : J) (a t : List Atom) (ij : i≠j) (kl : k≠l) (il : i≠l) (jk : j≠k) :
      PR cut b (.e i j a * .e k l t) (.e k l t * .e i j a)
  | chain (i j k : J) (a t : List Atom) (ij : i≠j) (jk : j≠k) (ik : i≠k) :
      PR cut b (.e i j a * .e j k t) (.e i k (listMul a t) * (.e j k t * .e i j a))
  | const {x : LWord J} : b=true → Const (expand x) →
      (∀ v, (expand x).act v=v) → PR cut b x 1
  | sym {x y : LWord J} : PR cut b x y → PR cut b y x
  | trans {x y z : LWord J} : PR cut b x y → PR cut b y z → PR cut b x z
  | mul {x y u v : LWord J} : PR cut b x y → PR cut b u v → PR cut b (x*u) (y*v)

theorem gs_expandList (i j : J) (l : List Atom) :
    gs cut b (expandList i j l)=rootList i j l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change root i j a * gs cut b (expandList i j l)=root i j a * rootList i j l
    rw [ih]

theorem expand_rel {x y : LWord J} (h : PR cut b x y) : SR cut b (expand x) (expand y) := by
  induction h with
  | r => exact .r _
  | assoc => exact .assoc _ _ _
  | one_mul => exact .one_mul _
  | mul_one => exact .mul_one _
  | zero => exact .r _
  | diag i l =>
    apply gs_eq.mp
    change gs cut b (expandList i i l)=1
    rw [gs_expandList,rootList_diag]
  | label i j h =>
    rename_i l r
    apply gs_eq.mp
    change gs cut b (expandList i j l)=gs cut b (expandList i j r)
    rw [gs_expandList,gs_expandList]
    cases cut
    · exact rootList_coeff l r h
    · exact rootList_coeff_cut l r h
  | add i j l r =>
    apply gs_eq.mp
    change gs cut b (expandList i j l) * gs cut b (expandList i j r) = gs cut b (expandList i j (l++r))
    rw [gs_expandList,gs_expandList,gs_expandList,rootList_cat]
  | commute i j k l a t ij kl il jk =>
    apply gs_eq.mp
    change gs cut b (expandList i j a)*gs cut b (expandList k l t)=gs cut b (expandList k l t)*gs cut b (expandList i j a)
    simp only [gs_expandList]
    exact rootList_comm ij kl il jk a t
  | chain i j k a t ij jk ik =>
    apply gs_eq.mp
    change gs cut b (expandList i j a)*gs cut b (expandList j k t)=
      gs cut b (expandList i k (listMul a t))*(gs cut b (expandList j k t)*gs cut b (expandList i j a))
    simp only [gs_expandList]
    exact rootList_chain ij jk ik a t
  | const flag C H => exact .const flag C H
  | sym _ ih => exact .sym ih
  | trans _ _ ih ih' => exact .trans ih ih'
  | mul _ _ ih ih' => exact .mul ih ih'

/-- Expansion of compressed monomial words differs only by trailing
units, so not just its matrix action but the original Steinberg word
class is preserved. -/
theorem expand_compress (x : W J) : SR cut b (expand (compress x)) x := by
  induction x with
  | one => exact .r _
  | e => exact .mul_one _
  | mul _ _ hx hy => exact .mul hx hy

theorem expand_compress_exact (x : W J) : ∀ v, (expand (compress x)).act v=x.act v := by
  induction x with
  | one => exact fun _=>rfl
  | e => exact fun _=>rfl
  | mul x y hx hy =>
    intro v
    change (expand (compress x)).act ((expand (compress y)).act v)=x.act (y.act v)
    rw [hx,hy]

omit [DecidableEq J] in
theorem expand_compress_const {x : W J} (h : Const x) : Const (expand (compress x)) := by
  induction x with
  | one => exact h
  | e => exact ⟨h,True.intro⟩
  | mul x y hx hy => exact ⟨hx h.1,hy h.2⟩

private theorem coeff_cancel (p : Nat) (s : Bool) : ∀ q,
    coeff [(p,s),(p,!s)] q=coeff [] q := by
  intro q
  rw [coeff_cons,coeff_cons]
  cases s <;> by_cases e : p=q <;> simp [e] <;> omega

private theorem coeff_single_high {n p : Nat} (s : Bool) (h : n<p) :
    SameCoeff (some n) [(p,s)] [] := by
  intro q hq
  rw [coeff_cons,if_neg (show p≠q by omega)]
  simp

theorem compress_rel {x y : W J} (h : SR cut b x y) : PR cut b (compress x) (compress y) := by
  induction h with
  | r => exact .r _
  | assoc => exact .assoc _ _ _
  | one_mul => exact .one_mul _
  | mul_one => exact .mul_one _
  | diag => exact .diag _ _
  | inverse i j p s =>
    refine (PR.add i j [(p,s)] [(p,!s)]).trans ((PR.label i j ?_).trans (.zero i j))
    cases cut
    · exact coeff_cancel p s
    · exact fun q _=>coeff_cancel p s q
  | commute => exact .commute _ _ _ _ _ _ (by assumption) (by assumption) (by assumption) (by assumption)
  | chain i j k p q s t ij jk ik =>
    exact .chain i j k [(p,s)] [(q,t)] ij jk ik
  | high i j p s n e hp =>
    subst cut
    exact (PR.label i j (coeff_single_high s hp)).trans (.zero i j)
  | const flag C H => exact .const flag (expand_compress_const C) (fun v=>(expand_compress_exact _ v).trans (H v))
  | sym _ ih => exact .sym ih
  | trans _ _ ih ih' => exact .trans ih ih'
  | mul _ _ ih ih' => exact .mul ih ih'

theorem compress_expandList (i j : J) (l : List Atom) : PR cut b (compress (expandList i j l)) (.e i j l) := by
  induction l with
  | nil => exact (PR.zero i j).sym
  | cons a l ih =>
    exact (PR.mul (.r _) ih).trans (.add i j [a] l)

theorem compress_expand (x : LWord J) : PR cut b (compress (expand x)) x := by
  induction x with
  | one => exact .r _
  | e i j l => exact compress_expandList i j l
  | mul _ _ hx hy => exact .mul hx hy

/-- Exact equality equivalence of the two presentations. This does
not require the homotopy theorem or order calculation. -/
theorem presentation_iff {x y : LWord J} : PR cut b x y ↔ SR cut b (expand x) (expand y) :=
  ⟨expand_rel,fun h=>(compress_expand x).sym.trans ((compress_rel h).trans (compress_expand y))⟩

theorem monomial_iff {x y : W J} : SR cut b x y ↔ PR cut b (compress x) (compress y) :=
  ⟨compress_rel,fun h=>(expand_compress x).sym.trans ((expand_rel h).trans (expand_compress y))⟩

def pSetoid (J : Type) [DecidableEq J] (cut : Option Nat) (b : Bool) : Setoid (LWord J) :=
  ⟨PR cut b, PR.r,PR.sym,PR.trans⟩

abbrev PGroup (J : Type) [DecidableEq J] (cut : Option Nat) (b : Bool) := Quotient (pSetoid J cut b)

def toMonomial : PGroup J cut b → G J cut b :=
  Quotient.lift (fun x=> gs cut b (expand x)) (fun _ _ h=>gs_eq.mpr (expand_rel h))

def toPolynomial : G J cut b → PGroup J cut b :=
  Quotient.lift (fun x=> Quotient.mk _ (compress x)) (fun _ _ h=>@Quotient.sound _ (pSetoid J cut b) _ _ (compress_rel h))

theorem monomial_inverse (x : G J cut b) : toMonomial (toPolynomial x)=x := by
  refine Quotient.inductionOn x ?_
  intro x
  exact gs_eq.mpr (expand_compress x)

theorem polynomial_inverse (x : PGroup J cut b) : toPolynomial (toMonomial x)=x := by
  refine Quotient.inductionOn x ?_
  intro x
  exact @Quotient.sound _ (pSetoid J cut b) _ _ (compress_expand x)

#print axioms expand_rel
#print axioms compress_rel
#print axioms monomial_iff
#print axioms monomial_inverse
#print axioms polynomial_inverse

end SFTDimension.SteinbergPolynomialPresentation
