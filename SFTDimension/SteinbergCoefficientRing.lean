import SFTDimension.SteinbergPolynomialPresentation
import SFTDimension.SeriesInverse

/-! The signed-list labels used in the stable Steinberg presentation
are ordinary integer polynomials, with usual coefficient addition,
multiplication and exact or truncated coefficient equality. -/
namespace SFTDimension.SteinbergCoefficientRing
open SteinbergLabels SteinbergPolynomialPresentation
open Lean.Grind Semiring

def atomCoeff (a : Atom) (p : Nat) : Int :=
  if a.1=p then if a.2 then -1 else 1 else 0

def sign (a : Atom) : Int := if a.2 then -1 else 1

@[simp] theorem coeff_nil (p : Nat) : coeff [] p=0 := by
  simp [coeff,positive,negative]

theorem coeff_cons' (a : Atom) (l : List Atom) (p : Nat) :
    coeff (a::l) p=coeff l p+atomCoeff a p := coeff_cons a l p

theorem coeff_cat (l r : List Atom) (p : Nat) :
    coeff (l++r) p=coeff l p+coeff r p := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.cons_append,coeff_cons',ih]; omega

theorem coeff_shift (a : Atom) (r : List Atom) (n : Nat) :
    coeff (r.map (atomMul a)) n=
      if a.1≤n then sign a*coeff r (n-a.1) else 0 := by
  induction r with
  | nil => simp
  | cons t r ih =>
    rw [List.map_cons,coeff_cons',ih,coeff_cons']
    obtain ⟨p,s⟩:=a
    obtain ⟨q,b⟩:=t
    dsimp [atomCoeff,sign,atomMul]
    by_cases h : p≤n
    · simp only [h,if_true]
      have E : p+q=n ↔ q=n-p := by omega
      simp only [E]
      cases s <;> cases b <;> by_cases e : q=n-p <;> simp [e] <;> omega
    · simp only [h,if_false,if_neg (show p+q≠n by omega)]
      rfl

theorem monomial_mul (a : Atom) (x : Nat→Int) (n : Nat) :
    SeriesInverse.mul (atomCoeff a) x n=
      if a.1≤n then sign a*x (n-a.1) else 0 := by
  unfold SeriesInverse.mul SeriesInverse.total
  by_cases h : a.1≤n
  · rw [if_pos h]
    let k : Fin (n+1) := ⟨n-a.1,by omega⟩
    have e : (fun i : Fin (n+1)=>atomCoeff a (n-i.val)*x i.val) =
        fun i=>if i=k then sign a*x (n-a.1) else 0 := by
      funext i
      by_cases hi : i=k
      · subst i
        have E : n-k.val=a.1 := by dsimp [k]; omega
        rw [E,if_pos rfl]
        simp [atomCoeff,sign,k]
      · rw [if_neg hi]
        have e' : a.1 ≠ n-i.val := by
          intro e'; apply hi; apply Fin.ext; dsimp [k]; have := i.isLt; omega
        change (if a.1=n-i.val then _ else _)*x i.val=0
        rw [if_neg e',Int.zero_mul]
    rw [e,IntegralRounding.sum_pick]
  · rw [if_neg h]
    apply IntegralRounding.sum_zero
    intro i
    have e : a.1≠n-i.val := by omega
    simp [atomCoeff,e]

theorem coeff_mul (l r : List Atom) (p : Nat) :
    coeff (listMul l r) p=SeriesInverse.mul (coeff l) (coeff r) p := by
  induction l with
  | nil =>
    change 0=SeriesInverse.mul (coeff []) (coeff r) p
    symm
    unfold SeriesInverse.mul SeriesInverse.total
    apply IntegralRounding.sum_zero
    intro i; simp
  | cons a l ih =>
    change coeff (r.map (atomMul a)++listMul l r) p=_
    rw [coeff_cat,ih,coeff_shift,←monomial_mul]
    unfold SeriesInverse.mul
    have E : (fun i=>coeff (a::l) (p-i)*coeff r i) =
        fun i=>coeff l (p-i)*coeff r i+atomCoeff a (p-i)*coeff r i := by
      funext i; rw [coeff_cons',Int.add_mul]
    rw [E,SeriesInverse.total_add]
    omega

def top (l : List Atom) : Nat := l.foldr (fun a z=>max a.1 z) 0

theorem finite_coeff (l : List Atom) (p : Nat) (h : top l<p) : coeff l p=0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have H : max a.1 (top l)<p := h
    rw [coeff_cons',ih (by omega)]
    simp [atomCoeff,show a.1≠p by omega]

/-- Every integer coefficient (positive or negative) is a signed sum
of monomials at precisely its degree. -/
def mon (p : Nat) (z : Int) : List Atom :=
  List.replicate z.natAbs (p,decide (z<0))

theorem coeff_replicate (a : Atom) (m p : Nat) :
    coeff (List.replicate m a) p=(m:Int)*atomCoeff a p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ,coeff_cons',ih]
    rw [show ((m+1:Nat):Int)=(m:Int)+1 by omega,Int.add_mul,Int.one_mul]

theorem coeff_mon (p : Nat) (z : Int) (q : Nat) :
    coeff (mon p z) q=if p=q then z else 0 := by
  unfold mon
  rw [coeff_replicate]
  by_cases e : p=q
  · rw [if_pos e]
    unfold atomCoeff
    rw [if_pos e]
    by_cases h : z<0
    · simp [h]; omega
    · simp [h]; omega
  · simp [e,atomCoeff]

/-- Canonical finite label with coefficients from degrees 0 to n−1. -/
def fromCoeff (f : Nat→Int) : Nat→List Atom
  | 0 => []
  | n+1 => fromCoeff f n++mon n (f n)

theorem coeff_fromCoeff (f : Nat→Int) (n q : Nat) :
    coeff (fromCoeff f n) q=if q<n then f q else 0 := by
  induction n with
  | zero => simp [fromCoeff]
  | succ n ih =>
    rw [fromCoeff,coeff_cat,ih,coeff_mon]
    by_cases e : q<n
    · simp [e,show n≠q by omega,show q<n+1 by omega]
    · by_cases eq : n=q
      · subst q; simp
      · simp [e,eq,show ¬ q<n+1 by omega]

theorem everyPolynomial (f : Nat→Int) (h : ∃ n, ∀ q, n≤q → f q=0) :
    ∃ l : List Atom, ∀ q, coeff l q=f q := by
  obtain ⟨n,hs⟩:=h
  refine ⟨fromCoeff f n,fun q=>?_⟩
  rw [coeff_fromCoeff]
  by_cases e : q<n
  · simp [e]
  · rw [if_neg e,hs q (by omega)]

theorem everyJet (f : Nat→Int) (n : Nat) : ∃ l : List Atom, ∀ q, q≤n → coeff l q=f q := by
  exact ⟨fromCoeff f (n+1),fun q h=>by rw [coeff_fromCoeff,if_pos (by omega)]⟩

/-- Multiplication depends only on the retained coefficient arrays,
not on signed-list representatives; this includes all finite cuts. -/
theorem mul_congr {cut : Option Nat} {l l' r r' : List Atom}
    (h : SameCoeff cut l l') (g : SameCoeff cut r r') :
    SameCoeff cut (listMul l r) (listMul l' r') := by
  cases cut with
  | none =>
    intro p
    rw [coeff_mul,coeff_mul,show coeff l=coeff l' from funext h,show coeff r=coeff r' from funext g]
  | some n =>
    intro p hp
    rw [coeff_mul,coeff_mul,SeriesInverse.mul,SeriesInverse.mul]
    apply SeriesInverse.total_congr
    intro i hi
    rw [h _ (by omega),g _ (by omega)]

#print axioms coeff_mul
#print axioms finite_coeff
#print axioms everyPolynomial
#print axioms everyJet
#print axioms mul_congr
end SFTDimension.SteinbergCoefficientRing
