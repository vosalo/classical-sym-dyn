import SFTDimension.StableSteinberg

/-! Passage from signed monomials to arbitrary polynomial root labels.
All coefficient comparisons include all exponents of the polynomial
(or all retained exponents in the truncated version). -/
namespace SFTDimension.SteinbergLabels
open LayerSymbol LayerSymbol.Poly Laws Kernel StableSteinberg

variable {J : Type} [DecidableEq J] {cut : Option Nat} {b : Bool}

private theorem sr_left_inv (x : W J) : SR cut b (x⁻¹*x) 1 := by
  induction x with
  | one => exact .one_mul _
  | e i j p s =>
    change SR cut b (.e i j p (!s)*.e i j p s) 1
    have H := SR.inverse (cut:=cut) (constants:=b) i j p (!s)
    simpa only [Bool.not_not] using H
  | mul x y hx hy =>
    change SR cut b ((y⁻¹*x⁻¹)*(x*y)) 1
    exact (SR.assoc _ _ _).trans ((SR.mul (.r _) (SR.assoc _ _ _).sym).trans
      ((SR.mul (.r _) (.mul hx (.r _))).trans ((SR.mul (.r _) (.one_mul _)).trans hy)))

private theorem sr_right_inv (x : W J) : SR cut b (x*x⁻¹) 1 := by
  simpa only [rev_rev] using sr_left_inv (cut:=cut) (b:=b) x⁻¹

theorem SR.inv_congr {x y : W J} (h : SR cut b x y) : SR cut b x⁻¹ y⁻¹ :=
  (SR.one_mul _).sym.trans (((SR.mul (sr_left_inv y).sym (.r _)).trans (.assoc _ _ _)).trans
    ((SR.mul (.r _) (.mul h.sym (.r _))).trans
      ((SR.mul (.r _) (sr_right_inv x)).trans (.mul_one _))))

/-- The presented group of actual words, with arbitrary optional cut
and optional killing of exact constant identities. -/
def sset (J : Type) [DecidableEq J] (cut : Option Nat) (b : Bool) : Setoid (W J) :=
  ⟨SR cut b, SR.r,SR.sym,SR.trans⟩

abbrev G (J : Type) [DecidableEq J] (cut : Option Nat) (b : Bool) := Quotient (sset J cut b)

def gs (cut : Option Nat) (b : Bool) (x : W J) : G J cut b := Quotient.mk _ x

theorem gs_eq {x y : W J} : gs cut b x=gs cut b y ↔ SR cut b x y :=
  ⟨Quotient.exact,fun h=> @Quotient.sound _ (sset J cut b) _ _ h⟩

instance : One (G J cut b) := ⟨gs cut b 1⟩
instance : Mul (G J cut b) := ⟨Quotient.lift₂ (fun x y=>gs cut b (x*y)) (fun _ _ _ _ h g=>gs_eq.mpr (.mul h g))⟩
instance : Inv (G J cut b) := ⟨Quotient.lift (fun x=>gs cut b x⁻¹) (fun _ _ h=>gs_eq.mpr (SR.inv_congr h))⟩

theorem gs_mul (x y : W J) : gs cut b (x*y)=gs cut b x * gs cut b y := rfl

theorem gs_one : gs cut b (1:W J) = 1 := rfl

theorem gs_inv (x : W J) : gs cut b x⁻¹ = (gs cut b x)⁻¹ := rfl

instance : Laws (G J cut b) where
  assoc := by
    intro x y z
    induction x using Quotient.ind
    induction y using Quotient.ind
    induction z using Quotient.ind
    exact gs_eq.mpr (.assoc _ _ _)
  one_mul := by intro x; induction x using Quotient.ind; exact gs_eq.mpr (.one_mul _)
  mul_one := by intro x; induction x using Quotient.ind; exact gs_eq.mpr (.mul_one _)
  left_inv := by intro x; induction x using Quotient.ind; exact gs_eq.mpr (sr_left_inv _)
  right_inv := by intro x; induction x using Quotient.ind; exact gs_eq.mpr (sr_right_inv _)

abbrev Atom := Nat × Bool

def root (i j : J) (a : Atom) : G J cut b := gs cut b (.e i j a.1 a.2)

def flip (a : Atom) : Atom := (a.1,!a.2)

theorem root_flip (i j : J) (a : Atom) : root (cut:=cut) (b:=b) i j (flip a) = (root i j a)⁻¹ := rfl

theorem root_comm {i j k l : J} (ij : i≠j) (kl : k≠l) (il : i≠l) (jk : j≠k) (a t : Atom) :
    root (cut:=cut) (b:=b) i j a * root k l t = root k l t * root i j a :=
  gs_eq.mpr (.commute i j k l a.1 t.1 a.2 t.2 ij kl il jk)

theorem root_chain {i j k : J} (ij : i≠j) (jk : j≠k) (ik : i≠k) (a t : Atom) :
    root (cut:=cut) (b:=b) i j a * root j k t = root i k (a.1+t.1,xor a.2 t.2) * (root j k t * root i j a) :=
  gs_eq.mpr (.chain i j k a.1 t.1 a.2 t.2 ij jk ik)

/-- Addition of root labels is concatenation of the signed monomial
lists; their contents need not be sorted and labels may contain
cancelling pairs. -/
def rootList (i j : J) (l : List Atom) : G J cut b := Kernel.eval (root i j) l

theorem rootList_cat (i j : J) (l r : List Atom) :
    rootList (cut:=cut) (b:=b) i j (l++r)=rootList i j l * rootList i j r := cat _ l r

theorem rootList_comm {i j k l : J} (ij : i≠j) (kl : k≠l) (il : i≠l) (jk : j≠k)
    (a t : List Atom) :
    rootList (cut:=cut) (b:=b) i j a * rootList k l t = rootList k l t * rootList i j a := by
  apply extendComm (member _ a)
  intro x
  exact (extendComm (member _ t) (fun z=>(root_comm (cut:=cut) (b:=b) ij kl il jk x z).symm)).symm

theorem rootList_diag (i : J) (l : List Atom) : rootList (cut:=cut) (b:=b) i i l=1 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    change root i i a * rootList i i t=1
    rw [ih,mul_one]
    exact gs_eq.mpr (.diag _ _ _)

def positive : List Atom → List Nat
  | [] => []
  | (p,s)::l => if s then positive l else p::positive l

def negative : List Atom → List Nat
  | [] => []
  | (p,s)::l => if s then p::negative l else negative l

def coeff (l : List Atom) (p : Nat) : Int := ((positive l).count p : Int) - (negative l).count p

def rootPos (i j : J) (l : List Nat) : G J cut b := Kernel.eval (fun p=>root i j (p,false)) l

theorem rootPos_cat (i j : J) (l r : List Nat) :
    rootPos (cut:=cut) (b:=b) i j (l++r)=rootPos i j l * rootPos i j r := cat _ l r

theorem rootPos_perm {i j : J} (ij : i≠j) {l r : List Nat} (h : l.Perm r) :
    rootPos (cut:=cut) (b:=b) i j l=rootPos i j r :=
  Kernel.permute (fun p q=>root_comm ij ij ij ij.symm (p,false) (q,false)) h

theorem rootPos_comm {i j : J} (ij : i≠j) (l : List Nat) (a : Atom) :
    rootPos (cut:=cut) (b:=b) i j l * root i j a = root i j a * rootPos i j l :=
  extendComm (member _ l) (fun p=>root_comm ij ij ij ij.symm (p,false) a)

theorem rootPos_comm_all {i j : J} (ij : i≠j) (l r : List Nat) :
    rootPos (cut:=cut) (b:=b) i j l * rootPos i j r = rootPos i j r * rootPos i j l :=
  Kernel.comm (member _ l) (member _ r) (fun p q=>root_comm ij ij ij ij.symm (p,false) (q,false))

private theorem inv_mul_inv {H : Type} [One H] [Mul H] [Inv H] [Laws H] (a b : H) :
    (a*b)⁻¹=b⁻¹*a⁻¹ := by
  symm
  apply inv_unique
  rw [assoc,←assoc a⁻¹ a b,left_inv,one_mul,left_inv]

theorem rootList_split {i j : J} (ij : i≠j) (l : List Atom) :
    rootList (cut:=cut) (b:=b) i j l = rootPos i j (positive l) * (rootPos i j (negative l))⁻¹ := by
  induction l with
  | nil =>
    change (1:G J cut b)=1*1⁻¹
    rw [one_mul,←inv_unique (mul_one (1:G J cut b))]
  | cons a l ih =>
    obtain ⟨p,s⟩:=a
    change root i j (p,s)*rootList i j l=_
    rw [ih]
    cases s
    · change _=(root i j (p,false)*rootPos i j (positive l))*(rootPos i j (negative l))⁻¹
      rw [assoc]
    · change root i j (p,true)*(rootPos i j (positive l)*(rootPos i j (negative l))⁻¹)=
        rootPos i j (positive l)*(root i j (p,false)*rootPos i j (negative l))⁻¹
      rw [inv_mul_inv]
      have comm := passInv (rootPos_comm (cut:=cut) (b:=b) ij (positive l) (p,false)).symm
      have com := (passInv (rootPos_comm (cut:=cut) (b:=b) ij (negative l) (p,false)).symm).symm
      have co := passInv (passInv (rootPos_comm (cut:=cut) (b:=b) ij (negative l) (p,false))).symm
      have er : root (cut:=cut) (b:=b) i j (p,true)=(root i j (p,false))⁻¹ := rfl
      rw [er,pass comm,co]

/-- Root labels with exactly the same integer coefficients represent
the same element. This proves independence of a choice of signed
monomial list without any normal form for the ambient group. -/
theorem rootList_coeff {i j : J} (l r : List Atom) (h : ∀ p, coeff l p=coeff r p) :
    rootList (cut:=cut) (b:=b) i j l=rootList i j r := by
  by_cases ij : i=j
  · subst j; rw [rootList_diag,rootList_diag]
  rw [rootList_split ij,rootList_split ij]
  have P : (positive l++negative r).Perm (positive r++negative l) := by
    apply List.perm_iff_count.mpr
    intro p
    have H := h p
    simp only [coeff] at H
    simp only [List.count_append]
    omega
  have EQ := rootPos_perm (cut:=cut) (b:=b) ij P
  rw [rootPos_cat,rootPos_cat] at EQ
  apply cancel (c:=rootPos (cut:=cut) (b:=b) i j (negative l)*rootPos i j (negative r))
  rw [assoc,←assoc (rootPos i j (negative l))⁻¹,left_inv,one_mul]
  rw [assoc,rootPos_comm_all ij (negative l) (negative r),←assoc (rootPos i j (negative r))⁻¹,left_inv,one_mul]
  exact EQ

#print axioms sr_left_inv
#print axioms rootList_split
#print axioms rootList_coeff


/-- Delete precisely the positive and negative atoms above the cut. -/
def cutList (n : Nat) : List Atom → List Atom
  | [] => []
  | a::l => if a.1≤n then a::cutList n l else cutList n l

theorem rootList_cut {n : Nat} (i j : J) (l : List Atom) :
    rootList (cut:=some n) (b:=b) i j l=rootList i j (cutList n l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change root i j a * rootList i j l=_
    rw [ih,cutList]
    split
    · rfl
    · rename_i h
      have E : root (cut:=some n) (b:=b) i j a=1 := gs_eq.mpr (.high _ _ _ _ n rfl (by omega))
      rw [E,one_mul]

theorem coeff_cons (a : Atom) (l : List Atom) (p : Nat) :
    coeff (a::l) p = coeff l p + (if a.1=p then if a.2 then (-1:Int) else 1 else 0) := by
  obtain ⟨i,s⟩:=a
  cases s <;> by_cases e : i=p <;> simp [coeff,positive,negative,e] <;> omega

theorem coeff_cut (n : Nat) (l : List Atom) (p : Nat) :
    coeff (cutList n l) p=if p≤n then coeff l p else 0 := by
  induction l with
  | nil => simp [cutList,coeff,positive,negative]
  | cons a l ih =>
    rw [cutList]
    by_cases h : a.1≤n <;> by_cases hp : p≤n
    · rw [if_pos h,coeff_cons,ih,if_pos hp,if_pos hp,coeff_cons]
    · rw [if_pos h,coeff_cons,ih,if_neg hp,if_neg hp,if_neg (show a.1≠p by omega)]
      rfl
    · rw [if_neg h,ih,if_pos hp,if_pos hp,coeff_cons,if_neg (show a.1≠p by omega)]
      omega
    · rw [if_neg h,ih,if_neg hp,if_neg hp]

/-- In a truncated ring, equality of all retained coefficients is
exactly the same input as equality of labels in the presented group. -/
theorem rootList_coeff_cut {n : Nat} {i j : J} (l r : List Atom)
    (h : ∀ p, p≤n → coeff l p=coeff r p) :
    rootList (cut:=some n) (b:=b) i j l=rootList i j r := by
  rw [rootList_cut i j l,rootList_cut i j r]
  apply rootList_coeff
  intro p
  simp only [coeff_cut]
  by_cases e : p≤n
  · rw [if_pos e,if_pos e,h _ e]
  · rw [if_neg e,if_neg e]

/-- Multiplication of labels, with signed Cartesian products before
collecting equal monomials. -/
def atomMul (a t : Atom) : Atom := (a.1+t.1,xor a.2 t.2)

def listMul (l r : List Atom) : List Atom := l.flatMap (fun a=>r.map (atomMul a))

theorem root_vs_list_comm {i j k l : J} (ij : i≠j) (kl : k≠l) (il : i≠l) (jk : j≠k)
    (a : Atom) (w : List Atom) :
    root (cut:=cut) (b:=b) i j a * rootList k l w=rootList k l w * root i j a := by
  exact (extendComm (member _ w) (fun z=>(root_comm ij kl il jk a z).symm)).symm

theorem root_chain_list {i j k : J} (ij : i≠j) (jk : j≠k) (ik : i≠k)
    (a : Atom) (r : List Atom) : root (cut:=cut) (b:=b) i j a * rootList j k r =
      rootList i k (r.map (atomMul a)) * (rootList j k r * root i j a) := by
  induction r with
  | nil =>
    change root i j a*1=1*(1*root i j a)
    rw [mul_one,one_mul,one_mul]
  | cons t r ih =>
    change root i j a*(root j k t*rootList j k r)=
      (root i k (atomMul a t)*rootList i k (r.map (atomMul a)))*((root j k t*rootList j k r)*root i j a)
    rw [←assoc,root_chain ij jk ik,assoc,assoc,ih]
    rw [pass (root_vs_list_comm jk ik jk ik.symm t (r.map (atomMul a))) ]
    simp only [assoc]
    rfl

/-- Steinberg's chain relation holds for arbitrary polynomial labels,
not merely roots with monomial labels. -/
theorem rootList_chain {i j k : J} (ij : i≠j) (jk : j≠k) (ik : i≠k)
    (l r : List Atom) : rootList (cut:=cut) (b:=b) i j l * rootList j k r =
      rootList i k (listMul l r) * (rootList j k r * rootList i j l) := by
  induction l with
  | nil =>
    change 1*rootList j k r=1*(rootList j k r*1)
    rw [one_mul,one_mul,mul_one]
  | cons a l ih =>
    change (root i j a*rootList i j l)*rootList j k r =
      rootList i k (r.map (atomMul a) ++ listMul l r)*(rootList j k r*(root i j a*rootList i j l))
    rw [rootList_cat,assoc,ih]
    rw [pass (root_vs_list_comm ij ik ik ij.symm a (listMul l r))]
    rw [←assoc (root i j a) (rootList j k r),root_chain_list ij jk ik]
    simp only [assoc]
    rw [pass (rootList_comm ik ik ik ik.symm (listMul l r) (r.map (atomMul a)))]

#print axioms rootList_coeff_cut
#print axioms rootList_chain

end SFTDimension.SteinbergLabels
