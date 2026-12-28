import SFTDimension.SteinbergPolynomialPresentation

/-! Centrality of the kernel of the stable Steinberg map, proved with
spare coordinates. We use row and column root groups, track word
conjugation on their coefficient arrays, and test the rows on a basis
stream. This works over the polynomial ring and every truncation.
No external central-extension theorem is assumed. -/
namespace SFTDimension.SteinbergCentral
open LayerSymbol LayerSymbol.Poly Laws Kernel StableSteinberg SteinbergLabels

variable {cut : Option Nat} {b : Bool}
abbrev SG := G Nat cut b
abbrev CAtom := (Nat × Nat) × Bool

/-- Signed coordinates of a list of row/column monomials. -/
def plus : List CAtom → List (Nat×Nat)
  | [] => []
  | (a,s)::l => if s then plus l else a::plus l

def minus : List CAtom → List (Nat×Nat)
  | [] => []
  | (a,s)::l => if s then a::minus l else minus l

def countAt (l : List CAtom) (a : Nat×Nat) : Int := ((plus l).count a : Int) - (minus l).count a

theorem countAt_cons (a : CAtom) (l : List CAtom) (c : Nat×Nat) :
    countAt (a::l) c=countAt l c+(if a.1=c then if a.2 then (-1:Int) else 1 else 0) := by
  obtain ⟨i,s⟩:=a
  cases s <;> by_cases e : i=c <;> simp [countAt,plus,minus,e] <;> omega

private theorem inv_mul_inv {H : Type} [One H] [Mul H] [Inv H] [Laws H] (a b : H) :
    (a*b)⁻¹=b⁻¹*a⁻¹ := by
  symm; apply inv_unique
  rw [assoc,←assoc a⁻¹ a b,left_inv,one_mul,left_inv]

section SignedFamily
variable {H : Type} [One H] [Mul H] [Inv H] [Laws H]
variable (f : Nat×Nat → H) (commutes : ∀ a c, f a*f c=f c*f a)

def signedValue (a : CAtom) : H := if a.2 then (f a.1)⁻¹ else f a.1

def signedList (l : List CAtom) : H := Kernel.eval (signedValue f) l

include commutes in
theorem signed_comm (a c : CAtom) : signedValue f a*signedValue f c=signedValue f c*signedValue f a := by
  obtain ⟨i,s⟩:=a; obtain ⟨j,t⟩:=c
  cases s <;> cases t
  · exact commutes i j
  · exact (passInv (commutes j i)).symm
  · exact passInv (commutes i j)
  · exact (passInv (passInv (commutes j i)).symm)

include commutes in
theorem signed_split (l : List CAtom) : signedList f l=Kernel.eval f (plus l)*(Kernel.eval f (minus l))⁻¹ := by
  induction l with
  | nil =>
    change (1:H)=1*1⁻¹
    rw [one_mul,←inv_unique (mul_one (1:H))]
  | cons a l ih =>
    obtain ⟨i,s⟩:=a
    change signedValue f (i,s)*signedList f l=_
    rw [ih]
    cases s
    · change f i*(Kernel.eval f (plus l)*(Kernel.eval f (minus l))⁻¹)=
        (f i*Kernel.eval f (plus l))*(Kernel.eval f (minus l))⁻¹
      rw [assoc]
    · change (f i)⁻¹*(Kernel.eval f (plus l)*(Kernel.eval f (minus l))⁻¹)=
        Kernel.eval f (plus l)*(f i*Kernel.eval f (minus l))⁻¹
      rw [inv_mul_inv]
      have c₁ := passInv (extendComm (member f (plus l)) (fun p=>commutes p i)).symm
      have c₂ := passInv (passInv (extendComm (member f (minus l)) (fun p=>commutes p i))).symm
      rw [pass c₁,c₂]

include commutes in
theorem signed_coeff (l r : List CAtom) (h : ∀ c, countAt l c=countAt r c) : signedList f l=signedList f r := by
  rw [signed_split f commutes,signed_split f commutes]
  have P : (plus l++minus r).Perm (plus r++minus l) := by
    apply List.perm_iff_count.mpr
    intro p
    have H := h p
    simp only [countAt] at H
    simp only [List.count_append]
    omega
  have EQ := Kernel.permute commutes P
  rw [cat,cat] at EQ
  apply cancel (c:=Kernel.eval f (minus l)*Kernel.eval f (minus r))
  rw [assoc,←assoc (Kernel.eval f (minus l))⁻¹,left_inv,one_mul]
  rw [assoc,Kernel.comm (member f (minus l)) (member f (minus r)) commutes,
    ←assoc (Kernel.eval f (minus r))⁻¹,left_inv,one_mul]
  exact EQ
end SignedFamily

/-- A fixed-column or fixed-row family of positive roots. -/
def column (k : Nat) (a : Nat×Nat) : G Nat cut b := root a.1 k (a.2,false)
def row (k : Nat) (a : Nat×Nat) : G Nat cut b := root k a.1 (a.2,false)

theorem column_comm (k : Nat) (a c : Nat×Nat) : column (cut:=cut) (b:=b) k a * column k c=column k c * column k a := by
  by_cases ak : a.1=k
  · have E : column (cut:=cut) (b:=b) k a=1 := gs_eq.mpr (by change SR cut b (.e a.1 k a.2 false) 1; rw [ak]; exact .diag _ _ _)
    rw [E,one_mul,mul_one]
  by_cases ck : c.1=k
  · have E : column (cut:=cut) (b:=b) k c=1 := gs_eq.mpr (by change SR cut b (.e c.1 k c.2 false) 1; rw [ck]; exact .diag _ _ _)
    rw [E,one_mul,mul_one]
  exact root_comm ak ck ak (Ne.symm ck) (a.2,false) (c.2,false)

theorem row_comm (k : Nat) (a c : Nat×Nat) : row (cut:=cut) (b:=b) k a * row k c=row k c * row k a := by
  by_cases ak : a.1=k
  · have E : row (cut:=cut) (b:=b) k a=1 := gs_eq.mpr (by change SR cut b (.e k a.1 a.2 false) 1; rw [ak]; exact .diag _ _ _)
    rw [E,one_mul,mul_one]
  by_cases ck : c.1=k
  · have E : row (cut:=cut) (b:=b) k c=1 := gs_eq.mpr (by change SR cut b (.e k c.1 c.2 false) 1; rw [ck]; exact .diag _ _ _)
    rw [E,one_mul,mul_one]
  exact root_comm (Ne.symm ak) (Ne.symm ck) (Ne.symm ck) ak (a.2,false) (c.2,false)

/-- The signed value of a column or row monomial is the root with
that actual sign. -/
theorem column_value (k : Nat) (a : CAtom) : signedValue (column (cut:=cut) (b:=b) k) a=root a.1.1 k (a.1.2,a.2) := by
  obtain ⟨⟨i,p⟩,s⟩:=a; cases s <;> rfl

theorem row_value (k : Nat) (a : CAtom) : signedValue (row (cut:=cut) (b:=b) k) a=root k a.1.1 (a.1.2,a.2) := by
  obtain ⟨⟨i,p⟩,s⟩:=a; cases s <;> rfl

/-- Drop above-cut atoms in signed row/column lists. -/
def retain (n : Nat) : List CAtom → List CAtom
  | [] => []
  | a::l => if a.1.2≤n then a::retain n l else retain n l

theorem retain_coeff (n : Nat) (l : List CAtom) (a : Nat×Nat) :
    countAt (retain n l) a=if a.2≤n then countAt l a else 0 := by
  induction l with
  | nil => simp [retain,countAt,plus,minus]
  | cons z l ih =>
    rw [retain]
    by_cases h : z.1.2≤n <;> by_cases hp : a.2≤n
    · rw [if_pos h,countAt_cons,ih,if_pos hp,if_pos hp,countAt_cons]
    · rw [if_pos h,countAt_cons,ih,if_neg hp,if_neg hp,if_neg (show z.1≠a by intro e; rw [e] at h; contradiction)]
      rfl
    · rw [if_neg h,ih,if_pos hp,if_pos hp,countAt_cons,if_neg (show z.1≠a by intro e; rw [e] at h; contradiction)]
      omega
    · rw [if_neg h,ih,if_neg hp,if_neg hp]

section TruncatedFamily
variable {H : Type} [One H] [Mul H] [Inv H] [Laws H]
variable {n : Nat} {f : Nat×Nat→H}

theorem signed_retain (high : ∀ a : Nat×Nat, n<a.2 → f a=1) (l : List CAtom) :
    signedList f l=signedList f (retain n l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change signedValue f a * signedList f l=_
    rw [ih,retain]
    split
    · rfl
    · rename_i h
      have E : signedValue f a=1 := by
        unfold signedValue
        rw [high _ (by omega)]
        split
        · exact (inv_unique (mul_one (1:H))).symm
        · rfl
      rw [E,one_mul]

theorem signed_coeff_cut (commutes : ∀ a c, f a*f c=f c*f a)
    (high : ∀ a : Nat×Nat, n<a.2 → f a=1) (l r : List CAtom)
    (h : ∀ a, a.2≤n → countAt l a=countAt r a) : signedList f l=signedList f r := by
  rw [signed_retain high l,signed_retain high r]
  apply signed_coeff f commutes
  intro a
  simp only [retain_coeff]
  by_cases e : a.2≤n
  · rw [if_pos e,if_pos e,h _ e]
  · rw [if_neg e,if_neg e]
end TruncatedFamily

/-- Column root groups and row root groups with the same retained
coefficient array evaluate to the same group element. -/
def EqCoeff (cut : Option Nat) (l r : List CAtom) : Prop := match cut with
  | none => ∀ a, countAt l a=countAt r a
  | some n => ∀ a, a.2≤n → countAt l a=countAt r a

theorem column_coeff (k : Nat) (l r : List CAtom) (h : EqCoeff cut l r) :
    signedList (column (cut:=cut) (b:=b) k) l=signedList (column k) r := by
  cases cut
  · exact signed_coeff _ (column_comm k) l r h
  · rename_i n
    exact signed_coeff_cut (column_comm k) (fun a e=>gs_eq.mpr (.high _ _ _ _ n rfl e)) l r h

theorem row_coeff (k : Nat) (l r : List CAtom) (h : EqCoeff cut l r) :
    signedList (row (cut:=cut) (b:=b) k) l=signedList (row k) r := by
  cases cut
  · exact signed_coeff _ (row_comm k) l r h
  · rename_i n
    exact signed_coeff_cut (row_comm k) (fun a e=>gs_eq.mpr (.high _ _ _ _ n rfl e)) l r h

#print axioms signed_coeff
#print axioms column_coeff
#print axioms row_coeff

/-- An elementary transvection adds one delayed signed monomial to
all labels at its source coordinate. -/
def moveStep (a c q : Nat) (s : Bool) : List CAtom → List CAtom
  | [] => []
  | z::l => if a≠c ∧ z.1.1=c then
      ((a,z.1.2+q),xor s z.2)::z::moveStep a c q s l
    else z::moveStep a c q s l

def countVec (l : List CAtom) : V Nat := fun i p=>countAt l (i,p)

theorem move_count (a c q : Nat) (s : Bool) (l : List CAtom) : countVec (moveStep a c q s l)=(W.e a c q s).act (countVec l) := by
  funext i d
  induction l with
  | nil => simp [moveStep,countVec,countAt,plus,minus,W.act]
  | cons z l ih =>
    obtain ⟨⟨j,p⟩,t⟩:=z
    have ih' : countAt (moveStep a c q s l) (i,d)=
        countAt l (i,d)+(if i=a ∧ a≠c ∧ q≤d then if s then -(countAt l (c,d-q)) else countAt l (c,d-q) else 0) := ih
    change countAt (moveStep a c q s (((j,p),t)::l)) (i,d)=_
    rw [moveStep]
    by_cases h : a≠c ∧ j=c
    · rw [if_pos h,countAt_cons,countAt_cons,ih']
      simp only [W.act,countVec,countAt_cons,Prod.mk.injEq]
      cases s <;> cases t <;> simp <;> grind
    · rw [if_neg h,countAt_cons,ih']
      simp only [W.act,countVec,countAt_cons,Prod.mk.injEq]
      cases s <;> cases t <;> simp <;> grind

/-- Functional defined by the signed row list, evaluated on a stream
and consuming the indicated total degree. This sum is finite even on
an infinite coordinate board. -/
def functional (l : List CAtom) (v : V Nat) (d : Nat) : Int := match l with
  | [] => 0
  | z::r => functional r v d + (if z.1.2≤d then if z.2 then -(v z.1.1 (d-z.1.2)) else v z.1.1 (d-z.1.2) else 0)

theorem move_functional (a c q : Nat) (s : Bool) (l : List CAtom) (v : V Nat) (d : Nat) :
    functional (moveStep a c q s l) v d = functional l ((W.e c a q s).act v) d := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨⟨j,p⟩,t⟩:=z
    rw [moveStep]
    by_cases h : a≠c ∧ j=c
    · rw [if_pos h,functional,functional,ih,functional]
      simp only [W.act]
      cases s <;> cases t <;> simp <;> grind
    · rw [if_neg h,functional,ih,functional]
      simp only [W.act]
      cases s <;> cases t <;> simp <;> grind

theorem functional_same (l : List CAtom) {v w : V Nat} {n : Nat} (h : Same n v w) (d : Nat) (hd : d≤n) :
    functional l v d=functional l w d := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    simp only [functional,ih]
    split
    · rw [h _ _ (by omega)]
    · rfl

theorem functional_unit (l : List CAtom) (i d : Nat) : functional l (unit i) d=countAt l (i,d) := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨⟨j,p⟩,s⟩:=z
    simp only [functional,countAt_cons,ih,unit,Prod.mk.injEq]
    cases s <;> simp <;> grind

/-- Column action uses left multiplication; row action uses right
multiplication by the inverse, written as a functional composition. -/
def colAction : W Nat → List CAtom → List CAtom
  | .one,l => l
  | .e a c q s,l => moveStep a c q s l
  | .mul x y,l => colAction x (colAction y l)

def rowAction : W Nat → List CAtom → List CAtom
  | .one,l => l
  | .e a c q s,l => moveStep c a q (!s) l
  | .mul x y,l => rowAction x (rowAction y l)

theorem colAction_count (x : W Nat) (l : List CAtom) : countVec (colAction x l)=x.act (countVec l) := by
  induction x generalizing l with
  | one => rfl
  | e => exact move_count _ _ _ _ l
  | mul x y hx hy =>
    change countVec (colAction x (colAction y l))=x.act (y.act (countVec l))
    rw [hx,hy]

theorem rowAction_functional (x : W Nat) (l : List CAtom) (v : V Nat) (d : Nat) :
    functional (rowAction x l) v d = functional l (x⁻¹.act v) d := by
  induction x generalizing l v with
  | one => rfl
  | e => exact move_functional _ _ _ _ l v d
  | mul x y hx hy =>
    change functional (rowAction x (rowAction y l)) v d=functional l (y⁻¹.act (x⁻¹.act v)) d
    rw [hx,hy]

/-- A board coordinate used by no generator of a word. -/
def Outside (k : Nat) : W Nat → Prop
  | .one => True
  | .e a c _ _ => a≠k ∧ c≠k
  | .mul x y => Outside k x ∧ Outside k y

def Safe (k : Nat) : List CAtom → Prop
  | [] => True
  | z::l => z.1.1≠k ∧ Safe k l

theorem outside_bound {k : Nat} (x : W Nat) (h : bound x ≤ k) : Outside k x := by
  induction x with
  | one => trivial
  | e a c p s =>
    change max a c + 1≤k at h
    exact ⟨by omega,by omega⟩
  | mul x y hx hy =>
    change max (bound x) (bound y)≤k at h
    exact ⟨hx (by omega),hy (by omega)⟩

theorem move_safe {k a c q : Nat} {s : Bool} (ak : a≠k) (l : List CAtom) (h : Safe k l) : Safe k (moveStep a c q s l) := by
  induction l with
  | nil => trivial
  | cons z l ih =>
    rw [moveStep]
    split
    · exact ⟨ak,h.1,ih h.2⟩
    · exact ⟨h.1,ih h.2⟩

theorem colAction_safe {k : Nat} (x : W Nat) (h : Outside k x) (l : List CAtom) (g : Safe k l) : Safe k (colAction x l) := by
  induction x generalizing l with
  | one => exact g
  | e => exact move_safe h.1 l g
  | mul x y hx hy => exact hx h.1 _ (hy h.2 l g)

theorem rowAction_safe {k : Nat} (x : W Nat) (h : Outside k x) (l : List CAtom) (g : Safe k l) : Safe k (rowAction x l) := by
  induction x generalizing l with
  | one => exact g
  | e => exact move_safe h.2 l g
  | mul x y hx hy => exact hx h.1 _ (hy h.2 l g)

#print axioms move_count
#print axioms move_functional
#print axioms functional_unit
#print axioms colAction_count
#print axioms rowAction_functional

private theorem conj_assoc {H : Type} [One H] [Mul H] [Inv H] [Laws H] (a c z : H) :
    conj (a*c) z=conj a (conj c z) := by
  simp only [conj,inv_mul_inv,assoc]

private theorem conjugate_exchange {H : Type} [One H] [Mul H] [Inv H] [Laws H] {a c z : H}
    (h : a*c=z*(c*a)) : conj a c=z*c := by
  rw [conj,h,assoc,assoc,right_inv,mul_one]

private theorem reverse_exchange {H : Type} [One H] [Mul H] [Inv H] [Laws H] {a c z : H}
    (h : c*a=z*(a*c)) : a*c=z⁻¹*(c*a) := by
  rw [h,←assoc,left_inv,one_mul]

private theorem commute_of_conj {H : Type} [One H] [Mul H] [Inv H] [Laws H] {a c : H}
    (h : conj a c=c) : a*c=c*a := by
  have E := congrArg (fun z=>z*a) h
  change (a*c*a⁻¹)*a=c*a at E
  rw [assoc _ _ a,left_inv,mul_one] at E
  exact E

/-- Conjugate a single column root by one transvection away from its
last coordinate. -/
theorem col_move_atom {k a c q : Nat} {s : Bool} (ak : a≠k) (ck : c≠k)
    (z : CAtom) (zk : z.1.1≠k) :
    conj (root (cut:=cut) (b:=b) a c (q,s)) (signedValue (column k) z)=
      signedList (column k) (moveStep a c q s [z]) := by
  rw [column_value]
  obtain ⟨⟨j,p⟩,t⟩:=z
  change j≠k at zk
  rw [moveStep]
  by_cases ac : a=c
  · subst c
    rw [if_neg (by simp)]
    have I : root (cut:=cut) (b:=b) a a (q,s)=1 := gs_eq.mpr (.diag _ _ _)
    rw [I,conj]
    have E : (1:G Nat cut b)⁻¹=1 := (inv_unique (mul_one (1:G Nat cut b))).symm
    rw [one_mul,E,mul_one]
    change _ = signedValue (column k) ((j,p),t)*1
    rw [column_value,mul_one]
  · by_cases cj : j=c
    · subst j
      rw [if_pos ⟨ac,rfl⟩]
      change _ = signedValue (column k) ((a,p+q),xor s t)*(signedValue (column k) ((c,p),t)*1)
      rw [column_value,column_value,mul_one,conjugate_exchange (root_chain ac ck ak (q,s) (p,t))]
      rw [Nat.add_comm p q]
    · rw [if_neg (fun h=>cj h.2)]
      change _ = signedValue (column k) ((j,p),t)*1
      rw [column_value,mul_one,conj_pass (root_comm ac zk ak (Ne.symm cj) (q,s) (p,t))]

/-- For rows the root added by conjugation has the opposite sign.
The chain relation in the reverse order is needed here. -/
theorem row_move_atom {k a c q : Nat} {s : Bool} (ak : a≠k) (ck : c≠k)
    (z : CAtom) (zk : z.1.1≠k) :
    conj (root (cut:=cut) (b:=b) a c (q,s)) (signedValue (row k) z)=
      signedList (row k) (moveStep c a q (!s) [z]) := by
  rw [row_value]
  obtain ⟨⟨j,p⟩,t⟩:=z
  change j≠k at zk
  rw [moveStep]
  by_cases ac : a=c
  · subst c
    rw [if_neg (by simp)]
    have I : root (cut:=cut) (b:=b) a a (q,s)=1 := gs_eq.mpr (.diag _ _ _)
    rw [I,conj]
    have E : (1:G Nat cut b)⁻¹=1 := (inv_unique (mul_one (1:G Nat cut b))).symm
    rw [one_mul,E,mul_one]
    change _ = signedValue (row k) ((j,p),t)*1
    rw [row_value,mul_one]
  · by_cases aj : j=a
    · subst j
      rw [if_pos ⟨Ne.symm ac,rfl⟩]
      change _ = signedValue (row k) ((c,p+q),xor (!s) t)*(signedValue (row k) ((a,p),t)*1)
      rw [row_value,row_value,mul_one,conjugate_exchange (reverse_exchange (root_chain ak.symm ac ck.symm (p,t) (q,s)))]
      cases s <;> cases t <;> rfl
    · rw [if_neg (fun h=>aj h.2)]
      change _ = signedValue (row k) ((j,p),t)*1
      rw [row_value,mul_one,conj_pass (root_comm ac zk.symm (Ne.symm aj) ck (q,s) (p,t))]

theorem moveStep_cons (a c q : Nat) (s : Bool) (z : CAtom) (l : List CAtom) :
    moveStep a c q s (z::l)=moveStep a c q s [z]++moveStep a c q s l := by
  rw [moveStep,moveStep]
  split <;> rfl

theorem col_move_list {k a c q : Nat} {s : Bool} (ak : a≠k) (ck : c≠k)
    (l : List CAtom) (h : Safe k l) :
    conj (root (cut:=cut) (b:=b) a c (q,s)) (signedList (column k) l)=signedList (column k) (moveStep a c q s l) := by
  induction l with
  | nil => exact conj_one _
  | cons z l ih =>
    change conj (root a c (q,s)) (signedValue (column k) z*signedList (column k) l)=_
    rw [conj_mul,col_move_atom ak ck z h.1,ih h.2,moveStep_cons a c q s z l]
    exact (cat (signedValue (column k)) _ _).symm

theorem row_move_list {k a c q : Nat} {s : Bool} (ak : a≠k) (ck : c≠k)
    (l : List CAtom) (h : Safe k l) :
    conj (root (cut:=cut) (b:=b) a c (q,s)) (signedList (row k) l)=signedList (row k) (moveStep c a q (!s) l) := by
  induction l with
  | nil => exact conj_one _
  | cons z l ih =>
    change conj (root a c (q,s)) (signedValue (row k) z*signedList (row k) l)=_
    rw [conj_mul,row_move_atom ak ck z h.1,ih h.2,moveStep_cons c a q (!s) z l]
    exact (cat (signedValue (row k)) _ _).symm

theorem col_conj {k : Nat} (x : W Nat) (h : Outside k x) (l : List CAtom) (g : Safe k l) :
    conj (gs cut b x) (signedList (column k) l)=signedList (column k) (colAction x l) := by
  induction x generalizing l with
  | one =>
    change conj (1:G Nat cut b) (signedList (column k) l)=signedList (column k) l
    rw [conj,one_mul,←inv_unique (mul_one (1:G Nat cut b)),mul_one]
  | e a c q s => exact col_move_list h.1 h.2 l g
  | mul x y hx hy =>
    change conj (gs cut b x * gs cut b y) (signedList (column k) l)=signedList (column k) (colAction x (colAction y l))
    rw [conj_assoc,hy h.2 l g,hx h.1 _ (colAction_safe y h.2 l g)]

theorem row_conj {k : Nat} (x : W Nat) (h : Outside k x) (l : List CAtom) (g : Safe k l) :
    conj (gs cut b x) (signedList (row k) l)=signedList (row k) (rowAction x l) := by
  induction x generalizing l with
  | one =>
    change conj (1:G Nat cut b) (signedList (row k) l)=signedList (row k) l
    rw [conj,one_mul,←inv_unique (mul_one (1:G Nat cut b)),mul_one]
  | e a c q s => exact row_move_list h.1 h.2 l g
  | mul x y hx hy =>
    change conj (gs cut b x * gs cut b y) (signedList (row k) l)=signedList (row k) (rowAction x (rowAction y l))
    rw [conj_assoc,hy h.2 l g,hx h.1 _ (rowAction_safe y h.2 l g)]

/-- Actual matrix identity in the coefficient ring represented by the
optional cutoff. -/
def MatrixIdentity (cut : Option Nat) (x : W Nat) : Prop := match cut with
  | none => ∀ v, x.act v=v
  | some n => JetAny n x

theorem matrix_inv {x : W Nat} (h : MatrixIdentity cut x) : MatrixIdentity cut x⁻¹ := by
  cases cut
  · intro v
    exact (h (x⁻¹.act v)).symm.trans (act_rev x v)
  · intro v i p hp
    have E := h (x⁻¹.act v) i p hp
    rw [act_rev] at E
    exact E.symm

theorem col_same {x : W Nat} (h : MatrixIdentity cut x) (l : List CAtom) : EqCoeff cut (colAction x l) l := by
  cases cut
  · intro a
    have E := congrArg (fun v : V Nat=>v a.1 a.2) (colAction_count x l)
    exact E.trans (congrArg (fun v : V Nat=>v a.1 a.2) (h (countVec l)))
  · intro a ha
    exact (congrArg (fun v : V Nat=>v a.1 a.2) (colAction_count x l)).trans (h (countVec l) a.1 a.2 ha)

theorem row_same {x : W Nat} (h : MatrixIdentity cut x) (l : List CAtom) : EqCoeff cut (rowAction x l) l := by
  have H := matrix_inv h
  cases cut
  · intro a
    have E := rowAction_functional x l (unit a.1) a.2
    rw [functional_unit,H _,functional_unit] at E
    exact E
  · intro a ha
    have E := rowAction_functional x l (unit a.1) a.2
    rw [functional_unit,functional_same l (H (unit a.1)) a.2 ha,functional_unit] at E
    exact E

theorem col_fixed {x : W Nat} (h : MatrixIdentity cut x) {k i : Nat} (out : Outside k x) (ik : i≠k) (p : Nat) (s : Bool) :
    gs cut b x * root i k (p,s) = root i k (p,s) * gs cut b x := by
  apply commute_of_conj
  have E := col_conj (cut:=cut) (b:=b) x out [((i,p),s)] ⟨ik,True.intro⟩
  rw [column_coeff k _ _ (col_same h [((i,p),s)])] at E
  change conj (gs cut b x) (signedValue (column k) ((i,p),s)*1)=signedValue (column k) ((i,p),s)*1 at E
  rw [column_value,mul_one] at E
  exact E

theorem row_fixed {x : W Nat} (h : MatrixIdentity cut x) {k i : Nat} (out : Outside k x) (ik : i≠k) (p : Nat) (s : Bool) :
    gs cut b x * root k i (p,s) = root k i (p,s) * gs cut b x := by
  apply commute_of_conj
  have E := row_conj (cut:=cut) (b:=b) x out [((i,p),s)] ⟨ik,True.intro⟩
  rw [row_coeff k _ _ (row_same h [((i,p),s)])] at E
  change conj (gs cut b x) (signedValue (row k) ((i,p),s)*1)=signedValue (row k) ((i,p),s)*1 at E
  rw [row_value,mul_one] at E
  exact E

/-- Stable Steinberg kernel centrality. Every root decomposes into
opposite-direction roots through a spare coordinate; matrix-identity
words act trivially on both corresponding abelian root groups. -/
theorem central_root {x : W Nat} (h : MatrixIdentity cut x) (i j p : Nat) (s : Bool) :
    gs cut b x * root i j (p,s) = root i j (p,s) * gs cut b x := by
  by_cases e : i=j
  · subst j
    have I : root (cut:=cut) (b:=b) i i (p,s)=1 := gs_eq.mpr (.diag _ _ _)
    rw [I,one_mul,mul_one]
  let k := max (max i j) (bound x)+1
  have out := outside_bound x (k:=k) (by dsimp [k]; omega)
  have ik : i≠k := by dsimp [k]; omega
  have jk : j≠k := by dsimp [k]; omega
  let A := root (cut:=cut) (b:=b) i k (p,s)
  let C := root (cut:=cut) (b:=b) k j (0,false)
  have EC : root (cut:=cut) (b:=b) i j (p,s)=bracket A C := by
    apply cancel (c:=C*A)
    rw [←exchange]
    have Q := root_chain (cut:=cut) (b:=b) ik jk.symm e (p,s) (0,false)
    simpa [A,C] using Q.symm
  rw [EC]
  exact (passBracket (col_fixed h out ik p s).symm (row_fixed h out jk 0 false).symm).symm

theorem central_word {x : W Nat} (h : MatrixIdentity cut x) (y : W Nat) :
    gs cut b x * gs cut b y = gs cut b y * gs cut b x := by
  induction y with
  | one => change gs cut b x*1=1*gs cut b x; rw [mul_one,one_mul]
  | e i j p s => exact central_root h i j p s
  | mul y z hy hz => exact (passBoth hy.symm hz.symm).symm

#print axioms col_move_list
#print axioms row_move_list
#print axioms col_conj
#print axioms row_conj
#print axioms central_word
end SFTDimension.SteinbergCentral
