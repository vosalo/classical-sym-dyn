import SFTDimension.SteinbergCentral

/-! Split constant kernel of the stable Steinberg group. The high
fibre after killing the exact constant words is proved equivalent to
the genuine relative kernel before killing them. This uses the checked
spare-coordinate centrality theorem, not an external K2 comparison. -/
namespace SFTDimension.SteinbergSplitKernel
open LayerSymbol LayerSymbol.Poly Laws Kernel StableSteinberg SteinbergLabels SteinbergCentral

variable {cut : Option Nat} {b : Bool} {n : Nat}

/-- Evaluation at t=0 on the generators. -/
def zerow : W Nat → W Nat
  | .one => 1
  | .e i j p s => if p=0 then .e i j p s else 1
  | .mul x y => zerow x*zerow y

theorem zerow_const (x : W Nat) : Const (zerow x) := by
  induction x with
  | one => trivial
  | e i j p s =>
    rw [zerow]
    split
    · exact (by assumption : p=0)
    · trivial
  | mul x y hx hy => exact ⟨hx,hy⟩

theorem zerow_of_const {x : W Nat} (h : Const x) : zerow x=x := by
  induction x with
  | one => rfl
  | e i j p s => exact if_pos h
  | mul x y hx hy => change zerow x*zerow y=x*y; rw [hx h.1,hy h.2]

theorem zerow_inv (x : W Nat) : zerow x⁻¹=(zerow x)⁻¹ := by
  induction x with
  | one => rfl
  | e i j p s =>
    change zerow (.e i j p (!s))=(zerow (.e i j p s))⁻¹
    simp only [zerow]
    split <;> rfl
  | mul x y hx hy =>
    change zerow y⁻¹*zerow x⁻¹=(zerow y)⁻¹*(zerow x)⁻¹
    rw [hx,hy]

theorem gs_zerow (x : W Nat) : gs cut b (zerow x) = gs cut b (zerow x) := rfl

/-- The zero evaluation of a relation fits in any truncation. This
also constructs the section from the constant degree-zero group. -/
theorem zerow_rel {x y : W Nat} (h : SR cut b x y) (cut' : Option Nat) :
    SR cut' b (zerow x) (zerow y) := by
  induction h with
  | r => exact .r _
  | assoc => exact .assoc _ _ _
  | one_mul => exact .one_mul _
  | mul_one => exact .mul_one _
  | diag i p s =>
    rw [zerow]
    split
    · exact .diag _ _ _
    · exact .r _
  | inverse i j p s =>
    apply gs_eq.mp
    change gs cut' b (zerow (.e i j p s)) * gs cut' b (zerow (.e i j p (!s))) = 1
    by_cases h : p=0
    · simp only [zerow,if_pos h]
      exact gs_eq.mpr (.inverse _ _ _ _)
    · simp only [zerow,if_neg h,gs_one,mul_one]
  | commute i j k l p q s t ij kl il jk =>
    apply gs_eq.mp
    change gs cut' b (zerow (.e i j p s)) * gs cut' b (zerow (.e k l q t)) =
      gs cut' b (zerow (.e k l q t)) * gs cut' b (zerow (.e i j p s))
    by_cases hp : p=0 <;> by_cases hq : q=0
    · simp only [zerow,if_pos hp,if_pos hq]
      exact gs_eq.mpr (.commute _ _ _ _ _ _ _ _ ij kl il jk)
    · simp only [zerow,if_pos hp,if_neg hq,gs_one,mul_one,one_mul]
    · simp only [zerow,if_neg hp,if_pos hq,gs_one,mul_one,one_mul]
    · simp only [zerow,if_neg hp,if_neg hq,gs_one,mul_one]
  | chain i j k p q s t ij jk ik =>
    apply gs_eq.mp
    change gs cut' b (zerow (.e i j p s)) * gs cut' b (zerow (.e j k q t)) =
      gs cut' b (zerow (.e i k (p+q) (xor s t))) * (gs cut' b (zerow (.e j k q t)) * gs cut' b (zerow (.e i j p s)))
    by_cases hp : p=0 <;> by_cases hq : q=0
    · simp only [zerow,if_pos hp,if_pos hq,if_pos (show p+q=0 by omega)]
      exact gs_eq.mpr (.chain _ _ _ _ _ _ _ ij jk ik)
    · simp only [zerow,if_pos hp,if_neg hq,if_neg (show p+q≠0 by omega),gs_one,mul_one,one_mul]
    · simp only [zerow,if_neg hp,if_pos hq,if_neg (show p+q≠0 by omega),gs_one,mul_one,one_mul]
    · simp only [zerow,if_neg hp,if_neg hq,if_neg (show p+q≠0 by omega),gs_one,mul_one]
  | high i j p s n c hp =>
    rw [zerow,if_neg (show p≠0 by omega)]
    exact .r _
  | const e C H => rw [zerow_of_const C]; exact .const e C H
  | sym _ ih => exact .sym ih
  | trans _ _ hx hy => exact .trans hx hy
  | mul _ _ hx hy => exact .mul hx hy

def zeroMap (cut' : Option Nat) : G Nat cut b → G Nat cut' b :=
  Quotient.lift (fun x=>gs cut' b (zerow x)) (fun _ _ h=>gs_eq.mpr (zerow_rel h cut'))

theorem zeroMap_mul (cut' : Option Nat) (x y : G Nat cut b) : zeroMap cut' (x*y)=zeroMap cut' x*zeroMap cut' y := by
  induction x using Quotient.ind
  induction y using Quotient.ind
  rfl

theorem zeroMap_inv (cut' : Option Nat) (x : G Nat cut b) : zeroMap cut' x⁻¹=(zeroMap cut' x)⁻¹ := by
  refine Quotient.inductionOn x ?_
  intro x
  change gs cut' b (zerow x⁻¹) = gs cut' b (zerow x)⁻¹
  rw [zerow_inv]

theorem zeroMap_one (cut' : Option Nat) : zeroMap (cut:=cut) (b:=b) cut' 1 = 1 := rfl

theorem zeroMap_idem (cut' cut'' : Option Nat) (x : G Nat cut b) :
    zeroMap cut'' (zeroMap cut' x)=zeroMap cut'' x := by
  refine Quotient.inductionOn x ?_
  intro x
  change gs cut'' b (zerow (zerow x))=gs cut'' b (zerow x)
  rw [zerow_of_const (zerow_const x)]

/-- The constant subgroup of each presented group is isomorphic to
the degree-zero Steinberg presentation; the endomorphism is split. -/
theorem zeroMap_split (x : G Nat (some 0) b) : zeroMap (some 0) (zeroMap cut x)=x := by
  rw [zeroMap_idem]
  refine Quotient.inductionOn x ?_
  intro x
  apply gs_eq.mpr
  induction x with
  | one => exact .r _
  | e i j p s =>
    rw [zerow]
    split
    · exact .r _
    · exact (SR.high i j p s 0 rfl (by omega)).sym
  | mul x y hx hy => exact .mul hx hy

/-- Exact degree-zero action of a word is its zero evaluation. -/
theorem zerow_act0 (x : W Nat) (v : V Nat) (i : Nat) : (zerow x).act v i 0 = x.act v i 0 := by
  induction x generalizing v i with
  | one => rfl
  | e a c p s =>
    rw [zerow]
    split
    · rfl
    · simp [W.act,show ¬p≤0 by omega]
  | mul x y hx hy =>
    change (zerow x).act ((zerow y).act v) i 0=x.act (y.act v) i 0
    rw [hx]
    apply same_act x (n:=0) _ i 0 (Nat.le_refl 0)
    intro a p hp
    have E : p=0 := by omega
    subst p
    exact hy v a

def shiftV (v : V Nat) (p : Nat) : V Nat := fun i q=>v i (p+q)

theorem const_shift {x : W Nat} (h : Const x) (v : V Nat) (p : Nat) :
    x.act (shiftV v p)=shiftV (x.act v) p := by
  induction x generalizing v with
  | one => rfl
  | e i j q s =>
    have e : q=0 := h
    subst q
    funext a d; simp [W.act,shiftV]
  | mul x y hx hy =>
    change x.act (y.act (shiftV v p))=shiftV (x.act (y.act v)) p
    rw [hy h.2,hx h.1]

theorem zerow_identity {x : W Nat} (h : MatrixIdentity cut x) : ∀ v, (zerow x).act v=v := by
  intro v; funext i p
  have E := congrArg (fun w : V Nat=>w i 0) (const_shift (zerow_const x) v p)
  change (zerow x).act (shiftV v p) i 0 = (zerow x).act v i (p+0) at E
  rw [Nat.add_zero,zerow_act0] at E
  cases cut
  · rw [h] at E
    exact E.symm
  · have H := h (shiftV v p) i 0 (Nat.zero_le _)
    rw [H] at E
    exact E.symm

theorem const_inv {x : W Nat} (h : Const x) : Const x⁻¹ := by
  induction x with
  | one => exact h
  | e => exact h
  | mul x y hx hy => exact ⟨hy h.2,hx h.1⟩

theorem const_exact_inv {x : W Nat} (h : ∀ v, x.act v=v) : ∀ v, x⁻¹.act v=v := by
  intro v
  exact ((h (x⁻¹.act v)).symm.trans (act_rev x v))

/-- Any exact constant word represents a central element before
killing constants; no assumption on K2's order. -/
theorem const_central {x : W Nat} (h : ∀ v, x.act v=v) (y : G Nat cut b) : gs cut b x*y=y*gs cut b x := by
  refine Quotient.inductionOn y ?_
  intro y
  apply central_word (cut:=cut) (b:=b) (x:=x) _ y
  cases cut
  · exact h
  · intro v i p hp; rw [h]

#print axioms zerow_rel
#print axioms zeroMap_split
#print axioms zerow_identity
#print axioms const_central

/-- The kernel from the constant coefficient ring. -/
def ConstKernel (x : W Nat) : Prop := Const x ∧ ∀ v, x.act v=v

theorem ConstKernel.one : ConstKernel 1 := ⟨True.intro,fun _=>rfl⟩

theorem ConstKernel.mul {x y : W Nat} (h : ConstKernel x) (g : ConstKernel y) : ConstKernel (x*y) :=
  ⟨⟨h.1,g.1⟩,fun v=>by rw [act_mul,h.2,g.2]⟩

theorem ConstKernel.inv {x : W Nat} (h : ConstKernel x) : ConstKernel x⁻¹ := ⟨const_inv h.1,const_exact_inv h.2⟩

/-- Turning on the extra flag does exactly kill the central constant
kernel, not any larger unexplained collection of elements. -/
theorem allow_const {x y : W Nat} (h : SR cut false x y) : SR cut true x y := by
  induction h with
  | r => exact .r _
  | assoc => exact .assoc _ _ _
  | one_mul => exact .one_mul _
  | mul_one => exact .mul_one _
  | diag => exact .diag _ _ _
  | inverse => exact .inverse _ _ _ _
  | commute => exact .commute _ _ _ _ _ _ _ _ (by assumption) (by assumption) (by assumption) (by assumption)
  | chain => exact .chain _ _ _ _ _ _ _ (by assumption) (by assumption) (by assumption)
  | high => exact .high _ _ _ _ _ (by assumption) (by assumption)
  | const e => contradiction
  | sym _ ih => exact .sym ih
  | trans _ _ ih ih' => exact .trans ih ih'
  | mul _ _ ih ih' => exact .mul ih ih'

def kill : G Nat cut false → G Nat cut true := Quotient.lift (fun x=>gs cut true x) (fun _ _ h=>gs_eq.mpr (allow_const h))

theorem kill_mul (x y : G Nat cut false) : kill (x*y)=kill x*kill y := by
  induction x using Quotient.ind; induction y using Quotient.ind; rfl

theorem kill_inv (x : G Nat cut false) : kill x⁻¹=(kill x)⁻¹ := by
  induction x using Quotient.ind; rfl

theorem kill_one : kill (cut:=cut) 1=1 := rfl

private theorem const_same {x y : W Nat} (h : SR cut false x y) :
    ∃ c, ConstKernel c ∧ gs cut false x=gs cut false c*gs cut false y :=
  ⟨1,ConstKernel.one,by change _=1*_; rw [one_mul]; exact gs_eq.mpr h⟩

/-- The exact equality statement for quotienting by the constant
kernel, proved by induction over the presented relations and the
checked stable centrality. -/
theorem const_difference {x y : W Nat} (h : SR cut true x y) :
    ∃ c, ConstKernel c ∧ gs cut false x=gs cut false c*gs cut false y := by
  induction h with
  | r => exact const_same (.r _)
  | assoc => exact const_same (.assoc _ _ _)
  | one_mul => exact const_same (.one_mul _)
  | mul_one => exact const_same (.mul_one _)
  | diag => exact const_same (.diag _ _ _)
  | inverse => exact const_same (.inverse _ _ _ _)
  | commute => exact const_same (.commute _ _ _ _ _ _ _ _ (by assumption) (by assumption) (by assumption) (by assumption))
  | chain => exact const_same (.chain _ _ _ _ _ _ _ (by assumption) (by assumption) (by assumption))
  | high => exact const_same (.high _ _ _ _ _ (by assumption) (by assumption))
  | const e C H => exact ⟨_,⟨C,H⟩,by change _=_*1; rw [mul_one]⟩
  | sym _ ih =>
    obtain ⟨c,C,e⟩:=ih
    refine ⟨c⁻¹,C.inv,?_⟩
    rw [gs_inv,e,←assoc,left_inv,one_mul]
  | trans _ _ ih ih' =>
    obtain ⟨c,C,e⟩:=ih
    obtain ⟨a,A,f⟩:=ih'
    exact ⟨c*a,C.mul A,by rw [e,f,gs_mul,assoc]⟩
  | mul _ _ ih ih' =>
    obtain ⟨c,C,e⟩:=ih
    obtain ⟨a,A,f⟩:=ih'
    refine ⟨c*a,C.mul A,?_⟩
    rw [gs_mul,gs_mul,gs_mul,e,f]
    simp only [assoc]
    rw [pass (const_central A.2 _).symm]

/-- Reverse direction of the same quotient assertion. -/
theorem equal_of_const_difference {x y c : W Nat} (C : ConstKernel c)
    (h : gs cut false x=gs cut false c*gs cut false y) : SR cut true x y := by
  apply gs_eq.mp
  have E := congrArg (kill (cut:=cut)) h
  rw [kill_mul] at E
  change gs cut true x=gs cut true c*gs cut true y at E
  have H : gs cut true c=1 := gs_eq.mpr (.const rfl C.1 C.2)
  rw [H,one_mul] at E
  exact E

/-- A direct formulation of polynomial homotopy invariance: every
stable polynomial Steinberg class with identity matrix is a class
coming from the constant kernel. -/
def HomotopyKernel : Prop := ∀ x : W Nat, (∀ v, x.act v=v) →
    ∃ c, ConstKernel c ∧ gs none false x=gs none false c

theorem homotopy_iff : PolynomialHomotopy ↔ HomotopyKernel := by
  constructor
  · intro H x E
    obtain ⟨c,C,h⟩:=const_difference (H x 1 E)
    exact ⟨c,C,by rw [gs_one,mul_one] at h; exact h⟩
  · intro H x y E
    have X : ∀ v, (x*y⁻¹).act v=v := by
      intro v; rw [act_mul,E,act_rev]
    obtain ⟨c,C,e⟩:=H _ X
    apply equal_of_const_difference C
    apply cancel (c:=gs none false y⁻¹)
    rw [gs_mul] at e
    rw [e,gs_inv,assoc,right_inv,mul_one]

/-- Matrix identity in the truncated ordinary Steinberg quotient. -/
def rawHigh (n : Nat) : G Nat (some n) false → Prop := Quotient.lift (JetAny n) (fun _ _ h=>by
  apply propext
  constructor
  · intro j v a p hp
    exact (agree (SR.toRel h) v a p hp).symm.trans (j v a p hp)
  · intro j v a p hp
    exact (agree (SR.toRel h) v a p hp).trans (j v a p hp))

/-- Honest relative K2, with no constant identities killed in the
ambient stable Steinberg presentation. It is the identity-matrix
kernel intersected with the kernel of evaluation at zero. -/
abbrev RelativeK2 (n : Nat) := {q : G Nat (some n) false // rawHigh n q ∧ zeroMap (some n) q=1}

theorem rawHigh_kill (q : G Nat (some n) false) : rawHigh n q ↔ stIsHigh n (kill q) := by
  refine Quotient.inductionOn q ?_
  intro x; rfl

def relativeToHigh (q : RelativeK2 n) : StHigh n := ⟨kill q.val,(rawHigh_kill q.val).mp q.property.1⟩

/-- No two elements of the relative kernel become identified upon
killing constants: evaluation at zero detects the constant difference. -/
theorem relativeToHigh_inj : Function.Injective (@relativeToHigh n) := by
  intro q r equal
  apply Subtype.ext
  have Q := q.property.2
  have R := r.property.2
  have E : kill q.val=kill r.val := congrArg Subtype.val equal
  revert Q R E
  refine Quotient.inductionOn q.val ?_
  intro x
  refine Quotient.inductionOn r.val ?_
  intro y Q R E
  obtain ⟨c,C,e⟩:=const_difference (gs_eq.mp E)
  have Ez := congrArg (zeroMap (some n)) e
  change zeroMap (some n) (gs (some n) false x)=1 at Q
  change zeroMap (some n) (gs (some n) false y)=1 at R
  rw [zeroMap_mul,Q,R,mul_one] at Ez
  change 1=gs (some n) false (zerow c) at Ez
  rw [zerow_of_const C.1] at Ez
  rw [←Ez,one_mul] at e
  exact e

/-- Every high matrix-identity class modulo constants has a
representative in the honest relative kernel, obtained by dividing
out the zero evaluation of any representative word. -/
theorem relativeToHigh_onto (q : StHigh n) : ∃ r : RelativeK2 n, relativeToHigh r=q := by
  have H := q.property
  have E : ∃ r : RelativeK2 n,(relativeToHigh r).val=q.val := by
    revert H
    refine Quotient.inductionOn q.val ?_
    intro x h
    have hx : JetAny n x := h
    let z := zerow x
    have C : ConstKernel z := ⟨zerow_const x,zerow_identity (cut:=some n) hx⟩
    let w := x*z⁻¹
    have W : rawHigh n (gs (some n) false w) := by
      change JetAny n w
      intro v i p hp
      change x.act (z⁻¹.act v) i p=v i p
      rw [const_exact_inv C.2]
      exact hx v i p hp
    have Z : zeroMap (some n) (gs (some n) false w)=1 := by
      change zeroMap (some n) (gs (some n) false x*(gs (some n) false z)⁻¹)=1
      rw [zeroMap_mul,zeroMap_inv]
      change gs (some n) false z * (gs (some n) false (zerow z))⁻¹=1
      rw [zerow_of_const C.1,right_inv]
    refine ⟨⟨_,W,Z⟩,?_⟩
    change gs (some n) true w=gs (some n) true x
    have e : gs (some n) true z=1 := gs_eq.mpr (.const rfl C.1 C.2)
    change gs (some n) true x*(gs (some n) true z)⁻¹=gs (some n) true x
    rw [e,←inv_unique (mul_one (1:G Nat (some n) true)),mul_one]
  obtain ⟨r,e⟩:=E
  exact ⟨r,Subtype.ext e⟩

/-- Thus the external cardinality assumption can be placed on the
ordinary relative K2 group, not on a newly invented quotient. -/
structure RelativeOrder (n : Nat) where
  map : RelativeK2 n → Fin (RelativeCardinality.size n)
  onto : ∀ i, ∃ q, map q=i

noncomputable def K2Order_of_relative (K : RelativeOrder n) : K2Order n := by
  classical
  let inverse (q : StHigh n) : RelativeK2 n := Classical.choose (relativeToHigh_onto q)
  have right (q : StHigh n) : relativeToHigh (inverse q)=q := Classical.choose_spec (relativeToHigh_onto q)
  have left (r : RelativeK2 n) : inverse (relativeToHigh r)=r := relativeToHigh_inj (right _)
  exact ⟨fun q=>K.map (inverse q),fun i=>by
    obtain ⟨r,h⟩:=K.onto i
    exact ⟨relativeToHigh r,by change K.map (inverse (relativeToHigh r))=i; rw [left,h]⟩⟩

theorem fullOrder_of_classical_inputs (H : HomotopyKernel) (T : Triple (Fin d)) (n : Nat)
    (K : ∀ k, 0<k → k≤n → Nonempty (RelativeOrder k)) : RelativeRankDescent.StableFullOrder T n := by
  apply fullOrder_of_K2 (homotopy_iff.mpr H)
  intro k kp kn
  obtain ⟨o⟩:=K k kp kn
  exact ⟨K2Order_of_relative o⟩

#print axioms const_difference
#print axioms homotopy_iff
#print axioms relativeToHigh_inj
#print axioms relativeToHigh_onto
#print axioms fullOrder_of_classical_inputs
end SFTDimension.SteinbergSplitKernel
