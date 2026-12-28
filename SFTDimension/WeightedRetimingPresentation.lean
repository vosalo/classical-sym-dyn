import SFTDimension.WeightedCountPresentation
import SFTDimension.RetimingAction
import SFTDimension.StreamFlatten

/-! Legal vertex recutting acts diagonally on the exact polynomial
module, with the opposite displacement in the inverse dimension chart.
The diagonal maps below need not be invertible over Z[t]. -/
namespace SFTDimension.WeightedPresentation
open Whitehead PresentationModel Stream Rectangle MergeRouteAction UnitPhase PrivateUnit Bipartite Dim Retiming
open Lean.Grind AddCommMonoid AddCommGroup
noncomputable section

variable {d : Nat} (a : Fin d → Nat)

def scaleEval (x : M d) : M d :=
  bundle (fun i=>T.power (a i) (get i x))

theorem scaleEval_coeff (x : M d) (i : Fin d) (n : Nat) :
    (scaleEval a x).atN n i = if a i ≤ n then x.atN (n-a i) i else 0 := by
  change (T.power (a i) (get i x)).atN n 0=_
  rw [power_at]; rfl

def scale : Hom (M d) (M d) := {
  fn := scaleEval a
  add := by
    intro x y
    apply PresentationModel.ext; intro n; funext i
    change (scaleEval a (x+y)).atN n i=(scaleEval a x).atN n i+(scaleEval a y).atN n i
    rw [scaleEval_coeff,scaleEval_coeff,scaleEval_coeff]
    split <;> rfl
  time := by
    intro x
    apply PresentationModel.ext; intro n; funext i
    change (scaleEval a ((M d).t x)).atN n i=((M d).t (scaleEval a x)).atN n i
    rw [scaleEval_coeff]
    cases n with
    | zero =>
      by_cases h : a i=0
      · rw [h]; rfl
      · rw [if_neg (by omega)]; rfl
    | succ n =>
      change _=(scaleEval a x).atN n i
      rw [scaleEval_coeff]
      by_cases le:a i≤n
      · rw [if_pos le,if_pos (by omega),show n+1-a i=n-a i+1 by omega]
        rfl
      · rw [if_neg le]
        by_cases le':a i≤n+1
        · rw [if_pos le',show n+1-a i=0 by omega]; rfl
        · rw [if_neg le'] }

theorem scale_coeff (x : M d) (i : Fin d) (n : Nat) :
    (scale a x).atN n i = if a i≤n then x.atN (n-a i) i else 0 := scaleEval_coeff a x i n

theorem scale_inj : Function.Injective (scale a) := by
  intro x y he
  apply PresentationModel.ext; intro n; funext i
  have E := congrArg (fun (x : M d)=>x.atN (n+a i) i) he
  change (scale a x).atN (n+a i) i=(scale a y).atN (n+a i) i at E
  simp only [scale_coeff,if_pos (show a i≤n+a i by omega),Nat.add_sub_cancel] at E
  exact E

theorem scale_gen (i : Fin d) :
    scale a (e i)=(M d).power (a i) (e i) := by
  apply PresentationModel.ext; intro n; funext j
  rw [scale_coeff,power_at]
  by_cases ij:i=j
  · subst j; rfl
  · by_cases h1:a i≤n <;> by_cases h2:a j≤n <;>
      simp only [h1,h2,if_true,if_false,e_coeff,ij,false_and]

variable {A : Counts d} {p : Cut d}
  (D : Data (lab A)) (J : Data (lab (p.table A)))
  (legal : p.Legal A) (good : Good A)
  (id : ∀ i, p.σ.act i=i) (off : ∀ i, p.u i=-(a i:Int))

include id off in
theorem retime_table (i j : Fin d) (m : Nat) :
    p.table A ⟨i,j,m⟩ =
      if 0 < (m:Int)+1+(a j:Int)-(a i:Int)
      then A ⟨i,j,((m:Int)+(a j:Int)-(a i:Int)).toNat⟩ else 0 := by
  have undo (v : Fin d) : p.σ.undo v=v := by
    have := p.σ.left v; rwa [id] at this
  have b : p.backLength ⟨i,j,m⟩=(m:Int)+1+(a j:Int)-(a i:Int) := by
    unfold Cut.backLength Edge.len
    rw [undo,undo,off,off]
    change (m:Int)+1+ -((a i:Int))- -((a j:Int))=_
    omega
  unfold Cut.table
  rw [b]
  split <;> rename_i h
  · rw [show p.pre ⟨i,j,m⟩=⟨i,j,((m:Int)+(a j:Int)-(a i:Int)).toNat⟩ by
      unfold Cut.pre
      rw [undo,undo,b]
      congr 1; omega]
  · rfl

include legal good off in
theorem no_shortened_zero (i j : Fin d) (m : Nat)
    (short : (m:Int)+1+(a i:Int)-(a j:Int)≤0) :
    A ⟨i,j,m⟩=0 := by
  have nz := good ⟨i,j,m⟩
  apply Int.le_antisymm _ nz
  apply Int.le_of_not_gt
  intro pos
  have h := legal _ pos
  unfold Cut.length Edge.len at h
  rw [off,off] at h
  change 0<(m:Int)+1+ -((a j:Int))- -((a i:Int)) at h
  omega

include legal good id off in
/-- The diagonal polynomial intertwining holds before quotienting,
even at the degree-zero boundary. Both signs in the exponent are
forced by the time-one geometric move. -/
theorem retime_relation :
    (scale a).comp (relation J)=(relation D).comp (scale a) := by
  apply (basis (Z d)).unique
  intro i
  change scale a (relation J (e i))=relation D (scale a (e i))
  rw [scale_gen,(relation D).power]
  apply PresentationModel.ext; intro n; funext j
  rw [scale_coeff,power_at]
  let gJ := p.good good
  by_cases hJ:a j<n
  · have eqJ : n-a j=(n-a j-1)+1 := by omega
    rw [if_pos (show a j≤n by omega),eqJ,weighted_coefficient_positive J _ _ _ gJ]
    by_cases hD:a i<n
    · have eqD : n-a i=(n-a i-1)+1 := by omega
      rw [if_pos (show a i≤n by omega),eqD,weighted_coefficient_positive D _ _ _ good,
        retime_table a id off,if_pos (by omega)]
      rw [show (((n-a j-1:Nat):Int)+(a j:Int)-(a i:Int)).toNat=n-a i-1 by omega]
    · rw [retime_table a id off,if_neg (by omega),Int.neg_zero]
      by_cases eq:a i=n
      · rw [if_pos (show a i≤n by omega),show n-a i=0 by omega,weighted_coefficient_zero D]
        exact (if_neg (by intro h; have := congrArg a h; omega)).symm
      · rw [if_neg (by omega)]
  · by_cases hD:a i<n
    · have eqD : n-a i=(n-a i-1)+1 := by omega
      rw [if_pos (show a i≤n by omega),eqD,weighted_coefficient_positive D _ _ _ good,
        no_shortened_zero a legal good off _ _ _ (by omega),Int.neg_zero]
      by_cases eq:a j=n
      · rw [if_pos (show a j≤n by omega),show n-a j=0 by omega,weighted_coefficient_zero J]
        exact if_neg (by intro h; have := congrArg a h; omega)
      · rw [if_neg (by omega)]
    · by_cases eqJ:a j=n <;> by_cases eqD:a i=n
      · simp only [if_pos (show a j≤n by omega),if_pos (show a i≤n by omega),show n-a j=0 by omega,
          show n-a i=0 by omega,weighted_coefficient_zero J,weighted_coefficient_zero D]
      · rw [if_pos (show a j≤n by omega),if_neg (show ¬a i≤n by omega),show n-a j=0 by omega,weighted_coefficient_zero J]
        exact if_neg (by intro h; have := congrArg a h; omega)
      · rw [if_neg (show ¬a j≤n by omega),if_pos (show a i≤n by omega),show n-a i=0 by omega,weighted_coefficient_zero D]
        exact (if_neg (by intro h; have := congrArg a h; omega)).symm
      · simp only [if_neg (show ¬a j≤n by omega),if_neg (show ¬a i≤n by omega)]

include good in
theorem dead_relation (i : Fin d) (dead : ∀ j n, A ⟨i,j,n⟩=0) :
    relation D (e i)=e i := by
  apply PresentationModel.ext; intro n; funext j
  cases n with
  | zero => rw [weighted_coefficient_zero,e_coeff]; simp
  | succ n =>
    rw [weighted_coefficient_positive D _ _ _ good,dead,Int.neg_zero,e_coeff]
    simp

include good in
theorem dead_quotient (i : Fin d) (dead : ∀ j n, A ⟨i,j,n⟩=0) :
    quotientMap D (e i)=0 := by
  rw [←dead_relation D good i dead]
  exact (weighted D).kill _

include id off in
theorem retime_dead (i : Fin d) (dead : ∀ j n, A ⟨i,j,n⟩=0) :
    ∀ j n, p.table A ⟨i,j,n⟩=0 := by
  intro j n
  rw [retime_table a id off]
  split
  · exact dead _ _
  · rfl

def inverseChart : Hom (limit J.graph) (limit D.graph) where
  fn := J.act D (p.code legal).flip
  add := (J.act_morphism D (p.code legal).flip).add
  time := (J.act_morphism D (p.code legal).flip).delay_eq

def forwardChart : Hom (limit D.graph) (limit J.graph) where
  fn := D.act J (p.code legal)
  add := (D.act_morphism J (p.code legal)).add
  time := (D.act_morphism J (p.code legal)).delay_eq

theorem chart_left (x : limit D.graph) :
    inverseChart D J legal (forwardChart D J legal x)=x :=
  D.act_left J (p.code legal) x
theorem chart_right (x : limit J.graph) :
    forwardChart D J legal (inverseChart D J legal x)=x :=
  D.act_right J (p.code legal) x

include good id off in
/-- The diagonal relation has the actual canonical inverse quotient
action, not just some algebraic isomorphism of its cokernels.
Every live vertex used here admits a bi-infinite cut; unused dummy
vertices may be retained and contribute zero. -/
theorem retime_quotient
    (cover : ∀ i : Fin d,
      (∃ (x : Point D.graph) (b : Letter A), starts (toSeq D.V D.N x) (a i) b ∧ b.edge.src=i) ∨
      (∀ j n, A ⟨i,j,n⟩=0)) :
    (inverseChart D J legal).comp (quotientMap J)=(quotientMap D).comp (scale a) := by
  apply (basis (Z d)).unique; intro i
  rw [Hom.comp_fn,Hom.comp_fn]
  change inverseChart D J legal (quotientMap J (e i)) = quotientMap D (scale a (e i))
  rw [scale_gen,quotient_power]
  rcases cover i with h|h
  · rw [quotient_origin]
    change J.act D (p.code legal).flip (J.gen 0 i)=D.gen (a i) i
    have e := D.retime_inverse_at p legal J i (a i) h (off i)
    rwa [id] at e
  · rw [dead_quotient J (p.good good) i (retime_dead a id off i h),Hom.zero]
    rw [←quotient_power,(quotientMap D).power,dead_quotient D good i h,Hom.zero]

#print axioms retime_relation
#print axioms retime_quotient
end
end SFTDimension.WeightedPresentation
