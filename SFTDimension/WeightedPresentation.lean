import SFTDimension.MergeRouteAction
import SFTDimension.StreamAction

/-! The exact weighted polynomial presentation of the actual integral
dimension module of a private unit subdivision. Private vertices require
no generators: each collapses to a delayed terminal vertex. -/

namespace SFTDimension.WeightedPresentation
open Whitehead PresentationModel Stream Rectangle MergeRouteAction UnitPhase PrivateUnit Bipartite Dim
open Lean.Grind AddCommMonoid AddCommGroup
noncomputable section

variable {V X : Space} {n : Nat}
def extendBasis (B : Basis V n) (w : Fin n → X) : Hom V X :=
  Classical.choose (B.extend X w)
theorem extendBasis_gen (B : Basis V n) (w : Fin n → X) (i : Fin n) :
    extendBasis B w (B.gen i)=w i :=
  Classical.choose_spec (B.extend X w) i

variable {d : Nat} {α : Type} {E : α → Edge d} (D : Data E)

def e (i : Fin d) : M d := (basis (Z d)).gen i

def u (v : Vertex E) : free D.graph :=
  (basis D.graph).gen (D.V.name v)

def expand : Hom (M d) (free D.graph) :=
  extendBasis (basis (Z d)) (fun i => u D (.orig i))

def collapse : Vertex E → M d
  | .orig i => e i
  | .interior p _ => (M d).power ((E p.letter).extra+1-p.offset) (e (E p.letter).dst)

def compress : Hom (free D.graph) (M d) :=
  extendBasis (basis D.graph) (fun j => collapse (D.V.read j))

def select : Hom (free D.graph) (M d) :=
  extendBasis (basis D.graph) (fun j => match D.V.read j with
    | .orig i => e i
    | .interior _ _ => 0)

@[simp] theorem expand_gen (i : Fin d) : expand D (e i)=u D (.orig i) :=
  extendBasis_gen (basis (Z d)) _ i
@[simp] theorem compress_gen (v : Vertex E) : compress D (u D v)=collapse v := by
  unfold u compress
  rw [extendBasis_gen,D.V.right]
@[simp] theorem select_orig (i : Fin d) : select D (u D (.orig i))=e i := by
  unfold select u
  rw [extendBasis_gen,D.V.right]
@[simp] theorem select_interior (p : Phase E) (hp : 0<p.offset) :
    select D (u D (.interior p hp))=0 := by
  unfold select u
  rw [extendBasis_gen,D.V.right]

theorem compress_expand : (compress D).comp (expand D)=Hom.ident (M d) := by
  apply (basis (Z d)).unique
  intro i
  change compress D (expand D (e i))=e i
  rw [expand_gen,compress_gen]
  rfl

theorem retract (x : M d) : compress D (expand D x)=x :=
  congrArg (fun (f : Hom (M d) (M d)) => f x) (compress_expand D)

-- Polynomial elimination of the private chain.
theorem collapse_interior (p : Phase E) (hp : 0<p.offset) :
    collapse (.interior p hp)=(M d).t (collapse (dst p)) := by
  by_cases hl : p.offset < (E p.letter).extra
  · have dstEq : dst p = Vertex.interior
        ⟨p.letter,p.offset+1,Nat.succ_le_of_lt hl⟩ (Nat.zero_lt_succ _) := dif_pos hl
    rw [dstEq]
    change (M d).power ((E p.letter).extra+1-p.offset) _ =
      (M d).t ((M d).power ((E p.letter).extra+1-(p.offset+1)) _)
    rw [show (E p.letter).extra+1-p.offset=(E p.letter).extra+1-(p.offset+1)+1 by omega]
    rfl
  · have hl' : p.offset=(E p.letter).extra := by have := p.bound; omega
    unfold dst
    rw [dif_neg hl]
    simp only [collapse,hl',Nat.add_sub_cancel_left,Space.power_succ]
    rfl

def relation : Hom (M d) (M d) :=
  (compress D).comp ((delta D.graph).comp (expand D))

def quotientMap : Hom (M d) (limit D.graph) :=
  (quotient D.graph).comp (expand D)

theorem relation_orig (i : Fin d) :
    compress D ((delta D.graph) (u D (.orig i)))=relation D (e i) := by
  unfold relation
  rw [Hom.comp_fn,Hom.comp_fn,expand_gen]

theorem relation_interior (p : Phase E) (hp : 0<p.offset) :
    compress D ((delta D.graph) (u D (.interior p hp)))=0 := by
  have he : u D (.interior p hp) = seed D.graph (unitVec (D.V.name (.interior p hp))) := rfl
  rw [he,delta_seed]
  unfold Data.graph
  rw [PrivateUnit.interior_row D.V D.N]
  change compress D (u D (.interior p hp) + -((free D.graph).t (u D (dst p))))=0
  rw [(compress D).add,(compress D).neg,(compress D).time,compress_gen,compress_gen]
  rw [collapse_interior,add_neg_cancel]

theorem relation_commute :
    (compress D).comp (delta D.graph)=(relation D).comp (select D) := by
  apply (basis D.graph).unique
  intro j
  rw [←D.V.left j]
  cases h : D.V.read j with
  | orig i =>
    change compress D ((delta D.graph) (u D (.orig i)))=relation D (select D (u D (.orig i)))
    rw [select_orig,relation_orig]
  | interior p hp =>
    change compress D ((delta D.graph) (u D (.interior p hp)))=relation D (select D (u D (.interior p hp)))
    rw [select_interior,Hom.zero,relation_interior]

theorem quotient_origin (i : Fin d) :
    quotientMap D (e i)=D.gen 0 i := by
  unfold quotientMap
  rw [Hom.comp_fn,expand_gen]
  rfl
theorem quotient_power (k : Nat) (i : Fin d) :
    quotientMap D ((M d).power k (e i))=D.gen k i := by
  rw [(quotientMap D).power,quotient_origin]
  induction k with
  | zero => rfl
  | succ k ih => rw [Space.power_succ,ih,D.gen_succ]; rfl

theorem quotient_commute :
    (quotientMap D).comp (compress D)=quotient D.graph := by
  apply (basis D.graph).unique
  intro j
  rw [←D.V.left j]
  cases h : D.V.read j with
  | orig i =>
    change quotientMap D (compress D (u D (.orig i)))=_ 
    rw [compress_gen]
    exact quotient_origin D i
  | interior p hp =>
    change quotientMap D (compress D (u D (.interior p hp))) =
      stage D.graph 0 (unitVec (D.V.name (.interior p hp)))
    rw [compress_gen]
    change quotientMap D ((M d).power _ (e (E p.letter).dst))=_
    rw [quotient_power]
    unfold Data.gen Data.graph
    rw [PrivateUnit.interior_stage D.V D.N]
    simp only [Nat.zero_add]

theorem normalized : Delayed 1 (relation D) := by
  intro x
  obtain ⟨z,hz⟩ := (presentation D.graph).normalized (expand D x)
  change (delta D.graph) (expand D x)-expand D x=(free D.graph).power 1 z at hz
  refine ⟨compress D z,?_⟩
  have h := congrArg (fun (x : free D.graph)=>compress D x) hz
  change compress D ((delta D.graph) (expand D x)-expand D x)=compress D ((free D.graph).power 1 z) at h
  rw [(compress D).sub,(compress D).power,retract] at h
  exact h

theorem relation_inj : Function.Injective (relation D) := by
  intro x y he
  have z : ∀ h, Cong h x y := by
    intro h
    apply cancel_cong (normalized D)
    rw [he]
    exact Cong.refl h _
  apply PresentationModel.ext
  intro n
  funext i
  obtain ⟨v,hv⟩ := z (n+1)
  have hc := congrArg (fun (x : M d) => x.atN n i) hv
  change (x-y).atN n i=((M d).power (n+1) v).atN n i at hc
  rw [Stream.power_at,if_neg (by omega)] at hc
  change x.atN n i + -y.atN n i=0 at hc
  omega

theorem quotient_onto : Function.Surjective (quotientMap D) := by
  intro y
  obtain ⟨x,hx⟩ := (presentation D.graph).onto y
  refine ⟨compress D x,?_⟩
  exact (congrArg (fun (f : Hom (free D.graph) (limit D.graph))=>f x) (quotient_commute D)).trans hx

theorem quotient_exact (x : M d) :
    quotientMap D x=0 ↔ ∃ z, relation D z=x := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := ((presentation D.graph).exactAt (expand D x)).mp h
    refine ⟨select D z,?_⟩
    rw [←show compress D ((delta D.graph) z) = relation D (select D z) from
      congrArg (fun (f : Hom (free D.graph) (M d))=>f z) (relation_commute D)]
    change (delta D.graph) z = expand D x at hz
    rw [hz,retract]
  · rintro ⟨z,rfl⟩
    change quotientMap D (compress D ((delta D.graph) (expand D z)))=0
    rw [show quotientMap D (compress D ((delta D.graph) (expand D z))) =
      quotient D.graph ((delta D.graph) (expand D z)) from
      congrArg (fun (f : Hom (free D.graph) (limit D.graph))=>f ((delta D.graph) (expand D z))) (quotient_commute D)]
    exact (presentation D.graph).kill _

/-- The weighted, unexpanded polynomial module presents the actual
dimension group of the unit-time edge shift, with the original vertex
generator at stage zero. The statement allows singular operators and
nonessential graphs. -/
def weighted : Presentation (M d) (limit D.graph) := {
  F := relation D
  π := quotientMap D
  inj := relation_inj D
  onto := quotient_onto D
  exactAt := quotient_exact D
  normalized := normalized D }

theorem seed_zero {n : Nat} (B : Mat n n) :
    seed B (fun _=>0)=0 := by
  apply PresentationModel.ext
  intro k
  exact (B.pow (k-0)).zero

theorem seed_sum {n : Nat} (B : Mat n n) (l : List (Vec n)) :
    seed B (fun i=>(l.map (fun v=>v i)).sum) = (l.map (seed B)).sum := by
  induction l with
  | nil => exact seed_zero B
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,seed_add,ih]

theorem hom_sum {V X : Space} (f : Hom V X) (l : List V) :
    f l.sum=(l.map f).sum := by
  induction l with
  | nil => exact f.zero
  | cons a l ih => simp only [List.map_cons,List.sum_cons,f.add,ih]

theorem compress_first (a : α) :
    (M d).t (collapse (dst (first E a))) =
      (M d).power ((E a).extra+1) (e (E a).dst) := by
  by_cases z : (E a).extra=0
  · have eq : dst (first E a)=.orig (E a).dst := by unfold dst; exact dif_neg (by simp [UnitPhase.first,z])
    rw [eq,z]
    rfl
  · let p : Phase E := ⟨a,1,by omega⟩
    have eq : dst (first E a)=.interior p (by dsimp [p]; omega) := by
      unfold dst
      rw [dif_pos (by dsimp [UnitPhase.first]; omega)]
      rfl
    rw [eq]
    change (M d).t ((M d).power ((E a).extra+1-1) (e (E a).dst))=_
    rw [Nat.add_sub_cancel]
    rfl

theorem compress_summand (i : Fin d) (j : Fin D.N.size) :
    (M d).t (compress D (seed D.graph (PrivateUnit.summand D.V D.N i j))) =
      if (D.N.read j).offset=0 ∧ i=(E (D.N.read j).letter).src then
        (M d).power ((E (D.N.read j).letter).extra+1) (e (E (D.N.read j).letter).dst) else 0 := by
  have eq : D.V.name (.orig i)=PrivateUnit.s D.V D.N j ↔
      (D.N.read j).offset=0 ∧ i=(E (D.N.read j).letter).src := by
    unfold PrivateUnit.s
    rw [D.V.name_eq_iff,PrivateUnit.orig_src_iff]
  unfold PrivateUnit.summand
  by_cases h : D.V.name (.orig i)=PrivateUnit.s D.V D.N j
  · have hg := eq.mp h
    simp only [if_pos h,if_pos hg]
    have ep : D.N.read j=first E (D.N.read j).letter := Phase.ext rfl hg.1
    change (M d).t (compress D (u D (dst (D.N.read j))))=_
    rw [compress_gen]
    conv => lhs; rw [ep]
    exact compress_first _
  · rw [if_neg h,if_neg (fun g=>h (eq.mpr g)),seed_zero,Hom.zero]
    exact (M d).tMap.zero

/-- This is exactly the weighted relation eᵢ − Σ t^length eⱼ:
the polynomial coefficient of each arrow is +1 regardless of its
length, and repeated parallel arrows contribute separately. -/
theorem weighted_relation (i : Fin d) :
    relation D (e i) = e i - ((List.finRange D.N.size).map (fun j =>
      if (D.N.read j).offset=0 ∧ i=(E (D.N.read j).letter).src then
        (M d).power ((E (D.N.read j).letter).extra+1)
          (e (E (D.N.read j).letter).dst) else 0)).sum := by
  rw [←relation_orig]
  change compress D ((delta D.graph) (seed D.graph (unitVec (D.V.name (.orig i)))))=_
  rw [delta_seed]
  change compress D (seed (PrivateUnit.graph D.V D.N) (unitVec (D.V.name (.orig i))) +
    -push (seed (PrivateUnit.graph D.V D.N) (PrivateUnit.graph D.V D.N
      (unitVec (D.V.name (.orig i))))))=_
  rw [PrivateUnit.original_row D.V D.N]
  change compress D (u D (.orig i) + -((free D.graph).t (seed D.graph
    (fun k => (((List.finRange D.N.size).map (PrivateUnit.summand D.V D.N i)).map (fun v=>v k)).sum))))=_
  rw [(compress D).add,(compress D).neg,(compress D).time,compress_gen]
  change e i + -((M d).t (compress D (seed D.graph _)))=_
  rw [seed_sum,hom_sum]
  change e i + -((M d).tMap (((List.finRange D.N.size).map (PrivateUnit.summand D.V D.N i)).map (seed D.graph) |>.map (compress D) |>.sum))=_
  rw [hom_sum,sub_eq_add_neg]
  apply congrArg (fun z : M d => e i + -z)
  simp only [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  exact compress_summand D i j

#print axioms weighted
#print axioms weighted_relation
end
end SFTDimension.WeightedPresentation
