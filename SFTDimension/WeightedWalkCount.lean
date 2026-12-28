import SFTDimension.HubCofactor
import SFTDimension.HubChartSplit
import SFTDimension.ReturnPathMass
import SFTDimension.ReturnRenewal

/-! The first-edge recursion for arbitrary weighted, individually named
walks and its formal Neumann equation. Every duration is positive. -/
namespace SFTDimension.WeightedWalkCount
open Rectangle ReturnRenewal ReturnPathMass
variable {d n : Nat} {R : Counts d}

def Paths (R : Counts d) (i j : Fin d) (n : Nat) :=
  { w : List (Letter R) // Walk i j w ∧ length w=n }

def Pieces (R : Counts d) (i j : Fin d) (n : Nat) :=
  Σ k : Fin d, Σ l : Fin n,
    Fin (R ⟨i,k,n-1-l.val⟩).toNat × Paths R k j l.val

def join (_h : Good R) {i j : Fin d} (x : Pieces R i j (n+1)) :
    Paths R i j (n+1) := by
  let a : Letter R := ⟨⟨i,x.1,n-x.2.1.val⟩,x.2.2.1.val,by
    have e := x.2.2.1.isLt
    change x.2.2.1.val < (R ⟨i,x.1,n-x.2.1.val⟩).toNat at e
    omega⟩
  refine ⟨a::x.2.2.2.val,⟨rfl,x.2.2.2.property.1⟩,?_⟩
  change n-x.2.1.val+1+length x.2.2.2.val=n+1
  rw [x.2.2.2.property.2]
  have := x.2.1.isLt
  omega

theorem join_inj (h : Good R) {i j : Fin d} :
    Function.Injective (@join d n R h i j) := by
  rintro ⟨k,l,m,w⟩ ⟨k',l',m',w'⟩ he
  have E := List.cons.inj (congrArg Subtype.val he)
  have hk : k=k' := congrArg (fun x : Letter R=>x.edge.dst) E.1
  subst k'
  have hl : l=l' := by
    apply Fin.ext
    have e := congrArg (fun x : Letter R=>x.edge.extra) E.1
    change n-l.val=n-l'.val at e
    have := l.isLt
    have := l'.isLt
    omega
  subst l'
  have hm : m=m' := Fin.ext (congrArg (fun x : Letter R=>x.idx) E.1)
  subst m'
  have hw : w=w' := Subtype.ext E.2
  subst w'
  rfl

theorem join_surj (h : Good R) {i j : Fin d} :
    Function.Surjective (@join d n R h i j) := by
  rintro ⟨w,hw,hl⟩
  cases w with
  | nil => simp [length] at hl
  | cons a w =>
    have e : a.edge.extra+1+length w=n+1 := hl
    have ok : (length w)<n+1 := by omega
    let l : Fin (n+1) := ⟨length w,ok⟩
    have src : a.edge.src=i := hw.1
    have key : (⟨i,a.edge.dst,n-l.val⟩ : Edge d)=a.edge :=
      Edge.ext src.symm rfl (by dsimp [l]; omega)
    have mlt : a.idx < (R ⟨i,a.edge.dst,n-l.val⟩).toNat := by rw [key]; have := a.ok; omega
    refine ⟨⟨a.edge.dst,l,⟨a.idx,mlt⟩,⟨w,hw.2,rfl⟩⟩,?_⟩
    apply Subtype.ext
    apply congrArg (fun z : Letter R=>z::w)
    exact Letter.ext key rfl

#print axioms join_inj
#print axioms join_surj
end SFTDimension.WeightedWalkCount

namespace SFTDimension.WeightedWalkCount
open Rectangle ReturnRenewal ReturnPathMass
variable {d n : Nat} {R : Counts d}

def count (R : Counts d) (i j : Fin d) : Nat → Nat
 | 0 => if i=j then 1 else 0
 | n+1 => ((List.finRange d).map (fun k => ((List.finRange (n+1)).map
    (fun l => (R ⟨i,k,n-l.val⟩).toNat * count R k j l.val)).sum)).sum
termination_by n => n
decreasing_by exact l.isLt

theorem count_card (h : Good R) (i j : Fin d) (n : Nat) :
    Card (Paths R i j n) (count R i j n) := by
  induction n using Nat.strongRecOn generalizing i j with
  | ind n ih =>
    cases n with
    | zero =>
      rw [count]
      have empty (x : Paths R i j 0) : x.val=[] := by
        cases e : x.val with
        | nil => rfl
        | cons a w =>
          have L := x.property.2
          rw [e] at L
          change a.edge.extra+1+length w=0 at L
          omega
      by_cases z : i=j
      · rw [if_pos z]
        exact ⟨fun _=>⟨[],z,rfl⟩,fun a b _=>Fin.ext (by have := a.isLt; have := b.isLt; omega),
          fun x=>⟨0,Subtype.ext (empty x).symm⟩⟩
      · rw [if_neg z]
        exact ⟨Fin.elim0,fun a=>Fin.elim0 a,fun x=>False.elim (z (by
          have e := x.property.1
          rw [empty x] at e
          exact e))⟩
    | succ n =>
      rw [count]
      apply Card.transport (α := Pieces R i j (n+1)) ?_ (join h) (join_inj h) (join_surj h)
      apply Card.sigma
      intro k
      apply Card.sigma
      intro l
      exact Card.product (Card.fin _) (ih l.val l.isLt k j)

#print axioms count_card
end SFTDimension.WeightedWalkCount

namespace SFTDimension.WeightedWalkCount
open Rectangle ReturnRenewal ReturnPathMass
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant SeriesAdjugate HubChart
open IntegralRounding (sum sum_zero)
variable {d n : Nat} {R : Counts d}

def counts (R : Counts d) : M Int d := fun i j n=>Int.ofNat (count R i j n)

private theorem list_cast_sum (l : List Nat) :
    (Int.ofNat l.sum) = (l.map Int.ofNat).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.sum_cons,List.map_cons]
    change ((a+l.sum : Nat) : Int) = (a:Int)+(l.map Int.ofNat).sum
    rw [Int.natCast_add]
    congr 1

theorem adjacency_delayed (R : Counts d) : AnalyticMatrix.Delayed 1 (adjacency R) := by
  intro i j k hk
  have e : k=0 := by omega
  subst k; rfl

theorem deep (R : Counts d) : DeepMatrix 1 (sub I (adjacency R)) := by
  intro i j k hk
  have e : k=0 := by omega
  subst k
  unfold sub add neg I identity
  rw [show adjacency R i j 0=0 from rfl]
  split <;> rfl

theorem recurrence (h : Good R) : counts R = add I (compose (adjacency R) (counts R)) := by
  funext i j n
  cases n with
  | zero =>
    unfold counts add I identity compose mul
    rw [count]
    have z : sum d (fun k=>total 1 (fun t=>adjacency R i k (0-t)*Int.ofNat (count R k j t)))=0 := by
      apply sum_zero
      intro k
      rw [last,initial]; simp [adjacency]
    rw [z]
    split <;> decide
  | succ n =>
    unfold counts add I identity compose mul
    rw [count]
    have z : (if i=j then SeriesInverse.unit Int else fun _=>0) (n+1)=0 := by
      split <;> simp [SeriesInverse.unit]
    rw [z,show (0:Int)+_=_ from Int.zero_add _,list_cast_sum,sum_finRange_int,List.map_map]
    congr 1
    apply List.map_congr_left
    intro k hk
    simp only [Function.comp_apply]
    rw [list_cast_sum,last]
    simp only [Nat.sub_self,adjacency,Int.zero_mul,add_zero]
    unfold total
    rw [sum_finRange_int,List.map_map]
    congr 1
    apply List.map_congr_left
    intro l hl
    have e : n+1-l.val=(n-l.val)+1 := by have := l.isLt; omega
    simp only [Function.comp_apply]
    change Int.ofNat ((R ⟨i,k,n-l.val⟩).toNat * count R k j l.val)=adjacency R i k (n+1-l.val)*Int.ofNat (count R k j l.val)
    rw [e]
    change (( (R ⟨i,k,n-l.val⟩).toNat * count R k j l.val : Nat) : Int)=R ⟨i,k,n-l.val⟩ * (count R k j l.val : Int)
    rw [Int.natCast_mul]
    rw [Int.toNat_of_nonneg (h _)]

theorem counts_resolvent (h : Good R) :
    counts R = HubCofactor.resolvent (sub I (adjacency R)) := by
  apply cancel_formal (deep R)
  rw [HubCofactor.resolvent_inverse (deep R),mul_sub_left,left_id]
  have E := recurrence h
  funext i j n
  have e := congrFun (congrFun (congrFun E i) j) n
  unfold add at e
  unfold sub add neg
  grind

#print axioms recurrence
#print axioms counts_resolvent
end SFTDimension.WeightedWalkCount

namespace SFTDimension.WeightedWalkCount
open Rectangle ReturnRenewal ReturnPathMass AnalyticMatrix HubChart SeriesDeterminant
variable {d e : Nat} {R : Counts d} {S : Counts e}

/-- Full based walk cardinalities, not just first-return cardinalities,
give the diagonal entry of the resolvent at the original unit clock. -/
theorem equal_based_resolvent (a : Good R) (b : Good S) (o : Fin d) (p : Fin e)
    (same : ∀ n, ∃ t, Card (Paths R o o n) t ∧ Card (Paths S p p n) t) :
    HubCofactor.resolvent (sub I (adjacency R)) o o =
    HubCofactor.resolvent (sub I (adjacency S)) p p := by
  rw [←counts_resolvent a,←counts_resolvent b]
  funext n
  obtain ⟨t,c,d⟩ := same n
  change Int.ofNat (count R o o n)=Int.ofNat (count S p p n)
  rw [(Card.unique (count_card a o o n) c),(Card.unique (count_card b p p n) d)]

theorem equal_based_cofactor (a : Good R) (b : Good S) (o : Fin d) (p : Fin e)
    (same : ∀ n, ∃ t, Card (Paths R o o n) t ∧ Card (Paths S p p n) t)
    (det_eq : det (sub I (adjacency R))=det (sub I (adjacency S))) :
    SeriesAdjugate.adjugate (sub I (adjacency R)) o o =
    SeriesAdjugate.adjugate (sub I (adjacency S)) p p :=
  HubCofactor.hub_cofactor_exact o p (deep R) (deep S) det_eq
    (equal_based_resolvent a b o p same)

#print axioms equal_based_cofactor
end SFTDimension.WeightedWalkCount
