import SFTDimension.PaidPortTransport
import SFTDimension.PreparedPaidBoard

/-! Read the actual paid-grid count formula as a complete polynomial
presentation sandwich. Analytic (column-source) convention. -/
namespace SFTDimension.PrepaidPorts.Board
open Rectangle CoreSchedule IsolateShort RankTiling HubPaddingSupply MarkedBorder
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick)
open ReturnPathMass hiding Path
attribute [local instance] Semiring.natCast Ring.intCast
local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " -ₘ " => AnalyticMatrix.sub
local infixl:65 " +ₘ " => AnalyticMatrix.add

variable {d m : Nat} (o : Fin d) (E : Nat) (D : Fin d→Nat)

/-- The exit and entrance blocks have literal monomial entries. -/
def Xblock : M Int (rank d m) := fun i j=>
  if i=srcHub o ∧ d≤j.val then fun k=>if k=E+1+D (copyOf o j) then 1 else 0 else fun _=>0

def Yblock : M Int (rank d m) := fun i j=>
  if j=srcHub o ∧ d≤i.val then fun k=>if k=E+1 then 1 else 0 else fun _=>0

def oldPresentation (B : Counts d) : M Int (rank d m) :=
  logicalPresentation (pad B (rank d m))

private theorem fullAdj_fresh (B : Counts d) (i j : Fin (rank d m)) (new : d≤i.val∨d≤j.val) :
    fullAdj (K:=Int) (pad B (rank d m)) i j = fun _=>0 := by
  funext k
  cases k with
  | zero=>rfl
  | succ k=>
    change (if True then pad B (rank d m) ⟨i,j,k⟩ else 0)=0
    rw [if_pos trivial]
    unfold RankTiling.pad
    split
    · next q=>
      change i.val<d ∧ j.val<d at q
      omega
    · rfl

private theorem fresh_row (B : Counts d) (i j : Fin (rank d m)) (new : d≤i.val) :
    oldPresentation (m:=m) B i j=I i j := by
  funext k
  change I i j k + -(fullAdj (K:=Int) (pad B (rank d m)) j i k)=I i j k
  rw [show fullAdj (K:=Int) (pad B (rank d m)) j i=fun _=>0 from fullAdj_fresh B j i (.inr new)]
  simp

private theorem fresh_col (B : Counts d) (i j : Fin (rank d m)) (new : d≤j.val) :
    oldPresentation (m:=m) B i j=I i j := by
  funext k
  change I i j k + -(fullAdj (K:=Int) (pad B (rank d m)) j i k)=I i j k
  rw [show fullAdj (K:=Int) (pad B (rank d m)) j i=fun _=>0 from fullAdj_fresh B j i (.inl new)]
  simp

theorem Xfixed (B : Counts d) : Xblock (m:=m) o E D ⊙ oldPresentation B=Xblock o E D := by
  funext i j n
  conv => rhs; rw [←right_id (Xblock (m:=m) o E D)]
  unfold compose
  apply congrArg (sum (rank d m)); funext k
  by_cases q : d≤k.val
  · rw [fresh_row B k j q]
  · simp [Xblock,q,zero_left]

theorem Yfixed (B : Counts d) : oldPresentation (m:=m) B ⊙ Yblock o E=Yblock o E := by
  funext i j n
  conv => rhs; rw [←left_id (Yblock (m:=m) o E)]
  unfold compose
  apply congrArg (sum (rank d m)); funext k
  by_cases q : d≤k.val
  · rw [fresh_col B i k q]
  · simp [Yblock,q,SeriesInverse.comm (oldPresentation B i k),SeriesInverse.comm (I i k),zero_left]

theorem Xsquare : Xblock (m:=m) o E D ⊙ Xblock o E D=fun _ _ _=>0 := by
  funext i j n
  unfold compose
  apply sum_zero
  intro k
  by_cases q : d≤k.val
  · have ne : k≠srcHub o := by intro e; have t := congrArg Fin.val e; change k.val=o.val at t; have := o.isLt; omega
    simp [Xblock,ne,SeriesInverse.comm (if i=srcHub o ∧ d≤k.val then _ else _),zero_left]
  · simp [Xblock,q,zero_left]

theorem Ysquare : Yblock (m:=m) o E ⊙ Yblock o E=fun _ _ _=>0 := by
  funext i j n
  unfold compose
  apply sum_zero
  intro k
  by_cases q : d≤k.val
  · have ne : k≠srcHub o := by intro e; have t := congrArg Fin.val e; change k.val=o.val at t; have := o.isLt; omega
    simp [Yblock,ne,zero_left]
  · rw [show Yblock o E k j=fun _=>0 by simp [Yblock,q],SeriesInverse.comm,zero_left]

/-- Sum of the loop payments in exactly the transpose convolution. -/
theorem product_sum_aux (R : Counts (rank d m)) (L : List (Edge (rank d m)))
    (tags : ∀ i∈L,i.src=srcHub o ∧ i.extra=E) (k : Nat) (gt : E<k) :
    products R L ⟨srcHub o,srcHub o,k⟩=
      sum (rank d m) (fun j=>multiplicity L ⟨srcHub o,j,E⟩ * R ⟨j,srcHub o,k-E-1⟩) := by
  induction L with
  | nil => simp only [products,multiplicity,Int.zero_mul]; exact (sum_zero _ (fun _=>rfl)).symm
  | cons i l ih =>
    rw [products,ih (fun j hj=>tags j (by simp [hj]))]
    have h := tags i (by simp)
    obtain ⟨is,it,id⟩ := i
    change is=srcHub o ∧ id=E at h
    obtain ⟨hs,hd⟩ := h
    subst is
    subst id
    rw [produce,if_pos ⟨rfl,gt⟩]
    change R ⟨it,srcHub o,k-E-1⟩+_ = _
    have t (j : Fin (rank d m)) : multiplicity (⟨srcHub o,it,E⟩::l) ⟨srcHub o,j,E⟩ * R ⟨j,srcHub o,k-E-1⟩=
        (if j=it then R ⟨it,srcHub o,k-E-1⟩ else 0)+multiplicity l ⟨srcHub o,j,E⟩*R ⟨j,srcHub o,k-E-1⟩ := by
      by_cases q : j=it
      · subst j; simp [multiplicity,Int.add_mul]
      · rw [if_neg q,multiplicity,if_neg (fun e=>q (congrArg Edge.dst e).symm)]
        simp
    simp only [t,sum_add,sum_pick]

theorem product_sum (k : Nat) :
    products (exitTable o E D) (entrances (m:=m) o E) ⟨srcHub o,srcHub o,k⟩=
      sum (rank d m) (fun j=>if d≤j.val ∧ k=2*E+1+D (copyOf o j) then (1:Int) else 0) := by
  by_cases z : E<k
  · rw [product_sum_aux o E _ _ (fun i hi=>by
      have q := (entrance_mem_iff o E i).mp hi; exact ⟨q.1,q.2.2⟩) k z]
    apply congrArg (sum (rank d m)); funext j
    rw [incoming_exact o E]
    unfold exitTable
    by_cases q : d≤j.val
    · simp only [q,true_and,if_true,and_true,Int.one_mul]
      have eq : k-E-1=E+D (copyOf o j) ↔ k=2*E+1+D (copyOf o j) := by omega
      by_cases h : k-E-1=E+D (copyOf o j)
      · rw [if_pos h,if_pos (eq.mp h)]
      · rw [if_neg h,if_neg (fun u=>h (eq.mpr u))]
    · simp [q]
  · have all : ∀ L : List (Edge (rank d m)),(∀ i∈L,i.extra=E)→products (exitTable o E D) L ⟨srcHub o,srcHub o,k⟩=0 := by
      intro L tags
      induction L with
      | nil=>rfl
      | cons i l ih=>
        rw [products,ih (fun j hj=>tags j (by simp [hj]))]
        unfold produce
        rw [if_neg (fun h=>z (show E<k from (tags i (by simp)) ▸ h.2))]
        rfl
    rw [all _ (fun i hi=>((entrance_mem_iff o E i).mp hi).2.2)]
    symm; apply sum_zero
    intro j; rw [if_neg (fun h=>z (by omega))]

theorem XYformula (i j : Fin (rank d m)) (n : Nat) :
    (Xblock o E D ⊙ Yblock o E) i j n =
      if i=srcHub o ∧ j=srcHub o then
        sum (rank d m) (fun k=>if d≤k.val ∧ n=2*(E+1)+D (copyOf o k) then (1:Int) else 0)
      else 0 := by
  unfold compose
  by_cases a : i=srcHub o
  · by_cases b : j=srcHub o
    · subst i; subst j; rw [if_pos ⟨rfl,rfl⟩]
      apply congrArg (sum (rank d m)); funext k
      by_cases q : d≤k.val
      · simp only [Xblock,Yblock,q,true_and,if_true]
        rw [HubChart.mul_monomial]
        by_cases z : n=2*(E+1)+D (copyOf o k)
        · rw [if_pos (by omega),if_pos (by omega),if_pos z]
        · by_cases h : E+1+D (copyOf o k)≤n
          · rw [if_pos h,if_neg (by omega),if_neg z]
          · rw [if_neg h,if_neg z]
      · simp [Xblock,Yblock,q,zero_left]
    · rw [if_neg (fun e=>b e.2)]
      apply sum_zero; intro k
      rw [show Yblock o E k j=fun _=>0 by simp [Yblock,b],SeriesInverse.comm,zero_left]
  · rw [if_neg (fun e=>a e.1)]
    apply sum_zero; intro k
    simp [Xblock,a,zero_left]

#print axioms Xfixed
#print axioms Yfixed
#print axioms Xsquare
#print axioms Ysquare
#print axioms product_sum
#print axioms XYformula
end SFTDimension.PrepaidPorts.Board

namespace SFTDimension.PrepaidPorts.Board
open Rectangle CoreSchedule IsolateShort RankTiling HubPaddingSupply MarkedBorder
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick)
open ReturnPathMass hiding Path
attribute [local instance] Semiring.natCast Ring.intCast
local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " -ₘ " => AnalyticMatrix.sub
local infixl:65 " +ₘ " => AnalyticMatrix.add
variable {c E m N : Nat} {X : State c} {v : Fin c} {D : Fin X.rank→Nat}
namespace Prepared
variable (P : Prepared X v D E m N)

/-- The actual weighted graph obtained by the paid split has exactly
this complete integral series identity, not merely a truncation. -/
theorem table_formula : logicalPresentation (K:=Int) P.table =
    oldPresentation P.old -ₘ Xblock (X.hub v) E D -ₘ Yblock (X.hub v) E +ₘ
      (Xblock (X.hub v) E D ⊙ Yblock (X.hub v) E) := by
  let d := X.rank
  let o := X.hub v
  let a := srcHub (m:=m) o
  funext i j n
  rw [show (oldPresentation P.old -ₘ Xblock o E D -ₘ Yblock o E +ₘ
    (Xblock o E D ⊙ Yblock o E)) i j n = oldPresentation P.old i j n - Xblock o E D i j n - Yblock o E i j n + (Xblock o E D ⊙ Yblock o E) i j n by rfl]
  rw [XYformula]
  change I i j n + -(fullAdj (K:=Int) P.table j i n)=
    I i j n + -(fullAdj (K:=Int) (pad P.old (rank d m)) j i n) - Xblock o E D i j n - Yblock o E i j n +
      (if i=a ∧ j=a then sum (rank d m) (fun k=>if d≤k.val ∧ n=2*(E+1)+D (copyOf o k) then (1:Int) else 0) else 0)
  cases n with
  | zero=>
    change I i j 0 + -(0:Int) = I i j 0 + -0 - Xblock o E D i j 0 - Yblock o E i j 0 + _
    have z : sum (rank d m) (fun k=>if d≤k.val ∧ 0=2*(E+1)+D (copyOf o k) then (1:Int) else 0)=0 :=
      sum_zero _ (fun k=>if_neg (fun h=>by omega))
    rw [z]
    have x : Xblock o E D i j 0=0 := by unfold Xblock; split <;> simp <;> omega
    have y : Yblock o E i j 0=0 := by unfold Yblock; split <;> simp
    rw [x,y]
    simp
  | succ k=>
    change I i j (k+1) + -(if True then P.table ⟨j,i,k⟩ else 0) =
      I i j (k+1) + -(if True then pad P.old (rank d m) ⟨j,i,k⟩ else 0) - Xblock o E D i j (k+1) - Yblock o E i j (k+1)+_
    simp only [if_true]
    by_cases hj : d≤j.val
    · have nj : j≠a := by intro e; have t := congrArg Fin.val e; change j.val=o.val at t; have := o.isLt; omega
      rw [P.fresh_source _ hj]
      have z : pad P.old (rank d m) ⟨j,i,k⟩=0 := by
        unfold RankTiling.pad
        split
        · next q=>change j.val<d ∧ i.val<d at q; omega
        · rfl
      rw [z,if_neg (fun h=>nj h.2)]
      unfold Xblock Yblock exitTable
      change I i j (k+1) + -(if X.rank≤j.val ∧ i=srcHub o ∧ k=E+D (copyOf o j) then (1:Int) else 0)=_
      have q : X.rank≤j.val := hj
      simp only [q,true_and,show j≠srcHub o from nj, false_and,if_false]
      by_cases io : i=srcHub o
      · simp only [io,true_and,if_true]
        by_cases c : k=E+D (copyOf o j)
        · rw [if_pos c,if_pos (by omega)]; omega
        · rw [if_neg c,if_neg (by omega)]; omega
      · simp [io]
    · by_cases hi : d≤i.val
      · have ni : i≠a := by intro e; have t := congrArg Fin.val e; change i.val=o.val at t; have := o.isLt; omega
        rw [P.fresh_target _ hi]
        have z : pad P.old (rank d m) ⟨j,i,k⟩=0 := by
          unfold RankTiling.pad
          split
          · next q=>change j.val<d ∧ i.val<d at q; omega
          · rfl
        rw [z]
        have prod : ¬(i=a ∧ j=a) := fun h=>ni h.1
        rw [if_neg prod]
        unfold Xblock Yblock
        have q : X.rank≤i.val := hi
        change I i j (k+1) + -(if j=srcHub o ∧ X.rank≤i.val ∧ k=E then (1:Int) else 0) = _
        simp only [q,true_and,show i≠srcHub o from ni, false_and,if_false]
        by_cases jo : j=srcHub o
        · simp only [jo,true_and,if_true]
          by_cases b : k=E
          · rw [if_pos b,if_pos (by omega)]; omega
          · rw [if_neg b,if_neg (by omega)]; omega
        · simp [jo]
      · let i' : Fin d := ⟨i.val,by omega⟩
        let j' : Fin d := ⟨j.val,by omega⟩
        have z : pad P.old (rank d m) ⟨j,i,k⟩=P.old ⟨j',i',k⟩ := pad_old P.old (old_le d m) ⟨j',i',k⟩
        rw [z]
        unfold Xblock Yblock
        have qi : ¬X.rank≤i.val := hi
        have qj : ¬X.rank≤j.val := hj
        simp only [qi,qj,and_false,if_false]
        by_cases io : i'=o
        · by_cases jo : j'=o
          · have ie : i=a := Fin.ext (congrArg (fun z : Fin d=>z.val) io)
            have je : j=a := Fin.ext (congrArg (fun z : Fin d=>z.val) jo)
            rw [if_pos ⟨ie,je⟩]
            have p : P.table ⟨j,i,k⟩=P.old ⟨o,o,k⟩-
              products (exitTable o E D) (entrances (m:=m) o E) ⟨a,a,k⟩ := by
              rw [ie,je]; exact P.loop_formula k
            rw [p,io,jo,product_sum]
            have u : (fun t : Fin (rank d m)=>if d≤t.val ∧ k=2*E+1+D (copyOf o t) then (1:Int) else 0)=
                fun t=>if d≤t.val ∧ k+1=2*(E+1)+D (copyOf o t) then 1 else 0 := by
              funext t
              by_cases q : d≤t.val ∧ k=2*E+1+D (copyOf o t)
              · rw [if_pos q,if_pos ⟨q.1,by omega⟩]
              · rw [if_neg q,if_neg (fun g=>q ⟨g.1,by omega⟩)]
            rw [u]
            grind
          · have p : P.table ⟨j,i,k⟩=P.old ⟨j',i',k⟩ := P.old_nonloop ⟨j',i',k⟩ (.inl jo)
            rw [p,if_neg (fun h=>jo (Fin.ext (congrArg (fun z : Fin (rank d m)=>z.val) h.2)))]; omega
        · have p : P.table ⟨j,i,k⟩=P.old ⟨j',i',k⟩ := P.old_nonloop ⟨j',i',k⟩ (.inr io)
          rw [p,if_neg (fun h=>io (Fin.ext (congrArg (fun z : Fin (rank d m)=>z.val) h.1)))]; omega

theorem table_sandwich : logicalPresentation (K:=Int) P.table =
    (I -ₘ Xblock (X.hub v) E D) ⊙ oldPresentation P.old ⊙ (I -ₘ Yblock (X.hub v) E) := by
  rw [P.table_formula]
  rw [mul_sub_left,left_id,Xfixed,mul_sub_right,right_id,mul_sub_left,Yfixed]
  funext i j n
  simp only [sub,AnalyticMatrix.add,neg]
  grind

#print axioms table_sandwich
#print axioms table_formula
end Prepared
end SFTDimension.PrepaidPorts.Board
