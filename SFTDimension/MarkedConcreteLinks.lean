import SFTDimension.MarkedQuotientComposition
import SFTDimension.MarkedSupplierOutsplit

/-! Concrete column free lifts of actual paid and supplier
endpoint codes. The inactive source columns are handled by the relation,
not by an untrue cut-cover assertion. -/
namespace SFTDimension.MarkedConcreteLinks
open Whitehead PresentationModel MergeRouteAction WeightedTableDet
open MarkedQuotientPadding MarkedQuotientCharts MarkedQuotientComposition
open FreePolynomialMatrix WeightedPresentation PlaqueAction
open Rectangle Rectangle.Positive HubChart
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open AddCommMonoid AddCommGroup
noncomputable section
set_option linter.unusedSectionVars false
variable {d n : Nat}
variable {W : Space}
local infixl:70 " ⊙ " => SeriesDeterminant.compose

/-- The integer version of the already checked weighted readout. -/
theorem weighted_read_int {A : Counts d} (D : Data (lab A)) (good : Good A) :
    read (weighted D).F=transposeM (sub I (adjacency A)) := by
  funext i j n
  cases n with
  | zero =>
    change (relation D (WeightedPresentation.e j)).atN 0 i=_
    rw [WeightedPresentation.weighted_coefficient_zero]
    by_cases q : i=j <;> simp [q,eq_comm,transposeM,sub,add,neg,I,identity,adjacency,SeriesInverse.unit]
  | succ n =>
    change (relation D (WeightedPresentation.e j)).atN (n+1) i=_
    rw [WeightedPresentation.weighted_coefficient_positive D j i n good]
    by_cases q : i=j <;> simp [q,eq_comm,transposeM,sub,add,neg,I,identity,adjacency,SeriesInverse.unit]

/-- Make a literal free automorphism from two mutually inverse integral
polynomial matrices. -/
def unitLift (M N : SeriesDeterminant.Mat Int d)
    (pm : Polynomial M) (pn : Polynomial N)
    (left : N⊙M=I) (right : M⊙N=I) : Auto (Free d) where
  f := applyMatrix M pm
  g := applyMatrix N pn
  left x := by
    have e : (applyMatrix N pn).comp (applyMatrix M pm)=Hom.ident (Free d) := by
      apply read_inj
      rw [read_comp,read_apply,read_apply,left,read_identity]
    exact congrArg (fun h : Hom (Free d) (Free d)=>h x) e
  right x := by
    have e : (applyMatrix M pm).comp (applyMatrix N pn)=Hom.ident (Free d) := by
      apply read_inj
      rw [read_comp,read_apply,read_apply,right,read_identity]
    exact congrArg (fun h : Hom (Free d) (Free d)=>h x) e

@[simp] theorem unitLift_read_f (M N : SeriesDeterminant.Mat Int d)
    (pm : Polynomial M) (pn : Polynomial N) (left : N⊙M=I) (right : M⊙N=I) :
    read (unitLift M N pm pn left right).f=M := read_apply M pm
@[simp] theorem unitLift_read_g (M N : SeriesDeterminant.Mat Int d)
    (pm : Polynomial M) (pn : Polynomial N) (left : N⊙M=I) (right : M⊙N=I) :
    read (unitLift M N pm pn left right).g=N := read_apply N pn

/-- Count a filtered list of distinct unit basis vectors. Used to match
the actual named outsplit branch count to its chart column. -/
theorem sum_gen_coeff (l : List (Fin d)) (nd : l.Nodup) (i : Fin d) (n : Nat) :
    ((l.map gen).sum : Free d).atN n i =
      if n=0 ∧ i∈l then 1 else 0 := by
  induction l with
  | nil => simp; rfl
  | cons j l ih =>
    obtain ⟨nm,hl⟩:=List.nodup_cons.mp nd
    change (gen j).atN n i+((l.map gen).sum : Free d).atN n i=_
    rw [gen_coeff,ih hl]
    by_cases nz : n=0
    · by_cases eq : i=j
      · subst i; simp [nz,nm]
      · simp [nz,eq]
    · simp [nz]

theorem inactive_of_int_col {P : Presentation (Free d) W} {i : Fin d}
    (h : ∀ j n, read P.F j i n=I j i n) : P.F (gen i)=gen i := by
  apply of_column
  intro j n
  rw [h,gen_coeff]
  by_cases e : j=i <;> by_cases q : n=0 <;> simp [I,identity,SeriesInverse.unit,e,q]

section Supplier
variable {L : CopyLayout d} {T : Twins L} {V : M Int d} (H : ProtectedHub L T V)
variable {A B : Counts d} (X : Data (lab A)) (Y : Data (lab B))

def supplierAuto (v : Polynomial V) : Auto (Free d) :=
  unitLift (transposeM H.PrightInv) (transposeM H.Pright)
    (transpose_poly (H.poly_charts v).2.2.2) (transpose_poly (H.poly_charts v).2.2.1)
    (by rw [←transpose_comp,H.inverse.2.2.2,transpose_I])
    (by rw [←transpose_comp,H.inverse.2.2.1,transpose_I])

theorem supplier_read (v : Polynomial V) :
    read (supplierAuto H v).f=transposeM H.PrightInv := unitLift_read_f ..
theorem supplier_inverse_read (v : Polynomial V) :
    read (supplierAuto H v).g=transposeM H.Pright := unitLift_read_g ..

/-- These are exactly the hypotheses established by the actual outsplit
and bridge expansion, with the old inactive relation coming from Plan. -/
theorem supplier_link (ga : Good A) (gb : Good B) (v : Polynomial V)
    (f : Conj A B)
    (frame : H.frame (sub I (adjacency A))=sub I (adjacency B))
    (inactive : ∀ i,L.old i=false→∀ j,adjacency A i j=fun _=>0)
    (action : ∀ i,L.old i=true→X.act Y f (X.gen 0 i)=
      ((MarkedSupplierOutsplit.fibre L.project i).map (Y.gen 0)).sum) :
    ∃ ℓ : Link (quotientMap X) (quotientMap Y), ℓ.code=X.block Y f ∧
      read ℓ.auto.f=transposeM H.PrightInv ∧ read ℓ.auto.g=transposeM H.Pright := by
  let U:=supplierAuto H v
  let R:=applyMatrix (transposeM H.PleftInv) (transpose_poly (H.poly_charts v).2.1)
  have ex : U.f.comp (weighted X).F=(weighted Y).F.comp R := by
    apply read_inj
    rw [read_comp,read_comp,weighted_read_int X ga,weighted_read_int Y gb,
      supplier_read,read_apply]
    rw [←frame,ProtectedHub.frame,transpose_comp,transpose_comp]
    simp only [mul_assocM]
    rw [←transpose_comp H.PleftInv H.Pleft,H.inverse.2.1,transpose_I,right_id]
  have carry : Carries (quotientMap X) (quotientMap Y)
      (dimHom (X.act Y f) (X.act_morphism Y f)) U.f := by
    apply from_active_relation (fun i=>L.old i=true) ex
    · intro i old
      change quotientMap Y (U.f (gen i))=X.act Y f (quotientMap X (gen i))
      have z : U.f (gen i)=((MarkedSupplierOutsplit.fibre L.project i).map gen).sum := by
        apply of_column
        intro j n
        change read U.f j i n=_
        rw [supplier_read]
        change H.PrightInv i j n=_
        rw [H.PrightInv_old_row i old,
          sum_gen_coeff (MarkedSupplierOutsplit.fibre L.project i) ((MarkedSupplierOutsplit.finRange_nodup d).filter _) j n]
        simp [MarkedSupplierOutsplit.fibre_mem,and_comm]
      rw [z,hom_sum,show quotientMap X (gen i) = X.gen 0 i from quotient_origin X i,action i old]
      congr 1
      rw [List.map_map]
      apply List.map_congr_left
      intro j _
      exact quotient_origin Y j
    · intro i no
      have h : L.old i=false := by cases b : L.old i <;> simp_all
      apply inactive_of_int_col
      intro j n
      rw [weighted_read_int X ga]
      change (sub I (adjacency A)) i j n=I j i n
      rw [show I j i n=I i j n by exact congrFun (congrFun (congrFun transpose_I i) j) n]
      simp [sub,add,neg,inactive i h j]
  exact ⟨⟨X.block Y f,U,carry⟩,rfl,supplier_read H v,supplier_inverse_read H v⟩

#print axioms supplier_link
end Supplier
end
end SFTDimension.MarkedConcreteLinks
