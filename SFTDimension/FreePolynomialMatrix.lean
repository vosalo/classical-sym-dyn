import SFTDimension.StreamBalancedEndpoint
import SFTDimension.PolynomialDetUnit
import SFTDimension.RectPhysicalCast

/-! Read all homomorphisms of a finite free integral stream module as
polynomial coefficient matrices, not merely supplied elementary words.
The readout respects identity and composition exactly. -/
namespace SFTDimension.FreePolynomialMatrix
open Whitehead PresentationModel Stream
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick)
variable {d : Nat}

noncomputable def gen (j : Fin d) : M d := (PresentationModel.basis (Z d)).gen j

theorem gen_coeff (j i : Fin d) (n : Nat) :
    (gen j).atN n i = if n=0 then (if i=j then 1 else 0) else 0 := by
  cases n with
  | zero => change unitVec j i=_; simp [unitVec,eq_comm]
  | succ n => change (Z d).pow (n+1) (unitVec j) i = 0; rfl

noncomputable def read (F : Hom (M d) (M d)) : SeriesDeterminant.Mat Int d :=
    fun i j n => (F (gen j)).atN n i

theorem read_poly (F : Hom (M d) (M d)) : Polynomial (read F) := by
  have p (j : Fin d) : ∃ k, ∀ n ≥ k, ∀ i, read F i j n=0 := by
    obtain ⟨k,hk⟩ := (F (gen j)).law
    refine ⟨k+1,?_⟩
    intro n hn i
    cases n with
    | zero => omega
    | succ n => exact congrFun (hk n (by omega)) i
  have q (l : List (Fin d)) : ∃ k, ∀ j ∈ l, ∀ n ≥ k, ∀ i, read F i j n=0 := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons j l ih =>
      obtain ⟨N,hN⟩ := ih
      obtain ⟨M,hM⟩ := p j
      refine ⟨N+M,?_⟩
      intro k hk n hn i
      rcases List.mem_cons.mp hk with rfl|e
      · exact hM n (by omega) i
      · exact hN _ e n (by omega) i
  obtain ⟨N,hN⟩ := q (List.finRange d)
  exact ⟨N,fun i j n hn=>hN j (by simp) n hn i⟩

def applyCoeff (A : SeriesDeterminant.Mat Int d) (x : M d) (n : Nat) (i : Fin d) : Int :=
    sum d (fun j=>mul (A i j) (fun k=>x.atN k j) n)

def applyMatrix (A : SeriesDeterminant.Mat Int d) (p : Polynomial A) : Hom (M d) (M d) where
  fn x := ⟨applyCoeff A x,by
    obtain ⟨L,hL⟩ := p
    obtain ⟨N,hN⟩ := x.law
    refine ⟨L+N+1,?_⟩
    intro n hn
    funext i
    change applyCoeff A x (n+1) i=0
    unfold applyCoeff
    apply sum_zero
    intro j
    unfold mul total
    apply sum_zero
    intro k
    dsimp only
    by_cases q : k.val≤N
    · rw [hL i j _ (by have := k.isLt; omega),Int.zero_mul]
    · have eq : x.atN k.val j=0 := by
        have e := congrFun (hN (k.val-1) (by omega)) j
        rwa [show k.val-1+1=k.val by omega] at e
      rw [eq,Int.mul_zero]⟩
  add x y := by
    apply PresentationModel.ext
    intro n; funext i
    change applyCoeff A (x+y) n i=applyCoeff A x n i+applyCoeff A y n i
    unfold applyCoeff
    rw [←sum_add]
    apply congrArg (sum d); funext j
    unfold mul total
    rw [←sum_add]
    apply congrArg (sum (n+1)); funext k
    change A i j (n-k.val)*(x.atN k.val j+y.atN k.val j)=_
    exact Int.mul_add ..
  time x := by
    apply PresentationModel.ext
    intro n; funext i
    cases n with
    | zero =>
      change applyCoeff A ((M d).t x) 0 i=0
      unfold applyCoeff
      apply sum_zero
      intro j
      rw [at_zero]
      change A i j 0*0=0
      exact Int.mul_zero _
    | succ n =>
      change applyCoeff A ((M d).t x) (n+1) i=applyCoeff A x n i
      unfold applyCoeff
      apply congrArg (sum d); funext j
      unfold mul
      rw [SeriesInverse.first]
      change A i j (n+1-0)*0 + total (n+1) _=total (n+1) _
      rw [Int.mul_zero,Int.zero_add]
      apply total_congr
      intro k hk
      rw [Nat.succ_sub_succ_eq_sub]
      rfl

theorem read_apply (A : SeriesDeterminant.Mat Int d) (p : Polynomial A) :
    read (applyMatrix A p)=A := by
  funext i j n
  change sum d (fun k=>mul (A i k) (fun s=>(gen j).atN s k) n)=_
  rw [←sum_pick j (A i j n)]
  apply congrArg (sum d); funext k
  by_cases e : k=j
  · subst k
    rw [if_pos rfl]
    have v : (fun s=>(gen j).atN s j)=unit Int := by
      funext s; rw [gen_coeff]; simp [unit]
    rw [v,mul_unit]
  · rw [if_neg e]
    have v : (fun s=>(gen j).atN s k)=fun _=>0 := by
      funext s; rw [gen_coeff]; simp [e]
    rw [v]
    unfold mul total
    apply sum_zero
    intro s
    exact Int.mul_zero _

theorem read_inj : Function.Injective (read (d:=d)) := by
  intro F G eq
  apply (PresentationModel.basis (Z d)).unique
  intro j
  apply PresentationModel.ext; intro n; funext i
  exact congrFun (congrFun (congrFun eq i) j) n

theorem apply_read (F : Hom (M d) (M d)) :
    applyMatrix (read F) (read_poly F)=F := read_inj (read_apply _ _)

theorem read_comp (F G : Hom (M d) (M d)) :
    read (F.comp G)=compose (read F) (read G) := by
  funext i j n
  change (F (G (gen j))).atN n i=_
  calc
    (F (G (gen j))).atN n i = (applyMatrix (read F) (read_poly F) (G (gen j))).atN n i := by rw [apply_read]
    _ = _ := rfl

theorem read_identity : read (Hom.ident (M d))=I := by
  funext i j n
  change (gen j).atN n i = _
  rw [gen_coeff]
  by_cases e : i=j <;> by_cases q : n=0 <;> simp [e,q,I,identity,unit]

theorem read_late {F G : Hom (M d) (M d)} {j : Fin d} {h : Nat}
    (e : Cong h (F (gen j)) (G (gen j))) :
    ∀ i n, n<h → read F i j n=read G i j n := by
  obtain ⟨z,hz⟩ := e
  intro i n hn
  have t := congrArg (fun x : M d=>x.atN n i) hz
  change (F (gen j)).atN n i-(G (gen j)).atN n i=((M d).power h z).atN n i at t
  rw [power_at,if_neg (by omega)] at t
  exact Int.sub_eq_zero.mp t


/-- Coefficient agreement at the requested single column is precisely
congruence of the corresponding free-module element. The witness is
obtained by dropping its initial zero coefficients, not by choice. -/
theorem late_of_read {F G : Hom (M d) (M d)} {j : Fin d} {h : Nat}
    (e : ∀ i n, n<h → read F i j n=read G i j n) :
    Cong h (F (gen j)) (G (gen j)) := by
  let y := F (gen j)-G (gen j)
  let z : M d := ⟨fun n=>y.atN (n+h),by
    obtain ⟨N,hN⟩ := y.law
    exact ⟨N,fun n hn=>by
      dsimp only
      rw [show n+1+h=n+h+1 by omega]
      exact hN (n+h) (by omega)⟩⟩
  refine ⟨z,?_⟩
  apply PresentationModel.ext
  intro n; funext i
  change y.atN n i=((M d).power h z).atN n i
  rw [power_at]
  by_cases hn : h≤n
  · rw [if_pos hn]
    change y.atN n i=y.atN (n-h+h) i
    rw [Nat.sub_add_cancel hn]
  · rw [if_neg hn]
    change (F (gen j)).atN n i-(G (gen j)).atN n i=0
    exact Int.sub_eq_zero.mpr (e i n (by omega))

#print axioms late_of_read

#print axioms read_comp
#print axioms read_identity
#print axioms read_late
end SFTDimension.FreePolynomialMatrix

namespace SFTDimension.FreePolynomialMatrix
open Whitehead PresentationModel Stream
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick)
open HubChart
attribute [local instance] Semiring.natCast Ring.intCast
variable {d : Nat} {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
set_option linter.unusedSectionVars false

noncomputable def readK (F : Hom (M d) (M d)) : AnalyticMatrix.M K d := castMatrix (read F)

theorem readK_comp (F G : Hom (M d) (M d)) :
    readK (K:=K) (F.comp G)=compose (readK F) (readK G) := by
  unfold readK; rw [read_comp,cast_comp]

theorem readK_identity : readK (K:=K) (Hom.ident (M d))=I := by
  unfold readK; rw [read_identity,cast_I]

theorem readK_poly (F : Hom (M d) (M d)) : Polynomial (readK (K:=K) F) := by
  obtain ⟨N,hN⟩ := read_poly F
  exact ⟨N,fun i j n hn=>by unfold readK castMatrix castLabel; rw [hN i j n hn,Ring.intCast_zero]⟩

theorem readK_integral (F : Hom (M d) (M d)) : AllIntegral (readK (K:=K) F) :=
  fun i j n => ⟨read F i j n,rfl⟩

theorem readK_late {F G : Hom (M d) (M d)} {j : Fin d} {h : Nat}
    (e : Cong h (F (gen j)) (G (gen j))) :
    ∀ i n, n<h → readK (K:=K) F i j n=readK G i j n := by
  intro i n hn
  unfold readK castMatrix castLabel
  rw [read_late e i n hn]


theorem late_of_readK {F G : Hom (M d) (M d)} {j : Fin d} {h : Nat}
    (e : ∀ i n, n<h → readK (K:=K) F i j n=readK G i j n) :
    Cong h (F (gen j)) (G (gen j)) := by
  apply late_of_read
  intro i n hn
  exact AnalyticStreamBridge.cast_int_inj (K:=K) (e i n hn)

theorem readK_deep {F : Hom (M d) (M d)} {h : Nat} (e : Delayed h F) :
    DeepMatrix h (readK (K:=K) F) := by
  intro i j n hn
  rw [readK_late (G:=Hom.ident _) (e (gen j)) i n hn,readK_identity]
  by_cases ij : i=j <;> simp [I,identity,ij]

theorem poly_bound (F G : Hom (M d) (M d)) (r : {x : K // 0≤x}) :
    ∃ b, 0≤b ∧ NormBound r.val b (readK F) ∧ NormBound r.val b (readK G) := by
  obtain ⟨a,ap,fa⟩ := PerronRootLift.polynomial_bound (readK (K:=K) F) r.val r.property (readK_poly F)
  obtain ⟨c,cp,gc⟩ := PerronRootLift.polynomial_bound (readK (K:=K) G) r.val r.property (readK_poly G)
  exact ⟨a+c,by grind,norm_mono fa (by grind),norm_mono gc (by grind)⟩

/-- Every actual free-module automorphism gives a polynomial unit, with
its actual inverse and an exact composition law. -/
noncomputable def readUnit (A : Auto (M d)) (r : {x : K // 0≤x}) : AnalyticMatrix.Unit K d r where
  f := readK A.f
  g := readK A.g
  left := by
    rw [←readK_comp,show A.g.comp A.f=Hom.ident (M d) from Comparison.hom_ext A.left,readK_identity]
  right := by
    rw [←readK_comp,show A.f.comp A.g=Hom.ident (M d) from Comparison.hom_ext A.right,readK_identity]
  bounded := poly_bound A.f A.g r

theorem readUnit_det (A : Auto (M d)) (r : {x : K // 0≤x}) (h : Delayed 1 A.f) :
    det (readUnit A r).f=unit K :=
  PolynomialDetUnit.determinant_unit (readK_deep h) (readK_poly _) (readK_poly _) (readUnit A r).right

#print axioms readUnit_det
end SFTDimension.FreePolynomialMatrix
