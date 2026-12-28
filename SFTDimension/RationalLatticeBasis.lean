import SFTDimension.IntegralPivot
import SFTDimension.FreeCoordinateElimination

/-! Exact ordinary lattices given by rational generators. Common denominator
clearance is followed by integral pivot operations and a single rescaling.
The resulting decoder is total and detects nonmembers by round trip. -/
namespace SFTDimension.RationalLatticeBasis
open Lean.Grind Semiring
open OrderGraph.Normalization
open FreeCoordinateElimination (ZSpan)
attribute [local instance] Semiring.natCast Ring.intCast

abbrev VecQ (n : Nat) := FreeCoordinateElimination.Vec n
variable {n : Nat}

structure Basis (gs : List (VecQ n)) where
  rank : Nat
  embed : Vec rank → VecQ n
  read : VecQ n → Vec rank
  left : ∀ x, read (embed x) = x
  inside : ∀ x, ZSpan gs (embed x)
  right : ∀ x, ZSpan gs x → embed (read x) = x
  add : ∀ x y, embed (fun i => x i + y i) = plus (embed x) (embed y)

namespace Basis
variable {gs : List (VecQ n)} (b : Basis gs)

theorem injective : Function.Injective b.embed := by
  intro x y he
  rw [←b.left x,he,b.left]

theorem exact (x : VecQ n) : ZSpan gs x ↔ ∃ z, b.embed z = x :=
  ⟨fun h => ⟨_,b.right x h⟩,fun ⟨z,e⟩ => e ▸ b.inside z⟩

theorem read_add {x y : VecQ n} (hx : ZSpan gs x) (hy : ZSpan gs y) :
    b.read (plus x y) = fun i => b.read x i + b.read y i := by
  apply b.injective
  rw [b.add,b.right _ hx,b.right _ hy,b.right _ (.add hx hy)]

def member (x : VecQ n) : Bool := decide (∀ i, b.embed (b.read x) i = x i)

theorem member_iff (x : VecQ n) : b.member x = true ↔ ZSpan gs x := by
  simp only [member,decide_eq_true_eq]
  exact ⟨fun h => (b.exact x).mpr ⟨_,funext h⟩,fun h => congrFun (b.right x h)⟩
end Basis

private def denProd (l : List Rat) : Nat := (l.map Rat.den).foldr (·*·) 1

private theorem denProd_pos (l : List Rat) : 0<denProd l := by
  induction l with
  | nil => decide
  | cons a l ih => exact Nat.mul_pos a.den_pos ih

private theorem denProd_clears (l : List Rat) {x : Rat} (hx : x∈l) :
    ∃ z : Int, (z:Rat)=(denProd l:Rat)*x := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with e|e
    · subst x
      refine ⟨a.num*(denProd l:Int),?_⟩
      change _=((a.den*denProd l:Nat):Rat)*a
      rw [Rat.intCast_mul,Rat.intCast_natCast,Rat.natCast_mul]
      have eq := SFTDimension.AbsolutePolynomialRationalLift.den_mul a
      grind
    · obtain ⟨z,hz⟩ := ih e
      refine ⟨(a.den:Int)*z,?_⟩
      change _=((a.den*denProd l:Nat):Rat)*x
      rw [Rat.intCast_mul,Rat.intCast_natCast,hz,Rat.natCast_mul,Semiring.mul_assoc]


def denom (gs : List (VecQ n)) : Rat :=
  (denProd (gs.flatMap fun x => (List.finRange n).map x) : Rat)

theorem denom_ne_zero (gs : List (VecQ n)) : denom gs ≠ 0 := by
  have pos : 0 < denom gs := Rat.natCast_pos.mpr (denProd_pos _)
  grind

def compress (a : Rat) (x : VecQ n) : Vec n := fun i => (a * x i).num
def expand (a : Rat) (x : Vec n) : VecQ n := fun i => a⁻¹ * (x i : Rat)

theorem compress_expand (gs : List (VecQ n)) (x : Vec n) :
    compress (denom gs) (expand (denom gs) x) = x := by
  have pos : 0 < denom gs := Rat.natCast_pos.mpr (denProd_pos _)
  have nz : denom gs ≠ 0 := by grind
  funext i
  simp only [compress,expand,←mul_assoc,Rat.mul_inv_cancel _ nz,one_mul,Rat.num_intCast]

theorem expand_compress (gs : List (VecQ n)) {x : VecQ n} (h : x ∈ gs) :
    expand (denom gs) (compress (denom gs) x) = x := by
  have pos : 0 < denom gs := Rat.natCast_pos.mpr (denProd_pos _)
  have nz : denom gs ≠ 0 := by grind
  funext i
  obtain ⟨z,eq⟩ : ∃ z : Int, (z : Rat) = denom gs * x i :=
    denProd_clears _ (List.mem_flatMap.mpr ⟨x,h,List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩⟩)
  simp only [expand,compress]
  rw [←eq,Rat.num_intCast,eq,←mul_assoc,Rat.inv_mul_cancel _ nz,one_mul]

theorem expand_add (a : Rat) (x y : Vec n) :
    expand a (fun i => x i + y i) = plus (expand a x) (expand a y) := by
  funext i
  simp only [expand,plus,Rat.intCast_add,left_distrib]

theorem expand_scale (a : Rat) (t : Int) (x : Vec n) :
    expand a (fun i => t*x i) = scale (t:Rat) (expand a x) := by
  funext i
  simp only [expand,scale,Rat.intCast_mul]; grind

theorem expand_zero (a : Rat) :
    expand a (fun _ : Fin n => 0) = OrderGraph.Normalization.zero := by
  funext i
  change a⁻¹ * (0 : Rat) = 0
  rw [mul_zero]

def cleared (gs : List (VecQ n)) := gs.map (compress (denom gs))

theorem inside {gs : List (VecQ n)} {x : Vec n} (h : IntegralPivot.Span (cleared gs) x) :
    ZSpan gs (expand (denom gs) x) := by
  induction h with
  | zero => rw [expand_zero]; exact .zero
  | gen hm =>
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
    rw [expand_compress gs hy]
    exact .gen y hy
  | add _ _ p q => rw [expand_add]; exact .add p q
  | scale a _ p => rw [expand_scale]; exact .times _ p

theorem represent {gs : List (VecQ n)} {x : VecQ n} (h : ZSpan gs x) :
    ∃ y, IntegralPivot.Span (cleared gs) y ∧ expand (denom gs) y=x := by
  induction h with
  | zero => exact ⟨_,.zero,expand_zero _⟩
  | gen g m => exact ⟨_,.gen (List.mem_map.mpr ⟨g,m,rfl⟩),expand_compress gs m⟩
  | add _ _ p q =>
    obtain ⟨u,hu,rfl⟩ := p
    obtain ⟨v,hv,rfl⟩ := q
    exact ⟨_,.add hu hv,expand_add _ u v⟩
  | times a _ p =>
    obtain ⟨u,hu,rfl⟩ := p
    exact ⟨_,.scale a hu,expand_scale _ a u⟩

def rescale (gs : List (VecQ n)) (b : IntegralPivot.Basis (cleared gs)) : Basis gs where
  rank := b.rank
  embed x := expand (denom gs) (b.B x)
  read x := b.read (compress (denom gs) x)
  left x := by rw [compress_expand,b.left]
  inside x := inside (b.inside x)
  right x hx := by
    obtain ⟨u,hu,rfl⟩ := represent hx
    rw [compress_expand,b.right _ hu]
  add x y := by rw [funext (b.B.add x y),expand_add]

def basis (gs : List (VecQ n)) : Basis gs := rescale gs (IntegralPivot.basis _)

#print axioms basis
#print axioms Basis.member_iff
end SFTDimension.RationalLatticeBasis
