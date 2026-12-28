import SFTDimension.SignedBasis
import SFTDimension.GraphExactCharts
import SFTDimension.SignedRelationTail

/-! Exact integral coordinates from generators, including rank-deficient lists.
Euclidean steps preserve the subgroup, so this construction never enlarges
an integer lattice to the integer points of its rational span. -/
namespace SFTDimension.IntegralPivot
open Signed

variable {d : Nat}

inductive Span (l : List (Vec d)) : Vec d → Prop where
  | zero : Span l (fun _ => 0)
  | gen {v} : v ∈ l → Span l v
  | add {x y} : Span l x → Span l y → Span l (fun i => x i + y i)
  | scale (a : Int) {x} : Span l x → Span l (fun i => a * x i)

theorem Span.sub {l : List (Vec d)} {x y} (hx : Span l x) (hy : Span l y) :
    Span l (fun i => x i - y i) := by
  simpa only [Int.neg_one_mul,Int.sub_eq_add_neg] using hx.add (hy.scale (-1))

def step (x y : Vec (d+1)) : Vec (d+1) :=
  fun i => x i - (x 0 / y 0) * y i

theorem step_zero (x y : Vec (d+1)) : step x y 0 = x 0 % y 0 := by
  rw [Int.emod_def,Int.mul_comm]
  rfl

def merge (x y : Vec (d+1)) : Vec (d+1) :=
  if y 0 = 0 then x else merge y (step x y)
termination_by (y 0).natAbs
decreasing_by
  rw [step_zero]
  have lt := Int.emod_lt (x 0) (b:=y 0) (by assumption)
  have nn := Int.emod_nonneg (x 0) (b:=y 0) (by assumption)
  omega

theorem merge_ok (x y : Vec (d+1)) :
    ((merge x y) 0 ∣ x 0) ∧ ((merge x y) 0 ∣ y 0) ∧
    ∀ l, Span l x → Span l y → Span l (merge x y) := by
  induction x,y using merge.induct with
  | case1 x y h =>
    rw [merge,if_pos h,h]
    exact ⟨Int.dvd_refl _,Int.dvd_zero _,fun _ hx _ => hx⟩
  | case2 x y h ih =>
    rw [merge,if_neg h]
    refine ⟨?_,ih.1,fun l hx hy => ih.2.2 l hy (hx.sub (hy.scale _))⟩
    have e : x 0 = step x y 0 + (x 0 / y 0) * y 0 := (Int.sub_add_cancel ..).symm
    exact e.symm ▸ (Int.dvd_add ih.2.1 (Int.dvd_mul_of_dvd_right (b:=x 0 / y 0) ih.1))

def pivot (l : List (Vec (d+1))) : Vec (d+1) :=
  l.foldr merge (fun _ => 0)

theorem pivot_in (l : List (Vec (d+1))) : Span l (pivot l) := by
  have aux (q : List (Vec (d+1))) (inc : q ⊆ l) : Span l (pivot q) := by
    induction q with
    | nil => exact .zero
    | cons x q ih =>
      obtain ⟨here,rest⟩ := List.cons_subset.mp inc
      exact (merge_ok x (pivot q)).2.2 l (.gen here) (ih rest)
  exact aux l (fun _ h => h)

theorem divides_gen (l : List (Vec (d+1))) (x : Vec (d+1)) (h : x ∈ l) :
    pivot l 0 ∣ x 0 := by
  induction l with
  | nil => contradiction
  | cons y l ih =>
    rcases List.mem_cons.mp h with rfl|m
    · exact (merge_ok _ (pivot l)).1
    · exact Int.dvd_trans (merge_ok y (pivot l)).2.1 (ih m)

theorem divides {l : List (Vec (d+1))} {x} (h : Span l x) : pivot l 0 ∣ x 0 := by
  induction h with
  | zero => exact Int.dvd_zero _
  | gen m => exact divides_gen l _ m
  | add _ _ h g => exact Int.dvd_add h g
  | scale _ _ h => exact Int.dvd_mul_of_dvd_right h

def drop (p x : Vec (d+1)) : Vec d := fun i => step x p i.succ

def smaller (l : List (Vec (d+1))) := l.map (drop (pivot l))

theorem smaller_in {l : List (Vec (d+1))} {x} (h : Span l x) :
    Span (smaller l) (drop (pivot l) x) := by
  induction h with
  | zero =>
    rw [show drop (pivot l) (fun _ => 0) = fun _ => 0 by
      funext i; simp [drop,step]]
    exact .zero
  | gen m => exact .gen (List.mem_map.mpr ⟨_,m,rfl⟩)
  | @add x y hx _ u v =>
    have e : drop (pivot l) (fun i => x i + y i) =
        fun i => drop (pivot l) x i + drop (pivot l) y i := by
      funext i; simp only [drop,step,Int.add_ediv_of_dvd_left (divides hx),Int.add_mul]; omega
    rw [e]; exact u.add v
  | @scale a x hx u =>
    have e : drop (pivot l) (fun i => a*x i) = fun i => a * drop (pivot l) x i := by
      funext i; simp only [drop,step,Int.mul_ediv_assoc a (divides hx),Int.mul_assoc,Int.mul_sub]
    rw [e]; exact u.scale _

theorem pad_drop {l : List (Vec (d+1))} {x} (h : Span l x) :
    pad (drop (pivot l) x) = step x (pivot l) := by
  funext i
  cases i using Fin.cases
  · rw [pad_zero,step_zero,Int.emod_eq_zero_of_dvd (divides h)]
  · rw [pad_succ]; rfl

theorem pad_in {l : List (Vec (d+1))} {y} (h : Span (smaller l) y) :
    Span l (pad y) := by
  induction h with
  | zero =>
    rw [show pad (fun _ : Fin d => 0) = fun _ => 0 by
      funext i; cases i using Fin.cases <;> simp]
    exact .zero
  | gen m =>
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
    rw [pad_drop (.gen mx)]
    exact (Span.gen mx).sub ((pivot_in _).scale _)
  | add _ _ u v => rw [pad_add]; exact u.add v
  | @scale a y _ u =>
    rw [show pad (fun i => a*y i) = fun i => a*pad y i by
      funext i; cases i using Fin.cases <;> simp]
    exact u.scale _

/-- The decoder is total. On the subgroup it is the inverse of the
additive map B, and outside the subgroup its round trip detects failure. -/
structure Basis (l : List (Vec d)) where
  rank : Nat
  B : ZMat rank d
  read : Vec d → Vec rank
  left : ∀ x, read (B x) = x
  inside : ∀ x, Span l (B x)
  right : ∀ x, Span l x → B (read x) = x

namespace Basis
variable {l : List (Vec d)} (b : Basis l)

theorem injective : Function.Injective b.B.act := by
  intro x y he
  rw [←b.left x,he,b.left]

theorem exact (x : Vec d) : Span l x ↔ ∃ z, b.B z = x :=
  ⟨fun h => ⟨_,b.right x h⟩,fun ⟨z,e⟩ => e ▸ b.inside z⟩

def member (x : Vec d) : Bool := decide (∀ i, b.B (b.read x) i = x i)

theorem member_iff (x : Vec d) : b.member x = true ↔ Span l x := by
  simp only [member,decide_eq_true_eq]
  exact ⟨fun h => (b.exact x).mpr ⟨_,funext h⟩,fun h => congrFun (b.right x h)⟩

def empty (l : List (Vec 0)) : Basis l where
  rank := 0
  B := integral (Mat.id 0)
  read := id
  left _ := rfl
  inside x := by
    rw [show (integral (Mat.id 0)) x = fun _ => 0 by funext i; exact Fin.elim0 i]
    exact .zero
  right _ _ := rfl

variable (q : List (Vec (d+1))) (c : Basis (smaller q))

def skip (h : pivot q 0 = 0) : Basis q where
  rank := c.rank
  B := extend c.B
  read x := c.read (drop (pivot q) x)
  left z := by
    have e : drop (pivot q) ((extend c.B) z) = c.B z := by
      funext i; simp [drop,step,extend,h]
    exact (congrArg c.read e).trans (c.left _)
  inside z := pad_in (c.inside z)
  right x hx := by
    change pad (c.B (c.read (drop (pivot q) x))) = x
    rw [c.right _ (smaller_in hx),pad_drop hx]
    funext i; simp [step,h]

def take (h : pivot q 0 ≠ 0) : Basis q where
  rank := c.rank + 1
  B := Subgroup.adjoin (extend c.B) (pivot q)
  read x := Fin.cases (x 0 / pivot q 0) (c.read (drop (pivot q) x))
  left z := by
    let x := Subgroup.adjoin (extend c.B) (pivot q) z
    have e : x 0 / pivot q 0 = z 0 := by
      simp only [x,Subgroup.adjoin,extend,pad_zero,Int.zero_add,Int.mul_ediv_cancel _ h]
    have w : drop (pivot q) x = c.B (fun i => z i.succ) := by
      funext i
      unfold drop step
      rw [e]
      simp only [x,Subgroup.adjoin,extend,pad_succ]
      omega
    change Fin.cases (motive:=fun _ => Int) (x 0 / pivot q 0) (c.read (drop (pivot q) x)) = z
    rw [e,w,c.left]
    funext i; cases i using Fin.cases <;> simp
  inside z := (pad_in (c.inside _)).add ((pivot_in q).scale _)
  right x hx := by
    funext i
    simp only [Subgroup.adjoin,extend,Fin.cases_succ,Fin.cases_zero,
      c.right _ (smaller_in hx),pad_drop hx,step,Int.sub_add_cancel]

end Basis

def basis : {d : Nat} → (l : List (Vec d)) → Basis l
  | 0, l => Basis.empty l
  | _+1, l =>
    let b := basis (smaller l)
    if h : pivot l 0 = 0 then Basis.skip l b h else Basis.take l b h

variable {e f : Nat} {l : List (Vec d)} {m : List (Vec e)}

theorem mat_scale (F : ZMat d e) (a : Int) (x : Vec d) :
    F (fun i => a*x i) = fun j => a*F x j := by
  have nsc (n : Nat) : F (fun i => (n:Int)*x i) = fun j => (n:Int)*F x j := by
    induction n with
    | zero => simp [F.zero]
    | succ n ih =>
      funext j
      simp only [Int.natCast_succ,Int.add_mul,Int.one_mul,F.add,ih]
  cases a with
  | ofNat n => exact nsc n
  | negSucc n =>
    funext j
    rw [Int.negSucc_eq,Int.neg_mul]
    simp only [Int.neg_mul,F.neg]
    exact congrArg Neg.neg (congrFun (nsc (n+1)) j)

theorem Span.image (F : ZMat d e) (gen : ∀ x ∈ l, Span m (F x)) {x : Vec d}
    (h : Span l x) : Span m (F x) := by
  induction h with
  | zero => rw [F.zero]; exact .zero
  | gen hm => exact gen _ hm
  | add _ _ u v => rw [funext (F.add _ _)]; exact u.add v
  | scale a _ u => rw [mat_scale]; exact u.scale a

namespace Basis
variable (b : Basis l) (c : Basis m) (F : ZMat d e) (gen : ∀ x ∈ l, Span m (F x))

/-- Coordinates of a homomorphism specified on the ambient lattices.
Preservation of target membership is only needed on the supplied generators. -/
def restrict (gen : ∀ x ∈ l, Span m (F x)) : ZMat b.rank c.rank where
  act x := c.read (F (b.B x))
  add x y i := by
    apply congrFun _ i
    apply c.injective
    rw [c.right _ ((b.inside _).image F gen),funext (c.B.add _ _),
      c.right _ ((b.inside x).image F gen),c.right _ ((b.inside y).image F gen),
      funext (b.B.add x y),funext (F.add _ _)]

theorem restrict_eval (x : Vec b.rank) :
    c.B (b.restrict c F gen x) = F (b.B x) :=
  c.right _ ((b.inside _).image F gen)

theorem restrict_comp {n : List (Vec f)} (a : Basis n) (G : ZMat e f)
    (hg : ∀ y ∈ m, Span n (G y)) (h : ∀ x ∈ l, Span n ((F.mul G) x)) :
    (b.restrict c F gen).mul (c.restrict a G hg) = b.restrict a (F.mul G) h := by
  apply ZMat.ext; funext x; apply a.injective
  change a.B (c.restrict a G hg (b.restrict c F gen x)) = _
  rw [restrict_eval,restrict_eval,restrict_eval]; rfl

variable {r : Nat} (T : ZMat d d) (O : Fin r → ZMat d d)
  (ht : ∀ x ∈ l, Span l (T x)) (ho : ∀ i, ∀ x ∈ l, Span l (O i x))

def node : OrderGraph.Node b.rank r := (b.restrict b T ht,fun i => b.restrict b (O i) (ho i))

def chart : OrderGraph.ExactCharts.Chart T.act (fun i => (O i).act) (b.node T O ht ho) where
  embed := b.B.act
  inject := b.injective
  time := b.restrict_eval b T ht
  marks i := b.restrict_eval b (O i) (ho i)

end Basis

/-- First k input coordinates agree, with k allowed to exceed d. -/
def Agree (k : Nat) (x y : Vec d) := ∀ i : Fin d, i.val < k → x i = y i

/-- Back substitution can complete any extendible initial segment to an
element of the given integral span, even when the remaining coordinates
of the input were chosen arbitrarily. -/
def complete : {d : Nat} → List (Vec d) → Vec d → Vec d
  | 0, _, _ => fun _ => 0
  | _+1, q, x =>
    let p := pivot q
    let y := complete (smaller q) (drop p x)
    fun i => pad y i + (x 0 / p 0) * p i

theorem complete_in (l : List (Vec d)) (x : Vec d) : Span l (complete l x) := by
  induction d with
  | zero => exact .zero
  | succ d ih =>
    exact (pad_in (ih (smaller l) _)).add ((pivot_in l).scale _)

theorem complete_agree {x y : Vec d} {k} (agree : Agree k x y) (hy : Span l y) :
    Agree k (complete l x) y := by
  induction d generalizing k with
  | zero => intro i; exact Fin.elim0 i
  | succ d ih =>
    cases k with
    | zero => intro i h; omega
    | succ k =>
      have h := agree 0 (by simp)
      have ag : Agree k (drop (pivot l) x) (drop (pivot l) y) := by
        intro j hj
        simp only [drop,step,h,agree j.succ (by simp [hj])]
      have recu := ih ag (smaller_in hy)
      intro i
      cases i using Fin.cases
      · intro _
        simp only [complete,pad_zero,Int.zero_add,h,Int.ediv_mul_cancel (divides hy)]
      · intro hi
        rw [complete]
        dsimp only
        rw [pad_succ,recu _ (by simpa using hi),h]
        exact Int.sub_add_cancel .. 

open RelationTail

/-- The extra coordinates in the graph generators record origin.
This works for rectangular maps with a nontrivial kernel. -/
def graph (F : ZMat d e) (l : List (Vec d)) : List (Vec (e+d)) :=
  l.map (fun x => join (F x) x)

theorem graph_sound {F : ZMat d e} {v} (h : Span (graph F l) v) :
    Span l (last v) ∧ F (last v) = first v := by
  induction h with
  | zero => exact ⟨.zero,F.zero⟩
  | gen hm =>
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    rw [first_join,last_join]
    exact ⟨.gen hx,rfl⟩
  | add _ _ u v =>
    exact ⟨u.1.add v.1,by rw [last_sum,funext (F.add _ _),u.2,v.2]; rfl⟩
  | scale a _ u =>
    exact ⟨u.1.scale a,by
      change F (fun i => a * last _ i) = _
      rw [mat_scale,u.2]; rfl⟩

theorem graph_image {F : ZMat d e} {y} (h : Span (l.map F.act) y) :
    ∃ v, Span (graph F l) v ∧ first v = y := by
  induction h with
  | zero => exact ⟨_,.zero,rfl⟩
  | gen hm =>
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    exact ⟨join (F x) x,.gen (List.mem_map.mpr ⟨x,hx,rfl⟩),first_join ..⟩
  | add _ _ u v =>
    obtain ⟨x,hx,rfl⟩ := u
    obtain ⟨y,hy,rfl⟩ := v
    exact ⟨_,hx.add hy,rfl⟩
  | scale a _ u =>
    obtain ⟨x,hx,rfl⟩ := u
    exact ⟨_,hx.scale a,rfl⟩

def preimage (F : ZMat d e) (l : List (Vec d)) (y : Vec e) : Vec d :=
  last (complete (graph F l) (join y (fun _ => 0)))

theorem preimage_in (F : ZMat d e) (l : List (Vec d)) (y : Vec e) :
    Span l (preimage F l y) :=
  (graph_sound (complete_in (graph F l) _)).1

theorem preimage_ok {F : ZMat d e} {y : Vec e} (h : Span (l.map F.act) y) :
    F (preimage F l y) = y := by
  obtain ⟨v,hv,rfl⟩ := graph_image h
  let x := join (first (d:=e) v) (fun _ : Fin d => (0:Int))
  have a : Agree e x v := by
    intro i hi
    let j : Fin e := ⟨i.val,hi⟩
    have eq : i = j.castAdd d := Fin.ext rfl
    rw [eq]
    exact join_left .. 
  exact (graph_sound (complete_in (graph F l) x)).2.trans
    (funext fun i => complete_agree a hv (left i) i.isLt)

#print axioms basis
#print axioms Basis.member_iff
#print axioms Basis.chart
#print axioms preimage_ok

def standard (d : Nat) : List (Vec d) := (List.finRange d).map unitVec

theorem standard_span (x : Vec d) : Span (standard d) x := by
  apply vec_ind (P := Span (standard d)) .zero _ (fun _ _ => Span.add) _ x
  · intro i
    exact .gen (List.mem_map.mpr ⟨i,by simp,rfl⟩)
  · intro y h
    simpa only [Int.neg_one_mul] using h.scale (-1)

def image (F : ZMat d e) : List (Vec e) := (standard d).map F.act

theorem image_iff (F : ZMat d e) (y : Vec e) : Span (image F) y ↔ ∃ x, F x = y := by
  constructor
  · intro h
    exact ⟨_,preimage_ok (l:=standard d) (F:=F) h⟩
  · rintro ⟨x,rfl⟩
    exact (standard_span x).image F (fun a h => .gen (List.mem_map.mpr ⟨a,h,rfl⟩))

theorem by_units {F G : ZMat d e} (h : ∀ i, F (unitVec i) = G (unitVec i)) : F = G := by
  rw [←F.expand,←G.expand,show F.entry = G.entry from funext h]

/-- Simultaneous integral lift of all rows through a rectangular map. -/
def lift (F : ZMat d e) (G : ZMat f e) : ZMat f d :=
  ZMat.ofRows (fun i => preimage F (standard d) (G (unitVec i)))

def liftTest (F : ZMat d e) (G : ZMat f e) : Bool :=
  let b := basis (image F)
  decide (∀ i, b.member (G (unitVec i)) = true)

theorem lift_ok {F : ZMat d e} {G : ZMat f e} (h : liftTest F G = true) :
    (lift F G).mul F = G := by
  simp only [liftTest,decide_eq_true_eq,Basis.member_iff] at h
  apply by_units
  intro i
  have he : lift F G (unitVec i) = preimage F (standard d) (G (unitVec i)) :=
    funext (ZMat.entry_ofRows _ _)
  change F (lift F G (unitVec i)) = _
  rw [he]
  exact preimage_ok (l:=standard d) (h i)

theorem liftTest_iff (F : ZMat d e) (G : ZMat f e) :
    liftTest F G = true ↔ ∃ H : ZMat f d, H.mul F = G := by
  refine ⟨fun h => ⟨_,lift_ok h⟩,?_⟩
  rintro ⟨H,rfl⟩
  simp only [liftTest,decide_eq_true_eq,Basis.member_iff,image_iff]
  exact fun i => ⟨H (unitVec i),rfl⟩

#print axioms image_iff
#print axioms liftTest_iff
end SFTDimension.IntegralPivot
