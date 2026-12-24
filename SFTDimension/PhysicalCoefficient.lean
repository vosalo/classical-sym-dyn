import SFTDimension.RectPositive
import SFTDimension.RectPhysicalSupport
import SFTDimension.SupplierWords

/-!
Physical operator equality implies the signed graph coefficient
identity. The increment is recovered from the action on the unit
columns. No separate convolution assumption is used.
-/
namespace SFTDimension.Stream.Physical
open Whitehead PresentationModel Precision LayerSymbol DirectCut Shear SeriesSlot
open Lean.Grind AddCommMonoid AddCommGroup
open Rectangle Rectangle.Positive.Coeff
variable {e n : Nat} {A B : Counts (e+2)}
  {Y : Hom (Board e) (Board e)}

def atC (z : Board e) (i : Fin (e+2)) (k : Nat) := code z (position i) k
def IsColumn (z : Board e) (A : Counts (e+2)) (i : Fin (e+2)) :=
  ∀ a k, atC z a k = SupplierWords.column A i a k

theorem unit_column (i : Fin (e+2)) :
    IsColumn (ins (position i) scalar) (fun _ => 0) i := by
  intro a k
  have eq : position a = position i ↔ a = i :=
    ⟨fun h => by simpa only [number_pos] using congrArg number h,congrArg _⟩
  simp only [atC,ins_code,eq]
  cases k <;> simp [scalar,SupplierWords.column]

theorem basis_column (i : Fin (e+2)) :
    unpack e ((PresentationModel.basis (Z (e+2))).gen i) = ins (position i) scalar := by
  apply inj
  funext j k
  rw [← pos_number j]
  change atC (unpackAt (seed (Z (e+2)) (unitVec i))) (number j) k =
    atC (ins (position i) scalar) (number j) k
  rw [unit_column i,atC,codeUnpack,number_pos]
  cases k with
  | zero =>
    change unitVec i (number j) = _
    simp [unitVec,SupplierWords.column,eq_comm]
  | succ k =>
    change (Z (e+2)).pow (k+1) (unitVec i) (number j) = -(0:Int)
    rw [Int.neg_zero]
    rfl

theorem determined {R S : Hom (Board e) (Board e)}
    (h : ∀ i : Fin (e+2), R (ins (position i) scalar) = S (ins (position i) scalar)) :
    ∀ z, R z = S z := by
  have t : R.comp (unpack e) = S.comp (unpack e) := by
    apply (PresentationModel.basis (Z (e+2))).unique
    intro i
    rw [Hom.comp_fn,Hom.comp_fn,basis_column,h]
  intro z
  exact (congrArg R.fn (unpackPack z).symm).trans
    ((congrArg (fun u : Hom (M (e+2)) (Board e) => u (pack e z)) t).trans
      (congrArg S.fn (unpackPack z)))

def term (i : Edge (e+2)) : Hom (Board e) (Board e) :=
  (ins (position i.src)).comp ((T.power (i.extra+1)).comp (proj (position i.dst)))

def terms : List (Edge (e+2)) → Hom (Board e) (Board e)
  | [] => Interpolate.zeroHom _ _
  | i :: l => (term i).plus (terms l)

theorem term_formula (i : Edge (e+2)) {b : Fin (e+2)} {x : Board e}
    (c : IsColumn x A b) (a : Fin (e+2)) (k : Nat) :
    atC (term i x) a (k+1) = -change A i ⟨a,b,k⟩ := by
  have eq : position a = position i.src ↔ a = i.src :=
    ⟨fun h => by simpa only [number_pos] using congrArg number h,congrArg _⟩
  simp only [atC,term,Hom.comp_fn,ins_code,eq,power_at]
  have u := c i.dst (k+1-(i.extra+1))
  unfold atC code at u
  rw [u,←SupplierWords.one_term A i.src i.dst a b i.extra k]
  split <;> simp_all only [true_and,false_and,if_false]

theorem terms_formula (l : List (Edge (e+2))) {b : Fin (e+2)} {x : Board e}
    (c : IsColumn x A b) (a : Fin (e+2)) (k : Nat) :
    atC (terms l x) a (k+1) = -sum A l ⟨a,b,k⟩ := by
  induction l with
  | nil => rw [sum,Int.neg_zero]; change atC (0 : Board e) a (k+1) = _; rw [atC,code,Hom.zero]; rfl
  | cons i l ih =>
    rw [terms,Hom.plus_fn,atC,code_add]
    change atC (term i x) a _ + atC (terms l x) a _ = _
    rw [term_formula i c,ih,sum]; omega

theorem terms_zero (l : List (Edge (e+2))) (x : Board e) (a : Fin (e+2)) :
    atC (terms l x) a 0 = 0 := by
  induction l with
  | nil => change atC (0 : Board e) a 0 = _; rw [atC,code,Hom.zero]; rfl
  | cons i l ih =>
    unfold atC at *
    rw [terms,Hom.plus_fn,code_add,ih,Int.add_zero,term,Hom.comp_fn,Hom.comp_fn,
      ins_code,power_at,if_neg (show ¬i.extra+1 ≤ 0 by omega)]
    simp

def synthesis (Y : Hom (Board e) (Board e)) (n : Nat) :=
  (terms (pos (coeff Y) n)).plus (terms (neg (coeff Y) n)).minus

theorem at_neg (z : Board e) (a : Fin (e+2)) (k : Nat) :
    atC (-z) a k = -atC z a k := by
  rw [atC,code,Hom.neg]
  rfl

theorem synthesis_column {b : Fin (e+2)} {x : Board e} (c : IsColumn x A b)
    (a : Fin (e+2)) (k : Nat) :
    atC (synthesis Y n x) a (k+1) =
    -weighted A (coeff Y) (keys (e+2) n) ⟨a,b,k⟩ := by
  rw [synthesis,Hom.plus_fn,Hom.minus_fn,atC,code_add]
  change atC _ a _ + atC _ a _ = _
  rw [at_neg,terms_formula _ c,terms_formula _ c,weighted_eq,pos,neg]
  omega

theorem synthesis_zero (x : Board e) (a : Fin (e+2)) :
    atC (synthesis Y n x) a 0 = 0 := by
  rw [synthesis,Hom.plus_fn,Hom.minus_fn,atC,code_add]
  change atC _ a _ + atC _ a _ = _
  rw [at_neg,terms_zero,terms_zero]; omega

theorem synthesis_exact (bound : ∀ i, n ≤ i.extra → coeff Y i = 0)
    (delay : ∀ z i, atC (Y z) i 0 = 0) : ∀ z, synthesis Y n z = Y z := by
  apply determined
  intro i
  apply inj
  funext j k
  rw [←pos_number j]
  change atC _ (number j) k = atC _ (number j) k
  cases k with
  | zero => rw [synthesis_zero,delay]
  | succ k =>
    rw [synthesis_column (unit_column i),weighted_product _ _ _ bound]
    have zero (u : Edge (e+2)) : produce (fun _ => 0) u ⟨number j,i,k⟩ = 0 := by
      unfold produce; split <;> rfl
    have rz (p : Nat) : (List.replicate p (0:Int)).sum = 0 := by
      induction p with
      | zero => rfl
      | succ p ih => rw [List.replicate_succ,List.sum_cons,ih,Int.zero_add]
    simp only [product,zero,Int.mul_zero,List.map_const',rz,
      Int.zero_sub,Int.neg_neg]
    rfl

def Acts (Y : Hom (Board e) (Board e)) (A B : Counts (e+2)) :=
  ∀ i, ∃ z, IsColumn z A i ∧ IsColumn (z + Y z) B i

theorem action_formula (bound : ∀ i, n ≤ i.extra → coeff Y i = 0)
    (delay : ∀ z i, atC (Y z) i 0 = 0) (h : Acts Y A B) : Apply A B (coeff Y) n := by
  refine ⟨bound,?_⟩
  rintro ⟨a,b,k⟩
  obtain ⟨z,u,v⟩ := h b
  have t := v a (k+1)
  have f : atC (z+Y z) a (k+1) = atC z a (k+1) + atC (Y z) a (k+1) := code_add .. 
  rw [f,←synthesis_exact bound delay z,synthesis_column u,u] at t
  simp only [SupplierWords.column] at t
  omega

theorem finite_coeff (Y : Hom (Board e) (Board e)) :
    ∃ n, ∀ i, n ≤ i.extra → coeff Y i = 0 := by
  let v (i : Fin (e+2)) := pack e (Y (ins (position i) scalar))
  have ev (i : Fin (e+2)) : ∃ n, ∀ k ≥ n, (v i).atN (k+1) = fun _ => 0 := by
    obtain ⟨n,h⟩ := (v i).law
    exact ⟨n,h⟩
  obtain ⟨n,t⟩ := uniform_fin ev
  exact ⟨n,fun i h => congrFun (t i.extra h i.dst) i.src⟩

theorem delayed_at {h k : Nat} (d : Deep h Y) (hk : k < h) (x : Board e) (i : Fin (e+2)) :
    atC (Y x) i k = 0 := by
  obtain ⟨z,g⟩ := d x
  rw [atC,code,g,Hom.power,power_at,if_neg (by omega)]

variable {m : Fin 4 → Idx e} {P : Hom (Board e) (Board e)}
  {h : Nat}

theorem signed_support (hm : Function.Injective m) (hp : Supports m P)
    (r : Shear.Rect P Y) : SignedRect (coeff Y) := by
  intro i j hi hj
  have t := supportList (L := [i,j]) hm hp r (by
    simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro k (rfl|rfl) <;> assumption)
  exact t _ (by simp) _ (by simp)

/-- The intermediate tables can be signed. This lemma needs no lower
bound, no explicit polynomial degree cutoff and no edge enumeration. -/
theorem signed_action (hm : Function.Injective m) (hp : Supports m P)
    (r : Shear.Rect P Y) (d : Deep h Y) (hh : 0 < h) (a : Acts Y A B) :
    SignedRect (coeff Y) ∧ ∃ n, Apply A B (coeff Y) n := by
  obtain ⟨k,t⟩ := finite_coeff Y
  exact ⟨signed_support hm hp r,k,action_formula t (delayed_at d hh) a⟩

theorem tiling (hm : Function.Injective m) (hp : Supports m P)
    (r : Shear.Rect P Y) (d : Deep h Y) (hh : 0 < h) (a : Acts Y A B)
    (ha : Good A) (hb : Good B) :
    Nonempty (Conj A B) ∧ ∀ i, i.extra+1 < h → B i = A i := by
  obtain ⟨s,n,u⟩ := signed_action hm hp r d hh a
  refine ⟨conjugacy u s ha hb,?_⟩
  intro i hi
  exact short (w:=h-1) u (fun j hj => delayed_at d (by omega) _ _) i (by omega)

end SFTDimension.Stream.Physical
