import SFTDimension.SignedPath
import SFTDimension.LatticePath

/-!
The actual integer cost on a family of based lattices. The input is
a system of time-stable subgroups with additive injective coordinates
and a common additive endomorphism. The matrices of inclusion and
return are constructed from these coordinates. Their triangle follows
by coordinate injectivity and the integer cost triangle.
-/
namespace SFTDimension.Signed
open LatticePath

theorem finite_group (n : Nat) [NeZero n] : GroupLaws (Fin n) := by
  have assoc (a b c : Fin n) : a+b+c = a+(b+c) := by
    apply Fin.ext
    simp [Fin.add_def,Nat.add_assoc]
  have neg (a : Fin n) : -a+a = 0 := by
    apply Fin.ext
    simp [Fin.add_def,Fin.neg_def,Nat.sub_add_cancel (Nat.le_of_lt a.isLt)]
  refine ⟨assoc,Fin.zero_add,neg,?_⟩
  intro a b d he
  have e : d + -d = 0 := by
    rw [show d + -d = -d + d by apply Fin.ext; simp [Fin.add_def,Nat.add_comm],neg]
  have h := congrArg (· + -d) he
  simpa only [assoc,e,Fin.add_zero] using h

variable {L V : Type} [LE L] [Add V] {S : System L} {T : V → V}
variable {d e n : Nat} {x y z : L}

structure Coordinates (S : System L) (T : V → V) where
  rank : L → Nat
  basis : ∀ x, Vec (rank x) → V
  inject : ∀ x, Function.Injective (basis x)
  add : ∀ x u v, basis x (fun i => u i + v i) = basis x u + basis x v
  sub : ∀ {x y}, x ≤ y → ∀ u, ∃ v, basis y v = basis x u
  time : ∀ x u, ∃ v, basis (S.T x) v = T (basis x u)
  linear : ∀ u v, T (u + v) = T u + T v

namespace Coordinates
variable (C : Coordinates S T)

theorem convert (p : Vec d → V) (b : Vec e → V) (inj : Function.Injective b)
    (pa : ∀ u v, p (fun i => u i + v i) = p u + p v)
    (ba : ∀ u v, b (fun i => u i + v i) = b u + b v)
    (h : ∀ u, ∃ v, b v = p u) : ∃ f : ZMat d e, ∀ u, b (f u) = p u := by
  let f := fun u => Classical.choose (h u)
  have he (u) : b (f u) = p u := Classical.choose_spec (h u)
  refine ⟨⟨f,?_⟩,he⟩
  intro u v i
  have eq : f (fun j => u j + v j) = fun j => f u j + f v j := by
    apply inj
    rw [he,pa,ba,he,he]
  exact congrFun eq i

theorem matrices (x y : L) (h : S.Edge x y) :
    ∃ (R : ZMat (C.rank x) (C.rank y)) (Q : ZMat (C.rank y) (C.rank x)),
      (∀ u, C.basis y (R u) = C.basis x u) ∧
      (∀ v, C.basis x (Q v) = T (C.basis y v)) := by
  obtain ⟨R,hr⟩ := convert _ _ (C.inject y) (C.add x) (C.add y) (C.sub h.1)
  have ht (v) : ∃ u, C.basis x u = T (C.basis y v) := by
    obtain ⟨w,hw⟩ := C.time y v
    obtain ⟨u,hu⟩ := C.sub h.2 w
    exact ⟨u,hu.trans hw⟩
  obtain ⟨Q,hq⟩ := convert (fun v => T (C.basis y v)) _ (C.inject x)
    (by intros; simp only [C.add,C.linear]) (C.add x) ht
  exact ⟨R,Q,hr,hq⟩

noncomputable def forward (h : S.Edge x y) :=
  Classical.choose (C.matrices x y h)
noncomputable def backward (h : S.Edge x y) :=
  Classical.choose (Classical.choose_spec (C.matrices x y h))

theorem inc (h : S.Edge x y) (u) :
    C.basis y (C.forward h u) = C.basis x u :=
  (Classical.choose_spec (Classical.choose_spec (C.matrices x y h))).1 u

theorem ret (h : S.Edge x y) (v) :
    C.basis x (C.backward h v) = T (C.basis y v) :=
  (Classical.choose_spec (Classical.choose_spec (C.matrices x y h))).2 v

noncomputable def clock (x : L) := C.backward (S.selfEdge x)

theorem product (h : S.Edge x y) : (C.forward h).mul (C.backward h) = C.clock x := by
  apply ZMat.ext; funext u; apply C.inject x
  simp only [ZMat.mul,clock,C.ret,C.inc]

theorem reverse_product (h : S.Edge x y) : (C.backward h).mul (C.forward h) = C.clock y := by
  apply ZMat.ext; funext u; apply C.inject y
  simp only [ZMat.mul,clock,C.ret,C.inc]

noncomputable def step (h : S.Edge x y) :
    Walk (C.clock x) (C.clock y) (C.forward h) 0 :=
  .edge _ _ (C.product h) (C.reverse_product h)

noncomputable def edgeCost (n : Nat) [NeZero n] (x y : L) : Fin n := by
  classical
  exact if h : S.Edge x y then ⟨cost (C.forward h) (C.backward h) n,
    cost_bound _ _ (Nat.pos_of_ne_zero (NeZero.ne _))⟩ else 0

theorem edgeCost_eq [NeZero n] (h : S.Edge x y) :
    (C.edgeCost n x y).val = (C.step h).value n := by
  simp only [edgeCost,dif_pos h,step,Walk.value]

theorem triangle_cost [NeZero n] (h : S.Edge x y) (g : S.Edge y z) (r : S.Edge x z) :
    C.edgeCost n x y + C.edgeCost n y z = C.edgeCost n x z := by
  have a : (C.forward h).mul (C.forward g) = C.forward r := by
    apply ZMat.ext; funext u; apply C.inject z
    simp only [ZMat.mul,C.inc]
  have b : (C.forward g).mul (C.backward r) = C.backward h := by
    apply ZMat.ext; funext u; apply C.inject x
    simp only [ZMat.mul,C.ret,C.inc]
  have c : (C.backward r).mul (C.forward h) = C.backward g := by
    apply ZMat.ext; funext u; apply C.inject y
    simp only [ZMat.mul,C.ret,C.inc]
  have ht := triangle (C.forward h) (C.forward g) (C.backward r)
    (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [a,b,c] at ht
  apply Fin.ext
  simpa only [Fin.add_def,edgeCost,dif_pos h,dif_pos g,dif_pos r] using ht.symm

noncomputable def character (n : Nat) [NeZero n] : Character S (Fin n) :=
  ⟨finite_group _,C.edgeCost n,C.triangle_cost⟩

theorem independent (n : Nat) [NeZero n] (p q : LatticePath.Path S x y) :
    (C.character n).sum p = (C.character n).sum q :=
  (C.character n).path_independent p q

end Coordinates
end SFTDimension.Signed
