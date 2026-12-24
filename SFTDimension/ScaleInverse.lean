import SFTDimension.NilImage

/-!
Clear denominators in the inverse of a nilpotent perturbation.
The endomorphism ring acts on an abelian group. We require injectivity
of the single scaling operation used for denominators. We do not need
a scalar division operation, a rational basis, or inverse powers of time.
-/
namespace SFTDimension.FilteredRadical
open Lean.Grind IntModule AddCommGroup
variable {E V : Type} [Ring E] [IntModule V]

structure Action (E V : Type) [Ring E] [IntModule V] where
  act : E → V → V
  one : ∀ v, act 1 v = v
  mul : ∀ x y v, act (x*y) v = act x (act y v)
  plus : ∀ x y v, act (x+y) v = act x v + act y v
  scale : ∀ (i : Int) x v, act (i • x) v = i • act x v
  add : ∀ x u v, act x (u+v) = act x u + act x v
  linear : ∀ x (i : Int) v, act x (i • v) = i • act x v

namespace Action
variable (A : Action E V) {I : Ideal E} {r : Int} {x : E} {h : V → V}

theorem sub (x : E) (u v : V) : A.act x (u-v) = A.act x u - A.act x v := by
  have e := A.add x (u-v) v
  rw [sub_add_cancel] at e
  exact (sub_eq_iff.mpr e).symm

theorem minus (x : E) (u : V) : A.act (-x) u = -(A.act x u) := by
  have e := A.scale (-1) x u
  rwa [neg_zsmul,one_zsmul,neg_zsmul,one_zsmul] at e

/-- After t steps, the residual error is (-x)^t on h(v)−v. -/
theorem geometric_scaled (eq : ∀ v, r • (h v - v) = A.act x v) (t : Nat) :
    ∃ w : E, ∀ v, A.act w (h v) =
      (r^t) • v + iterOp (A.act (-x)) t (h v - v) := by
  induction t with
  | zero =>
    refine ⟨1,fun v => ?_⟩
    rw [A.one,Int.pow_zero,one_zsmul,iterOp]; grind
  | succ k ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨(r^(k+1)) • (1:E) + (-x)*w,fun v => ?_⟩
    rw [A.plus,A.scale,A.one,A.mul,hw,A.add,A.linear,A.minus x v,← eq,
      Int.pow_succ,mul_zsmul,mul_zsmul,iterOp]
    simp only [zsmul_neg,zsmul_sub]
    grind

def NilOn (I : Ideal E) : Prop :=
  ∀ a, I.mem a → ∃ t, ∀ v, iterOp (A.act a) t v = 0

theorem clear_inverse (nil : A.NilOn I) (hx : I.mem x)
    (eq : ∀ v, r • (h v - v) = A.act x v) :
    ∃ (t : Nat) (w : E), ∀ v, A.act w (h v) = (r^t) • v := by
  obtain ⟨t,kill⟩ := nil _ (Ideal.neg hx)
  obtain ⟨w,hw⟩ := A.geometric_scaled eq t
  exact ⟨t,w,fun v => by rw [hw,kill]; grind⟩

theorem pow_injective (inj : Function.Injective (fun v : V => r • v)) (t : Nat) :
    Function.Injective (fun v : V => r^t • v) := by
  induction t with
  | zero => intro a b eq; simpa only [Int.pow_zero,one_zsmul] using eq
  | succ t ih =>
    intro a b eq
    simp only [Int.pow_succ,mul_zsmul] at eq
    exact inj (ih eq)

theorem scaled_nil (nil : A.NilOn I) (hx : I.mem x)
    (inj : Function.Injective (fun v : V => r • v))
    (eq : ∀ v, r • h v = A.act x v) :
    ∃ t, ∀ v, iterOp h t v = 0 := by
  have iterate (t : Nat) (v) : r^t • iterOp h t v = iterOp (A.act x) t v := by
    induction t with
    | zero => rw [Int.pow_zero,one_zsmul,iterOp,iterOp]
    | succ k ih => rw [Int.pow_succ,mul_zsmul,iterOp,eq,← A.linear,ih,iterOp]
  obtain ⟨t,kill⟩ := nil _ hx
  refine ⟨t,fun v => pow_injective inj t ?_⟩
  dsimp only
  rw [iterate,kill,zsmul_zero]

theorem scaled_sub (inj : Function.Injective (fun v : V => r • v))
    (eq : ∀ v, r • h v = A.act x v) :
    ∀ a b, h (a-b) = h a - h b := by
  intro a b
  apply inj
  dsimp only
  rw [zsmul_sub,eq,eq,eq,A.sub]

theorem bijective (nil : A.NilOn I) (hx : I.mem x)
    (inj : Function.Injective (fun v : V => r • v))
    (eq : ∀ v, r • (h v - v) = A.act x v) :
    Function.Injective h ∧ Function.Surjective h := by
  let J := fun v => h v - v
  have e : ∀ v, r • J v = A.act x v := eq
  have k := A.scaled_nil nil hx inj e
  have l := A.scaled_sub inj e
  have same (v) : v + J v = h v := by unfold J; grind
  constructor
  · intro a b g
    apply nil_injective l k
    dsimp only
    rw [same,same,g]
  · intro v
    obtain ⟨u,_,p⟩ := (nil_image (P:=fun _ => True) trivial
      (fun _ _ => trivial) l (fun _ => trivial) k v).mp trivial
    exact ⟨u,(same u).symm.trans p⟩

/-- All two such restricted images agree as soon as one is contained
in the other. The difference on the target is nilpotent, even if the
two original endomorphisms do not commute. -/
theorem relative {y : E} {f : V → V} (nil : A.NilOn I) (hx : I.mem x) (hy : I.mem y)
    (inj : Function.Injective (fun v : V => r • v))
    (eq : ∀ v, r • (h v - v) = A.act x v)
    (eq' : ∀ v, r • (f v - v) = A.act y v) :
    ∃ N : V → V, (∀ a b, N (a-b) = N a - N b) ∧ (∃ j, ∀ v, iterOp N j v = 0) ∧
      ∀ v, f v = h v + N (h v) := by
  obtain ⟨j,s⟩ := A.bijective nil hx inj eq
  obtain ⟨t,w,hw⟩ := A.clear_inverse nil hx eq
  let g := fun v => Classical.choose (s v)
  have hg (v) : h (g v) = v := Classical.choose_spec (s v)
  have gh (v) : g (h v) = v := j (hg _)
  let N := fun v => f (g v) - v
  have e (v) : f v = h v + N (h v) := by unfold N; rw [gh]; grind
  have idn (v) : r^(t+1) • N v = A.act ((y + -x)*w) v := by
    obtain ⟨a,rfl⟩ := s v
    have q : r • N (h a) = A.act y a + -(A.act x a) := by
      unfold N
      rw [gh,←eq,←eq',zsmul_sub,zsmul_sub,zsmul_sub]
      grind
    rw [Int.pow_succ,mul_zsmul,q,A.mul,hw,A.linear,A.plus,A.minus]
  have ix := pow_injective inj (t+1)
  exact ⟨N,A.scaled_sub ix idn,A.scaled_nil nil (I.right (I.add hy (Ideal.neg hx)) w) ix idn,e⟩

end Action
end SFTDimension.FilteredRadical
