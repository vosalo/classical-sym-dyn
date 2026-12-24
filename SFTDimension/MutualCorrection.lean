import SFTDimension.BoundedCorrection

/-!
Two independently supplied inclusions of nilpotent type force equality.
No inverse relation between the two witnesses is assumed. The finite
lists for the two directions may use different scalings.
-/
namespace SFTDimension.FilteredRadical.Action
open Lean.Grind IntModule AddCommGroup BetweenLattices
variable {E V : Type} [Ring E] [IntModule V]
  {I : Ideal E} {c d x y : E} {P Q C : V → Prop} {h f : V → V} {r s : Int}
  (A : Action E V)

/-- The composite can be cleared at the product of the denominators. -/
theorem graph_comp (eq : ∀ v, A.Graph r x v (h v))
    (eq' : ∀ v, A.Graph s y v (f v)) (v : V) :
    A.Graph (r*s) (r • y + s • x + y*x) v (f (h v)) := by
  unfold Graph at *
  rw [A.plus,A.plus,A.scale,A.scale,A.mul,←eq,A.linear,A.sub,
    show f (h v) - v = (f (h v) - h v) + (h v - v) by grind,
    zsmul_add,mul_zsmul,eq',Int.mul_comm,mul_zsmul,zsmul_sub]
  simp only [zsmul_sub]
  grind

/-- On Q the endomorphism h ∘ f is I plus a nilpotent operator
stabilizing Q. It is surjective there even if h and f are unrelated. -/
theorem mutual_onto (nil : A.NilOn I) (hx : I.mem x) (hy : I.mem y)
    (ir : Function.Injective (fun v : V => r • v))
    (is : Function.Injective (fun v : V => s • v))
    (eq : ∀ v, A.Graph r x v (h v)) (eq' : ∀ v, A.Graph s y v (f v))
    (group : Subgroup Q) (forward : Included (image h P) Q)
    (back : Included (image f Q) P) : image h P = Q := by
  have act := A.graph_comp eq' eq
  have inc : Included (image (fun v => h (f v)) Q) Q := by
    rintro _ ⟨v,hv,rfl⟩
    exact forward ⟨f v,back ⟨v,hv,rfl⟩,rfl⟩
  have inj : Function.Injective (fun v : V => (s*r) • v) := by
    intro a b e
    simp only [mul_zsmul] at e
    exact ir (is e)
  have ih : I.mem (s • x + r • y + x*y) :=
    I.add (I.add (Ideal.scale _ hx) (Ideal.scale _ hy)) (I.right hx _)
  have zero : ∀ v, A.Graph (s*r) 0 v (id v) := by
    intro v
    unfold Graph
    rw [id,sub_self,zsmul_zero]
    have a := A.scale 0 0 v
    rw [zero_zsmul,zero_zsmul] at a
    exact a.symm
  have idq : image id Q = Q := by funext v; simp [image]
  have onto := (A.onto_of_inclusion nil I.zero ih inj zero act group idq inc).1
  funext u
  apply propext
  refine ⟨fun q => forward q,fun hu => ?_⟩
  rw [←onto] at hu
  obtain ⟨v,hv,rfl⟩ := hu
  exact ⟨f v,back ⟨v,hv,rfl⟩,rfl⟩

def Sends (I : Ideal E) (P Q : V → Prop) (k : Nat) : Prop :=
  ∃ x, I.mem x ∧ ∃ h : V → V, (∀ v, A.Graph k x v (h v)) ∧ Included (image h P) Q

def Hits (L : Lattice I c) (P Q : V → Prop) (k m : Nat) : Prop :=
  ∃ x ∈ residues m L.basis, ∃ h : V → V,
    (∀ v, A.Graph k x v (h v)) ∧ image h P = Q

theorem Hits.sends {L : Lattice I c} {k m : Nat} (yes : A.Hits L P Q k m) :
    A.Sends I P Q k := by
  obtain ⟨x,mem,h,g,e⟩ := yes
  exact ⟨x,residues_mem L.inside mem,h,g,by rw [e]; exact fun _ a => a⟩

theorem hits_of_mutual (L : Lattice I c) (dc : d*c = 1)
    {a b k l : Nat} (pos : 0 < k*b*a)
    (nil : A.NilOn I)
    (ir : Function.Injective (fun v : V => (k:Int) • v))
    (is : Function.Injective (fun v : V => (l:Int) • v))
    (group : Subgroup Q)
    (upper : ∀ v, P v → C ((b:Int) • v))
    (lower : ∀ v, C v → Q ((a:Int) • v))
    (pres : ∀ z, I.mem z → ∀ v, C v → C (A.act z v))
    (left : A.Sends I P Q k) (right : A.Sends I Q P l) :
    A.Hits L P Q k (k*b*a) := by
  obtain ⟨x,hx,h,g,m⟩ := left
  obtain ⟨y,hy,f,q,n⟩ := right
  have full := A.mutual_onto nil hx hy ir is g q group m n
  obtain ⟨z,mem,_,v,act,onto,_⟩ := A.small_correction L dc a b k pos nil hx ir g
    group full upper lower pres
  exact ⟨z,mem,v,act,onto⟩

/-- Two inclusions with unrestricted ideal coefficients are equivalent
to exact comparisons in both bounded lists. Each scalar is allowed to
share prime factors with the time determinant. -/
theorem finite_pair (L : Lattice I c) (dc : d*c = 1)
    {a b k l : Nat} (pos : 0 < k*b*a) (pos' : 0 < l*a*b)
    (nil : A.NilOn I)
    (ir : Function.Injective (fun v : V => (k:Int) • v))
    (is : Function.Injective (fun v : V => (l:Int) • v))
    (gp : Subgroup P) (gq : Subgroup Q)
    (up : ∀ v, P v → C ((b:Int) • v))
    (uq : ∀ v, Q v → C ((a:Int) • v))
    (lp : ∀ v, C v → P ((b:Int) • v))
    (lq : ∀ v, C v → Q ((a:Int) • v))
    (pres : ∀ z, I.mem z → ∀ v, C v → C (A.act z v)) :
    A.Sends I P Q k ∧ A.Sends I Q P l ↔
      A.Hits L P Q k (k*b*a) ∧ A.Hits L Q P l (l*a*b) := by
  exact ⟨fun ⟨u,v⟩ =>
    ⟨A.hits_of_mutual L dc pos nil ir is gq up lq pres u v,
     A.hits_of_mutual L dc pos' nil is ir gp uq lp pres v u⟩,
    fun ⟨u,v⟩ => ⟨Hits.sends A u,Hits.sends A v⟩⟩

end SFTDimension.FilteredRadical.Action
