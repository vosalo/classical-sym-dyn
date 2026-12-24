import SFTDimension.ScaleInverse
import SFTDimension.SmallResidue
import SFTDimension.BetweenLattices

/-!
One correction at the target, with an explicit finite list (§10.4).
P is the transported group, Q the target, C the reference localization.
For a common denominator b it is enough that bP ⊆ C and bC ⊆ Q.
The acting ideal preserves C. No splitting of P or Q is postulated.
-/
namespace SFTDimension.FilteredRadical.Action
open Lean.Grind IntModule AddCommGroup BetweenLattices
variable {E V : Type} [Ring E] [IntModule V]
  {I : Ideal E} {c d x y : E} {P Q C : V → Prop} {h f : V → V} {r : Int}
  (A : Action E V)

/-- w = (1 + x/r)v, expressed without any division. -/
def Graph (r : Int) (x : E) (v w : V) : Prop := r • (w-v) = A.act x v

theorem graph_unique (inj : Function.Injective (fun v : V => r • v))
    {u v w : V} (a : A.Graph r x v u) (b : A.Graph r x v w) : u = w := by
  have e : u-v = w-v := inj (a.trans b.symm)
  grind

/-- An inclusion suffices *in the presence of a known exact comparison*
with coefficients in the same nil ideal. In particular P need not split.
The proof also gives nilpotence on the target of the relative difference. -/
theorem onto_of_inclusion (nil : A.NilOn I) (hx : I.mem x) (hy : I.mem y)
    (inj : Function.Injective (fun v : V => r • v))
    (eq : ∀ v, A.Graph r x v (h v)) (eq' : ∀ v, A.Graph r y v (f v))
    (group : Subgroup Q) (onto : image h P = Q) (incl : Included (image f P) Q) :
    image f P = Q ∧
    ∃ N : V → V, (∀ a b, N (a-b) = N a - N b) ∧ (∃ j, ∀ v, iterOp N j v = 0) ∧
      (∀ u, Q u → Q (N u)) ∧ ∀ v, f v = h v + N (h v) := by
  obtain ⟨N,l,n,e⟩ := A.relative nil hx hy inj eq eq'
  have sub : ∀ {a b}, Q a → Q b → Q (a-b) := by
    intro a b ha hb
    rw [sub_eq_add_neg]
    exact group.add ha (group.neg hb)
  have st : ∀ {u}, Q u → Q (N u) := by
    intro u hu
    have old := hu
    rw [←onto] at old
    obtain ⟨v,hv,rfl⟩ := old
    have t : Q (f v) := incl ⟨v,hv,rfl⟩
    rw [e] at t
    have s := sub t hu
    rwa [show h v + N (h v) - h v = N (h v) by grind] at s
  refine ⟨?_,N,l,n,fun _ => st,e⟩
  funext u
  apply propext
  refine ⟨fun a => incl a,fun hu => ?_⟩
  obtain ⟨z,hz,hzu⟩ := (nil_image group.zero sub l st n u).mp hu
  rw [←onto] at hz
  obtain ⟨v,hv,rfl⟩ := hz
  exact ⟨v,hv,(e v).trans hzu⟩

/-- More generally the two exponents on the input and target sides can
differ. A modulus r·b·a suffices if bP ⊆ C and aC ⊆ Q. -/
theorem small_correction (L : Lattice I c) (dc : d*c = 1)
    (a b k : Nat) (pos : 0 < k*b*a)
    (nil : A.NilOn I) (hx : I.mem x)
    (inj : Function.Injective (fun v : V => (k:Int) • v))
    (eq : ∀ v, A.Graph k x v (h v)) (group : Subgroup Q) (onto : image h P = Q)
    (upper : ∀ v, P v → C ((b:Int) • v))
    (lower : ∀ v, C v → Q ((a:Int) • v))
    (pres : ∀ z, I.mem z → ∀ v, C v → C (A.act z v)) :
    ∃ y ∈ residues (k*b*a) L.basis, I.mem y ∧
      ∃ f : V → V, (∀ v, A.Graph k y v (f v)) ∧ image f P = Q ∧
        ∃ N : V → V, (∀ u v, N (u-v) = N u - N v) ∧ (∃ j, ∀ v, iterOp N j v = 0) ∧
          (∀ u, Q u → Q (N u)) ∧ ∀ v, f v = h v + N (h v) := by
  obtain ⟨y,z,mem,hy,hz,rep⟩ := L.small dc pos hx
  let f (v : V) := h v - (a:Int) • A.act z ((b:Int) • v)
  have ok (v : V) : A.Graph k y v (f v) := by
    have e := eq v
    unfold Graph at e ⊢
    rw [rep,A.plus,A.scale,Int.natCast_mul,Int.natCast_mul,
      Int.mul_assoc,Int.mul_comm (b:Int) (a:Int),mul_zsmul,mul_zsmul] at e
    unfold f
    rw [A.linear,show ∀ u v w : V, u-v-w=u-w-v by intros; grind,zsmul_sub,e]
    grind
  have incl : Included (image f P) Q := by
    rintro _ ⟨v,hv,rfl⟩
    have hv' : Q (h v) := by rw [←onto]; exact ⟨v,hv,rfl⟩
    unfold f
    rw [sub_eq_add_neg]
    exact group.add hv' (group.neg (lower _ (pres z hz _ (upper v hv))))
  exact ⟨y,mem,hy,f,ok,A.onto_of_inclusion nil hx hy inj eq ok group onto incl⟩

end SFTDimension.FilteredRadical.Action
