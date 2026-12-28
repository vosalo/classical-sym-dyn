import SFTDimension.ClockPowers

/-! Trace detection without eigenvalues. In a hypothetical counterexample,
remove a one-dimensional image direction by left projection. The resulting
right ideal would be strictly smaller. -/
namespace SFTDimension.ClockTrace
open Lean.Grind Semiring AddCommGroup
variable {C : Type} [Ring C]

theorem submul (x y z : C) : (x-y)*z=x*z-y*z := by
  rw [Ring.sub_eq_add_neg,right_distrib,Ring.neg_mul,Ring.sub_eq_add_neg]

theorem mulsub (x y z : C) : x*(y-z)=x*y-x*z := by
  rw [Ring.sub_eq_add_neg,left_distrib,Ring.mul_neg,Ring.sub_eq_add_neg]

def Divides (a b : C) := ∃ y, b = a*y

theorem Divides.chain {a b d : C} (h : Divides a b) (k : Divides b d) : Divides a d := by
  obtain ⟨y,rfl⟩ := h
  obtain ⟨z,rfl⟩ := k
  exact ⟨_,mul_assoc ..⟩

theorem descent (c : Coords C) (P : C → Prop)
    (step : ∀ a, P a → ∃ b, P b ∧ Divides a b ∧ ¬Divides b a) (a : C) : ¬P a := by
  intro bad
  let S := {x // P x}
  have more : ∀ x : S, ∃ y : S, Divides x.val y.val ∧ ¬Divides y.val x.val := by
    intro x
    obtain ⟨y,p,h⟩ := step _ x.property
    exact ⟨⟨y,p⟩,h⟩
  obtain ⟨next,h⟩ := Classical.axiomOfChoice more
  let seq : Nat → S := Nat.rec ⟨a,bad⟩ (fun _ x => next x)
  let W (k : Nat) := Divides (seq k).val
  have closed : c.Closed W := by
    rintro k _ _ t ⟨y,rfl⟩ ⟨z,rfl⟩
    exact ⟨y-c.scalar t*z,by rw [mulsub,←mul_assoc (c.scalar t),c.central,mul_assoc]⟩
  have dec : ∀ n m, n ≤ m → ∀ x, W m x → W n x := by
    intro n m le
    induction le with
    | refl => exact fun _ hx => hx
    | @step i _ ih => exact fun x hx => ih x ((h (seq i)).1.chain hx)
  obtain ⟨k,s⟩ := c.stabilizes c.forms (fun _ m => m) W closed
    (fun _ => ⟨0,(mul_zero _).symm⟩) dec (fun _ x _ => c.separates x)
  exact (h (seq k)).2 (s (k+1) (by omega) _ ⟨1,(mul_one _).symm⟩)

structure TraceLaws (tr : C → Rat) : Prop where
  zero : tr 0 = 0
  sub : ∀ a b, tr (a-b) = tr a - tr b
  cycle : ∀ a b, tr (a*b) = tr (b*a)
  line : ∀ v, v ≠ 0 → ∃ r, Divides v r ∧ r*r=r ∧ tr r=1

namespace TraceLaws
variable {tr : C → Rat} (t : TraceLaws tr) (c : Coords C)

theorem shrink {a r : C} (h : Divides a r) (id : r*r=r) (nz : r≠0) :
    Divides a (a-r*a) ∧ ¬Divides (a-r*a) a := by
  obtain ⟨z,e⟩ := h
  refine ⟨⟨1-z*a,by rw [mulsub,mul_one,←mul_assoc,e]⟩,?_⟩
  rintro ⟨y,f⟩
  have z0 : r*a=0 := by
    calc
      _ = r*((a-r*a)*y) := congrArg (r*·) f
      _ = 0 := by rw [←mul_assoc,mulsub,←mul_assoc r r a,id,sub_self,zero_mul]
  exact nz (by calc
    r = r*r := id.symm
    _ = r*(a*z) := congrArg (r*·) e
    _ = 0 := by rw [←mul_assoc,z0,zero_mul])

theorem last {a : C} (na : a≠0) (nil : Nil a) :
    ∃ v, Divides a v ∧ v≠0 ∧ a*v=0 := by
  obtain ⟨n,h⟩ := nil
  have aux (k : Nat) (zero : a^(k+1)=0) : ∃ v, Divides a v ∧ v≠0 ∧ a*v=0 := by
    induction k with
    | zero => rw [pow_succ,pow_zero,one_mul] at zero; contradiction
    | succ k ih =>
      by_cases z : a^(k+1)=0
      · exact ih z
      refine ⟨a^(k+1),⟨a^k,by rw [pow_succ,move_power a a rfl]⟩,z,?_⟩
      rw [←move_power a a rfl,←pow_succ,zero]
  exact aux n (by rw [pow_succ,h,zero_mul])

include t c
theorem detect : Detect tr := by
  refine ⟨?_,?_,t.cycle⟩
  · have no := descent c (fun a => a*a=a ∧ a≠0 ∧ tr a ≤ 0) (by
      rintro a ⟨id,nz,le⟩
      obtain ⟨r,h,ir,one⟩ := t.line a nz
      have ar : a*r=r := by obtain ⟨z,rfl⟩ := h; rw [←mul_assoc,id]
      have ne : r≠0 := by intro e; rw [e,t.zero] at one; contradiction
      have lt : tr (a-r*a)<0 := by rw [t.sub,t.cycle,ar,one]; grind
      refine ⟨_,⟨?_,?_,Rat.le_of_lt lt⟩,shrink h ir ne⟩
      · rw [submul,mulsub,mulsub,←mul_assoc a r,ar,id,mul_assoc r a a,id,
          mul_assoc r a,←mul_assoc a r,ar,←mul_assoc,ir,sub_self]; grind
      · intro e; rw [e,t.zero] at lt; grind)
    intro a id z
    exact Classical.byContradiction fun nz => no a ⟨id,nz,by rw [z]; grind⟩
  · have no := descent c (fun a => Nil a ∧ tr a≠0) (by
      rintro a ⟨nil,nz⟩
      have na : a≠0 := by intro e; exact nz (e ▸ t.zero)
      obtain ⟨v,h,nv,kill⟩ := last na nil
      obtain ⟨r,g,ir,one⟩ := t.line v nv
      have ar : a*r=0 := by obtain ⟨z,rfl⟩ := g; rw [←mul_assoc,kill,zero_mul]
      have ne : r≠0 := by intro e; rw [e,t.zero] at one; contradiction
      refine ⟨a-r*a,⟨?_,by rw [t.sub,t.cycle,ar,t.zero]; grind⟩,shrink (h.chain g) ir ne⟩
      obtain ⟨m,hm⟩ := nil
      have step (k : Nat) : (a-r*a)^(k+1)=(a-r*a)*a^k := by
        induction k with
        | zero => rw [pow_succ,pow_zero,pow_zero,one_mul,mul_one]
        | succ k ih =>
          have ra : (a-r*a)*a^k*r=0 := by
            cases k with
            | zero => rw [pow_zero,mul_one,submul,ar,mul_assoc,ar,mul_zero,sub_self]
            | succ k => rw [pow_succ,mul_assoc,mul_assoc,ar,mul_zero,mul_zero]
          rw [pow_succ,ih,mulsub,←mul_assoc _ r,ra,zero_mul,pow_succ,mul_assoc]
          grind
      exact ⟨m+1,by rw [step,hm,mul_zero]⟩)
    exact fun a nil => Classical.byContradiction fun nz => no a ⟨nil,nz⟩

end TraceLaws
end SFTDimension.ClockTrace
