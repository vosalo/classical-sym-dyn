import SFTDimension.RotorBoardPhysical
import SFTDimension.RelativeStableClass

/-! The stable high relative class set is not merely covered by the
mixed-radix digits. The rotor calibration proves injectivity as well.
This derives the exact stable cardinality for the concrete integral
word quotient without a K-theory comparison theorem. -/
namespace SFTDimension.RelativeStableClass
open LayerSymbol LayerSymbol.Poly RelativeFiniteCover RelativeRankDescent RelativeCardinality
variable {d n : Nat}

theorem stable_eq_read (T : Triple (Fin d)) {x y : Rep d} (h : StableEq d n x y) (v : Digits n) :
    Rel n false x.2 (padW (read (RelativeFiniteDecision.computableFamily T n) v) x.1) ↔
    Rel n false y.2 (padW (read (RelativeFiniteDecision.computableFamily T n) v) y.1) := by
  induction h with
  | same e=>exact ⟨fun h=>e.sym.join h,fun h=>e.join h⟩
  | @append s u=>
    change Rel n false u (padW (read (RelativeFiniteDecision.computableFamily T n) v) s) ↔
      Rel n false (PerronAppendWord.appendW u) (PerronAppendWord.appendW (padW (read (RelativeFiniteDecision.computableFamily T n) v) s))
    exact ⟨PerronAppendWord.appendW_rel,descend_eq (padTriple T s) (RotorBoardPhysical.stableFullOrder T (s+1))⟩
  | refl x=>exact Iff.rfl
  | sym h ih=>exact ih.symm
  | trans h g ih ig=>exact ih.trans ig

theorem stableDigit_injective (T : Triple (Fin d)) (n : Nat) : Function.Injective (stableDigit T n) := by
  intro u v eq
  have q := congrArg Subtype.val eq
  change cls n 0 (read (RelativeFiniteDecision.computableFamily T n) u)=
    cls n 0 (read (RelativeFiniteDecision.computableFamily T n) v) at q
  have H := Quotient.exact q
  change StableEq d n ⟨0,read (RelativeFiniteDecision.computableFamily T n) u⟩
    ⟨0,read (RelativeFiniteDecision.computableFamily T n) v⟩ at H
  have r := (stable_eq_read T H v).mpr (.r _)
  exact unique _ n (RotorBoardPhysical.stableFullOrder T 0) u v r

theorem stableDigit_bijective (T : Triple (Fin d)) (n : Nat) :
    Function.Injective (stableDigit T n) ∧ (∀ q,∃ v,stableDigit T n v=q) := ⟨stableDigit_injective T n,stable_high_cover T⟩

def digitCode : {n : Nat}→Digits n→Fin (size n)
  | _,.nil=>⟨0,by decide⟩
  | _,@Digits.push k a v=>⟨a.val+(k+2)*(digitCode v).val,by
    have h : (digitCode v).val+1≤size k:=(digitCode v).isLt
    have t:=Nat.mul_le_mul_left (k+2) h
    rw [Nat.mul_add,Nat.mul_one] at t
    simp only [size]
    have ah:=a.isLt
    omega⟩

theorem digitCode_injective (n : Nat) : Function.Injective (digitCode (n:=n)) := by
  intro x y eq
  induction n with
  | zero=>cases x;cases y;rfl
  | succ k ih=>
    cases x with
    | push a v=>
      cases y with
      | push b w=>
        have e:=congrArg Fin.val eq
        change a.val+(k+2)*(digitCode v).val=b.val+(k+2)*(digitCode w).val at e
        have aeq:=congrArg (fun x=>x%(k+2)) e
        simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] at aeq
        have veq:=congrArg (fun x=>x/(k+2)) e
        simp only [Nat.add_mul_div_left _ _ (by omega : 0<k+2),Nat.div_eq_of_lt a.isLt,Nat.div_eq_of_lt b.isLt,Nat.zero_add] at veq
        have ab: a=b:=Fin.ext aeq
        have vw := ih (Fin.ext veq)
        subst b;subst w;rfl

theorem digitCode_onto (n : Nat) (i : Fin (size n)) : ∃ v : Digits n,digitCode v=i := by
  induction n with
  | zero=>exact ⟨.nil,Fin.ext (by have := i.isLt;change i.val<1 at this;change 0=i.val;omega)⟩
  | succ k ih=>
    have a : i.val%(k+2)<k+2:=Nat.mod_lt _ (by omega)
    have b : i.val/(k+2)<size k := by
      apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
      have t:=i.isLt
      change i.val<(k+2)*size k at t
      rwa [Nat.mul_comm]
    obtain ⟨v,e⟩:=ih ⟨i.val/(k+2),b⟩
    refine ⟨.push ⟨i.val%(k+2),a⟩ v,Fin.ext ?_⟩
    change i.val%(k+2)+(k+2)*(digitCode v).val=i.val
    rw [e]
    exact Nat.mod_add_div _ _

/-- The previously postulated lower cardinality input is now constructed
internally. The map is a genuine bijective finite numbering of high
classes, although the quotient itself is not a computational datatype. -/
noncomputable def digitOf (T : Triple (Fin d)) (n : Nat) (q : HighClass d n) : Digits n :=
  Classical.choose (stable_high_cover T q)

theorem digitOf_exact (T : Triple (Fin d)) (n : Nat) (q : HighClass d n) :
    stableDigit T n (digitOf T n q)=q := Classical.choose_spec (stable_high_cover T q)

noncomputable def countExact (T : Triple (Fin d)) (n : Nat) : Surjection d n where
  map q := digitCode (digitOf T n q)
  onto i := by
    obtain ⟨v,hv⟩:=digitCode_onto n i
    refine ⟨stableDigit T n v,?_⟩
    change digitCode (digitOf T n (stableDigit T n v))=i
    rw [stableDigit_injective T n (digitOf_exact T n _),hv]

theorem countExact_injective (T : Triple (Fin d)) (n : Nat) : Function.Injective (countExact T n).map := by
  intro x y h
  have e:=digitCode_injective n h
  have q:=congrArg (stableDigit T n) e
  simpa only [digitOf_exact] using q

#print axioms countExact
#print axioms countExact_injective
#print axioms stableDigit_injective
#print axioms stableDigit_bijective
end SFTDimension.RelativeStableClass
