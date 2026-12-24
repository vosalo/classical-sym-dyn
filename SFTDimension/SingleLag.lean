import SFTDimension.LagModulus
import SFTDimension.BridgeLength

/-!
For the yes/no question it suffices to try exactly the final lag, use
a fixed split and test only one reverse factor per forward matrix.
No nonsingularity assumption is used.
-/
namespace SFTDimension.SingleLag
open Signed Signed.Effective ArithMixReduce ArithMixMod ArithMixDescent
variable {d e L k l : Nat} {A : Mat d d} {B : Mat e e} {P : Mat d e} {Q : Mat e d}

def reverseFactor (A : Mat d d) (B : Mat e e) (P : Mat d e) (L : Nat) :=
  (candidates (cap (B.pow L)+1) e d).find? fun Q => decide (SE A B P Q L)

theorem found (h : reverseFactor A B P L = some Q) : SE A B P Q L :=
  of_decide_eq_true (List.find?_some (p:=fun T => decide (SE A B P T L)) h)

theorem exists_reverse (x : Primitive A) (h : SE A B P Q L) :
    ∃ V, reverseFactor A B P L = some V := by
  apply Option.isSome_iff_exists.mp
  apply List.find?_isSome.mpr
  exact ⟨Q,mem_box (factor_bound x h.flip),decide_eq_true h⟩

def profile (A : Mat d d) (B : Mat e e) (P : Mat d e) (L : Nat) : Option Bool :=
  (reverseFactor A B P L).bind fun Q => screen A B P Q 0 L

theorem profile_eq (x : Primitive A) (y : Primitive B)
    (h : SE A B P Q (k+l)) (le : k+l ≤ L) :
    profile A B P L = screen A B P Q k l := by
  have g := BridgeTransport.compose_se (BridgeLength.Records.idle A (L-(k+l))).data.1 h
  rw [Nat.sub_add_cancel le] at g
  obtain ⟨V,u⟩ := exists_reverse x g
  change reverseFactor A B P L = some V at u
  rw [profile,u,Option.bind_some]
  have v : SE A B P V (0+L) := by simpa using found u
  exact BridgeLength.same_profile (i:=0) (j:=0) x y v h rfl

theorem profile_iff (x : Primitive A) (y : Primitive B) :
    profile A B P L = some true ↔
      ∃ (Q : Mat e d) (k l : Nat), k+l ≤ L ∧ screen A B P Q k l = some true := by
  constructor
  · intro a
    unfold profile at a
    cases u : reverseFactor A B P L with
    | none => rw [u] at a; contradiction
    | some Q => exact ⟨Q,0,L,by omega,by simpa only [u,Option.bind_some] using a⟩
  · rintro ⟨Q,k,l,le,pass⟩
    obtain ⟨g,_⟩ := (accepts x y).mp pass
    exact (profile_eq x y g le).trans pass

def check (A : Mat d d) (B : Mat e e) (L : Nat) : Bool :=
  (candidates (cap (A.pow L)+1) d e).any fun P => decide (profile A B P L = some true)

theorem check_eq (x : Primitive A) (y : Primitive B) (L : Nat) :
    check A B L = bounded A B L := by
  rw [Bool.eq_iff_iff,check,List.any_eq_true,bounded_iff x y]
  constructor
  · rintro ⟨P,_,h⟩
    exact ⟨P,(profile_iff x y).mp (of_decide_eq_true h)⟩
  · rintro ⟨P,Q,k,l,le,pass⟩
    obtain ⟨g,_⟩ := (accepts x y).mp pass
    have padded := BridgeTransport.compose_se (BridgeLength.Records.idle A (L-(k+l))).data.1 g
    rw [Nat.sub_add_cancel le] at padded
    exact ⟨P,mem_box (factor_bound y padded),decide_eq_true ((profile_eq x y g le).trans pass)⟩

theorem necessary (x : Primitive A) (y : Primitive B) (h : Steps A B k) (le : k ≤ L) :
    check A B L = true := by
  obtain ⟨P,Q,g⟩ := BridgeLength.necessary x y h
  rw [check_eq x y,bounded_iff x y]
  exact ⟨P,Q,0,k,by omega,g⟩

theorem strict_lower_bound (x : Primitive A) (y : Primitive B)
    (no : check A B L = false) (h : Steps A B k) : L < k :=
  Nat.lt_of_not_ge (fun le => Bool.noConfusion (no.symm.trans (necessary x y h le)))

end SFTDimension.SingleLag

