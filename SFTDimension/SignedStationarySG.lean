import SFTDimension.SignedStationaryPacking
import SFTDimension.EmbeddedPeriodicSG

/-! Addition of the actual sign-gyration cost under disjoint sums. The
canonical orbit bases on the two different endpoints have the same
component ordering and no new phase offsets. The contribution from each
summand is calculated by extension by identity, not by guessing a basis. -/
namespace SFTDimension.Signed.StationarySum
open RelationTail Bipartite OrbitCount PeriodBound Periodic PeriodicAction
variable {d e a b : Nat}
variable (R : Mat d e) (S : Mat e d) (T : Mat a b) (U : Mat b a)

theorem image_left (n : Nat) (p : Index (R.thenM S) n) :
    image (sumCode R S T U) n (indexL (R.thenM S) (T.thenM U) n p) =
      indexL (S.thenM R) (U.thenM T) n (image (code R S) n p) := by
  apply decode_injective _ _
  apply Subtype.ext
  rw [decode_image,decode_left,decode_left,decode_image,code_left]

theorem image_right (n : Nat) (p : Index (T.thenM U) n) :
    image (sumCode R S T U) n (indexR (R.thenM S) (T.thenM U) n p) =
      indexR (S.thenM R) (U.thenM T) n (image (code T U) n p) := by
  apply decode_injective _ _
  apply Subtype.ext
  rw [decode_image,decode_right,decode_right,decode_image,code_right]

/-- The same numeric labels are used on both source and target. -/
theorem action_left (n : Nat) (p : Index (R.thenM S) n) :
    (action (sumCode R S T U) n).act (indexL (R.thenM S) (T.thenM U) n p) =
      indexL (R.thenM S) (T.thenM U) n ((action (code R S) n).act p) := by
  change reindex _ (image (sumCode R S T U) n _) = _
  rw [image_left]
  exact Prod.ext (Fin.ext rfl) rfl

theorem action_right (n : Nat) (p : Index (T.thenM U) n) :
    (action (sumCode R S T U) n).act (indexR (R.thenM S) (T.thenM U) n p) =
      indexR (R.thenM S) (T.thenM U) n ((action (code T U) n).act p) := by
  change reindex _ (image (sumCode R S T U) n _) = _
  rw [image_right]
  apply Prod.ext
  · apply Fin.ext
    have he := count_eq (code R S) n
    change count (S.thenM R) n + (image (code T U) n p).1.val =
      count (R.thenM S) n + (image (code T U) n p).1.val
    rw [he]
  · rfl

section Components
variable (A : Mat d d) (B : Mat a a)

theorem indexR_inj (n : Nat) : Function.Injective (indexR A B n) := by
  intro x y he
  have h := congrArg (fun z : Index (sumN A B) n => z.1.val) he
  change count A n+x.1.val=count A n+y.1.val at h
  exact Prod.ext (Fin.ext (by omega)) (congrArg (fun z : Index (sumN A B) n => z.2) he)

theorem indexR_step (n : Nat) (x : Index B n) :
    indexR A B n (step x) = step (indexR A B n x) := rfl

def leftSystem (p : System (count A)) : System (count (sumN A B)) :=
  pullSystem (funext (count_sum_all A B)) (fun n => padOrbits (count B n) (p n))

theorem leftSystem_on (p : System (count A)) (n : Nat) (x : Index A n) :
    (leftSystem A B p n).act (indexL A B n x) = indexL A B n ((p n).act x) := by
  unfold leftSystem
  rw [pullSystem_act]
  have he : reindex (count_sum_all A B n) (indexL A B n x) =
      (Fin.castAdd (count B n) x.1,x.2) := reindex_back _ _
  change reindex _ ((padOrbits _ _).act (reindex (count_sum_all A B n) _)) = _
  rw [he]
  exact congrArg (reindex (count_sum_all A B n).symm) (padAct_on _ _ _)

theorem leftSystem_out (p : System (count A)) (n : Nat) (x : Index B n) :
    (leftSystem A B p n).act (indexR A B n x) = indexR A B n x := by
  unfold leftSystem
  rw [pullSystem_act]
  have he : reindex (count_sum_all A B n) (indexR A B n x) =
      (Fin.natAdd (count A n) x.1,x.2) := reindex_back _ _
  change reindex _ ((padOrbits _ _).act (reindex (count_sum_all A B n) _)) = _
  rw [he]
  apply congrArg (reindex (count_sum_all A B n).symm)
  exact padAct_outside _ _ _ (by change count A n ≤ count A n + x.1.val;omega)

theorem leftSystem_commutes (p : System (count A)) (hp : ∀ n, Commutes (p n)) :
    ∀ n, Commutes (leftSystem A B p n) :=
  pullSystem_commutes _ _ (fun n => padOrbits_commutes (count B n) (p n) (hp n))

theorem leftSystem_sg (p : System (count A)) (n : Nat) : sg (leftSystem A B p) n = sg p n := by
  rw [leftSystem,pullSystem_sg,padOrbits_sg]

/-- Any periodic action that acts separately on these canonical bases
has the sum of the two characters. -/
theorem sg_components (p : System (count A)) (q : System (count B))
    (w : System (count (sumN A B)))
    (hp : ∀ j, Commutes (p j)) (hq : ∀ j, Commutes (q j))
    (hw : ∀ j, Commutes (w j))
    (wl : ∀ j x, (w j).act (indexL A B j x)=indexL A B j ((p j).act x))
    (wr : ∀ j x, (w j).act (indexR A B j x)=indexR A B j ((q j).act x))
    (n : Nat) (hn : 0<n) : sg w n = (sg p n + sg q n)%n := by
  let P := leftSystem A B p
  let Q : System (count (sumN A B)) := fun j=>composePerm (reverse (P j)) (w j)
  have hP := leftSystem_commutes A B p hp
  have hl (j : Nat) (x : Index A j) : (Q j).act (indexL A B j x)=indexL A B j x := by
    change (w j).act ((P j).undo (indexL A B j x)) = _
    have he : (P j).act (indexL A B j ((p j).undo x))=indexL A B j x := by
      rw [leftSystem_on,(p j).right]
    have e' : (P j).undo (indexL A B j x)=indexL A B j ((p j).undo x) := by
      have z := congrArg (P j).undo he
      rw [(P j).left] at z
      exact z.symm
    rw [e',wl,(p j).right]
  have hr (j : Nat) (x : Index B j) : (Q j).act (indexR A B j x)=indexR A B j ((q j).act x) := by
    change (w j).act ((P j).undo (indexR A B j x)) = _
    have he : (P j).undo (indexR A B j x)=indexR A B j x := by
      have := congrArg (P j).undo (leftSystem_out A B p j x)
      rwa [(P j).left,eq_comm] at this
    rw [he,wr]
  have hQ : ∀ j, Commutes (Q j) := fun j =>
    composePerm_commutes _ _ (reverse_commutes _ (hP j)) (hw j)
  have eqQ : sg Q n=sg q n := by
    apply extension_sg (indexR A B) (indexR_inj A B) (indexR_step A B)
      (by rw [count_sum_all];omega) q hq Q hn
    · intro j _ _ x; exact hr j x
    · intro j _ _ y out
      rcases index_coverage A B j y with ⟨x,rfl⟩|⟨x,rfl⟩
      · exact hl j x
      · exact (out x rfl).elim
  have eqW : w = fun j => composePerm (P j) (Q j) := by
    funext j
    apply perm_ext_act
    intro x
    change (w j).act x=(w j).act ((P j).undo ((P j).act x))
    rw [(P j).left]
  calc
    sg w n = sg (fun j => composePerm (P j) (Q j)) n := congrArg (fun u=>sg u n) eqW
    _ = (sg P n+sg Q n)%n := sg_comp _ _ hP hQ n hn
    _ = _ := by rw [leftSystem_sg A B p,eqQ]

end Components

private theorem elementary_cost {d e : Nat} {A : Mat d d} {B : Mat e e}
    {R : Mat d e} {S : Mat e d} (hr : R.thenM S=A) (hs : S.thenM R=B) (n : Nat) :
    sg (action (elementary hr hs)) n = posCost R S n := by
  subst A; subst B; rfl

/-- Exact additivity of the positive factor character. -/
theorem posCost_sum (n : Nat) (hn : 0<n) :
    posCost (sumN R T) (sumN S U) n = (posCost R S n + posCost T U n)%n := by
  have e : sg (action (sumCode R S T U)) n = posCost (sumN R T) (sumN S U) n := by
    exact elementary_cost _ _ n
  rw [←e]
  exact sg_components (R.thenM S) (T.thenM U) (action (code R S)) (action (code T U))
    (action (sumCode R S T U)) (commutes _) (commutes _) (commutes _)
    (action_left R S T U) (action_right R S T U) n hn

#print axioms action_left
#print axioms action_right
#print axioms sg_components
#print axioms posCost_sum
end SFTDimension.Signed.StationarySum
