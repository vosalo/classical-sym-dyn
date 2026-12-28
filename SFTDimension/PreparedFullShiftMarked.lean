import SFTDimension.PreparedUnconditionalAlgebra
import SFTDimension.FullRange

/-! The unmarked full-shift-class theorem upgrades to prescribed action
using the separate, already proved realization theorem for a full shift.
No such upgrade is assumed for arbitrary mixing shifts. -/
namespace SFTDimension.PreparedActualExistence
open Bipartite PeriodicAction
variable {d e n l m : Nat} {A : Mat d d} {B : Mat e e}
variable {R : Mat d 1} {S : Mat 1 d} {P : Mat e 1} {Q : Mat 1 e}

/-- Every dimension isomorphism between primitive presentations in the
same full-shift ordinary shift equivalence class has a tracked realization. -/
theorem full_class_prescribed (pa : Primitive A) (pb : Primitive B) (hn : 0<n)
    (a : SE A (Little.full n) R S l) (b : SE B (Little.full n) P Q m)
    (U : Iso A B) : ∃ F, Traversal A B U.act F :=
  FullRange.prescribed hn (full_shift_sse pa hn a) (full_shift_sse pb hn b) U

/-- In particular, the image of the dimension representation is the entire
ordered dimension automorphism group on this class. -/
theorem full_class_surjective (pa : Primitive A) (hn : 0<n)
    (a : SE A (Little.full n) R S l) (U : Iso A A) : InImage U :=
  FullRange.transfer hn (full_shift_sse pa hn a) (full_shift_sse pa hn a) U

#print axioms full_class_prescribed
#print axioms full_class_surjective
end SFTDimension.PreparedActualExistence
