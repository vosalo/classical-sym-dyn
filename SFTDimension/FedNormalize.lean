import SFTDimension.FedScalar
import SFTDimension.FedAlign
import SFTDimension.FedPad
import SFTDimension.ShortestCertificate
import SFTDimension.ReturnBound

/-! Pull back a connector by an effectively extracted product. This
normalizes the presentation of any primitive source conjugate to a full shift. -/
namespace SFTDimension.CycleFire
open Bridge BridgeTransport Bipartite MultiBridgeImage RawMatrixDecision MissingPeriod
variable {d e r k a : Nat} {P : Mat d d} {Q : Mat r r} {H : Mat e e}
 {Y : Mat r e} {D : Mat d r}

theorem Fed.pull (b : Fed Q Y H) (p : Primitive P) (pd : Product P Q D) :
    Fed P (D.thenM Y) H := by
  obtain ⟨m,c,h⟩ := b
  refine ⟨m,c,?_⟩
  rw [pull_power pd]
  intro i j
  obtain ⟨u,t⟩ := BridgeProducts.row p pd i
  exact then_pos t (h u j)

theorem scalar_trace (h : Strong (scalar a) P) : trace P = a := by
  have t : trace P = trace (scalar a) := ReturnWidth.transport h 1 (by decide)
  rw [t]
  simp [trace,List.finRange_succ,scalar_mult]

private def forwardRect : {d e k : Nat} → {M : Rect d d} → {N : Rect e e} →
    Certificate M N k → Mat d e
  | _,_,_,_,_,.nil A => Mat.id _
  | _,_,_,_,_,.cons R S c => (Signed.matrix R).thenM (forwardRect c)

private theorem forward_product {M : Rect d d} {N : Rect e e} (c : Certificate M N k) :
    Product (Signed.matrix M) (Signed.matrix N) (forwardRect c) := by
  induction c with
  | nil => exact .nil _
  | cons R S c ih =>
    rw [forwardRect]
    exact (Product.edge (elementary_of_factors (Signed.matrix R) (Signed.matrix S)
      (write_mul R S).symm (write_mul S R).symm)).append ih

def normal (P : Mat d d) (a : Nat) : Option (Mat 1 d) :=
  (shortest (mult (scalar a)) (mult P)).map fun s => forwardRect s.proofData

theorem normal_sound {D : Mat 1 d} (h : normal P a = some D) :
    Product (scalar a) P D := by
  obtain ⟨s,_,rfl⟩ := Option.map_eq_some_iff.mp h
  have u := forward_product s.proofData
  rw [write_mult,write_mult] at u
  exact u

theorem normal_iff (p : Primitive P) (ha : 0 < a) :
    (normal P a).isSome = true ↔ Strong (scalar a) P := by
  rw [normal,Option.isSome_map,shortest_iff,prim_iff,prim_iff,sse_iff,write_mult,write_mult]
  exact ⟨fun h => h.2.2,fun h => ⟨by rw [scalar_full]; exact Little.full_primitive ha,p,h⟩⟩

#print axioms normal_sound
#print axioms normal_iff
#print axioms scalar_trace
#print axioms Fed.pull
end SFTDimension.CycleFire
