import SFTDimension.FedOrder
import SFTDimension.FedBranch

/-! Transporting finite order through both projected products.
The exponent killing the connector is preserved. The time at which
it kills the connector increases only by the upstream lag. -/
namespace SFTDimension.CycleFire
open Bridge BridgeGrowth Bipartite

variable {d e r f k z : Nat} {P : Mat d d} {Q : Mat r r} {H : Mat e e} {G : Mat f f}
  {X : Mat d e} {Y : Mat r f} {D : Mat d r} {E : Mat e f}

def EventualTor (P : Mat d d) (X : Mat d e) (H : Mat e e) :=
  ∃ k, finiteOrder P ((P.pow k).thenM X) H = true

theorem positive_pad (p : Primitive P) (x : PositiveEntry X) (k : Nat) :
    PositiveEntry ((P.pow k).thenM X) := BridgeProducts.positive_left p (.power P k) x

theorem scale_natural (R : Mat d e) (a : Nat) :
    (scaleId d a).thenM R = R.thenM (scaleId e a) := by
  apply Mat.ext
  funext x i
  change R (fun j => (a:Int)*x j) i = (a:Int)*R x i
  induction a with
  | zero => simp [Mat.zero]
  | succ a ih =>
    simp only [Int.natCast_succ,Int.add_mul,Int.one_mul,Mat.add,ih]

theorem transport_order {F : Mat r d} {l : Nat}
    (se : SE P Q D F l) (c : H.thenM E = E.thenM G)
    (linkage : Same P G (X.thenM E) (D.thenM Y))
    (v : Torsion P ((P.pow k).thenM X) H z) :
    Torsion Q ((Q.pow (l+k)).thenM Y) G z := by
  have v₁ := Same.right v c
  rw [zero_times] at v₁
  have t := linkage.left (show P.thenM (P.pow k) = (P.pow k).thenM P from
    Mat.ext (funext (P.pow_turn k)))
  have u := t.left (scale_natural P z).symm
  have b := (u.symm.trans v₁).left (show Q.thenM F = F.thenM P from Mat.ext (funext se.backward))
  have s : F.thenM ((scaleId d z).thenM ((P.pow k).thenM (D.thenM Y))) =
      (scaleId r z).thenM ((Q.pow (l+k)).thenM Y) := by
    change (F.thenM (scaleId d z)).thenM ((P.pow k).thenM (D.thenM Y)) = _
    rw [←scale_natural]
    apply Mat.ext
    funext x
    change Y (D (P.pow k (F (scaleId r z x)))) = _
    rw [Dim.commute_pow D se.forward,se.sr]
    exact congrArg Y (Q.pow_add l k (scaleId r z x)).symm
  rw [s,times_zero] at b
  exact b

theorem eventual_transport (p : Primitive P) (h : Primitive H) (q : Primitive Q)
    (g : Primitive G) (y : PositiveEntry Y)
    (s : Strong (upper P X H) (upper Q Y G)) (v : EventualTor P X H) :
    EventualTor Q Y G := by
  obtain ⟨D,E,pd,pe,linkage⟩ := branch_extract p h q g y s
  obtain ⟨F,l,se⟩ := BridgeProducts.shift_equivalence pd
  obtain ⟨_,_,u⟩ := BridgeProducts.shift_equivalence pe
  obtain ⟨k,w⟩ := v
  obtain ⟨z,hz,b⟩ := finiteOrder_iff.mp w
  exact ⟨l+k,finiteOrder_iff.mpr ⟨z,hz,transport_order se (Mat.ext (funext u.forward)) linkage b⟩⟩

#print axioms positive_pad
#print axioms transport_order
#print axioms eventual_transport
end SFTDimension.CycleFire
