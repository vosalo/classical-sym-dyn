import SFTDimension.FedAlign
import SFTDimension.FedPad
import SFTDimension.ClockFinal

namespace SFTDimension.CycleFire
open Bridge Bipartite LoopTransfer MultiBridgeImage ArithMixReduce BridgeDecompose

variable {d e r f n m : Nat} {P : Mat d d} {Q : Mat r r} {G : Mat f f} {H : Mat e e}
 {X : Mat d e} {Y : Mat r f} {D : Mat d r} {E : Mat e f}

/-- No marked equivalence of the extensions is given. -/
theorem fed_iff (p : Primitive P) (q : Primitive Q)
    (he : 0 < e) (hf : 0 < f) (hn : 0 < n) (hm : 0 < m)
    (hc : H.pow n = Mat.id e) (gc : G.pow m = Mat.id f)
    (a : Fed P X H) (b : Fed Q Y G) :
    Strong (upper P X H) (upper Q Y G) ↔
      ∃ E ∈ alignments H G, ∃ D, Product P Q D ∧ Same P G (X.thenM E) (D.thenM Y) := by
  constructor
  · intro s
    obtain ⟨D,E,T,pd,inv,c,h⟩ := fed_necessary he hf hn hm hc gc a b s
    refine ⟨E,mem_alignments.mpr ⟨inv,c⟩,D,pd,T,zero d f,?_⟩
    simp only [Balance,times_zero,zero_times,zero_right,←h,commute_plus (X.thenM E)]
  · rintro ⟨E,u,D,h,v⟩
    obtain ⟨_,_,t,_⟩ := attach_signed p q (a.rename u) b hm gc h v
    exact (BridgeProducts.right (alignment_product u) P X).trans t.strong

def NullClass (P : Mat d d) (X : Mat d e) (H : Mat e e) := Same P H X (zero d e)

theorem NullClass.left (h : NullClass Q Y G) (pd : Product P Q D) :
    NullClass P (D.thenM Y) G := by
  obtain ⟨_,_,v⟩ := BridgeProducts.shift_equivalence pd
  exact Same.left h (Mat.ext (funext v.forward))

theorem NullClass.right (h : NullClass P X H) (u : E ∈ alignments H G) :
    NullClass P (X.thenM E) G := by
  have g := Same.right h (mem_alignments.mp u).2
  rwa [zero_times] at g

theorem null_back (he : 0 < e) (hf : 0 < f) (hn : 0 < n) (hm : 0 < m)
    (hc : H.pow n = Mat.id e) (gc : G.pow m = Mat.id f)
    (a : Fed P X H) (b : Fed Q Y G) (s : Strong (upper P X H) (upper Q Y G))
    (h : NullClass Q Y G) : NullClass P X H := by
  obtain ⟨D,E,T,pd,⟨F,u,v⟩,c,g⟩ := fed_necessary he hf hn hm hc gc a b s
  have l : Same P G (X.thenM E) (D.thenM Y) := by
    refine ⟨T,zero d f,?_⟩
    simp only [Balance,times_zero,zero_times,zero_right,←g,commute_plus (X.thenM E)]
  have t : G.thenM F = F.thenM H := by
    calc
      _ = ((F.thenM E).thenM G).thenM F := by rw [v,id_times]
      _ = (F.thenM (H.thenM E)).thenM F := by rw [c]; rfl
      _ = F.thenM H := by change (F.thenM H).thenM (E.thenM F) = _; rw [u,times_id]
  have z := (l.trans (h.left pd)).right t
  change Same P H (X.thenM (E.thenM F)) _ at z
  rwa [u,times_id,zero_times] at z

def nullTest (P : Mat d d) (X : Mat d e) (H : Mat e e) :=
  sameTest P H X (zero d e)

def nullDecision (P : Mat d d) (X : Mat d e) (H : Mat e e)
    (Q : Mat r r) (Y : Mat r f) (G : Mat f f) :=
  nullTest P X H && nullTest Q Y G && !(alignments H G).isEmpty &&
    decide (ClockTrace.run P Q = some true)

theorem null_decision (p : Primitive P) (q : Primitive Q)
    (he : 0 < e) (hf : 0 < f) (hn : 0 < n) (hm : 0 < m)
    (hc : H.pow n = Mat.id e) (gc : G.pow m = Mat.id f)
    (a : Fed P X H) (b : Fed Q Y G) (h : NullClass P X H ∨ NullClass Q Y G) :
    nullDecision P X H Q Y G = true ↔ Topology.Conjugate (upper P X H) (upper Q Y G) := by
  simp only [nullDecision,nullTest,Bool.and_eq_true,sameTest_iff,Bool.not_eq_true',
    List.isEmpty_eq_false_iff,decide_eq_true_eq,ClockTrace.decides p q,AllSFT.conjugate_iff]
  constructor
  · rintro ⟨⟨⟨u,v⟩,w⟩,s⟩
    obtain ⟨D,pd⟩ := s.product
    obtain ⟨E,mem⟩ := List.exists_mem_of_ne_nil _ w
    exact (fed_iff p q he hf hn hm hc gc a b).mpr ⟨E,mem,D,pd,
      Same.trans (NullClass.right u mem) (Same.symm (NullClass.left v pd))⟩
  · intro s
    obtain ⟨E,mem,D,pd,_⟩ := (fed_iff p q he hf hn hm hc gc a b).mp s
    refine ⟨⟨?_,List.ne_nil_of_mem mem⟩,pd.strong⟩
    rcases h with u|v
    · exact ⟨u,null_back hf he hm hn gc hc b a s.symm u⟩
    · exact ⟨null_back he hf hn hm hc gc a b s v,v⟩

#print axioms fed_iff
#print axioms null_decision
end SFTDimension.CycleFire
