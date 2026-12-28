import SFTDimension.AnalyticStreamBridge
import SFTDimension.StreamPrecision

/-! Concrete polynomial endpoint certificates from the abstract normal
class, using two inert scalar positions and exact relabelling. -/
namespace SFTDimension.StreamNormalEndpoint
open Whitehead Precision LayerSymbol.Poly
open Stream Stream.SeriesSlot
variable {d h n : Nat}

def numberWord : Word d → W (Fin (d+2))
  | .one => 1
  | .e i j p s => .e (number i) (number j) p s
  | .mul u v => .mul (numberWord u) (numberWord v)

theorem numberWord_inverse (u : Word d) : AnalyticStreamBridge.streamWord (numberWord u)=u := by
  induction u with
  | one => rfl
  | e i j p s => simp [numberWord,AnalyticStreamBridge.streamWord,pos_number]
  | mul u v a b =>
    change W.mul (AnalyticStreamBridge.streamWord (numberWord u))
      (AnalyticStreamBridge.streamWord (numberWord v))=W.mul u v
    rw [a,b]

theorem numberWord_act (u : Word d) (v : V (Fin (d+2))) (i : Idx d) (n : Nat) :
    (numberWord u).act v (number i) n = u.act (fun i n=>v (number i) n) i n := by
  have numInj : ∀ {i j : Idx d}, number i = number j ↔ i=j :=
    fun {i j}=>⟨fun e=>by simpa only [pos_number] using congrArg position e,congrArg _⟩
  induction u generalizing v i n with
  | one => rfl
  | e i j p s => simp [numberWord,W.act,numInj]
  | mul u w a b =>
    change (numberWord u).act ((numberWord w).act v) (number i) n = u.act (w.act _) i n
    rw [a]
    congr 1
    funext j k
    exact b _ _ _

theorem numberWord_rel {u v : Word d} (e : Rel n false u v) :
    Rel n false (numberWord u) (numberWord v) := by
  induction e with
  | exactEq eq =>
    apply Rel.exactEq
    intro z; funext j n
    obtain ⟨i,rfl⟩ : ∃ i, number i=j := ⟨position j,number_pos j⟩
    rw [numberWord_act,numberWord_act,eq]
  | high i j p h => exact .high (number i) (number j) p h
  | swap _ _ _ _ _ e _ => cases e
  | sym _ i => exact i.sym
  | join _ _ i j => exact i.join j
  | mul _ _ i j => exact .mul i j

/-- Actual unit normality gives a syntax-level relative certificate on
the extended finite polynomial board, without a jet-to-word inference. -/
theorem normal_certificate {A : Auto (M d)} (e : Normal T h A) (hh : 1≤h) :
    ∃ w : W (Fin (d+2)),
      run (AnalyticStreamBridge.streamWord w)=transfer (padded T A) ∧
      Rel (h-1) false w 1 := by
  have eq := atDepth hh e.samePadded
  obtain ⟨u,v,hu,hv,rel⟩ := eq
  have v0 : run v=run (1:Word d) := hv
  have rel0 := rel.join (.exactEq (faithful v0))
  refine ⟨numberWord u,?_,numberWord_rel rel0⟩
  rwa [numberWord_inverse]

#print axioms normal_certificate
end SFTDimension.StreamNormalEndpoint
