import SFTDimension.RetimingInterval
import SFTDimension.HubPaddingSupply

/-! Simultaneous name and interval control for actual spend routes. -/
namespace SFTDimension.Rectangle.Retiming
variable {d : Nat} {A B : Counts d} {o : Fin d}

theorem ExpansionCode.cap {f : Conj A B} {L : List (Edge d)}
    (r : Rectangle.ExpansionCode L f) (h : ∀ i∈L,i.dst≠o) :
    Keeps o f ∧ IntervalLocal o f := by
  induction r with
  | done => exact ⟨Keeps.id _ _,IntervalLocal.id⟩
  | step i ok ne has r ih =>
    let c : Letter _ := ⟨i,0,has⟩
    have k := elementary ok c ne (h i (by simp))
    obtain ⟨a,b⟩ := ih (fun i hi=>h i (by simp [hi]))
    exact ⟨k.thenIso a,(elementary_interval ok c ne (h i (by simp))).thenIso k b⟩

end SFTDimension.Rectangle.Retiming

namespace SFTDimension.HubPaddingSupply.Spend
open Rectangle Retiming
variable {d : Nat} {A : Counts d} {o : Fin d} {L : List (Edge d)}

theorem strong (a : Good A) (z : Good (table A L))
    (into : ∀ i∈L,i.src=o ∧ i.dst≠o) :
    ∃ f : Conj A (table A L), Retiming.Keeps o f ∧ IntervalLocal o f := by
  have rect : Rect L := fun i hi j hj eq => (into j hj).2 (eq.symm.trans (into i hi).1)
  obtain ⟨f,U,perm,code,_⟩ := schedule_protected (w:=0) a z L rect
    (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ _ => Nat.zero_le _)
  exact ⟨f,Retiming.ExpansionCode.cap code (fun i hi=>(into i (perm.mem_iff.mp hi)).2)⟩

#print axioms strong
end SFTDimension.HubPaddingSupply.Spend
