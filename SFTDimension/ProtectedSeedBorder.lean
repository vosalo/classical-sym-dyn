import SFTDimension.MarkedWeightSupply

/-! Seed-scaled common-hub preparation. Drain short border multiplicities
*down to one* chosen unit rather than protecting the entire seed type.
This ensures that seed normalization does not magnify an uncontrolled
multiplicity at the seed degree. -/
namespace SFTDimension.MarkedBorder
open Rectangle CoreSchedule
variable {d : Nat} {A : Counts d} {o : Fin d}

def cappedEntry (A : Counts d) (o : Fin d) (L e : Fin d→Nat) : Counts d :=
  fun j=>if Entry o L j then (if j.extra=e j.dst then 1 else 0) else A j

theorem cappedEntry_good (good : Good A) (L e : Fin d→Nat) : Good (cappedEntry A o L e) := by
  intro j; unfold cappedEntry; split
  · split <;> omega
  · exact good j

theorem cappedEntry_lower (good : Good A) (L e : Fin d→Nat)
    (has : ∀j,j≠o→0<A ⟨o,j,e j⟩) : ∀ j, cappedEntry A o L e j≤A j := by
  intro j; unfold cappedEntry; split
  next h =>
    split
    next eq =>
      have x := has j.dst h.2.1
      obtain ⟨a,b,c⟩ := j
      dsimp only at h eq x
      have hsrc : a=o := h.1
      rw [hsrc,eq]; omega
    next _ => exact good j
  next _ => omega

/-- The selected short border is exactly the prescribed table, including
its one protected incoming letter. All unselected types are lower
protected and every nonhub row is unchanged. -/
theorem capped_entry_drain (good : Good A) (fin : IsolateShort.FiniteTable A)
    (L e : Fin d→Nat) (H : Nat) (bound : ∀i,L i≤H)
    (has : ∀j,j≠o→0<A ⟨o,j,e j⟩) :
    ∃ B, RestrictedDrain.Route (Entry o L) A B ∧ Retiming.Passage o A B ∧
      IsolateShort.FiniteTable B ∧
      (∀ j, Entry o L j→B j=(if j.extra=e j.dst then 1 else 0)) ∧
      (∀ j, ¬Entry o L j→A j≤B j) ∧
      (∀ j : Edge d,j.src≠o→B j=A j) := by
  obtain ⟨B,rt,lo,z⟩ := RestrictedDrain.prepare_upto (ok:=Entry o L)
    (cappedEntry_good (o:=o) good L e) (cappedEntry_lower good L e has) H
    (fun j h eq=>h.2.1 (eq.symm.trans h.1))
  refine ⟨B,rt,rt.passage fin o (fun _ a=>a.2.1),rt.finite fin,?_,?_,?_⟩
  · intro j h
    have hb := bound j.dst
    rw [z j (by have := h.2.2; omega) h,cappedEntry,if_pos h]
  · intro j h
    have q := lo j
    rwa [cappedEntry,if_neg h] at q
  · intro j h; exact rt.stays_row j (fun k a eq=>h (eq.symm.trans a.1))

/-- Reflected one-unit border drainage. In particular the entire
original hub-to-vertex entrance stream survives untouched. -/
theorem capped_exit_drain (good : Good A) (fin : IsolateShort.FiniteTable A)
    (L e : Fin d→Nat) (H : Nat) (bound : ∀i,L i≤H)
    (has : ∀j,j≠o→0<A ⟨j,o,e j⟩) :
    ∃ B, Retiming.Passage o A B ∧ IsolateShort.FiniteTable B ∧
      (∀ j, Exit o L j→B j=(if j.extra=e j.src then 1 else 0)) ∧
      (∀ j, ¬Exit o L j→A j≤B j) ∧
      (∀ j : Edge d,j.dst≠o→B j=A j) := by
  obtain ⟨C,rt,p,hf,z,lo,fixed⟩ := capped_entry_drain (o:=o) (A:=transpose A)
    (fun j=>good j.rev) (RestrictedDrain.finite_transpose fin) L e H bound (by
      intro j ne; exact has j ne)
  let B := transpose C
  refine ⟨B,p.backwards (B:=B) (RestrictedDrain.finite_bounded fin),
    RestrictedDrain.finite_transpose hf,?_,?_,?_⟩
  · intro j h; exact z j.rev h
  · intro j h; exact lo j.rev h
  · intro j h; exact fixed j.rev h

#print axioms capped_entry_drain
#print axioms capped_exit_drain
end SFTDimension.MarkedBorder

namespace SFTDimension.MarkedBorder
open Rectangle CoreSchedule
open ReturnPathMass hiding Path
variable {c h n E t : Nat} {X : State c} {v : Fin c} {D : Fin X.rank→Nat}

/-- Actual simultaneous capped preparation of both borders of a marked
chart. Keep one uniform entrance and one duration-affine seed exit at
*every* nonhub vertex. The nonhub deletion is unchanged. The remaining
short border multiplicities vanish regardless of what the input was.
The original unit connectors are available at these exact tags. -/
theorem capped_two_border (g : CoreExtract.Mark X v D h n E t)
    (I O : Fin X.rank→Nat) (HI HO : Nat)
    (bi : ∀j,I j≤HI) (bo : ∀j,O j≤HO)
    (li : ∀j,E<I j) (lo : ∀j,E+D j<O j) :
    ∃ B, Retiming.Passage (X.hub v) X.table B ∧
      IsolateShort.FiniteTable B ∧ Good B ∧
      (∀ j, Entry (X.hub v) I j→B j=(if j.extra=E then 1 else 0)) ∧
      (∀ j, Exit (X.hub v) O j→B j=(if j.extra=E+D j.src then 1 else 0)) ∧
      (∀ j : Edge X.rank,j.src≠X.hub v→j.dst≠X.hub v→B j=X.table j) ∧
      (∀ j,¬Entry (X.hub v) I j→¬Exit (X.hub v) O j→X.table j≤B j) ∧
      (∀ j,j≠X.hub v→B ⟨X.hub v,j,E⟩=1 ∧ B ⟨j,X.hub v,E+D j⟩=1) := by
  obtain ⟨C,p,fc,out,lC,fixC⟩ := capped_exit_drain (o:=X.hub v) X.good X.finite O
    (fun j=>E+D j) HO bo (by
      intro j ne; have x := (g.connectors j ne 0 (Nat.zero_le _)).2
      simpa only [Nat.add_zero] using x)
  obtain ⟨B,rt,k,fb,inn,lB,fixB⟩ := capped_entry_drain (o:=X.hub v) p.good fc I
    (fun _=>E) HI bi (by
      intro j ne; rw [fixC _ ne]
      have x := (g.connectors j ne 0 (Nat.zero_le _)).1
      simpa only [Nat.add_zero] using x)
  have bout : ∀ j, Exit (X.hub v) O j→B j=(if j.extra=E+D j.src then 1 else 0) := by
    intro j q; rw [fixB j q.2.1,out j q]
  refine ⟨B,p.trans k,fb,k.good,inn,bout,?_,?_,?_⟩
  · intro j hs ht; rw [fixB j hs,fixC j ht]
  · intro j hs ht; exact Int.le_trans (lC j ht) (lB j hs)
  · intro j ne
    have e := inn ⟨X.hub v,j,E⟩ ⟨rfl,ne,li j⟩
    have f := bout ⟨j,X.hub v,E+D j⟩ ⟨rfl,ne,lo j⟩
    exact ⟨by simpa only [if_pos rfl] using e,by simpa only [if_pos rfl] using f⟩

#print axioms capped_two_border
end SFTDimension.MarkedBorder
