import SFTDimension.FirstMassEquivalence

/-! Asymmetric preparation of both actual hub borders at arbitrary
vertex-dependent depths. Do the exit sweep first, retaining the old
short entrances as analytic witnesses. Next sweep the entrances,
without changing any nonhub row. All high reserve multiplicities are
protected, and the full physical column norm stays rank-independent.
-/
namespace SFTDimension.MarkedBorder
open Rectangle CoreSchedule
variable {d : Nat} {A : Counts d} {o : Fin d}

def Exit (o : Fin d) (L : Fin d→Nat) (i : Edge d) : Prop :=
  i.dst=o ∧ i.src≠o ∧ i.extra<L i.src

/-- Reflected drainage of all selected short exits. Entire nonhub
columns are unchanged. The actual code is again a time-one conjugacy
preserving hub visits and diagonal names. -/
theorem variable_drain_exit (good : Good A) (fin : IsolateShort.FiniteTable A)
    (L : Fin d→Nat) (H : Nat) (bound : ∀ i,L i≤H) :
    ∃ B, Retiming.Passage o A B ∧ IsolateShort.FiniteTable B ∧
      (∀ i, Exit o L i→B i=0) ∧
      (∀ i, ¬Exit o L i→A i≤B i) ∧
      (∀ i : Edge d, i.dst≠o→B i=A i) := by
  obtain ⟨C,rt,pass,f,z,lower,same⟩ :=
    variable_drain (o:=o) (A:=transpose A) (fun i=>good i.rev)
      (RestrictedDrain.finite_transpose fin) L H bound
  let B := transpose C
  have ps := pass.backwards (B:=B) (RestrictedDrain.finite_bounded fin)
  refine ⟨B,ps,RestrictedDrain.finite_transpose f,?_,?_,?_⟩
  · intro i q; exact z i.rev q
  · intro i q; exact lower i.rev q
  · intro i q; exact same i.rev q

end SFTDimension.MarkedBorder

namespace SFTDimension.MarkedBorder
open Rectangle CoreSchedule Lean.Grind Semiring Std AnalyticMatrix
open ReturnPathMass hiding Path
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

/-- Both borders can be made arbitrarily deep, with separate variables
for each nonhub endpoint. Exit bound is charged to original short
entrance connectors, whereas the new entrance mass is charged to an
independent surviving exit per destination. No rank multiplier and
no analytic control of the *whole* initial Mark chart are required. -/
theorem two_border_col_bound
    {c h n E t : Nat} {X : State c} {v : Fin c} {D : Fin X.rank→Nat}
    (g : CoreExtract.Mark X v D h n E t) (clr : Cleared v X h) (hn : h≤n)
    (I O q : Fin X.rank→Nat) (HI HO : Nat)
    (boundI : ∀ i,I i≤HI) (boundO : ∀ i,O i≤HO)
    (exitTag : ∀ i,i≠X.hub v→q i≤t ∧ O i≤E+q i+D i)
    (s u M a b e x : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1)
    (ap : 0≤a) (bp : 0≤b) (ep : 0≤e) (xp : 0≤x) (mp : 0≤M)
    (bud₁ : u^(h+1)*M≤s^(2*(E+1))*a)
    (bud₂ : u^(n+1)*M≤s^(2*(E+1)+h)*b)
    (budExit : M≤s^(E+1)*x)
    (budEntry : ∀ j,u^(I j+1)*M≤s^(E+q j+D j+1)*e)
    (ret : FullFirstMassBound X.table (X.hub v) s M) :
    ∃ B, Retiming.Passage (X.hub v) X.table B ∧ IsolateShort.FiniteTable B ∧
      (∀ i, Entry (X.hub v) I i→B i=0) ∧
      (∀ i, Exit (X.hub v) O i→B i=0) ∧
      (∀ i : Edge X.rank, i.src≠X.hub v→i.dst≠X.hub v→B i=X.table i) ∧
      (∀ i, ¬Entry (X.hub v) I i→¬Exit (X.hub v) O i→X.table i≤B i) ∧
      FullFirstMassBound B (X.hub v) s M ∧
      NormBound (s*u) (s*u+(a+b)+(x+(e+M))) (fun i j=>fullAdj B j i) := by
  obtain ⟨C,pc,cf,zO,loC,colC⟩ :=
    variable_drain_exit (o:=X.hub v) X.good X.finite O HO boundO
  obtain ⟨f,fkeep⟩ := pc.action
  have keep : RankTiling.Keeps (X.hub v) (X.hub v) (RankTiling.Iso.ofSame f) :=
    fun X h t=>fkeep.visit h t
  have retC := ret.rank_transport X.good X.finite pc.good cf _ keep
  let ent (w : Other (X.hub v)) : Letter C :=
    ⟨⟨X.hub v,w.val,E⟩,0,by
      rw [colC _ w.property]
      exact (g.connectors w.val w.property 0 (Nat.zero_le _)).1⟩
  have xbound := exit_col_bound pc.good ent (fun _=>⟨rfl,rfl⟩)
    (b:=E+1) (fun _=>Nat.le_refl _) s u M x sp hs up hu xp budExit retC
  obtain ⟨B,rt,pass,fin,zI,loB,rowB⟩ :=
    variable_drain (o:=X.hub v) pc.good cf I HI boundI
  have retB := retC.route rt (fun i a=>a.2.1)
  have oldsame (i : Edge X.rank) (hs : i.src≠X.hub v) (ht : i.dst≠X.hub v) : B i=X.table i :=
    (rowB i hs).trans (colC i ht)
  let exit (w : Other (X.hub v)) : Letter B :=
    ⟨⟨w.val,X.hub v,E+q w.val+D w.val⟩,0,by
      rw [rowB _ w.property]
      have ht := exitTag w.val w.property
      have ol := (g.connectors w.val w.property (q w.val) ht.1).2
      have lb := loC ⟨w.val,X.hub v,E+q w.val+D w.val⟩
        (fun h=>by have := h.2.2; change E+q w.val+D w.val<O w.val at this; omega)
      omega⟩
  have ebound := entry_col_bound rt.good exit (fun _=>⟨rfl,rfl⟩)
    (fun j=>E+q j+D j+1) I (fun _=>Nat.le_refl _)
    (fun i q late=>zI i ⟨q.1,q.2,late⟩)
    s u M e sp hs up hu ep budEntry retB
  have mbound := hub_loop_col_bound rt.good s u M sp hs up hu mp retB
  have nbound := g.deletion_col_bound clr hn s u M a b sp hs up hu ap bp bud₁ bud₂ ret.first
  have nb : selectedAdj (K:=K) B (Nonhub (X.hub v))=CoreExtract.deletion X v := by
    funext i j k
    cases k with
    | zero => rfl
    | succ k =>
      change (if Nonhub (X.hub v) ⟨i,j,k⟩ then (B ⟨i,j,k⟩:K) else 0)=
        (if Nonhub (X.hub v) ⟨i,j,k⟩ then (X.table ⟨i,j,k⟩:K) else 0)
      split
      next h => rw [oldsame _ h.1 h.2]
      next _ => rfl
  have xb : selectedAdj (K:=K) B (Exits (X.hub v))=selectedAdj C (Exits (X.hub v)) :=
    selected_row_preservation _ (fun _ q=>q.1) rowB
  refine ⟨B,pc.trans pass,fin,zI,?_,oldsame,?_,retB,?_⟩
  · intro i q; exact (rowB i q.2.1).trans (zO i q)
  · intro i hi ho; exact Int.le_trans (loC i ho) (loB i hi)
  · apply full_col_bound_from_blocks (o:=X.hub v) (s*u) (s*u+(a+b)) x e M
      (OrderedRing.mul_nonneg (by grind) up)
    · rw [nb]; exact nbound
    · rw [xb]; exact xbound
    · exact ebound
    · exact mbound

#print axioms variable_drain_exit
#print axioms two_border_col_bound
end SFTDimension.MarkedBorder
