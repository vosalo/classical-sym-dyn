import SFTDimension.ProtectedSeedBorder
import SFTDimension.WeightedRetimingPresentation
import SFTDimension.RetimingInterval

/-! Legal backward cuts of principal orbits can be made without moving
the hub clock or shortening the protected common entrance tag.  The
outgoing connector displacement is accounted for by a *seed weight*
independent of the principal loop duration. -/
namespace SFTDimension.MarkedBorder
open Rectangle CoreSchedule
open Retiming

variable {d c : Nat} {A : Counts d} {o : Fin d}

def backwardCut (a : Fin d → Nat) (t : Nat) (ha : ∀ i, a i ≤ t) : Cut d where
  σ := ⟨id,id,fun _ => rfl,fun _=>rfl⟩
  u i := -(a i : Int)
  radius := t
  bound i := by
    have q := ha i
    change -(t : Int) ≤ -(a i : Int) ∧ -(a i : Int) ≤ t
    omega

theorem backward_table (a : Fin d → Nat) (t : Nat) (ha : ∀ i, a i ≤ t)
    (i j : Fin d) (k : Nat) :
    (backwardCut a t ha).table A ⟨i,j,k⟩ =
      if 0 < (k : Int)+1+(a j : Int)-(a i : Int)
      then A ⟨i,j,((k : Int)+(a j : Int)-(a i : Int)).toNat⟩
      else 0 :=
  WeightedPresentation.retime_table (A:=A) (p:=backwardCut a t ha) a
    (fun _=>rfl) (fun _=>rfl) i j k

/-- After removing short entrances, backward cuts are legal on all
occupied edges. No internal edge crosses the duration-zero boundary. -/
theorem backward_legal (a : Fin d → Nat) (t n : Nat) (ha : ∀ i, a i ≤ t)
    (tn : t ≤ n) (ho : a o=0) (old : Fin d→Prop)
    (zero : ∀ i, ¬old i → a i=0)
    (sparse : IsolateLoop.Sparse o old n A)
    (entry : ∀ j : Edge d, j.src=o → j.dst≠o → j.extra<a j.dst → A j=0) :
    (backwardCut a t ha).Legal A := by
  intro j hj
  change 0<(j.extra : Int)+1+ -(a j.dst : Int)- -(a j.src : Int)
  apply Classical.byContradiction
  intro ht
  have sm : j.extra < a j.dst := by omega
  by_cases hs : j.src = o
  · have ne : j.dst≠o := by
      intro eq; have z := ho; rw [eq] at sm; omega
    rw [entry j hs ne sm] at hj
    omega
  · have hd : j.dst≠o := by
      intro eq; rw [eq,ho] at sm; omega
    have ne : j.src≠j.dst := by
      intro eq; rw [eq] at ht; omega
    have oldDst : old j.dst := by
      apply Classical.byContradiction
      intro hd; have e := zero j.dst hd; rw [e] at sm; omega
    rw [sparse j (by have z := ha j.dst; omega) hs hd ne (.inr oldDst)] at hj
    omega

/-- Bound finite support under a bounded cut. -/
theorem backward_finite (a : Fin d→Nat) (t : Nat) (ha : ∀i,a i≤t)
    (fin : IsolateShort.FiniteTable A) :
    IsolateShort.FiniteTable ((backwardCut a t ha).table A) := by
  obtain ⟨n,hn⟩ := fin
  refine ⟨n+t,?_⟩
  rintro ⟨i,j,k⟩ hk
  have hi := ha i
  have hj := ha j
  rw [backward_table]
  split <;> rename_i h
  · apply hn
    change n+t<k at hk
    change n<((k : Int)+(a j : Int)-(a i : Int)).toNat
    omega
  · rfl

/-- A profile with two independent marks: the exact diagonal duration D
and the surplus connector tag W.  They agree in the old unshifted
construction but are not required to agree after a phase correction. -/
structure SeedProfile (c : Nat) (o : Fin d) (D W : Fin d→Nat)
    (h n E t : Nat) (A : Counts d) : Prop where
  ordinary : ∀ v,v.val<c → D v=0 ∧ W v=0
  marked : ∀ v,c≤v.val → 0<D v ∧ D v≤h ∧ D v≤W v ∧ W v≤2*D v
  sparse : IsolateLoop.Sparse o (fun v => c≤v.val) n A
  loops : ∀ j : Edge d,c≤j.src.val → j.src=j.dst → j.extra<n →
    A j=if j.extra+1=D j.src then 1 else 0
  connectors : ∀ v,v≠o → ∀ k≤t,
    0<A ⟨o,v,E+k⟩ ∧ 0<A ⟨v,o,E+k+W v⟩

/-- The companion chart does not need to be recut; it chooses a deeper
tag of its existing exit window. -/
theorem unshifted_seed {X : State c} {v : Fin c} {D : Fin X.rank→Nat}
    {h n E t s : Nat} (g : CoreExtract.Mark X v D h n E t)
    (a : Fin X.rank→Nat) (ordinary : ∀ i,i.val<c→a i=0)
    (leD : ∀ i,a i≤D i) (room : ∀ i,a i+s≤t) :
    SeedProfile c (X.hub v) D (fun i=>D i+a i) h n E s X.table where
  ordinary i hi := by rw [g.ordinary i hi,ordinary i hi]; exact ⟨rfl,rfl⟩
  marked i hi := by
    have z := g.marked i hi
    have w := leD i
    exact ⟨z.1,z.2,by omega,by omega⟩
  sparse := g.sparse
  loops := g.loops
  connectors i nei k hk := by
    have b := room i
    obtain ⟨hin,_⟩ := g.connectors i nei k (by omega)
    obtain ⟨_,hout⟩ := g.connectors i nei (a i+k) (by omega)
    refine ⟨hin,?_⟩
    rwa [show E+(a i+k)+D i=E+k+(D i+a i) by omega] at hout

/-- Predrain all entrances shorter than their backward displacement;
then recut.  All protected diagonal streams have preserved edge/label
and the specified phase, up to subsequent tag capping. -/
theorem recut_seed {X : State c} {v : Fin c} {D : Fin X.rank→Nat}
    {h n E t s q : Nat} (g : CoreExtract.Mark X v D h n E t)
    (a : Fin X.rank→Nat) (ordinary : ∀ i,i.val<c→a i=0)
    (leD : ∀ i,a i≤D i) (ha : ∀i,a i≤q) (qn : q≤n)
    (room : ∀ i,a i+s≤t) :
    ∃ B, IsolateShort.FiniteTable B ∧ Good B ∧
      SeedProfile c (X.hub v) D (fun i=>D i+a i) h (n-q) E s B ∧
      ∃ f : Conj X.table B, IntervalLocal (X.hub v) f ∧
        (∀ V, Tiled (lab X.table) V → ∀ i, Visit (X.hub v) (f.act V) i ↔ Visit (X.hub v) V i) ∧
        (∀ x : Letter X.table, x.edge.src=x.edge.dst → ∀ z : Int,
          ∃ y : Letter B, y.edge=x.edge ∧ y.idx=x.idx ∧
            f.act (orbit x z)=orbit y (z+a x.edge.src)) ∧
        (∀ j : Edge X.rank,j.src≠X.hub v→j.dst≠X.hub v→
           j.src.val<c→j.dst.val<c→ B j=X.table j) := by
  have oh : a (X.hub v)=0 := ordinary _ v.isLt
  have start : ∀ j,j≠X.hub v→0<X.table ⟨X.hub v,j,E+a j⟩ := by
    intro j ne
    have z := room j
    exact (g.connectors j ne (a j) (by omega)).1
  obtain ⟨C,rt,p,hf,inn,lo,fix⟩ := capped_entry_drain (o:=X.hub v)
    X.good X.finite a (fun j=>E+a j) q ha start
  have cs : IsolateLoop.Sparse (X.hub v) (fun i=>c≤i.val) n C := by
    intro j k hs hd ne old
    rw [fix j hs]
    exact g.sparse j k hs hd ne old
  have en : ∀ j : Edge X.rank, j.src=X.hub v→j.dst≠X.hub v→j.extra<a j.dst→ C j=0 := by
    intro j hs hd lt; rw [inn j ⟨hs,hd,lt⟩,if_neg (by omega)]
  let pcut := backwardCut a q ha
  have leg := backward_legal (A:=C) a q n ha qn oh (fun i=>c≤i.val)
    (fun i no=>ordinary i (by omega)) cs en
  let B := pcut.table C
  have tb (i j k) : B ⟨i,j,k⟩ =
      if 0 < (k : Int)+1+(a j : Int)-(a i : Int)
      then C ⟨i,j,((k : Int)+(a j : Int)-(a i : Int)).toNat⟩ else 0 :=
    backward_table a q ha i j k
  refine ⟨B,backward_finite a q ha hf,pcut.good p.good,?_,?_⟩
  · constructor
    · intro i hi; rw [g.ordinary i hi,ordinary i hi]; exact ⟨rfl,rfl⟩
    · intro i hi; obtain ⟨ip,ih⟩:=g.marked i hi; have w := leD i
      exact ⟨ip,ih,by omega,by omega⟩
    · rintro ⟨i,j,k⟩ lt hs hd ne old
      rw [tb]
      split
      · apply cs
        · have hi := ha i; have hj := ha j
          change k<n-q at lt
          simp only; omega
        · exact hs
        · exact hd
        · exact ne
        · exact old
      · rfl
    · rintro ⟨i,j,k⟩ hi eq lt
      change i=j at eq; subst j
      rw [tb]
      have hpos : 0 < (k : Int)+1+(a i : Int)-(a i : Int) := by omega
      rw [if_pos hpos,show ((k : Int)+(a i : Int)-(a i : Int)).toNat=k by omega]
      rw [fix _ (by intro eq; have z := v.isLt; change c≤i.val at hi; have e := congrArg Fin.val eq; change i.val=v.val at e; omega)]
      exact g.loops ⟨i,i,k⟩ hi rfl (by change k<n-q at lt; change k<n; omega)
    · intro j ne k hk
      have z := room j
      constructor
      · rw [tb,oh]
        rw [if_pos (by omega),show (((E+k : Nat):Int)+(a j:Int)- ((0:Nat):Int)).toNat=E+k+a j by omega]
        change 0<C ⟨X.hub v,j,E+k+a j⟩
        have h := lo ⟨X.hub v,j,E+k+a j⟩ (by intro h; have p := h.2.2; change E+k+a j<a j at p; omega)
        have g' := (g.connectors j ne (k+a j) (by omega)).1
        exact Int.lt_of_lt_of_le (by simpa only [Nat.add_assoc] using g') h
      · rw [tb,oh]
        rw [if_pos (by omega)]
        have eq : (((E+k+(D j+a j):Nat):Int)+((0:Nat):Int)-(a j:Int)).toNat=E+k+D j := by omega
        rw [eq,fix _ ne]
        exact (g.connectors j ne k (by omega)).2
  · obtain ⟨f,hf,lf⟩ := rt.interval (X.hub v) (fun _ x=>x.2.1)
    refine ⟨f.thenIso (pcut.code leg),lf.thenIso hf (pcut.interval leg rfl (by change -(a (X.hub v):Int)=0; rw [oh]; rfl)),?_,?_,?_⟩
    · intro V ht i
      have hv := pcut.visit leg (f.act V) (X.hub v) i
      change Visit (X.hub v) ((pcut.code leg).act (f.act V)) i ↔
        Visit (X.hub v) (f.act V) (i - -(a (X.hub v):Int)) at hv
      rw [oh,show i - -((0:Nat):Int)=i by omega] at hv
      exact hv.trans (hf.visit ht i)
    · intro x hx z
      obtain ⟨w,he,hn,eq⟩ := (hf.diag (orbit_tiled hx z) (orbit_diag hx z)).orbit_eq
      refine ⟨pcut.send leg w,?_,hn,?_⟩
      · rw [show (pcut.send leg w).edge=pcut.edge w.edge by rfl,he]
        apply Edge.ext
        · rfl
        · rfl
        · change (pcut.length x.edge-1).toNat=x.edge.extra
          rw [pcut.loop_len hx]
          simp [Edge.len]
      · change (pcut.code leg).act (f.act (orbit x z))=_
        have hw : w.edge.src=w.edge.dst := by rw [he]; exact hx
        rw [eq,pcut.phase leg hw]
        change orbit (pcut.send leg w) (z- -(a w.edge.src:Int))=_
        rw [he]; congr 1; omega
    · rintro ⟨i,j,k⟩ hi hj oi oj
      rw [tb,ordinary i oi,ordinary j oj]
      rw [if_pos (by omega),show ((k : Int)+((0:Nat):Int)-((0:Nat):Int)).toNat=k by omega]
      exact fix _ hi

#print axioms backward_legal
#print axioms recut_seed

end SFTDimension.MarkedBorder
