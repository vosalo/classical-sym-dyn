import SFTDimension.RetimedSeedState
import SFTDimension.RichExtract

/-! Principal phase recuts preserving arbitrary multiplicity of
all selected entrance and exit seeds, for subsequent paid ports. -/
namespace SFTDimension.MarkedBorder
open Rectangle CoreSchedule Retiming
variable {d c : Nat} {A : Counts d} {o : Fin d}

structure RichSeedProfile (c : Nat) (o : Fin d) (D W : Fin d→Nat)
    (h n E t m : Nat) (A : Counts d) : Prop where
  ordinary : ∀ v,v.val<c → D v=0 ∧ W v=0
  marked : ∀ v,c≤v.val → 0<D v ∧ D v≤h ∧ D v≤W v ∧ W v≤2*D v
  sparse : IsolateLoop.Sparse o (fun v => c≤v.val) n A
  loops : ∀ j : Edge d,c≤j.src.val → j.src=j.dst → j.extra<n →
    A j=if j.extra+1=D j.src then 1 else 0
  connectors : ∀ v,v≠o → ∀ k≤t,
    (m:Int)+1≤A ⟨o,v,E+k⟩ ∧ (m:Int)+1≤A ⟨v,o,E+k+W v⟩

theorem RichSeedProfile.toSeed {D W : Fin d→Nat} {h n E t m : Nat}
    (g : RichSeedProfile c o D W h n E t m A) : SeedProfile c o D W h n E t A := by
  refine ⟨g.ordinary,g.marked,g.sparse,g.loops,?_⟩
  intro j ne k hk
  obtain ⟨a,b⟩ := g.connectors j ne k hk
  omega

theorem RichSeedProfile.seed_le {D W : Fin d→Nat} {h n E t m : Nat}
    (g : RichSeedProfile c o D W h n E t m A) (v : Fin d) : W v≤2*h := by
  by_cases q:v.val<c
  · rw [(g.ordinary v q).2]; omega
  · have a:=g.marked v (by omega); omega

/-- The companion chart does not need to be recut; it chooses a deeper
tag of its existing exit window. -/
theorem unshifted_rich_seed {X : State c} {v : Fin c} {D : Fin X.rank→Nat}
    {h n E t s m : Nat} (g : RichExtract.Mark X v D h n E t m)
    (a : Fin X.rank→Nat) (ordinary : ∀ i,i.val<c→a i=0)
    (leD : ∀ i,a i≤D i) (room : ∀ i,a i+s≤t) :
    RichSeedProfile c (X.hub v) D (fun i=>D i+a i) h n E s m X.table where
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
theorem recut_rich_seed {X : State c} {v : Fin c} {D : Fin X.rank→Nat}
    {h n E t s q m : Nat} (g : RichExtract.Mark X v D h n E t m)
    (a : Fin X.rank→Nat) (ordinary : ∀ i,i.val<c→a i=0)
    (leD : ∀ i,a i≤D i) (ha : ∀i,a i≤q) (qn : q≤n)
    (room : ∀ i,a i+s≤t) :
    ∃ B, IsolateShort.FiniteTable B ∧ Good B ∧
      RichSeedProfile c (X.hub v) D (fun i=>D i+a i) h (n-q) E s m B ∧
      (∀ k,X.table ⟨X.hub v,X.hub v,k⟩≤B ⟨X.hub v,X.hub v,k⟩) ∧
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
    have h := (g.connectors j ne (a j) (by omega)).1
    omega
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
  refine ⟨B,backward_finite a q ha hf,pcut.good p.good,?_,?_,?_⟩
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
        change (m:Int)+1≤C ⟨X.hub v,j,E+k+a j⟩
        have h := lo ⟨X.hub v,j,E+k+a j⟩ (by intro h; have p := h.2.2; change E+k+a j<a j at p; omega)
        have g' := (g.connectors j ne (k+a j) (by omega)).1
        exact Int.le_trans (by simpa only [Nat.add_assoc] using g') h
      · rw [tb,oh]
        rw [if_pos (by omega)]
        have eq : (((E+k+(D j+a j):Nat):Int)+((0:Nat):Int)-(a j:Int)).toNat=E+k+D j := by omega
        rw [eq,fix _ ne]
        exact (g.connectors j ne k (by omega)).2
  · intro k
    rw [tb,oh]
    rw [if_pos (by omega),show ((k:Int)+(0:Nat)-(0:Nat)).toNat=k by omega]
    exact lo _ (fun h=>h.2.1 rfl)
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


section Permute
open Periodic
variable {D W : Fin d→Nat} {h n E t : Nat}
theorem RichSeedProfile.permute {m : Nat} (seed : RichSeedProfile c o D W h n E t m A)
    (σ : Perm (Fin d)) (fixOrdinary : ∀j,j.val<c→σ.act j=j)
    (hub : o.val<c) (good : Good A) (finite : IsolateShort.FiniteTable A) :
    ∃ B, IsolateShort.FiniteTable B ∧ Good B ∧
      RichSeedProfile c o (D ∘ σ.undo) (W ∘ σ.undo) h n E t m B ∧
      (∀ j : Edge d,j.src.val<c→j.dst.val<c→B j=A j) ∧
      ∃ f : Conj A B,IntervalLocal o f ∧
        (∀ V, Tiled (lab A) V → ∀ i, Visit o (f.act V) i ↔ Visit o V i) ∧
        (∀ x : Letter A,x.edge.src=x.edge.dst→∀ z : Int,
          ∃ y : Letter B, y.edge.src=σ.act x.edge.src ∧ y.edge.dst=σ.act x.edge.dst ∧
            y.edge.extra=x.edge.extra ∧ y.idx=x.idx ∧ f.act (orbit x z)=orbit y z) := by
  let p:=permCut σ
  let B:=p.table A
  have lg:=perm_legal (A:=A) σ
  have hubF := fixOrdinary o hub
  have hubU := perm_fixes_ordinary σ fixOrdinary hub
  have ne {i j : Fin d} (h : i≠j) : σ.undo i≠σ.undo j := by
    intro q; apply h; simpa only [σ.right] using congrArg σ.act q
  have table (i j k) : B ⟨i,j,k⟩ = A ⟨σ.undo i,σ.undo j,k⟩ := perm_table σ i j k
  refine ⟨B,perm_finite σ finite,p.good good,?_,?_,?_⟩
  · constructor
    · intro i hi; exact seed.ordinary _ ((perm_ordinary σ fixOrdinary i).mpr hi)
    · intro i hi; exact seed.marked _ (by have q:=perm_ordinary σ fixOrdinary i; omega)
    · rintro ⟨i,j,k⟩ lt hs ht neq old
      rw [table]
      exact seed.sparse _ lt (by rw [←hubU]; exact ne hs) (by rw [←hubU]; exact ne ht) (ne neq) (by
        change c≤i.val∨c≤j.val at old
        have a:=perm_ordinary σ fixOrdinary i; have b:=perm_ordinary σ fixOrdinary j
        change c≤(σ.undo i).val∨c≤(σ.undo j).val
        omega)
    · rintro ⟨i,j,k⟩ hi eq lt
      change i=j at eq; subst j
      rw [table]
      exact seed.loops _ (by have e:=perm_ordinary σ fixOrdinary i; change c≤i.val at hi; change c≤(σ.undo i).val; omega) rfl lt
    · intro j neJ k hk
      rw [table,table,hubU]
      exact seed.connectors _ (by rw [←hubU]; exact ne neJ) k hk
  · rintro ⟨i,j,k⟩ hi hj
    rw [table,perm_fixes_ordinary σ fixOrdinary hi,perm_fixes_ordinary σ fixOrdinary hj]
  · refine ⟨p.code lg,p.interval lg hubF rfl,?_,?_⟩
    · intro V _ i
      have q := p.visit lg V o i
      change Visit (σ.act o) ((p.code lg).act V) i ↔ Visit o V (i-0) at q
      simpa only [hubF,Int.sub_zero] using q
    · intro x xx z
      refine ⟨p.send lg x,rfl,rfl,?_,rfl,?_⟩
      · change (p.length x.edge-1).toNat=x.edge.extra
        rw [p.loop_len xx]; simp [Edge.len]
      · exact (p.phase lg xx z).trans (by change orbit _ (z-0)=orbit _ z; rw [Int.sub_zero])


end Permute

section State
variable {X : State c} {v : Fin c} {D : Fin X.rank→Nat}
variable {h n E t s q : Nat}
theorem recut_permute_rich_state {m : Nat} (g : RichExtract.Mark X v D h n E t m)
    (clr : Cleared v X h)
    (a : Fin X.rank→Nat) (ordinary : ∀i,i.val<c→a i=0)
    (leD : ∀i,a i≤D i) (ha : ∀i,a i≤q) (qn : q≤n)
    (room : ∀i,a i+s≤t)
    (σ : Periodic.Perm (Fin X.rank)) (fixed : ∀i,i.val<c→σ.act i=i)
    (equalDur : ∀i,D (σ.undo i)=D i) :
    ∃ B, ∃ good : Good B, ∃ finite : IsolateShort.FiniteTable B,
      RichSeedProfile c (X.hub v) D (fun i=>D i+a (σ.undo i)) h (n-q) E s m B ∧
      Cleared v (State.retable X B good finite) h ∧
      (∀ k,X.table ⟨X.hub v,X.hub v,k⟩≤B ⟨X.hub v,X.hub v,k⟩) ∧
      ∃ f : Conj X.table B, ClockPreserving (X.hub v) f ∧ IntervalLocal (X.hub v) f ∧
        (∀ x : Letter X.table,x.edge.src=x.edge.dst→∀ z : Int,
          ∃ y : Letter B,y.edge.src=σ.act x.edge.src∧y.edge.dst=σ.act x.edge.dst∧
            y.edge.extra=x.edge.extra∧y.idx=x.idx∧
            f.act (orbit x z)=orbit y (z+a x.edge.src)) := by
  obtain ⟨C,cfin,cgood,seed,menu,f,fl,fk,fph,fixedC⟩:=
    recut_rich_seed g a ordinary leD ha qn room
  obtain ⟨B,fin,good,bseed,fixedB,k,kl,kk,kph⟩ :=
    seed.permute σ fixed v.isLt cgood cfin
  have bef : (D ∘ σ.undo) = D := funext equalDur
  have aft : ((fun i=>D i+a i) ∘ σ.undo) = fun i=>D i+a (σ.undo i) := by
    funext i; exact congrArg (·+a (σ.undo i)) (equalDur i)
  rw [bef,aft] at bseed
  refine ⟨B,good,fin,bseed,State.retable_cleared good fin clr ?_,?_,f.thenIso k,?_,?_,?_⟩
  · intro j hs ht oldS oldT
    exact (fixedB j oldS oldT).trans (fixedC j hs ht oldS oldT)
  · intro l
    rw [fixedB _ v.isLt v.isLt]
    exact menu l
  · exact ClockPreserving.thenIso (fun {_}=>fk _) (fun {_}=>kk _)
  · exact fl.clock_thenIso (fun {V}=>fk V) kl
  · intro x xx z
    obtain ⟨w,we,wi,Q⟩:=fph x xx z
    have ws : w.edge.src=w.edge.dst := by rw [we]; exact xx
    obtain ⟨y,ys,yt,yl,yi,H⟩:=kph w ws (z+a x.edge.src)
    refine ⟨y,by rwa [we] at ys,by rwa [we] at yt,by rwa [we] at yl,yi.trans wi,?_⟩
    change k.act (f.act (orbit x z))=_
    rw [Q,H]


end State

#print axioms RichSeedProfile.permute
#print axioms recut_permute_rich_state
#print axioms recut_rich_seed
#print axioms unshifted_rich_seed
end SFTDimension.MarkedBorder
