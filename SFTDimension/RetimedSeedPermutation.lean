import SFTDimension.RetimedSeedProfile

/-! Relabel a principal mark by a vertex permutation after its phase
has been corrected. The seed weight travels with that vertex. -/
namespace SFTDimension.MarkedBorder
open Rectangle CoreSchedule Retiming Periodic
variable {d c : Nat} {A : Counts d} {o : Fin d}
variable {D W : Fin d→Nat} {h n E t : Nat}

def permCut (σ : Perm (Fin d)) : Cut d :=
  ⟨σ,fun _=>0,0,fun _=>by simp⟩

theorem perm_table (σ : Perm (Fin d)) (i j : Fin d) (k : Nat) :
    (permCut σ).table A ⟨i,j,k⟩ = A ⟨σ.undo i,σ.undo j,k⟩ := by
  unfold Cut.table Cut.backLength Cut.pre permCut
  simp [Edge.len,Cut.backLength,show (0:Int) < (k:Int)+1 by omega]

theorem perm_legal (σ : Perm (Fin d)) : (permCut σ).Legal A := by
  intro j _
  simp [permCut,Cut.length,Edge.pos]

theorem perm_finite (σ : Perm (Fin d)) (finite : IsolateShort.FiniteTable A) :
    IsolateShort.FiniteTable ((permCut σ).table A) := by
  obtain ⟨b,hb⟩:=finite
  refine ⟨b,?_⟩
  rintro ⟨i,j,k⟩ lt; rw [perm_table]
  exact hb _ lt

theorem perm_fixes_ordinary (σ : Perm (Fin d)) (fixed : ∀j,j.val<c→σ.act j=j)
    {j : Fin d} (ordinary : j.val<c) : σ.undo j=j := by
  exact (congrArg σ.undo (fixed j ordinary).symm).trans (σ.left j)

theorem perm_ordinary (σ : Perm (Fin d)) (fixed : ∀j,j.val<c→σ.act j=j)
    (j : Fin d) : (σ.undo j).val<c ↔ j.val<c := by
  constructor
  · intro h
    have e := (σ.right j).symm.trans (fixed _ h)
    rwa [e]
  · intro h; rwa [perm_fixes_ordinary σ fixed h]

theorem SeedProfile.permute (seed : SeedProfile c o D W h n E t A)
    (σ : Perm (Fin d)) (fixOrdinary : ∀j,j.val<c→σ.act j=j)
    (hub : o.val<c) (good : Good A) (finite : IsolateShort.FiniteTable A) :
    ∃ B, IsolateShort.FiniteTable B ∧ Good B ∧
      SeedProfile c o (D ∘ σ.undo) (W ∘ σ.undo) h n E t B ∧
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

#print axioms SeedProfile.permute
end SFTDimension.MarkedBorder
