import SFTDimension.RetimedSeedPermutation
import SFTDimension.RetimedSeedPolicy

/-! Composition and transport of the seed chart. All estimates use the
same first-return mass bound, because the clock is preserved.
The ordinary block is unchanged by precutting and principal permutation. -/
namespace SFTDimension.MarkedBorder
open Rectangle CoreSchedule Retiming
variable {d c : Nat}

def State.retable (X : State c) (A : Counts X.rank) (good : Good A)
    (finite : IsolateShort.FiniteTable A) : State c :=
  ⟨X.rank,X.core,A,good,finite⟩

theorem State.retable_cleared {X : State c} {v : Fin c} {h : Nat} {A : Counts X.rank}
    (good : Good A) (fin : IsolateShort.FiniteTable A) (clr : Cleared v X h)
    (fixed : ∀j : Edge X.rank,j.src≠X.hub v→j.dst≠X.hub v→j.src.val<c→j.dst.val<c→A j=X.table j) :
    Cleared v (State.retable X A good fin) h := by
  intro j hj lt
  change A (RankTiling.incEdge X.core j) = 0
  have ne {i : Fin c} (q : i≠v) : Rectangle.inc X.core i≠X.hub v :=
    fun e=>q (Fin.ext (congrArg (fun z : Fin X.rank=>z.val) e))
  rw [fixed _ (ne hj.1) (ne hj.2) j.src.isLt j.dst.isLt]
  exact clr j hj lt

variable {X : State c} {v : Fin c} {D : Fin X.rank→Nat}
variable {h n E t s q : Nat}

/-- A single named code from the raw chart preserves return intervals,
permutes principal vertices, and corrects their phases. Its final
ordinary core is still cleared to the original extent. -/
theorem recut_permute_state (g : CoreExtract.Mark X v D h n E t)
    (clr : Cleared v X h)
    (a : Fin X.rank→Nat) (ordinary : ∀i,i.val<c→a i=0)
    (leD : ∀i,a i≤D i) (ha : ∀i,a i≤q) (qn : q≤n)
    (room : ∀i,a i+s≤t)
    (σ : Periodic.Perm (Fin X.rank)) (fixed : ∀i,i.val<c→σ.act i=i)
    (equalDur : ∀i,D (σ.undo i)=D i) :
    ∃ B, ∃ good : Good B, ∃ finite : IsolateShort.FiniteTable B,
      SeedProfile c (X.hub v) D (fun i=>D i+a (σ.undo i)) h (n-q) E s B ∧
      Cleared v (State.retable X B good finite) h ∧
      ∃ f : Conj X.table B, ClockPreserving (X.hub v) f ∧ IntervalLocal (X.hub v) f ∧
        (∀ x : Letter X.table,x.edge.src=x.edge.dst→∀ z : Int,
          ∃ y : Letter B,y.edge.src=σ.act x.edge.src∧y.edge.dst=σ.act x.edge.dst∧
            y.edge.extra=x.edge.extra∧y.idx=x.idx∧
            f.act (orbit x z)=orbit y (z+a x.edge.src)) := by
  obtain ⟨C,cfin,cgood,seed,f,fl,fk,fph,fixedC⟩:=
    recut_seed g a ordinary leD ha qn room
  obtain ⟨B,fin,good,bseed,fixedB,k,kl,kk,kph⟩ :=
    seed.permute σ fixed v.isLt cgood cfin
  have bef : (D ∘ σ.undo) = D := funext equalDur
  have aft : ((fun i=>D i+a i) ∘ σ.undo) = fun i=>D i+a (σ.undo i) := by
    funext i; exact congrArg (·+a (σ.undo i)) (equalDur i)
  rw [bef,aft] at bseed
  refine ⟨B,good,fin,bseed,State.retable_cleared good fin clr ?_,f.thenIso k,?_,?_,?_⟩
  · intro j hs ht oldS oldT
    exact (fixedB j oldS oldT).trans (fixedC j hs ht oldS oldT)
  · exact ClockPreserving.thenIso (fun {_}=>fk _) (fun {_}=>kk _)
  · exact fl.clock_thenIso (fun {V}=>fk V) kl
  · intro x xx z
    obtain ⟨w,we,wi,Q⟩:=fph x xx z
    have ws : w.edge.src=w.edge.dst := by rw [we]; exact xx
    obtain ⟨y,ys,yt,yl,yi,H⟩:=kph w ws (z+a x.edge.src)
    refine ⟨y,by rwa [we] at ys,by rwa [we] at yt,by rwa [we] at yl,yi.trans wi,?_⟩
    change k.act (f.act (orbit x z))=_
    rw [Q,H]

open ReturnPathMass Lean.Grind Semiring Std
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

/-- Every input first-return mass bound survives an actual chart map, even
if the mark phases change and even if many short hub excursions exist. -/
theorem recut_mass {B : Counts X.rank} {f : Conj X.table B}
    (good : Good B) (finite : IsolateShort.FiniteTable B) (keep : ClockPreserving (X.hub v) f)
    {r M : K} (mass : FullFirstMassBound X.table (X.hub v) r M) :
    FullFirstMassBound B (X.hub v) r M :=
  mass.rank_transport X.good X.finite good finite (RankTiling.Iso.ofSame f)
    (fun _ q i=>keep q i)

#print axioms recut_permute_state
#print axioms recut_mass
end SFTDimension.MarkedBorder
