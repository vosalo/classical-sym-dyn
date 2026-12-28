import SFTDimension.CommonHubPairCounts

/-! Trim impossible reset states without changing any cyclic or
based-loop counts. Every retained state is on a positive cyclic
word. Primitivity of the deletion is a separate assertion. -/
namespace SFTDimension.ReturnRenewal
variable {G : Graph} {n : Nat}

def CyclicLive (G : Graph) (v : G.Vertex) : Prop :=
  ∃ (n : Nat) (p : Cyclic G n) (i : Fin n), p.vertex i=v

def liveGraph (h : CyclicLive G G.hub) : Graph :=
  ⟨{v : G.Vertex // CyclicLive G v},G.Label,fun v a w=>G.step v.val a w.val,⟨G.hub,h⟩⟩

namespace liveGraph
variable (h : CyclicLive G G.hub)

def trim (p : Cyclic G n) : Cyclic (liveGraph h) n :=
  ⟨fun i=>⟨p.vertex i,⟨n,p,i,rfl⟩⟩,p.word,p.next⟩

def forget (p : Cyclic (liveGraph h) n) : Cyclic G n :=
  ⟨fun i=>(p.vertex i).val,p.word,p.next⟩

theorem trim_forget (p : Cyclic (liveGraph h) n) : trim h (forget h p)=p := by
  apply Cyclic.ext
  · intro i; apply Subtype.ext; rfl
  · intro i; rfl

theorem forget_trim (p : Cyclic G n) : forget h (trim h p)=p := by
  cases p; rfl

theorem trim_inj : Function.Injective (trim h (n:=n)) :=
  fun _ _ he => (forget_trim h _).symm.trans ((congrArg (forget h) he).trans (forget_trim h _))

theorem trim_surj : Function.Surjective (trim h (n:=n)) :=
  fun p=>⟨forget h p,trim_forget h p⟩

theorem cyclic_card {a : Nat} (c : Card (Cyclic G n) a) : Card (Cyclic (liveGraph h) n) a :=
  Card.transport c (trim h) (trim_inj h) (trim_surj h)

include h in
theorem loop_live (p : Loop G n) (i : Fin (n+1)) : CyclicLive G (p.vertex i) := by
  by_cases lt : i.val<n
  · exact ⟨n,Cyclic.ofLoop p,⟨i.val,lt⟩,rfl⟩
  · have eq : i=⟨n,by omega⟩ := Fin.ext (by change i.val=n; have := i.isLt; omega)
    rw [eq,p.stop]; exact h

def trimLoop (p : Loop G n) : Loop (liveGraph h) n :=
  ⟨fun i=>⟨p.vertex i,loop_live h p i⟩,p.word,Subtype.ext p.start,Subtype.ext p.stop,p.next⟩

def forgetLoop (p : Loop (liveGraph h) n) : Loop G n :=
  ⟨fun i=>(p.vertex i).val,p.word,congrArg Subtype.val p.start,congrArg Subtype.val p.stop,p.next⟩

theorem trimLoop_forget (p : Loop (liveGraph h) n) : trimLoop h (forgetLoop h p)=p := by
  apply Loop.ext
  · intro i; apply Subtype.ext; rfl
  · intro i; rfl

theorem forgetLoop_trim (p : Loop G n) : forgetLoop h (trimLoop h p)=p := by
  cases p; rfl

theorem trimLoop_inj : Function.Injective (trimLoop h (n:=n)) :=
  fun _ _ he => (forgetLoop_trim h _).symm.trans ((congrArg (forgetLoop h) he).trans (forgetLoop_trim h _))

theorem trimLoop_surj : Function.Surjective (trimLoop h (n:=n)) :=
  fun p=>⟨forgetLoop h p,trimLoop_forget h p⟩

theorem loop_card {a : Nat} (c : Card (Loop G n) a) : Card (Loop (liveGraph h) n) a :=
  Card.transport c (trimLoop h) (trimLoop_inj h) (trimLoop_surj h)

def trimFirst (p : First G n) : First (liveGraph h) n :=
  ⟨trimLoop h p.val,p.property.1,fun j lo hi eq=>p.property.2 j lo hi (congrArg Subtype.val eq)⟩

def forgetFirst (p : First (liveGraph h) n) : First G n :=
  ⟨forgetLoop h p.val,p.property.1,fun j lo hi eq=>p.property.2 j lo hi (Subtype.ext eq)⟩

theorem trimFirst_inj : Function.Injective (trimFirst h (n:=n)) :=
  fun _ _ he=>Subtype.ext (trimLoop_inj h (congrArg Subtype.val he))

theorem trimFirst_surj : Function.Surjective (trimFirst h (n:=n)) :=
  fun p=>⟨forgetFirst h p,Subtype.ext (trimLoop_forget h p.val)⟩

theorem first_card {a : Nat} (c : Card (First G n) a) : Card (First (liveGraph h) n) a :=
  Card.transport c (trimFirst h) (trimFirst_inj h) (trimFirst_surj h)

def trimAvoid (p : Cyclic.Avoid G n) : Cyclic.Avoid (liveGraph h) n :=
  ⟨trim h p.val,fun i e=>p.property i (congrArg Subtype.val e)⟩

def forgetAvoid (p : Cyclic.Avoid (liveGraph h) n) : Cyclic.Avoid G n :=
  ⟨forget h p.val,fun i e=>p.property i (Subtype.ext e)⟩

theorem trimAvoid_inj : Function.Injective (trimAvoid h (n:=n)) :=
  fun _ _ he=>Subtype.ext (trim_inj h (congrArg Subtype.val he))

theorem trimAvoid_surj : Function.Surjective (trimAvoid h (n:=n)) :=
  fun p=>⟨forgetAvoid h p,Subtype.ext (trim_forget h p.val)⟩

theorem avoid_card {a : Nat} (c : Card (Cyclic.Avoid G n) a) : Card (Cyclic.Avoid (liveGraph h) n) a :=
  Card.transport c (trimAvoid h) (trimAvoid_inj h) (trimAvoid_surj h)

theorem chart_exists {a b : Nat} (v : Card G.Vertex a) (l : Card G.Label b) :
    ∃ r, Nonempty (UnitChart (liveGraph h) r) := by
  obtain ⟨r,c⟩ := Card.subtype_exists v (CyclicLive G)
  exact ⟨r,ReturnRenewal.chart_exists c l⟩

end liveGraph
theorem live_of_positive_based {n b : Nat} (pos : 0<n) (nonzero : 0<b)
    (card : Card (Loop G n) b) : CyclicLive G G.hub := by
  obtain ⟨f,_,_⟩ := card
  let p:=f ⟨0,nonzero⟩
  exact ⟨n,Cyclic.ofLoop p,⟨0,pos⟩,p.start⟩

end SFTDimension.ReturnRenewal

namespace SFTDimension.CommonHubMatching
open Bipartite ReturnRenewal Rectangle IsolatedInventory SuffixMatchReset CommonHubCount
variable {d e H : Nat} {A : Mat d d} {B : Mat e e} {R : Mat d e} {j : Fin e}

/-- Common counts for the actual, occurrence-restricted, unit-time
weighted charts. The live hub follows from a positive common
based count; no assumption of primitive unused-state deletion. -/
theorem live_chart_pair (S : Spec A H) (T : Spec (tr B) H)
    (traces : ∀ n, 0<n → MissingPeriod.trace (A.pow n)=MissingPeriod.trace (B.pow n))
    (b : Nat → Nat) (ba : ∀ k, Card (Loop (resetGraph S) k) (b k))
    (bb : ∀ k, Card (Loop (Graph.reverse (resetGraph T)) k) (b k))
    (live : ∃ n, 0<n ∧ 0<b n) :
    ∃ (ha : CyclicLive (resetGraph S) (resetGraph S).hub)
      (hb : CyclicLive (Graph.reverse (resetGraph T)) (Graph.reverse (resetGraph T)).hub)
      (r s : Nat) (C : UnitChart (liveGraph ha) r) (D : UnitChart (liveGraph hb) s)
      (f : Nat→Nat),
      (∀ k, 0<k →
        Card (HubPaddingSupply.ReturnPrefix.Based C.table C.hub k) (f k) ∧
        Card (HubPaddingSupply.ReturnPrefix.Based D.table D.hub k) (f k)) ∧
      (∀ k, 0<k → ∃ a, Card (AvoidFixed C.table C.hub k) a ∧
        Card (AvoidFixed D.table D.hub k) a) := by
  obtain ⟨k,hk,hb⟩ := live
  have ha := live_of_positive_based hk hb (ba k)
  have hc := live_of_positive_based hk hb (bb k)
  obtain ⟨vA,cardVA⟩ := state_finite A H
  obtain ⟨lA,cardLA⟩ := arrow_finite A
  obtain ⟨vB,cardVB⟩ := state_finite (tr B) H
  obtain ⟨lB,cardLB⟩ := arrow_finite (tr B)
  obtain ⟨r,⟨C⟩⟩ := liveGraph.chart_exists ha cardVA cardLA
  obtain ⟨s,⟨D⟩⟩ := liveGraph.chart_exists hc cardVB cardLB
  obtain ⟨f,fa⟩ := first_sizes b ba
  obtain ⟨g,gb⟩ := first_sizes b bb
  have eq := first_equal b f g ba bb fa gb
  have fb (k : Nat) : Card (First (Graph.reverse (resetGraph T)) k) (f k) := eq k ▸ gb k
  refine ⟨ha,hc,r,s,C,D,f,?_,?_⟩
  · intro k pos
    exact ⟨C.first_card pos (liveGraph.first_card ha (fa k)),D.first_card pos (liveGraph.first_card hc (fb k))⟩
  · intro k pos
    have full := reset_cyclic_card S pos
    have full' := reflected_cyclic_card T pos
    rw [←traces k pos] at full'
    obtain ⟨a,ma,mb⟩ := Cyclic.avoid_equal full full' b f ba fa bb fb
    exact ⟨a,C.avoid_card pos (liveGraph.avoid_card ha ma),D.avoid_card pos (liveGraph.avoid_card hc mb)⟩

theorem terminal_live (F : TerminalFamily A R j H) (p : 0<mult R F.pivot.dst j) :
    ∃ n, 0<n ∧ 0<Terminal.baseCount F n := by
  refine ⟨H+1,by omega,?_⟩
  unfold Terminal.baseCount
  rw [if_neg (by omega),if_neg (by omega),Nat.sub_self]
  change 0<mult R F.pivot.dst j
  exact p

end SFTDimension.CommonHubMatching
