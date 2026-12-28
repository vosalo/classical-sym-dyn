import SFTDimension.CoreExtract
import SFTDimension.IsolatedInventoryCount

/-! Independent short-cycle extraction from equal hub-avoiding counts.
Only the within-system extraction codes are required. -/
namespace SFTDimension.CoreExtract
open Rectangle Retiming CoreSchedule ReturnRenewal IsolatedInventory

variable {c h n m E t F s : Nat} {o : Fin c} {X Z Y W : State c}
  {D : Fin Y.rank → Nat} {J : Fin W.rank → Nat}

def AvoidCounts (X Z : State c) (o : Fin c) (h : Nat) : Prop :=
  ∀ k, 0<k → k≤h → ∃ a,
    Card (AvoidFixed X.table (X.hub o) k) a ∧ Card (AvoidFixed Z.table (Z.hub o) k) a

theorem AvoidCounts.transfer (a : AvoidCounts X Z o h)
    (r : Reach o X Y) (u : Reach o Z W) : AvoidCounts Y W o h := by
  obtain ⟨f,hf⟩ := r
  obtain ⟨g,hg⟩ := u
  intro k hk hh
  obtain ⟨a,ca,cb⟩ := a k hk hh
  exact ⟨a,avoid_transport f hf ca,avoid_transport g hg cb⟩

theorem Mark.core_iff (g : Mark Y o D h n E t) (v : Fin Y.rank) :
    0<D v ↔ c≤v.val := by
  constructor
  · intro p
    by_cases q : v.val<c
    · rw [g.ordinary _ q] at p
      omega
    · omega
  · intro q; exact (g.marked _ q).1

theorem count_zero_of_bound {d : Nat} (D : Fin d → Nat) (k h : Nat)
    (bound : ∀ v, D v≤h) (bad : k=0 ∨ h<k) : Basis.count D k=0 := by
  apply Decidable.byContradiction
  intro hn
  let i : Fin (Basis.count D k) := ⟨0,by omega⟩
  have pos := Basis.positive i
  have d := Basis.duration i
  have le := bound (Basis.label D k i)
  omega

theorem compare_prepared (a : AvoidCounts X Z o h) (r : Reach o X Y) (u : Reach o Z W)
    (hn : h≤n) (hm : h≤m) (y : Cleared o Y h) (w : Cleared o W h)
    (g : Mark Y o D h n E t) (j : Mark W o J h m F s) :
    Y.rank=W.rank ∧ ∀ k, Basis.count D k=Basis.count J k := by
  have ca := a.transfer r u
  have G := normal g hn y
  have H := normal j hm w
  refine ⟨rank_from_counts G H c Y.core W.core g.core_iff j.core_iff ca,?_⟩
  intro k
  by_cases hk : 0<k ∧ k≤h
  · exact count_determined G hk.1 hk.2 H (fun x hx hh=>ca x hx (by omega))
  · have bad : k=0 ∨ h<k := by omega
    rw [count_zero_of_bound D k h G.bound bad,count_zero_of_bound J k h H.bound bad]

/-- Equality of avoiding counts at the fixed initial cutoff suffices
for independently extracted tables to have identical rank and
isolation-duration inventory, for arbitrary later precision. -/
theorem prepare_pair (a : AvoidCounts X Z o h) (hn : h≤n) (hm : h≤m)
    (g : Invariant X o h n E t) (j : Invariant Z o h m F s) :
    ∃ (Y W : State c) (D : Fin Y.rank→Nat) (J : Fin W.rank→Nat),
      Reach o X Y ∧ Reach o Z W ∧ Cleared o Y h ∧ Cleared o W h ∧
      Mark Y o D h n E t ∧ Mark W o J h m F s ∧
      Y.rank=W.rank ∧ ∀ k, Basis.count D k=Basis.count J k := by
  obtain ⟨Y,r,y,D,g,_⟩ := prepare hn g
  obtain ⟨W,u,w,J,j,_⟩ := prepare hm j
  obtain ⟨rank,inv⟩ := compare_prepared a r u hn hm y w g j
  exact ⟨Y,W,D,J,r,u,y,w,g,j,rank,inv⟩

end SFTDimension.CoreExtract
