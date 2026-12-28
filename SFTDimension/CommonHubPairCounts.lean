import SFTDimension.FiniteNamedGraph
import SFTDimension.CommonHubMatching
import SFTDimension.CommonHubMenu
import SFTDimension.CommonCoreExtract

/-! Pairwise exact counts on actual finite weighted tables for the
common matched hub, with the second reflected at the original unit
clock. This is a preparatory result, not a conjugacy theorem. -/
namespace SFTDimension.CommonHubMatching
open Bipartite ReturnRenewal Rectangle IsolatedInventory
variable {G : ReturnRenewal.Graph} {n : Nat}

namespace Graph

def revVertex (i : Fin n) : Fin n :=
  ⟨(n-i.val)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def revWord (i : Fin n) : Fin n :=
  ⟨n-1-i.val,by have := i.isLt; omega⟩

theorem revVertex_twice (i : Fin n) : revVertex (revVertex i)=i := by
  apply Fin.ext
  change (n-(n-i.val)%n)%n=i.val
  by_cases z : i.val=0
  · rw [z,Nat.sub_zero,Nat.mod_self,Nat.sub_zero,Nat.mod_self]
  · have lt : n-i.val<n := by have := i.isLt; omega
    rw [Nat.mod_eq_of_lt lt,show n-(n-i.val)=i.val by have := i.isLt; omega,Nat.mod_eq_of_lt i.isLt]

theorem revWord_twice (i : Fin n) : revWord (revWord i)=i := by
  apply Fin.ext
  change n-1-(n-1-i.val)=i.val
  have := i.isLt; omega

theorem reversed_next (i : Fin n) : revVertex (Cyclic.index i 1)=revWord i := by
  apply Fin.ext
  change (n-(i.val+1)%n)%n=n-1-i.val
  by_cases last : i.val+1=n
  · rw [last,Nat.mod_self,Nat.sub_zero,Nat.mod_self]
    omega
  · have lt : i.val+1<n := by have := i.isLt; omega
    rw [Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt (by omega : n-(i.val+1)<n)]
    omega

theorem reversed_current (i : Fin n) : Cyclic.index (revWord i) 1=revVertex i := by
  apply Fin.ext
  change (n-1-i.val+1)%n=(n-i.val)%n
  congr 1; have := i.isLt; omega

def reverseCycle (p : Cyclic G n) : Cyclic (reverse G) n where
  vertex i := p.vertex (revVertex i)
  word i := p.word (revWord i)
  next i := by
    change G.step (p.vertex (revVertex (Cyclic.index i 1))) (p.word (revWord i))
      (p.vertex (revVertex i))
    rw [reversed_next,←reversed_current]
    exact p.next _

theorem reverseCycle_inj : Function.Injective (reverseCycle (G:=G) (n:=n)) := by
  intro p q eq
  apply Cyclic.ext
  · intro i
    have e := congrArg (fun p : Cyclic (reverse G) n=>p.vertex (revVertex i)) eq
    change p.vertex (revVertex (revVertex i))=q.vertex (revVertex (revVertex i)) at e
    rwa [revVertex_twice] at e
  · intro i
    have e := congrArg (fun p : Cyclic (reverse G) n=>p.word (revWord i)) eq
    change p.word (revWord (revWord i))=q.word (revWord (revWord i)) at e
    rwa [revWord_twice] at e

theorem reverseCycle_surj : Function.Surjective (reverseCycle (G:=G) (n:=n)) := by
  cases G
  intro p
  refine ⟨reverseCycle p,?_⟩
  apply Cyclic.ext
  · intro i
    change p.vertex (revVertex (revVertex i))=p.vertex i
    rw [revVertex_twice]
  · intro i
    change p.word (revWord (revWord i))=p.word i
    rw [revWord_twice]

theorem reverseCycle_card {b : Nat} (h : Card (Cyclic G n) b) :
    Card (Cyclic (reverse G) n) b :=
  Card.transport h reverseCycle reverseCycle_inj reverseCycle_surj

end Graph

open SuffixMatchReset CommonHubCount
variable {d e H : Nat} {A : Mat d d} {B : Mat e e} {R : Mat d e} {j : Fin e}

theorem reflected_cyclic_card (S : Spec (tr B) H) (pos : 0<n) :
    Card (Cyclic (Graph.reverse (resetGraph S)) n) (MissingPeriod.trace (B.pow n)) := by
  have h := Graph.reverseCycle_card (reset_cyclic_card S pos)
  have eq : MissingPeriod.trace ((tr B).pow n)=MissingPeriod.trace (B.pow n) := by
    rw [←tr_pow]
    unfold MissingPeriod.trace
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [mult_tr]
  rw [←eq]; exact h

theorem reflected_chart_exists (S : Spec (tr B) H) :
    ∃ r, Nonempty (UnitChart (Graph.reverse (resetGraph S)) r) := by
  obtain ⟨r,v⟩ := state_finite (tr B) H
  obtain ⟨b,l⟩ := arrow_finite (tr B)
  exact ⟨r,chart_exists v l⟩

/-- Both charts are provided by named finite enumeration. For any
positive period, common exact based returns and equal original trace
force equal avoiding counts at the unit clock. -/
theorem chart_avoid_common (S : Spec A H) (T : Spec (tr B) H)
    {r s : Nat} (C : UnitChart (resetGraph S) r)
    (D : UnitChart (Graph.reverse (resetGraph T)) s)
    (b : Nat → Nat) (ca : ∀ k, Card (Loop (resetGraph S) k) (b k))
    (cb : ∀ k, Card (Loop (Graph.reverse (resetGraph T)) k) (b k))
    (trace : MissingPeriod.trace (A.pow n)=MissingPeriod.trace (B.pow n))
    (pos : 0<n) :
    ∃ a, Card (AvoidFixed C.table C.hub n) a ∧ Card (AvoidFixed D.table D.hub n) a := by
  obtain ⟨f,fa⟩ := first_sizes b ca
  obtain ⟨g,gb⟩ := first_sizes b cb
  have eq := first_equal b f g ca cb fa gb
  have fb (k : Nat) : Card (First (Graph.reverse (resetGraph T)) k) (f k) := eq k ▸ gb k
  have full := reflected_cyclic_card T pos
  rw [←trace] at full
  obtain ⟨a,ma,mb⟩ := Cyclic.avoid_equal (reset_cyclic_card S pos) full b f ca fa cb fb
  exact ⟨a,C.avoid_card pos ma,D.avoid_card pos mb⟩

/-- Shared actual finite-table first-return menus with no initial
first-conjugacy assumption, for any common based-return data. -/
theorem chart_menu_common (S : Spec A H) (T : Spec (tr B) H)
    {r s : Nat} (C : UnitChart (resetGraph S) r)
    (D : UnitChart (Graph.reverse (resetGraph T)) s)
    (b : Nat → Nat) (ca : ∀ k, Card (Loop (resetGraph S) k) (b k))
    (cb : ∀ k, Card (Loop (Graph.reverse (resetGraph T)) k) (b k)) :
    ∃ f : Nat→Nat, ∀ k, 0<k →
      Card (HubPaddingSupply.ReturnPrefix.Based C.table C.hub k) (f k) ∧
      Card (HubPaddingSupply.ReturnPrefix.Based D.table D.hub k) (f k) := by
  obtain ⟨f,fa⟩ := first_sizes b ca
  obtain ⟨g,gb⟩ := first_sizes b cb
  have eq := first_equal b f g ca cb fa gb
  refine ⟨f,fun k pos=>⟨C.first_card pos (fa k),D.first_card pos ?_⟩⟩
  rw [eq k]
  exact gb k

end SFTDimension.CommonHubMatching
