import SFTDimension.ClockConsequences

/-! Direct time-one consequences for two vertices and arbitrary ranks. -/
namespace SFTDimension
open Bipartite PeriodBound PlaqueAction
namespace ExactRange
variable {d e : Nat} {X : Mat d d} {Y : Mat e e}

/-- A loop and a genuine two-cycle through the same vertex supply
all the required periods, regardless of the rest of the graph. -/
theorem supply_of_crossing {i j : Fin d} (ne : i ≠ j) (a : 0 < mult X i i)
    (b : 0 < mult X i j) (c : 0 < mult X j i) : TwoVertex.FullSupply X := by
  intro n hn
  let loop : Arrow X := ⟨i,i,⟨0,a⟩⟩
  let out : Arrow X := ⟨i,j,⟨0,b⟩⟩
  let back : Arrow X := ⟨j,i,⟨0,c⟩⟩
  let w : Walk X i i n := {
    edge := fun t => if t=0 then out else if t=1 then back else loop
    start := rfl
    stop := by simp [show n ≠ 0 by omega,show n ≠ 1 by omega,loop]
    next := by
      intro t _
      cases t with
      | zero => rfl
      | succ t =>
        cases t with
        | zero => rfl
        | succ t => rfl }
  refine ⟨w.repeatPoint (by omega),by omega,w.shift_repeat _,?_⟩
  intro k hk lt sh
  have eq := congrArg Arrow.dst (w.translated (by omega) sh 0 k (by omega) lt (by omega))
  by_cases one : k=1
  · subst k
    exact ne eq
  · simp [w,show k ≠ 0 by omega,one,loop,out,ne] at eq

theorem se_iff_strong (x : Primitive X) (y : Primitive Y) (f : TwoVertex.FullSupply X) :
    (∃ (n : Nat) (P : Mat d e) (Q : Mat e d), SE X Y P Q n) ↔ Strong X Y := by
  rw [← AllSFT.conjugate_iff,PerronSpectralClosure.all_periods_iff_iso x y f]
  constructor
  · rintro ⟨n,P,Q,h⟩
    have q : SE X Y P Q (0+n) := by simpa using h
    exact ⟨SE.iso (k:=0) (l:=n) q⟩
  · rintro ⟨U⟩
    obtain ⟨k,l,P,Q,_,_,h⟩ := U.shift_equivalence
    exact ⟨k+l,P,Q,h⟩

theorem simultaneous (x : Primitive X) (y : Primitive Y) (f : TwoVertex.FullSupply X)
    {n : Nat} {P : Mat d e} {Q : Mat e d} (h : SE X Y P Q n) :
    ∃ N, ∀ i j, N ≤ i → N ≤ j →
      PairedProduct X Y (P.thenM (Y.pow i)) (Q.thenM (X.pow j)) (n+i+j) := by
  have q : SE X Y P Q (n+0) := h
  exact (PairedProduct.eventual (k:=n) (l:=0) q).mp
    ((marked x y _).mpr (TwoVertex.feasible f (OrbitCount.covers X) _))

end ExactRange
namespace Baker

theorem prescribed_time_one (k : Nat) (hk : 2 ≤ k) :
    ∃ F : BlockIso (A k) (B k), Represents (canonical F) (T k) 0 := by
  obtain ⟨U,h⟩ := ordered k hk
  obtain ⟨F,eq⟩ := ExactRange.every_map (primitive_A k hk) (primitive_B k hk) (periods k hk) U
  exact ⟨F,eq.symm ▸ h⟩

theorem conjugate (k : Nat) (hk : 2 ≤ k) : Topology.Conjugate (A k) (B k) := by
  obtain ⟨F,_⟩ := prescribed_time_one k hk
  exact Topology.block_iff.mp ⟨F⟩

theorem strong (k : Nat) (hk : 2 ≤ k) : Strong (A k) (B k) :=
  AllSFT.conjugate_iff.mp (conjugate k hk)

theorem eleven : Topology.Conjugate (A 11) (B 11) ∧ Strong (A 11) (B 11) :=
  ⟨conjugate 11 (by omega),strong 11 (by omega)⟩

theorem both_products (k : Nat) (hk : 2 ≤ k) :
    ∃ S, SE (A k) (B k) (T k) S (lag k) ∧
    ∃ N, ∀ i j, N ≤ i → N ≤ j →
      PairedProduct (A k) (B k) ((T k).thenM ((B k).pow i)) (S.thenM ((A k).pow j))
        (lag k+i+j) := by
  obtain ⟨S,h⟩ := shift_equivalence k hk
  exact ⟨S,h,ExactRange.simultaneous (primitive_A k hk) (primitive_B k hk) (periods k hk) h⟩

#print axioms prescribed_time_one
#print axioms eleven
#print axioms both_products
end Baker
end SFTDimension
