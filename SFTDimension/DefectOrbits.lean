import SFTDimension.DefectGuard

/-! A bounded span of p-defects yields a computable finite list of orbit
representatives. The list can contain repetitions. No live graph hypothesis
or choice of cycle decomposition is required. -/

namespace SFTDimension.Defect
open OrbitCount
variable {d p w : Nat} {A : Mat d d}

/-- With a defect at the origin the point is isolated at radius w+p.
Any point in the cylinder has the same defect and periodic tails. -/
theorem pinned (a : Narrow A p w) (hp : 0 < p) {x y : Point A}
    (b : Bad p x 0)
    (e : ∀ i : Int, -((w+p:Nat):Int) ≤ i → i ≤ ((w+p:Nat):Int) → x.word i = y.word i) :
    x = y := by
  have c : Bad p y 0 := by
    unfold Bad
    rw [←e 0 (by omega) (by omega),←e (0+p) (by omega) (by omega)]
    exact b
  have periodic (z : Point A) (h : Bad p z 0) (i : Int) (u : i < -(w:Int) ∨ (w:Int) < i) :
      z.word i = z.word (i+p) := by
    apply Classical.byContradiction
    intro ne
    have := a z i 0 ne h
    have := a z 0 i h ne
    omega
  have extend (n : Nat) (i : Int) (l : -((w+p+n:Nat):Int) ≤ i) (r : i ≤ ((w+p+n:Nat):Int)) :
      x.word i = y.word i := by
    induction n generalizing i with
    | zero => exact e i l r
    | succ n ih =>
      by_cases neg : i < -((w+p:Nat):Int)
      · rw [periodic x b i (by omega),periodic y c i (by omega)]
        exact ih _ (by omega) (by omega)
      by_cases pos : ((w+p:Nat):Int) < i
      · have u : i-p < -(w:Int) ∨ (w:Int) < i-p := by omega
        have q := (periodic x b (i-p) u).symm.trans
          ((ih (i-p) (by omega) (by omega)).trans (periodic y c (i-p) u))
        rwa [Int.sub_add_cancel] at q
      exact e _ (by omega) (by omega)
  apply Point.ext
  funext i
  exact extend i.natAbs i (by omega) (by omega)

/-- A finite cover by full orbits when the defect span is bounded. -/
def orbitList (A : Mat d d) (p w : Nat) : List (Point A) :=
  fixed A p ++ PointSamples.samples A (w+p)

theorem orbitList_covers (a : Narrow A p w) (hp : 0 < p) (x : Point A) :
    ∃ y ∈ orbitList A p w, Same x y := by
  by_cases h : ∃ i, Bad p x i
  · obtain ⟨i,b⟩ := h
    obtain ⟨y,m,e⟩ := PointSamples.covers (w+p) x i
    refine ⟨y,List.mem_append.mpr (.inr m),i,pinned a hp ?_ (fun k l r => (e k l r).symm)⟩
    simpa [Bad,Point.shift] using b
  have per : x.shift p = x := by
    apply Point.ext
    funext i
    change x.word (↑p+i) = x.word i
    rw [Int.add_comm]
    exact Eq.symm (Classical.byContradiction fun ne => h ⟨i,ne⟩)
  exact ⟨x,List.mem_append.mpr (.inl (mem_fixed.mpr ⟨hp,per⟩)),Same.refl _⟩

theorem finite_of_narrow (a : Narrow A p w) (hp : 0 < p) :
    WanderExtra.FiniteOrbits A :=
  ⟨orbitList A p w,orbitList_covers a hp⟩

#print axioms finite_of_narrow
end SFTDimension.Defect
