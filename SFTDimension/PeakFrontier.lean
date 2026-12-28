import SFTDimension.PeakBounded

/-! The complete width and length tradeoff. The first test is the
unrestricted decision. Every subsequent minimization has a witness. -/
namespace SFTDimension.Peak
open ExactPair (minimum minimum_spec)
variable {x y : Node} {w k : Nat}

theorem Fits.longer (p : Fits x y w k) {j : Nat} (h : k ≤ j) :
    Fits x y w j := by
  induction j with
  | zero =>
    have : k = 0 := by omega
    exact this ▸ p
  | succ j ih =>
    by_cases q : k = j+1
    · exact q ▸ p
    have r : Fits y y w 1 :=
      ⟨p.2.1,p.2.1,.cons ⟨p.2.1,p.2.1,⟨_,_,y.M,Mat.id _⟩,rfl,rfl⟩ (.nil _)⟩
    exact (ih (by omega)).append r

def Minimal (x y : Node) (w k : Nat) :=
  Fits x y w k ∧ ∀ u j, u ≤ w → j ≤ k → Fits x y u j → w ≤ u ∧ k ≤ j

def argmin (f : Nat → Bool) (d : Bool) (ok : d = true ↔ ∃ n, f n = true) : Nat :=
  if h : d = true then minimum f (ok.mp h) else 0

theorem argmin_spec {f : Nat → Bool} {d : Bool} (ok : d = true ↔ ∃ n, f n = true)
    (h : f k = true) : f (argmin f d ok) = true ∧ argmin f d ok ≤ k := by
  rw [argmin,dif_pos (ok.mpr ⟨_,h⟩)]
  have m := minimum_spec f ⟨_,h⟩
  exact ⟨m.1,m.2 _ h⟩

theorem length_iff (a : Cyclic x.M) :
    ArithMixLength.test k x.M y.M = true ↔ ∃ w, Fits x y w k := by
  rw [ArithMixLength.test_iff (.inl (cyclic_live a))]
  exact ⟨fun h => steps_fit h,fun ⟨_,p⟩ => p.steps⟩

theorem all_iff (a : Cyclic x.M) :
    Shear.Full.compare x.M y.M = true ↔ ∃ k, ArithMixLength.test k x.M y.M = true :=
  Shear.Full.conjugate.trans (ArithMixLength.conjugate_iff (.inl (cyclic_live a)))

variable (a : Cyclic x.M) (b : Cyclic y.M)
def leastLength (x y : Node) (a : Cyclic x.M) :=
  argmin (fun n => ArithMixLength.test n x.M y.M) (Shear.Full.compare x.M y.M) (all_iff a)

def thin (a : Cyclic x.M) (b : Cyclic y.M) (k : Nat) :=
  argmin (fun w => exactTest x y w k) (ArithMixLength.test k x.M y.M)
    (by simp only [length_iff a,exact_iff a b])

def short (a : Cyclic x.M) (b : Cyclic y.M) (w : Nat) :=
  argmin (exactTest x y w) (widthTest x y w)
    (by simp only [width_iff_exists a b,exact_iff a b])

theorem thin_spec (p : Fits x y w k) :
    Fits x y (thin a b k) k ∧ thin a b k ≤ w := by
  unfold thin
  have z := argmin_spec (f:=fun u => exactTest x y u k)
    (d:=ArithMixLength.test k x.M y.M) (by simp only [length_iff a,exact_iff a b])
    ((exact_iff a b).mpr p)
  exact ⟨(exact_iff a b).mp z.1,z.2⟩

theorem short_spec (p : Fits x y w k) :
    Fits x y w (short a b w) ∧ short a b w ≤ k := by
  unfold short
  have z := argmin_spec (f:=exactTest x y w) (d:=widthTest x y w)
    (by simp only [width_iff_exists a b,exact_iff a b]) ((exact_iff a b).mpr p)
  exact ⟨(exact_iff a b).mp z.1,z.2⟩

def stop (a : Cyclic x.M) (b : Cyclic y.M) := thin a b (leastLength x y a)

theorem stop_spec (p : Fits x y w k) :
    Fits x y (stop a b) (leastLength x y a) ∧ leastLength x y a ≤ k := by
  have z := argmin_spec (f:=fun n => ArithMixLength.test n x.M y.M) (all_iff a)
    ((length_iff a).mpr ⟨_,p⟩)
  obtain ⟨_,r⟩ := (length_iff a).mp z.1
  exact ⟨(thin_spec a b r).1,z.2⟩

theorem minimal_iff : Minimal x y w k ↔
    Fits x y w k ∧ short a b w = k ∧ thin a b k = w := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨s,t⟩ := short_spec a b p
    obtain ⟨u,v⟩ := thin_spec a b p
    exact ⟨p,Nat.le_antisymm t (h _ _ (Nat.le_refl _) t s).2,
      Nat.le_antisymm v (h _ _ v (Nat.le_refl _) u).1⟩
  · rintro ⟨p,s,t⟩
    refine ⟨p,?_⟩
    intro u j hu hj q
    exact ⟨t ▸ (thin_spec a b (q.longer hj)).2,s ▸ (short_spec a b (q.up hu)).2⟩

include a b in
theorem below (p : Fits x y w k) : ∃ u j, u ≤ w ∧ j ≤ k ∧ Minimal x y u j := by
  obtain ⟨q,h⟩ := short_spec a b p
  obtain ⟨r,l⟩ := thin_spec a b q
  refine ⟨_,_,l,h,(minimal_iff a b).mpr ⟨r,?_,rfl⟩⟩
  obtain ⟨z,t⟩ := short_spec a b r
  exact Nat.le_antisymm t (short_spec a b (z.up l)).2

def frontier (a : Cyclic x.M) (b : Cyclic y.M) : List (Nat × Nat) :=
  if Shear.Full.compare x.M y.M then
    (((List.range (stop a b+1)).filter fun w =>
      widthTest x y w && decide (thin a b (short a b w) = w))).map fun w => (w,short a b w)
  else []

theorem frontier_iff : (w,k) ∈ frontier a b ↔ Minimal x y w k := by
  unfold frontier
  split
  next h =>
    simp only [List.mem_map,List.mem_filter,List.mem_range,Bool.and_eq_true,decide_eq_true_iff,
      Prod.mk.injEq,width_iff_exists a b]
    constructor
    · rintro ⟨i,⟨_,⟨j,p⟩,u⟩,rfl,rfl⟩
      exact (minimal_iff a b).mpr ⟨(short_spec a b p).1,rfl,u⟩
    · intro m
      obtain ⟨p,s,t⟩ := (minimal_iff a b).mp m
      obtain ⟨q,l⟩ := stop_spec a b p
      have le : w ≤ stop a b := by
        by_cases r : stop a b ≤ w
        · exact (m.2 _ _ r l q).1
        · omega
      exact ⟨w,⟨by omega,⟨_,p⟩,by rw [s,t]⟩,rfl,s⟩
  next h =>
    simp only [List.not_mem_nil,false_iff]
    exact fun m => h (Shear.Full.compare_iff.mpr m.1.steps.strong)

theorem frontier_spec (a : Cyclic x.M) (b : Cyclic y.M) (w k : Nat) :
    Fits x y w k ↔ ∃ u j, (u,j) ∈ frontier a b ∧ u ≤ w ∧ j ≤ k := by
  constructor
  · intro p
    obtain ⟨u,j,r,t,m⟩ := below a b p
    exact ⟨u,j,(frontier_iff a b).mpr m,r,t⟩
  · rintro ⟨u,j,m,r,t⟩
    exact (((frontier_iff a b).mp m).1.up r).longer t

#print axioms frontier_spec
#print axioms frontier_iff
end SFTDimension.Peak
