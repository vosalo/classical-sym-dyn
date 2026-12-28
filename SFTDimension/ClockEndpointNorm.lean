import SFTDimension.ClockAlgorithm

/-! The exact integral mass in the executable graph bound controls
the rational ℓ¹ norm. The empty tuple and zero-dimensional vector
space require no special case. -/
namespace SFTDimension.ClockTrace.EndpointNorm
open Lean.Grind Semiring Signed OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.CoordinateClearance
open OrderGraph.Normalization (plus scale zero)
open IntegralRounding (magnitude)
open SeriesInverse (mag_nonneg mag_add mag_mul mag_neg)

variable {m r : Nat}

def g (x : VecQ m) : Rat :=
  ((List.finRange m).map fun i=> magnitude (x i)).sum

theorem triangle (x y : VecQ m) : g (plus x y) ≤ g x + g y := by
  unfold g plus
  induction List.finRange m with
  | nil => simp <;> grind
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons]
    have := mag_add (x i) (y i)
    grind

theorem rat_scale (t : Rat) (x : VecQ m) : g (scale t x) = magnitude t * g x := by
  unfold g scale
  induction List.finRange m with
  | nil => simp <;> grind
  | cons i l ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,mag_mul,left_distrib]

theorem mag_int (k : Int) : magnitude (k:Rat)=(k.natAbs:Rat) := by
  have hn (n : Nat) : magnitude (n:Rat) = (n:Rat) := by
    exact if_pos (by grind)
  by_cases hk : 0 ≤ k
  · have eq : k=(k.natAbs:Int) := by omega
    calc
      _ = magnitude ((k.natAbs:Int):Rat) := congrArg (fun z : Int=> magnitude (z:Rat)) eq
      _ = _ := by rw [Rat.intCast_natCast,hn]
  · have eq : k= -(k.natAbs:Int) := by omega
    calc
      _ = magnitude (((-(k.natAbs:Int)):Int):Rat) := congrArg (fun z : Int=> magnitude (z:Rat)) eq
      _ = _ := by rw [Rat.intCast_neg,mag_neg,Rat.intCast_natCast,hn]

theorem int_scale (k : Int) (x : VecQ m) :
    g (scale (k:Rat) x)=(k.natAbs:Rat)*g x := by rw [rat_scale,mag_int]

private theorem partial_nonneg (x : VecQ m) (l : List (Fin m)) :
    0 ≤ (l.map fun i=>magnitude (x i)).sum := by
  induction l with
  | nil => simp <;> grind
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons]
    have := mag_nonneg (x i)
    grind

theorem nonneg (x : VecQ m) : 0 ≤ g x := partial_nonneg x _

theorem g_zero (m : Nat) : g (zero : VecQ m) = 0 := by
  unfold g zero
  induction List.finRange m with
  | nil => simp <;> grind
  | cons i l ih => rw [List.map_cons,List.sum_cons,ih]; simp [magnitude]; grind

theorem coord_le (x : VecQ m) (i : Fin m) : magnitude (x i) ≤ g x := by
  unfold g
  generalize he : List.finRange m = l
  have h : i ∈ l := he ▸ List.mem_finRange i
  clear he
  induction l with
  | nil => simp at h
  | cons j l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hi
    · have := partial_nonneg x l; grind
    · have := mag_nonneg (x j); have := ih hi; grind

theorem basis_le (i : Fin m) : g (End.basis i) ≤ 1 := by
  have single (l : List (Fin m)) (hl : l.Nodup) :
      (l.map (fun k=>magnitude (End.basis i k))).sum=if i∈l then 1 else 0 := by
    induction l with
    | nil => simp <;> grind
    | cons k l ih =>
      obtain ⟨hk,ht⟩:=List.nodup_cons.mp hl
      by_cases hi:i=k
      · subst k; rw [List.map_cons,List.sum_cons,ih ht]; simp [hk,End.basis,magnitude]; grind
      · rw [List.map_cons,List.sum_cons,ih ht]; simp [End.basis,hi,magnitude]; grind
  rw [g,single _ (by unfold List.Nodup; rw [List.pairwise_iff_getElem]; simp; intros; omega)]
  simp; grind

theorem minimum {x : VecQ m} (h : Ordinary x) (ne : x ≠ zero) : 1 ≤ g x := by
  obtain ⟨z,rfl⟩ := h
  have ex : ∃ i, z i ≠ 0 := by
    apply Classical.byContradiction
    intro hn
    apply ne
    funext j
    have e : z j = 0 := Classical.byContradiction fun hj=>hn ⟨j,hj⟩
    simp [End.castVec,e,zero]
  obtain ⟨i,hi⟩ := ex
  have b := coord_le (End.castVec z) i
  change magnitude (z i : Rat) ≤ _ at b
  rw [mag_int] at b
  have := Rat.natCast_le_natCast.mpr (show 1 ≤ (z i).natAbs by omega)
  grind

/-- Each row contributes its own length times the corresponding
coordinate. This estimate also applies to proof-only rational charts. -/
theorem sum_stretch (a : Fin m → VecQ m) (x : VecQ m) (l : List (Fin m)) :
    g (fun j => (l.map fun i=>x i * a i j).sum) ≤
      (l.map fun i=>g (a i)).sum * g x := by
  induction l with
  | nil =>
    change g (zero : VecQ m) ≤ 0 * g x
    rw [g_zero]; grind
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons]
    have h := triangle (scale (x i) (a i)) (fun j => (l.map fun k=>x k * a k j).sum)
    rw [rat_scale] at h
    have pr := Rat.mul_le_mul_of_nonneg_right (coord_le x i) (nonneg (a i))
    rw [CommSemiring.mul_comm (g x)] at pr
    apply Std.le_trans h
    rw [right_distrib]
    exact OrderedAdd.add_le_add pr ih

theorem rational_stretch (F : End m) (x : VecQ m) :
    g (F x) ≤ ((List.finRange m).map fun i=>g (F.entry i)).sum * g x := by
  have t := sum_stretch F.entry x (List.finRange m)
  change g (End.ofRows F.entry x) ≤ _ at t
  rwa [End.table] at t

private theorem cast_sum (f : Fin m → Nat) (l : List (Fin m)) :
    (l.map fun i=>(f i : Rat)).sum = ((l.map f).sum : Rat) := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.sum_cons,Rat.natCast_add,ih]

theorem cast_length (z : Vec m) :
    g (End.castVec z) = (((List.finRange m).map fun i=>(z i).natAbs).sum:Rat) := by
  unfold g End.castVec
  simp only [mag_int]
  exact cast_sum (fun i=>(z i).natAbs) _

theorem stretch (A : ZMat m m) (x : VecQ m) :
    g (End.integralMap A x) ≤ (mass A:Rat)*g x := by
  have t := sum_stretch (fun i=> End.castVec (A.entry i)) x (List.finRange m)
  have e : ((List.finRange m).map fun i=>g (End.castVec (A.entry i))).sum =
      (mass A : Rat) := by
    unfold mass
    simp only [cast_length]
    exact cast_sum (fun i=>((List.finRange m).map fun j=>(A.entry i j).natAbs).sum) _
  rw [e] at t
  exact t

theorem time_le (p : Node m r) : mass p.1 ≤ weight p := Nat.le_add_right ..

theorem mark_le (p : Node m r) (i : Fin r) : mass (p.2 i) ≤ weight p := by
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  generalize he : List.finRange r = l
  have h : i ∈ l := he ▸ List.mem_finRange i
  clear he
  induction l with
  | nil => simp at h
  | cons j l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hi
    · exact Nat.le_add_right ..
    · exact Nat.le_trans (ih hi) (Nat.le_add_left ..)

#print axioms minimum
#print axioms stretch
#print axioms basis_le
#print axioms mark_le
end SFTDimension.ClockTrace.EndpointNorm
