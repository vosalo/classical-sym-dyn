import SFTDimension.ClockEndpointNorm

/-! Uniform rational comparison for pulled-back norms and finite
short-vector sets from a single common denominator. No bound on a
projection chosen in the normalization is used here. -/
namespace SFTDimension.ClockTrace.EndpointNorm
open Lean.Grind Semiring Signed OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.CoordinateClearance FilteredRadical LocalDecision
open OrderGraph.Normalization (scale zero)
open IntegralRounding (magnitude)

variable {m : Nat}

theorem upper (F : End m) :
    ∃ C : Rat, 0<C ∧ ∀ x, g (F x) ≤ C*g x := by
  let b := ((List.finRange m).map fun i=>g (F.entry i)).sum
  refine ⟨magnitude b + 1,by have := SeriesInverse.mag_nonneg b; grind,?_⟩
  intro x
  apply Std.le_trans (rational_stretch F x)
  apply Rat.mul_le_mul_of_nonneg_right _ (nonneg x)
  change b ≤ magnitude b + 1
  unfold magnitude; split <;> grind

theorem comparable (u : U (End m)) :
    ∃ c C : Rat, 0<c ∧ 0<C ∧ ∀ x, g x ≤ c*g (u.val x) ∧ g (u.val x) ≤ C*g x := by
  obtain ⟨c,hc,b⟩ := upper u.back
  obtain ⟨C,hC,f⟩ := upper u.val
  refine ⟨c,C,hc,hC,fun x=>⟨?_,f x⟩⟩
  have t := b (u.val x)
  change g ((u.back*u.val) x) ≤ _ at t
  rwa [u.l,one_eval] at t

private theorem list_exact {α : Type} (P : α → Prop) (s : List α) :
    ∃ l : List α, l.Nodup ∧ ∀ x, x∈l ↔ P x ∧ x∈s := by
  induction s with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons a s ih =>
    obtain ⟨l,hl,e⟩ := ih
    by_cases h : P a ∧ a ∉ s
    · refine ⟨a::l,List.nodup_cons.mpr ⟨by rw [e]; exact fun b=>h.2 b.2,hl⟩,?_⟩
      intro x
      rw [List.mem_cons,e,List.mem_cons]
      grind
    · refine ⟨l,hl,?_⟩
      intro x
      rw [e,List.mem_cons]
      grind

private theorem vectors_in {α : Type} (s : List α) (f : Fin m→α) (h : ∀ i, f i∈s) :
    f ∈ vectors s m := by
  induction m with
  | zero =>
    rw [vectors,List.mem_singleton]
    funext j; exact Fin.elim0 j
  | succ m ih =>
    rw [vectors,List.mem_flatMap]
    refine ⟨f 0,h 0,List.mem_map.mpr ⟨fun i=>f i.succ,ih _ (fun i=>h i.succ),?_⟩⟩
    funext j; cases j using Fin.cases <;> simp

private def interval (N : Nat) : List Int := (List.range (N+N+1)).map fun i : Nat=>(i:Int)-N

private theorem mem_interval (R : Rat) (z : Int) (h : (z.natAbs:Rat) ≤ R) :
    z ∈ interval R.floor.toNat := by
  have a : (z.natAbs:Int) ≤ R.floor := Rat.le_floor_iff.mpr (by rw [Rat.intCast_natCast]; exact h)
  refine List.mem_map.mpr ⟨(z+R.floor.toNat).toNat,List.mem_range.mpr (by omega),?_⟩
  omega

variable {A : VecQ m → Prop}

theorem finite_box (d : ∃ D : Nat, 0<D ∧ ∀ x, A x→ Ordinary (scale (D:Rat) x))
    (R : Rat) : ∃ l : List (VecQ m), l.Nodup ∧ ∀ x, x∈l ↔ A x ∧ g x ≤ R := by
  obtain ⟨D,hD,den⟩ := d
  let bound := (D:Rat)*R
  let items := vectors (interval bound.floor.toNat) m
  let lift (z : Vec m) := scale (D:Rat)⁻¹ (End.castVec z)
  have incl (x : VecQ m) (a : A x) (h : g x ≤ R) : x ∈ items.map lift := by
    obtain ⟨z,e⟩ := den _ a
    have pos := Rat.natCast_pos.mpr hD
    have b : g (End.castVec z) ≤ bound := by
      rw [←e,rat_scale,magnitude,if_pos (Rat.le_of_lt pos)]
      exact Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt pos)
    refine List.mem_map.mpr ⟨z,vectors_in _ _ ?_,?_⟩
    · intro i
      have t := Std.le_trans (coord_le (End.castVec z) i) b
      change magnitude (z i : Rat) ≤ bound at t
      rw [mag_int] at t
      exact mem_interval _ _ t
    · rw [show lift z = scale (D:Rat)⁻¹ (End.castVec z) from rfl,←e]
      funext i
      change (D:Rat)⁻¹*((D:Rat)*x i)=x i
      rw [←mul_assoc,Rat.mul_comm (D:Rat)⁻¹,Rat.mul_inv_cancel _ (Rat.ne_of_gt pos),one_mul]
  obtain ⟨l,hl,e⟩ := list_exact (fun x=>A x ∧ g x ≤ R) (items.map lift)
  refine ⟨l,hl,fun x=>?_⟩
  rw [e]
  exact ⟨And.left,fun h=>⟨h,incl x h.1 h.2⟩⟩

theorem finite_nonzero (d : ∃ D : Nat, 0<D ∧ ∀ x, A x→ Ordinary (scale (D:Rat) x))
    (R : Rat) : ∃ l : List (VecQ m), l.Nodup ∧ ∀ x, x∈l ↔ A x ∧ x≠zero ∧ g x ≤ R := by
  obtain ⟨l,_,e⟩ := finite_box d R
  obtain ⟨s,hs,p⟩ := list_exact (fun x=>x≠zero) l
  exact ⟨s,hs,fun x=>by rw [p,e]; grind⟩

#print axioms comparable
#print axioms finite_nonzero
end SFTDimension.ClockTrace.EndpointNorm
