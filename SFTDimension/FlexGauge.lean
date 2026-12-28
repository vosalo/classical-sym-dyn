import SFTDimension.ClockNormBox
import SFTDimension.FlexShortRows

/-! Integer homogeneity on rational coordinates forces rational
homogeneity. Every gauge admits an upper ℓ¹ comparison. Only the
lower comparison has to be maintained under normalization. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring Signed OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.CoordinateClearance FilteredRadical ShortLayer
open OrderGraph.Normalization (scale zero plus)
open IntegralRounding (magnitude)
open SeriesInverse (mag_nonneg mag_add mag_mul mag_neg)
variable {m : Nat}

theorem gauge_scale (h : Gauge m) (t : Rat) (x : VecQ m) :
    h.len (scale t x)=magnitude t*h.len x := by
  have int (k : Int) (y : VecQ m) :
      h.len (scale (k:Rat) y)=magnitude (k:Rat)*h.len y := by
    rw [EndpointNorm.mag_int,←nsmul_eq_natCast_mul]
    exact h.scale _ _
  have den := AbsolutePolynomialRationalLift.den_mul t
  rw [Rat.mul_comm] at den
  have eq : scale (t.den:Rat) (scale t x)=scale (t.num:Rat) x := by
    funext j
    simp only [scale,←mul_assoc,den]
  have pos := Rat.natCast_pos.mpr t.den_pos
  have e := int (t.den:Int) (scale t x)
  rw [Rat.intCast_natCast,eq,int,←den,mag_mul,
    show magnitude (t.den:Rat)=(t.den:Rat) from if_pos (Rat.le_of_lt pos),mul_assoc] at e
  have e' := congrArg (fun y=> (t.den:Rat)⁻¹*y) e
  simpa only [←mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt pos),one_mul] using e'.symm

theorem gauge_sum (h : Gauge m) (a : Fin m → VecQ m) (x : VecQ m) (l : List (Fin m)) :
    h.len (fun j => (l.map fun i=>x i * a i j).sum) ≤
      (l.map fun i=>h.len (a i)).sum * EndpointNorm.g x := by
  induction l with
  | nil =>
    change h.len 0 ≤ 0 * EndpointNorm.g x
    rw [h.zero]; grind
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons]
    have z := h.tri (scale (x i) (a i)) (fun j => (l.map fun k=>x k * a k j).sum)
    rw [gauge_scale] at z
    have pr := Rat.mul_le_mul_of_nonneg_right (EndpointNorm.coord_le x i) (h.nonneg (a i))
    rw [Rat.mul_comm (EndpointNorm.g x)] at pr
    apply Std.le_trans z
    rw [right_distrib]
    exact OrderedAdd.add_le_add pr ih

theorem gauge_table (h : Gauge m) (F : End m) (x : VecQ m) :
    h.len (F x) ≤ ((List.finRange m).map fun i=>h.len (F.entry i)).sum * EndpointNorm.g x := by
  have z := gauge_sum h F.entry x (List.finRange m)
  change h.len (End.ofRows F.entry x) ≤ _ at z
  rwa [End.table] at z

theorem gauge_upper (h : Gauge m) :
    ∃ C : Rat, 0<C ∧ ∀ x, h.len x ≤ C*EndpointNorm.g x := by
  let b := ((List.finRange m).map fun i=>h.len ((1:End m).entry i)).sum
  refine ⟨magnitude b + 1,by have := mag_nonneg b; grind,?_⟩
  intro x
  have t := gauge_table h 1 x
  rw [one_eval] at t
  apply Std.le_trans t
  apply Rat.mul_le_mul_of_nonneg_right _ (EndpointNorm.nonneg x)
  change b ≤ magnitude b + 1
  unfold magnitude; split <;> grind

theorem gauge_box {A : Lat m} (g : Gauge m)
    (lower : ∃ c : Rat, 0<c ∧ ∀ x, EndpointNorm.g x ≤ c*g.len x)
    (d : ∃ D : Nat, 0<D ∧ ∀ x, A x→ Ordinary (scale (D:Rat) x))
    (R : Rat) : ∃ l : List (VecQ m), l.Nodup ∧
      (∀ x∈l, A x ∧ x≠zero) ∧ (∀ x, A x → x≠zero → g.len x ≤ R → x∈l) := by
  obtain ⟨c,hc,b⟩ := lower
  obtain ⟨l,hl,e⟩ := EndpointNorm.finite_nonzero d (c*R)
  refine ⟨l,hl,fun x hx=>?_,fun x hx ne h=>?_⟩
  · have t := (e x).mp hx
    exact ⟨t.1,t.2.1⟩
  · exact (e x).mpr ⟨hx,ne,Rat.le_trans (b x) (Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt hc))⟩

private theorem finite_minimum (g : Gauge m) (a : VecQ m) (l : List (VecQ m)) :
    ∃ x, (x=a ∨ x∈l) ∧ g.len x ≤ g.len a ∧ ∀ y∈l, g.len x ≤ g.len y := by
  induction l with
  | nil => exact ⟨a,.inl rfl,Std.le_refl _,by simp⟩
  | cons b l ih =>
    obtain ⟨x,hx,t,w⟩ := ih
    rcases Std.le_total (a:=g.len x) (b:=g.len b) with h|h
    · refine ⟨x,hx.imp_right (List.mem_cons_of_mem _),t,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|e
      · exact h
      · exact w _ e
    · refine ⟨b,.inr List.mem_cons_self,Rat.le_trans h t,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|e
      · exact Std.le_refl _
      · exact Rat.le_trans h (w _ e)

theorem exists_minimum {A : Lat m} (g : Gauge m)
    (lower : ∃ c : Rat, 0<c ∧ ∀ x, EndpointNorm.g x ≤ c*g.len x)
    (d : ∃ D : Nat, 0<D ∧ ∀ x, A x→ Ordinary (scale (D:Rat) x))
    (some : ∃ x, A x ∧ x≠zero) :
    ∃ x, A x ∧ x≠zero ∧ ∀ y, A y → y≠zero → g.len x ≤ g.len y := by
  obtain ⟨a,ha,ne⟩ := some
  obtain ⟨l,_,s,b⟩ := gauge_box g lower d (g.len a)
  obtain ⟨x,hx,t,w⟩ := finite_minimum g a l
  have h : A x ∧ x≠zero := by
    rcases hx with rfl|h
    · exact ⟨ha,ne⟩
    · exact s _ h
  refine ⟨x,h.1,h.2,?_⟩
  intro y hy ny
  rcases Std.le_total (a:=g.len y) (b:=g.len a) with e|e
  · exact w y (b _ hy ny e)
  · exact Rat.le_trans t e

#print axioms gauge_scale
#print axioms gauge_upper
#print axioms exists_minimum
end SFTDimension.ClockTrace.Flex.Frame
