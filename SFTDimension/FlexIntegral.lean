import SFTDimension.FlexCutSum

/-! Every finite clipped operator sum is Lipschitz, even when cuts
coincide or their order changes. The coefficient operator need not be
a projection, and no operator bound is required as input. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.Normalization (scale zero plus minus)
open IntegralRounding (magnitude)
open SeriesInverse (mag_nonneg mag_add)
variable {m : Nat}

def ScalarLip (f : Rat→Rat) := ∃ B : Rat, 0<B ∧
  ∀ s t : Rat, 0≤s→s≤1→0≤t→t≤1→ magnitude (f t-f s) ≤ magnitude (t-s)*B

namespace ScalarLip
variable {f g : Rat→Rat}

theorem const (a : Rat) : ScalarLip (fun _=>a) := by
  refine ⟨1,by decide,?_⟩
  intro s t _ _ _ _
  rw [Rat.mul_one,show a-a=0 by grind,show magnitude (0:Rat)=0 from if_pos (by decide)]
  exact mag_nonneg _

private theorem combine (F : Rat→Rat→Rat)
    (w : ∀ a b c d : Rat, magnitude (F a b-F c d) ≤ magnitude (a-c)+magnitude (b-d))
    (hf : ScalarLip f) (hg : ScalarLip g) : ScalarLip (fun t=>F (f t) (g t)) := by
  obtain ⟨B,hB,u⟩ := hf
  obtain ⟨C,hC,v⟩ := hg
  refine ⟨B+C,by grind,?_⟩
  intro s t sl sh tl th
  rw [left_distrib]
  exact Rat.le_trans (w _ _ _ _) (OrderedAdd.add_le_add (u s t sl sh tl th) (v s t sl sh tl th))

theorem sub (hf : ScalarLip f) (hg : ScalarLip g) : ScalarLip (fun t=>f t-g t) := by
  apply combine (·-·) _ hf hg
  intro a b c d
  unfold magnitude; split <;> split <;> split <;> grind

theorem cap (hf : ScalarLip f) (hg : ScalarLip g) : ScalarLip (fun t=>min (f t) (g t)) := by
  apply combine min _ hf hg
  intro a b c d
  have e (x y : Rat) : min x y = if x≤y then x else y := by rfl
  rw [e,e]
  unfold magnitude
  grind

theorem cup (hf : ScalarLip f) (hg : ScalarLip g) : ScalarLip (fun t=>max (f t) (g t)) := by
  apply combine max _ hf hg
  intro a b c d
  have e (x y : Rat) : max x y = if x≤y then y else x := by rfl
  rw [e,e]
  unfold magnitude
  grind

end ScalarLip

theorem ScalarLip.operator {f : Rat→Rat} (h : ScalarLip f) (D : End m) :
    OperatorLip (fun t _ _=>End.scalar (f t)*D) := by
  obtain ⟨B,hB,b⟩ := h
  obtain ⟨C,hC,c⟩ := EndpointNorm.upper D
  refine ⟨B*C,Rat.mul_pos hB hC,?_⟩
  intro s t sl sh tl th x
  have eq : minus ((End.scalar (f t)*D : End m) x) ((End.scalar (f s)*D : End m) x) =
      scale (f t-f s) (D x) := by
    funext j
    change f t*D x j-f s*D x j=(f t-f s)*D x j
    grind
  rw [eq,EndpointNorm.rat_scale]
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (b s t sl sh tl th) (EndpointNorm.nonneg _))
  rw [←mul_assoc (magnitude _) (B*C),←mul_assoc (magnitude _) B C,mul_assoc _ C]
  exact Rat.mul_le_mul_of_nonneg_left (c x) (Rat.mul_nonneg (mag_nonneg _) (Rat.le_of_lt hB))

theorem OperatorLip.add {F G : EndPath m} (u : OperatorLip F) (v : OperatorLip G) :
    OperatorLip (fun t lo hi=>F t lo hi+G t lo hi) := by
  obtain ⟨B,hB,b⟩ := u
  obtain ⟨C,hC,c⟩ := v
  refine ⟨B+C,by grind,?_⟩
  intro s t sl sh tl th x
  have eq : minus ((F t tl th+G t tl th) x) ((F s sl sh+G s sl sh) x) =
      plus (minus (F t tl th x) (F s sl sh x)) (minus (G t tl th x) (G s sl sh x)) := by
    funext j
    change (F t tl th x j+G t tl th x j)-(F s sl sh x j+G s sl sh x j) =
      (F t tl th x j-F s sl sh x j)+(G t tl th x j-G s sl sh x j)
    grind
  rw [eq,right_distrib,left_distrib]
  exact Rat.le_trans (EndpointNorm.triangle _ _) (OrderedAdd.add_le_add (b s t sl sh tl th x)
    (c s t sl sh tl th x))

theorem cutSum_variable_lip (a : Rat → VecQ m → Rat) (H : Lat m → End m) (P : Lat m)
    (lo hi : Rat→Rat) (l : List (VecQ m)) (u : ScalarLip lo) (v : ScalarLip hi)
    (lip : ∀ x∈l, ScalarLip (fun t=>a t x)) :
    OperatorLip (fun t _ _=>cutSum (a t) H P (lo t) (hi t) l) := by
  induction l generalizing P lo hi with
  | nil => exact (v.sub u).operator (H P)
  | cons x l ih =>
    have w := v.cap (u.cup (lip x List.mem_cons_self))
    have z : ∀ y∈l, ScalarLip (fun t=>a t y) := fun y hy=>lip y (List.mem_cons_of_mem _ hy)
    exact (ih (fun y=>P y ∨ y=x) lo _ u w z).add (ih P _ hi w v z)

theorem cutSum_lip (a : Rat → VecQ m → Rat) (H : Lat m → End m) (P : Lat m)
    (lo hi : Rat) (l : List (VecQ m)) (lip : ∀ x, ∃ B : Rat, 0<B ∧
      ∀ s t : Rat, 0≤s→s≤1→0≤t→t≤1→ magnitude (a t x-a s x) ≤ magnitude (t-s)*B) :
    OperatorLip (fun t _ _=>cutSum (a t) H P lo hi l) :=
  cutSum_variable_lip a H P _ _ l (.const lo) (.const hi) (fun x _=>lip x)

#print axioms cutSum_lip
end SFTDimension.ClockTrace.Flex.Frame
