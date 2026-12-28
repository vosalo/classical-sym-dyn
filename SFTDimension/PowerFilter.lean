import SFTDimension.FlexExact

/-! A second central clock can filter the bounded walk. Every lattice
used by the normalization proof is equivalent at this clock whenever
the two endpoints are. This concerns the actual pulled-back lattices,
before any change of coordinates or estimation of heights. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.FibreOperations OrderGraph.LocalizedCornerReadout
open OrderGraph.CoordinateClearance Signed FilteredRadical ShortLayer
open OrderGraph.Normalization (zero plus)
variable {n m : Nat} {T : Setup n} {p q : Node m (count T)}
local notation "E" => End.encoding m
variable {A B C : Lat m} {t z : End m}

def Clears (z : End m) (A B : Lat m) := ∃ k : Nat, ∀ x, A x → B ((z^k) x)

theorem Clears.refl (z : End m) (A : Lat m) : Clears z A A :=
  ⟨0,fun _ h => by rwa [pow_zero,one_eval]⟩

theorem Clears.trans (a : Clears z A B) (b : Clears z B C) : Clears z A C := by
  obtain ⟨i,u⟩ := a
  obtain ⟨j,w⟩ := b
  exact ⟨j+i,fun x h => by rw [pow_add]; exact w _ (u x h)⟩

theorem Stable.power (a : Stable t A) (i : Nat) : Stable (t^i) A := by
  induction i with
  | zero => intro x h; rwa [pow_zero,one_eval]
  | succ i ih => intro x h; rw [pow_succ]; exact ih _ (a _ h)

theorem Clears.sum (a : Clears z A C) (b : Clears z B C)
    (st : Stable z C) (small : Stable t C) (comm : z*t=t*z)
    (add : ∀ x y, C x → C y → C (plus x y)) (i : Nat) :
    Clears z (chain t A B i) C := by
  obtain ⟨j,hj⟩ := a
  obtain ⟨k,hk⟩ := b
  refine ⟨j+k,?_⟩
  rintro _ ⟨x,y,h,g,rfl⟩
  rw [(z^(j+k)).lin.add]
  apply add
  · rw [Nat.add_comm,pow_add]; exact st.power k _ (hj _ h)
  · have eq : z^(j+k)*t^i=t^i*z^(j+k) :=
      inter_pow (inter_pow comm.symm (j+k)).symm i
    change C ((z^(j+k)*t^i) y)
    rw [eq,pow_add]
    exact small.power i _ (st.power j _ (hk _ g))

theorem Clears.left (a : Clears z C A) (b : B zero) (t : End m) (i : Nat) :
    Clears z C (chain t A B i) := by
  obtain ⟨k,hk⟩ := a
  refine ⟨k,fun x h => ⟨_,_,hk _ h,b,?_⟩⟩
  rw [(t^i).lin.zero]; funext j; exact add_zero _

variable {v : Arrow (End.encoding m) p q}

theorem used_clears (u : used v A)
    (f : Clears z (pull 1) (pull v.unit.val)) (g : Clears z (pull v.unit.val) (pull 1))
    (st : Stable z (pull 1)) (comm : z*(E).time p=(E).time p*z) :
    Clears z (pull 1) A ∧ Clears z A (pull 1) := by
  have sm : Stable ((E).time p) (pull 1) := pull_time (T:=T) (Arrow.id p)
  have add := fun x y => pull_closed (1 : End m) (x:=x) (y:=y)
  have r := Clears.refl z (pull (1 : End m))
  obtain ⟨i,h|h⟩ := u
  · rw [h]; exact ⟨r.left (pull_zero _) _ _,r.sum g st sm comm add i⟩
  · rw [h]; exact ⟨f.left (pull_zero _) _ _,g.sum r st sm comm add i⟩

theorem used_pair (u : used v A) (w : used v B)
    (f : Clears z (pull 1) (pull v.unit.val)) (g : Clears z (pull v.unit.val) (pull 1))
    (st : Stable z (pull 1)) (comm : z*(E).time p=(E).time p*z) :
    Clears z A B ∧ Clears z B A := by
  obtain ⟨a,b⟩ := used_clears u f g st comm
  obtain ⟨c,d⟩ := used_clears w f g st comm
  exact ⟨b.trans c,d.trans a⟩

theorem clears_iff_integral (z : End m) (F G : U (End m)) :
    Clears z (pull F.val) (pull G.val) ↔
      ∃ k : Nat, (E).IntEntry (G.val * z^k * F.back) := by
  constructor
  · rintro ⟨k,h⟩
    refine ⟨k,(integral_basis_iff _).mpr ?_⟩
    intro i
    have t : pull F.val (F.back (End.basis i)) := by
      change Ordinary ((F.val*F.back) (End.basis i))
      rw [F.r,one_eval]
      exact ⟨unitVec i,(End.cast_basis i).symm⟩
    exact h _ t
  · rintro ⟨k,h⟩
    refine ⟨k,fun x hx => ?_⟩
    have a := integral_preserves h hx
    change Ordinary ((G.val*z^k*F.back*F.val) x) at a
    rw [mul_assoc _ F.back,F.l,mul_one] at a
    exact a

#print axioms used_pair
#print axioms clears_iff_integral
end SFTDimension.ClockTrace.Flex.Frame
