import SFTDimension.RectPhysicalCast

/-!
Physical lifting of a whole finite signed logical route with one
uniform mass envelope. Every state of every four-rectangle replacement
is included, and the supplier is preserved at every step.
-/

namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum_zero sum_pick)
open AnalyticSpareBounds Rectangle Rectangle.Positive
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [CommRing K] {d h : Nat}

local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " +ₘ " => AnalyticMatrix.add
local infixl:65 " -ₘ " => AnalyticMatrix.sub

namespace ProtectedHub
variable {L : CopyLayout d} {T : Twins L} {V : M Int d} (H : ProtectedHub L T V)

def frame (A : M Int d) := H.Pleft ⊙ A ⊙ H.PrightInv

theorem frame_left (A Y : M Int d) :
    H.frame ((I +ₘ Y) ⊙ A) =
      (I +ₘ H.Pleft ⊙ Y ⊙ H.PleftInv) ⊙ H.frame A := by
  unfold frame
  rw [mul_add_left,mul_add_right,left_id]
  have e : (H.Pleft ⊙ Y ⊙ H.PleftInv) ⊙ (H.Pleft ⊙ A ⊙ H.PrightInv) =
      H.Pleft ⊙ (Y ⊙ A) ⊙ H.PrightInv := by
    simp only [mul_assocM]
    rw [←mul_assocM H.PleftInv H.Pleft,H.inverse.2.1,left_id]
  rw [mul_add_left,mul_add_left,left_id,e]

theorem frame_right (A Y : M Int d) :
    H.frame (A ⊙ (I +ₘ Y)) =
      H.frame A ⊙ (I +ₘ H.Pright ⊙ Y ⊙ H.PrightInv) := by
  unfold frame
  rw [mul_add_right,mul_add_right,right_id]
  have e : (H.Pleft ⊙ A ⊙ H.PrightInv) ⊙ (H.Pright ⊙ Y ⊙ H.PrightInv) =
      H.Pleft ⊙ (A ⊙ Y) ⊙ H.PrightInv := by
    simp only [mul_assocM]
    rw [←mul_assocM H.PrightInv H.Pright,H.inverse.2.2.2,left_id]
  rw [mul_add_right,right_id,e,mul_add_left]

theorem frame_start : H.frame (I -ₘ L.coarse V) = H.physical := H.physical_reframe.symm

section Norm
variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {r b c e : K}

structure ChartMass (H : ProtectedHub L T V) (r b : K) : Prop where
  left : NormBound r b (castMatrix H.Pleft)
  leftInv : NormBound r b (castMatrix H.PleftInv)
  right : NormBound r b (castMatrix H.Pright)
  rightInv : NormBound r b (castMatrix H.PrightInv)

def tolerance (_H : ProtectedHub L T V) (r b : K) (h : Nat) := (b+b)*r^h
def envelope (H : ProtectedHub L T V) (r b c e : K) (h : Nat) :=
  b*e*b + rad (H.tolerance r b h) 4*(b*c*b)

/-- A single logical left monomial is realized as exactly four signed
physical steps. Every source vertex of these steps is within the same
uniform mass envelope as any other such burst. -/
theorem lift_left {A F : M Int d} (chart : H.ChartMass r b)
    (rp : 0≤r) (r1 : r≤1) (bp : 0≤b) (cp : 0≤c) (ep : 0≤e)
    (v : Polynomial V)
    (size : NormBound r c (castMatrix A))
    (close : NormBound r e (castMatrix (A -ₘ F)))
    (i j : Fin d) (hi : T.Active i) (hj : T.Active j) (ne : i≠j)
    (k : Nat) (late : h+h≤k) (s : Bool) :
    ∃ t, MatrixRoute H.bridge.src h (H.frame A)
        (H.frame ((I +ₘ sparse i j (atom (K:=Int) k s)) ⊙ A)) t ∧
      t.length=4 ∧
      ∀ Z∈t, NormBound r (H.envelope r b c e h) (castMatrix (Z -ₘ H.frame F)) := by
  let x := powerTerm Int h
  let y := atom (K:=Int) (k-h) s
  obtain ⟨X,Y,xr,yr,xs,ys,eq,p,q,pq,ex,ey⟩ := H.left_root i j hi hj ne x y
  have pchart := H.poly_charts v
  have xp : Polynomial X := by rw [ex]; exact firstRect_poly pchart.1 _ _ (finite_power _)
  have yp : Polynomial Y := by rw [ey]; exact secondRect_poly pchart.2.1 _ _ _ (polynomial_atom _ _)
  have xd : SeriesDeterminant.Delayed h X := by rw [ex]; exact firstRect_delayed _ _ _ (powerTerm_delay _ _)
  have yd : SeriesDeterminant.Delayed h Y := by rw [ey]; exact secondRect_delayed _ _ _ _ (delay_atom _ _ _ (by omega))
  let Z := H.frame A
  let Z1 := (I -ₘ Y) ⊙ Z
  let Z2 := (I -ₘ X) ⊙ Z1
  let Z3 := (I +ₘ Y) ⊙ Z2
  have path := four_left_path Z X Y H.bridge.src xr yr xp yp xd yd xs ys
  change MatrixRoute H.bridge.src h Z ((I +ₘ X) ⊙ Z3) [Z,Z1,Z2,Z3] at path
  have fin : (I +ₘ X) ⊙ Z3 =
      H.frame ((I +ₘ sparse i j (atom (K:=Int) k s)) ⊙ A) := by
    unfold Z3 Z2 Z1 Z
    simp only [←mul_assocM]
    rw [eq,atom_mul_power k h s (by omega),←H.frame_left]
  rw [fin] at path
  refine ⟨_,path,rfl,?_⟩
  have mass := atom_halves_mass rp r1 bp chart.left chart.leftInv i j (H.marked p) (H.marked q) h k late s
  have mx : NormBound r (H.tolerance r b h) (castMatrix X) := by
    rw [ex,cast_first,cast_power]; exact mass.1
  have my : NormBound r (H.tolerance r b h) (castMatrix Y) := by
    rw [ey,cast_second,cast_atom]; exact mass.2
  have prefixes := four_left_prefixes (F:=Z) rp mx my
  intro W w
  obtain ⟨n,n4,bt⟩ := prefixes W w
  rw [show castMatrix (K:=K) Z = castMatrix H.Pleft ⊙ castMatrix A ⊙ castMatrix H.PrightInv by
    unfold Z frame; simp only [cast_comp]] at bt
  rw [cast_sub] at close ⊢
  rw [show castMatrix (K:=K) (H.frame F) =
      castMatrix H.Pleft ⊙ castMatrix F ⊙ castMatrix H.PrightInv by unfold frame; simp only [cast_comp]]
  exact burst_envelope rp (by unfold tolerance; exact OrderedRing.mul_nonneg (by grind) (IntegralRounding.power_nonneg rp h))
    bp cp ep chart.left chart.rightInv size close bt n4

theorem lift_right {A F : M Int d} (chart : H.ChartMass r b)
    (rp : 0≤r) (r1 : r≤1) (bp : 0≤b) (cp : 0≤c) (ep : 0≤e)
    (v : Polynomial V)
    (supplier : SupplierRow H.bridge.src H.physical (H.frame A))
    (sameS : ∀ p q : Fin 4, V H.bridge.src (H.marked p) = V H.bridge.src (H.marked q))
    (sameR : ∀ p q : Fin 4, V H.bridge.dst (H.marked p) = V H.bridge.dst (H.marked q))
    (size : NormBound r c (castMatrix A))
    (close : NormBound r e (castMatrix (A -ₘ F)))
    (i j : Fin d) (hi : T.Active i) (hj : T.Active j) (ne : i≠j)
    (k : Nat) (late : h+h≤k) (s : Bool) :
    ∃ t, MatrixRoute H.bridge.src h (H.frame A)
        (H.frame (A ⊙ (I +ₘ sparse i j (atom (K:=Int) k s)))) t ∧
      t.length=4 ∧
      ∀ Z∈t, NormBound r (H.envelope r b c e h) (castMatrix (Z -ₘ H.frame F)) := by
  let x := powerTerm Int h
  let y := atom (K:=Int) (k-h) s
  obtain ⟨X,Y,xr,yr,xs,ys,eq,p,q,pq,ex,ey⟩ := H.right_root i j hi hj ne x y sameS sameR
  have pchart := H.poly_charts v
  have xp : Polynomial X := by rw [ex]; exact firstRect_poly pchart.2.2.1 _ _ (finite_power _)
  have yp : Polynomial Y := by rw [ey]; exact secondRect_poly pchart.2.2.2 _ _ _ (polynomial_atom _ _)
  have xd : SeriesDeterminant.Delayed h X := by rw [ex]; exact firstRect_delayed _ _ _ (powerTerm_delay _ _)
  have yd : SeriesDeterminant.Delayed h Y := by rw [ey]; exact secondRect_delayed _ _ _ _ (delay_atom _ _ _ (by omega))
  let Z := H.frame A
  let Z1 := Z ⊙ (I +ₘ X)
  let Z2 := Z1 ⊙ (I +ₘ Y)
  let Z3 := Z2 ⊙ (I -ₘ X)
  have path := four_right_path Z X Y H.bridge.src xr yr xp yp xd yd
    (right_protect_transfer supplier xs) (right_protect_transfer supplier ys)
  change MatrixRoute H.bridge.src h Z (Z3 ⊙ (I -ₘ Y)) [Z,Z1,Z2,Z3] at path
  have fin : Z3 ⊙ (I -ₘ Y) =
      H.frame (A ⊙ (I +ₘ sparse i j (atom (K:=Int) k s))) := by
    unfold Z3 Z2 Z1 Z
    rw [mul_assocM (H.frame A) (I +ₘ X),mul_assocM (H.frame A),mul_assocM (H.frame A)]
    rw [eq,atom_mul_power k h s (by omega),←H.frame_right]
  rw [fin] at path
  refine ⟨_,path,rfl,?_⟩
  have mass := atom_halves_mass rp r1 bp chart.right chart.rightInv i j (H.marked p) (H.marked q) h k late s
  have mx : NormBound r (H.tolerance r b h) (castMatrix X) := by
    rw [ex,cast_first,cast_power]; exact mass.1
  have my : NormBound r (H.tolerance r b h) (castMatrix Y) := by
    rw [ey,cast_second,cast_atom]; exact mass.2
  have prefixes := four_right_prefixes (F:=Z) rp mx my
  intro W w
  obtain ⟨n,n4,bt⟩ := prefixes W w
  rw [show castMatrix (K:=K) Z = castMatrix H.Pleft ⊙ castMatrix A ⊙ castMatrix H.PrightInv by
    unfold Z frame; simp only [cast_comp]] at bt
  rw [cast_sub] at close ⊢
  rw [show castMatrix (K:=K) (H.frame F) =
      castMatrix H.Pleft ⊙ castMatrix F ⊙ castMatrix H.PrightInv by unfold frame; simp only [cast_comp]]
  exact burst_envelope rp (by unfold tolerance; exact OrderedRing.mul_nonneg (by grind) (IntegralRounding.power_nonneg rp h))
    bp cp ep chart.left chart.rightInv size close bt n4

end Norm

/-- A logical signed trace uses only the old coordinates and reserved
active twins. The unused anchors and supplier slots have identity action. -/
inductive LogicalRoute (H : ProtectedHub L T V) (h : Nat) : M Int d → M Int d → List (M Int d) → Prop where
  | nil (A) : LogicalRoute H h A A []
  | left {A B l} (i j : Fin d) (hi : T.Active i) (hj : T.Active j) (ne : i≠j)
      (k : Nat) (late : h+h≤k) (s : Bool)
      (rest : LogicalRoute H h ((I +ₘ sparse i j (atom (K:=Int) k s)) ⊙ A) B l) :
      LogicalRoute H h A B (A::l)
  | right {A B l} (i j : Fin d) (hi : T.Active i) (hj : T.Active j) (ne : i≠j)
      (k : Nat) (late : h+h≤k) (s : Bool)
      (rest : LogicalRoute H h (A ⊙ (I +ₘ sparse i j (atom (K:=Int) k s))) B l) :
      LogicalRoute H h A B (A::l)

section Norm
variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {r b c e : K} {A B F : M Int d} {l : List (M Int d)}

/-- Lifting a *whole* logical trace uses one fixed chart at each side,
one fixed supplier and one mass envelope. The bound is independent of
the number of atomic steps, and the factor count is exactly four times
the logical length. -/
theorem lift_route (route : H.LogicalRoute h A B l)
    (chart : H.ChartMass r b)
    (rp : 0≤r) (r1 : r≤1) (bp : 0≤b) (cp : 0≤c) (ep : 0≤e)
    (v : Polynomial V)
    (supplier : SupplierRow H.bridge.src H.physical (H.frame A))
    (sameS : ∀ p q : Fin 4, V H.bridge.src (H.marked p) = V H.bridge.src (H.marked q))
    (sameR : ∀ p q : Fin 4, V H.bridge.dst (H.marked p) = V H.bridge.dst (H.marked q))
    (size : ∀ Z∈l, NormBound r c (castMatrix Z))
    (close : ∀ Z∈l, NormBound r e (castMatrix (Z -ₘ F))) :
    ∃ t, MatrixRoute H.bridge.src h (H.frame A) (H.frame B) t ∧ t.length=4*l.length ∧
      ∀ Z∈t, NormBound r (H.envelope r b c e h) (castMatrix (Z -ₘ H.frame F)) := by
  induction route with
  | nil => exact ⟨[],.nil _,rfl,fun _ e=>False.elim (List.not_mem_nil e)⟩
  | left i j hi hj ne k late s _ ih =>
    obtain ⟨t,path,et,bt⟩ := H.lift_left chart rp r1 bp cp ep v
      (size _ List.mem_cons_self) (close _ List.mem_cons_self) i j hi hj ne k late s
    obtain ⟨u,last,eu,bu⟩ := ih (supplier.trans path.same)
      (fun Z hz=>size Z (List.mem_cons_of_mem _ hz)) (fun Z hz=>close Z (List.mem_cons_of_mem _ hz))
    exact ⟨t++u,path.trans last,by rw [List.length_append,et,eu,List.length_cons]; omega,
      fun Z hz=>(List.mem_append.mp hz).elim (bt Z) (bu Z)⟩
  | right i j hi hj ne k late s _ ih =>
    obtain ⟨t,path,et,bt⟩ := H.lift_right chart rp r1 bp cp ep v supplier sameS sameR
      (size _ List.mem_cons_self) (close _ List.mem_cons_self) i j hi hj ne k late s
    obtain ⟨u,last,eu,bu⟩ := ih (supplier.trans path.same)
      (fun Z hz=>size Z (List.mem_cons_of_mem _ hz)) (fun Z hz=>close Z (List.mem_cons_of_mem _ hz))
    exact ⟨t++u,path.trans last,by rw [List.length_append,et,eu,List.length_cons]; omega,
      fun Z hz=>(List.mem_append.mp hz).elim (bt Z) (bu Z)⟩

end Norm
end ProtectedHub
end SFTDimension.HubChart
