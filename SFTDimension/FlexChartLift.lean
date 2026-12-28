import SFTDimension.FlexTransition

/-! Any rational basis for a lattice on either clock ladder gives an
actual marked graph fibre. The original common clearance exponents
work simultaneously for every such lattice and every such basis. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.FibreOperations OrderGraph.LocalizedCornerReadout
open OrderGraph.CoordinateClearance FilteredRadical Signed
open OrderGraph.Normalization (zero plus)
variable {n m : Nat} {T : Setup n} {a : RingQ T} {p q : Node m (count T)}
local notation "E" => End.encoding m
variable (L : Frame T a p) {v : Arrow (End.encoding m) p q} {A : Lat m}

theorem pull_mark (u : Arrow E p q) (i : Fin (count T)) :
    Stable ((E).mark p i) (pull u.unit.val) := by
  intro x hx
  change Ordinary ((u.unit.val*(E).mark p i) x)
  rw [u.mark]
  exact integral_preserves (F:=(E).mark q i) ⟨q.2 i,rfl⟩ hx

theorem chain_stable {t f : End m} {B : Lat m} (comm : t*f=f*t)
    (ha : Stable f A) (hb : Stable f B) (i : Nat) :
    Stable f (chain t A B i) := by
  rintro _ ⟨x,y,h,g,rfl⟩
  refine ⟨f x,f y,ha _ h,hb _ g,?_⟩
  rw [f.lin.add]
  change plus (f x) ((t^i*f) y)=plus (f x) ((f*t^i) y)
  rw [move_power _ _ comm]

theorem used_stable (h : used v A) : Stable ((E).time p) A := by
  have t : Stable ((E).time p) (pull 1) := pull_time (T:=T) (Arrow.id p)
  obtain ⟨i,rfl|rfl⟩ := h
  · exact chain_stable rfl t (pull_time v) i
  · exact chain_stable rfl (pull_time v) t i

include L in
theorem used_mark (h : used v A) (j : Fin (count T)) : Stable ((E).mark p j) A := by
  have t : Stable ((E).mark p j) (pull 1) := pull_mark (T:=T) (Arrow.id p) j
  obtain ⟨i,rfl|rfl⟩ := h
  · exact chain_stable (L.commute j) t (pull_mark v j) i
  · exact chain_stable (L.commute j) (pull_mark v j) t i

private theorem chain_left {F G t : End m} {i : Nat} {x : VecQ m} (h : pull F x) :
    chain t (pull F) (pull G) i x := by
  refine ⟨x,zero,h,pull_zero _,?_⟩
  rw [(t^i).lin.zero]; funext j; exact add_zero _

theorem used_lower (h : used v A) {k : Nat}
    (e : (E).IntEntry ((E).time q^k*v.unit.val)) {x : VecQ m} (hx : Ordinary x) :
    A (((E).time p^k) x) := by
  obtain ⟨i,rfl|rfl⟩ := h
  · apply chain_left
    rw [pull,one_eval]
    exact integral_preserves (time_power p k) hx
  · apply chain_left
    change Ordinary ((v.unit.val*(E).time p^k) x)
    rw [inter_pow v.time]
    exact integral_preserves e hx

private theorem chain_upper {B : Lat m} {k i : Nat}
    (u : ∀ x, A x→Ordinary (((E).time p^k) x))
    (w : ∀ x, B x→Ordinary (((E).time p^k) x))
    {z : VecQ m} (hz : chain ((E).time p) A B i z) : Ordinary (((E).time p^k) z) := by
  obtain ⟨x,y,hx,hy,rfl⟩ := hz
  rw [((E).time p^k).lin.add]
  apply ordinary_add (u _ hx)
  change Ordinary ((((E).time p^k)*((E).time p^i)) y)
  rw [←pow_add]
  exact ordinary_stage p (w _ hy) (Nat.le_add_right k i)

theorem used_upper (h : used v A) {k : Nat}
    (e : (E).IntEntry ((E).time p^k*v.unit.back)) {z : VecQ m} (hz : A z) :
    Ordinary (((E).time p^k) z) := by
  have u : ∀ x, pull 1 x→Ordinary (((E).time p^k) x) := by
    intro x hx
    rw [pull,one_eval] at hx
    exact integral_preserves (time_power p k) hx
  have w : ∀ x, pull v.unit.val x→Ordinary (((E).time p^k) x) := by
    intro x hx
    have d := integral_preserves e hx
    change Ordinary (((((E).time p)^k*v.unit.back)*v.unit.val) x) at d
    rwa [mul_assoc,v.unit.l,mul_one] at d
  obtain ⟨i,rfl|rfl⟩ := h
  · exact chain_upper (p:=p) u w hz
  · exact chain_upper (p:=p) w u hz

theorem basis_in_pull (F : U (End m)) (i : Fin m) :
    pull F.val (F.back (End.basis i)) := by
  change Ordinary ((F.val*F.back) (End.basis i))
  rw [F.r,one_eval]
  exact ⟨unitVec i,(End.cast_basis i).symm⟩

theorem stable_conj (F : U (End m)) (f : End m) (hf : Stable f (pull F.val)) :
    F.val*f=End.integralMap (End.floorRows (F.val*f*F.back))*F.val := by
  have e : (E).IntEntry (F.val*f*F.back) :=
    (integral_basis_iff _).mpr (fun i=>hf _ (basis_in_pull F i))
  rw [integral_floor _ e,mul_assoc,F.l,mul_one]

include L in
theorem chart_lift (h : used v A) (F : U (End m)) (hf : pull F.val=A) :
    ∃ (s : Node m (count T)) (u : Arrow (End.encoding m) p s), u.unit=F := by
  subst A
  let s : Node m (count T) := (End.floorRows (F.val*(E).time p*F.back),
    fun i=>End.floorRows (F.val*(E).mark p i*F.back))
  have t : F.val*(E).time p=(E).time s*F.val := stable_conj F _ (used_stable h)
  refine ⟨s,⟨F,t,fun i=>stable_conj F _ (used_mark L h i),?_,?_⟩,rfl⟩
  · obtain ⟨k,e⟩ := v.forward
    refine ⟨k,?_⟩
    rw [←inter_pow t]
    exact (integral_basis_iff _).mpr
      (fun i=>used_lower h e (x:=End.basis i) ⟨unitVec i,(End.cast_basis i).symm⟩)
  · obtain ⟨k,e⟩ := v.backward
    exact ⟨k,(integral_basis_iff _).mpr (fun i=>used_upper h e (basis_in_pull F i))⟩

open OrderGraph.Normalization (scale)
attribute [local instance] Semiring.natCast Ring.intCast

theorem pull_neg (F : End m) {x : VecQ m} (hx : pull F x) : pull F (scale (-1) x) := by
  rw [pull,F.lin.mul]
  obtain ⟨z,e⟩ := hx
  rw [e]
  refine ⟨fun i=>-z i,?_⟩
  funext i; simp [scale,End.castVec]; grind

private theorem chain_add {F G t : End m} {i : Nat} {x y : VecQ m}
    (hx : chain t (pull F) (pull G) i x) (hy : chain t (pull F) (pull G) i y) :
    chain t (pull F) (pull G) i (plus x y) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hx
  obtain ⟨c,d,hc,hd,rfl⟩ := hy
  refine ⟨plus a c,plus b d,pull_closed _ ha hc,pull_closed _ hb hd,?_⟩
  rw [(t^i).lin.add]
  funext j; simp only [plus]; grind

private theorem chain_neg {F G t : End m} {i : Nat} {x : VecQ m}
    (hx : chain t (pull F) (pull G) i x) :
    chain t (pull F) (pull G) i (scale (-1) x) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hx
  refine ⟨_,_,pull_neg _ ha,pull_neg _ hb,?_⟩
  rw [(t^i).lin.mul]
  funext j; simp only [scale,plus]; grind

theorem used_add (h : used v A) {x y : VecQ m} (hx : A x) (hy : A y) :
    A (plus x y) := by
  obtain ⟨i,rfl|rfl⟩ := h <;> exact chain_add hx hy

theorem used_neg (h : used v A) {x : VecQ m} (hx : A x) : A (scale (-1) x) := by
  obtain ⟨i,rfl|rfl⟩ := h <;> exact chain_neg hx

open RationalLatticeBasis (denom compress expand_compress denom_ne_zero expand)

theorem ordinary_clear (R : End m) :
    ∃ d : Nat, 0<d ∧ ∀ x, Ordinary x→Ordinary (scale (d:Rat) (R x)) := by
  let gs := (List.finRange m).map fun i=>R (End.basis i)
  have dn : ∃ d : Nat, denom gs=(d:Rat) := ⟨_,rfl⟩
  obtain ⟨d,h⟩ := dn
  have pos : 0<d := by
    have ne := denom_ne_zero gs
    rw [h] at ne
    exact Nat.pos_of_ne_zero (fun e=>ne (by simp [e]))
  refine ⟨d,pos,?_⟩
  rw [←h]
  have z : (E).IntEntry (End.scalar (denom gs)*R) := by
    apply (integral_basis_iff _).mpr
    intro i
    have mem : R (End.basis i)∈gs := List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
    refine ⟨compress (denom gs) (R (End.basis i)),?_⟩
    funext j
    change denom gs * (R (End.basis i) j)=_
    rw [←congrFun (expand_compress gs mem) j]
    simp only [expand,End.castVec,←mul_assoc,Rat.mul_inv_cancel _ (denom_ne_zero _),one_mul]
  exact fun _ hx=>integral_preserves z hx

include L in
theorem used_clear (h : used v A) (R : End m) :
    ∃ d : Nat, 0<d ∧ ∀ x, A x→Ordinary (scale (d:Rat) (R x)) := by
  obtain ⟨k,e⟩ := v.backward
  obtain ⟨d,pos,z⟩ := ordinary_clear (R*L.unit.back^k)
  refine ⟨d,pos,?_⟩
  intro x hx
  have g : Ordinary (scale (d:Rat) (((R*L.unit.back^k)*L.unit.val^k) x)) :=
    z _ (used_upper h e hx)
  rwa [mul_assoc,pow_cancel L.unit.l,mul_one] at g

include L in
theorem used_full (h : used v A) :
    ∃ F : U (End m), ∀ x, Ordinary x → A (F.val x) := by
  obtain ⟨k,e⟩ := v.forward
  exact ⟨⟨L.unit.val^k,L.unit.back^k,pow_cancel L.unit.l k,pow_cancel L.unit.r k⟩,
    fun _ hx=>used_lower h e hx⟩

#print axioms chart_lift
#print axioms used_clear
#print axioms used_full
end SFTDimension.ClockTrace.Flex.Frame
