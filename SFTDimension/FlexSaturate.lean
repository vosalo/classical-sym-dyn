import SFTDimension.FlexTriangular
import SFTDimension.FlexMetric

/-! Saturation with the graph's stated length bound, in the coordinates
of any given independent short family. No index estimate is required. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.FibreOperations OrderGraph.LocalizedCornerReadout
open OrderGraph.CoordinateClearance Signed FilteredRadical ShortLayer
open OrderGraph.Normalization (zero plus scale minus)
variable {n m : Nat} {T : Setup n} {a : RingQ T} {p q : Node m (count T)}
variable (L : Frame T a p) {v : Arrow (End.encoding m) p q} {A : Lat m}

include L in
theorem used_closed (h : used v A) : Super.Closed A := by
  obtain ⟨U,hu⟩ := L.used_full h
  have z : Ordinary (zero : VecQ m) := ⟨fun _=>0,by funext i; simp [zero,End.castVec]⟩
  exact ⟨by simpa only [U.val.lin.zero] using hu _ z,used_add h,used_neg h⟩

include L in
theorem used_super (h : used v A) {F : U (End m)} (inc : ∀ i,A (F.back (End.basis i))) :
    Super (fun x=>A (F.back x)) := by
  obtain ⟨D,pD,c⟩ := L.used_clear h F.val
  refine ⟨fun hx=>(L.used_closed h).compose F.back inc hx,?_,?_,D,pD,?_⟩
  · intro x y hx hy
    rw [F.back.lin.add]; exact used_add h hx hy
  · intro x hx
    rw [F.back.lin.mul]; exact used_neg h hx
  · intro x hx
    simpa only [unit_val] using c (F.back x) hx

include L in
theorem saturate_coordinates (h : used v A) {F : U (End m)} (inc : ∀ i,A (F.back (End.basis i))) :
    ∃ G : U (End m), pull G.val=A ∧
      (∀ i j, 0≤(F.val*G.back).entry i j ∧ (F.val*G.back).entry i j≤1) ∧
      (∀ i j, i<j→(F.val*G.back).entry i j=0) ∧ (∀ i, 0<(F.val*G.back).entry i i) := by
  obtain ⟨U,hU,b,t,p⟩ := (L.used_super h inc).basis
  let G : FilteredRadical.U (End m) := ⟨U.val*F.val,F.back*U.back,by
    rw [mul_assoc,←mul_assoc U.back,U.l,one_mul,F.l],by
    rw [mul_assoc,←mul_assoc F.val,F.r,one_mul,U.r]⟩
  have e : F.val*G.back=U.back := by
    change F.val*(F.back*U.back)=U.back
    rw [←mul_assoc,F.r,one_mul]
  refine ⟨G,?_,by rw [e]; exact b,by rw [e]; exact t,by rw [e]; exact p⟩
  funext x
  change pull U.val (F.val x)=A x
  rw [hU]; exact congrArg A (unit_back F x)

theorem gauge_scale_nonneg (g : Gauge m) {q : Rat} (hq : 0≤q) (x : VecQ m) :
    g.len (scale q x) = q*g.len x := by
  have he : q=(q.num:Rat)/(q.den:Rat) := by
    rw [←Rat.intCast_natCast,←Rat.divInt_eq_div,Rat.num_divInt_den]
  have pos := Rat.natCast_pos.mpr q.den_pos
  have de : (q.den:Rat)*q=(q.num:Rat) := by
    rw [Rat.mul_comm]
    exact (congrArg (fun r : Rat=>r*(q.den:Rat)) he).trans (Rat.div_mul_cancel (Rat.ne_of_gt pos))
  have e : (q.den:Int) • scale q x = q.num • x := by
    funext j
    change ((q.den:Int):Rat)*(q*x j)=(q.num:Rat)*x j
    rw [Rat.intCast_natCast,←Rat.mul_assoc,de]
  have t := congrArg g.len e
  rw [g.scale,g.scale,nsmul_eq_natCast_mul,nsmul_eq_natCast_mul] at t
  have u : (q.num.natAbs:Rat)=(q.num:Rat) := by
    have := Rat.num_nonneg.mpr hq
    rw [←Rat.intCast_natCast,show (q.num.natAbs:Int)=q.num by omega]
  rw [u,←de,Rat.mul_assoc] at t
  have refl {a b : Rat} (h : a=b) : a ≤ b := h ▸ Std.le_refl a
  exact Rat.le_antisymm (Rat.le_of_mul_le_mul_left (refl t) pos)
    (Rat.le_of_mul_le_mul_left (refl t.symm) pos)

theorem Short.box {F : U (End m)} {g : Gauge m} {b : Nat} (short : Short F b g)
    (x : VecQ m) (box : ∀ i, 0≤x i ∧ x i≤1) :
    g.len (F.back x) ≤ (m:Rat)*(b:Rat) := by
  have aux (n : Nat) (hn : n≤m) :
      g.len (F.back (fun j=>if j.val<n then x j else 0)) ≤ (n:Rat)*(b:Rat) := by
    induction n with
    | zero =>
      have e : (fun j : Fin m=>if j.val<0 then x j else 0)=zero := by
        funext j; simp [zero]
      rw [e,F.back.lin.zero]
      change g.len 0 ≤ _
      rw [g.zero]; simp; grind
    | succ n ih =>
      let i : Fin m := ⟨n,by omega⟩
      have e : (fun j : Fin m=>if j.val<n+1 then x j else 0)=
          plus (fun j=>if j.val<n then x j else 0) (scale (x i) (End.basis i)) := by
        funext j
        by_cases ij : i=j
        · subst j; simp [i,plus,scale,End.basis]; grind
        · have ne : j.val≠n := fun eq=>ij (Fin.ext eq.symm)
          by_cases lt : j.val<n
          · simp [lt,show j.val<n+1 by omega,ij,plus,scale,End.basis]; grind
          · simp [lt,show ¬j.val<n+1 by omega,ij,plus,scale,End.basis]; grind
      rw [e,F.back.lin.add,F.back.lin.mul]
      apply Rat.le_trans (g.tri _ _)
      rw [gauge_scale_nonneg g (box i).1,Rat.natCast_add]
      have h := Rat.mul_le_mul_of_nonneg_right (box i).2 (g.nonneg (F.back (End.basis i)))
      have := short i
      have := ih (by omega)
      grind
  simpa only [Fin.isLt,↓reduceIte] using aux m (Nat.le_refl _)

include L in
theorem saturate (h : used v A) {F : U (End m)} (inc : ∀ i,A (F.back (End.basis i)))
    {g : Gauge m} {b : Nat} (short : Short F b g) :
    ∃ G : U (End m), pull G.val=A ∧ Short G ((m+1)*b) g := by
  obtain ⟨G,e,box,_⟩ := L.saturate_coordinates h inc
  refine ⟨G,e,?_⟩
  intro i
  have t := short.box (F.val (G.back (End.basis i))) (box i)
  rw [unit_back] at t
  rw [Rat.natCast_mul]
  exact Rat.le_trans t (Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (by omega)) Rat.natCast_nonneg)

#print axioms saturate
end SFTDimension.ClockTrace.Flex.Frame
