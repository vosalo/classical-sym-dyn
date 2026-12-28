import SFTDimension.FlexTransition

/-! A triangular short basis for any bounded-denominator superlattice
in rational coordinates. All arguments include the zero-dimensional case. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.CoordinateClearance FilteredRadical
open OrderGraph.Normalization (zero plus scale minus)
variable {m : Nat} {A : Lat m}

structure Super (A : Lat m) : Prop where
  ordinary : ∀ {x}, Ordinary x→A x
  add : ∀ {x y}, A x→A y→A (plus x y)
  neg : ∀ {x}, A x→A (scale (-1) x)
  clear : ∃ D : Nat, 0<D ∧ ∀ x, A x→Ordinary (scale (D:Rat) x)

namespace Super

theorem std (h : Super A) (i : Fin m) : A (End.basis i) :=
  h.ordinary ⟨unitVec i,(End.cast_basis i).symm⟩

theorem origin (h : Super A) : A zero :=
  h.ordinary ⟨fun _=>0, by funext i; simp [End.castVec,zero]⟩

structure Closed (A : Lat m) : Prop where
  origin : A zero
  add : ∀ {x y}, A x→A y→A (plus x y)
  neg : ∀ {x}, A x→A (scale (-1) x)

theorem closed (h : Super A) : Closed A := ⟨h.origin,h.add,h.neg⟩

theorem Closed.int (h : Closed A) {x} (hx : A x) (t : Int) : A (scale (t:Rat) x) := by
  have nat (n : Nat) : A (scale (n:Rat) x) := by
    induction n with
    | zero =>
      have e : scale ((0:Nat):Rat) x=zero := by funext i; simp [scale,zero]
      rw [e]; exact h.origin
    | succ n ih =>
      have e : scale ((n+1:Nat):Rat) x=plus (scale (n:Rat) x) x := by
        funext i; simp only [scale,plus,Rat.natCast_add]; grind
      rw [e]; exact h.add ih hx
  by_cases e : 0≤t
  · rw [←Int.toNat_of_nonneg e,Rat.intCast_natCast]
    exact nat _
  · have eq : scale (t:Rat) x=scale (-1) (scale ((-t).toNat:Rat) x) := by
      rw [←Rat.intCast_natCast,Int.toNat_of_nonneg (by omega),Rat.intCast_neg]
      funext i; simp only [scale]; grind
    rw [eq]; exact h.neg (nat _)

theorem sub (h : Super A) {x y} (hx : A x) (hy : A y) : A (minus x y) := by
  have e : minus x y=plus x (scale (-1) y) := by funext i; simp only [minus,plus,scale]; grind
  rw [e]; exact h.add hx (h.neg hy)

private theorem least (P : Nat→Prop) (n : Nat) (hn : P n) :
    ∃ k, P k ∧ ∀ j, P j→k≤j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ j, j<n ∧ P j
    · obtain ⟨j,hj,hp⟩ := h; exact ih j hj hp
    · exact ⟨n,hn,fun j hj=>Nat.le_of_not_gt (fun e=>h ⟨j,e,hj⟩)⟩

def Supported (x : VecQ m) (i : Fin m) := ∀ j, i<j→x j=0

theorem first (h : Super A) (i : Fin m) :
    ∃ w, A w ∧ Supported w i ∧ 0<w i ∧
      ∀ x, A x→Supported x i→0<x i→w i≤x i := by
  obtain ⟨D,hD,c⟩ := h.clear
  let P (k : Nat) := ∃ x, A x ∧ Supported x i ∧ 0<x i ∧ (D:Rat)*x i=(k:Rat)
  have pd : P D := by
    refine ⟨End.basis i,h.std i,fun j hj=>if_neg (by omega),?_,?_⟩ <;> simp [End.basis] <;> grind
  obtain ⟨k,⟨w,hw,sw,pw,ew⟩,lo⟩ := least P D pd
  refine ⟨w,hw,sw,pw,?_⟩
  intro x hx sx px
  obtain ⟨z,hz⟩ := c x hx
  have ez : (D:Rat)*x i=(z i:Rat) := congrFun hz i
  have pos := Rat.natCast_pos.mpr hD
  have zp : 0<z i := Rat.intCast_pos.mp (ez ▸ Rat.mul_pos pos px)
  have eq : (D:Rat)*x i=((z i).toNat:Rat) := by
    rw [←Rat.intCast_natCast (z i).toNat,Int.toNat_of_nonneg (by omega),ez]
  have low := lo (z i).toNat ⟨x,hx,sx,px,eq⟩
  apply Rat.not_lt.mp
  intro lt
  have a := Rat.mul_lt_mul_of_pos_left lt pos
  rw [eq,ew,Rat.natCast_lt_natCast] at a
  omega

structure Pivot (A : Lat m) (i : Fin m) (w : VecQ m) : Prop where
  mem : A w
  supp : Supported w i
  pos : 0<w i
  small : ∀ j, 0≤w j ∧ w j≤1
  least : ∀ x, A x→Supported x i→0<x i→w i≤x i

theorem bounded (h : Super A) (i : Fin m) : ∃ w, Pivot A i w := by
  obtain ⟨w,hw,sw,pw,lo⟩ := h.first i
  let z : Vec m := fun j=>if j<i then (w j).floor else 0
  let y := minus w (End.castVec z)
  have diag : y i=w i := by simp [y,minus,End.castVec,z]; grind
  have supp : Supported y i := by
    intro j hj
    simp [y,minus,End.castVec,z,sw j hj,show ¬j<i by omega]; grind
  refine ⟨y,h.sub hw (h.ordinary ⟨z,rfl⟩),supp,diag ▸ pw,?_,?_⟩
  · intro j
    by_cases e : j=i
    · subst j
      have u := lo _ (h.std i) (fun j hj=>if_neg (by omega)) (by simp [End.basis]; grind)
      rw [diag]; exact ⟨Rat.le_of_lt pw,by simpa [End.basis] using u⟩
    by_cases b : i<j
    · rw [supp j b]; grind
    have low := Rat.floor_le (w j)
    have hi := Rat.lt_floor_add_one (w j)
    rw [Rat.intCast_add,Rat.intCast_one] at hi
    simp only [y,minus,End.castVec,z,if_pos (show j<i by omega)]
    grind
  · rwa [diag]

theorem eliminate (h : Super A) {i : Fin m} {w} (p : Pivot A i w) {x}
    (hx : A x) (sx : Supported x i) :
    ∃ k : Int, A (minus x (scale (k:Rat) w)) ∧
      ∀ j, i≤j→minus x (scale (k:Rat) w) j=0 := by
  let k := (x i/w i).floor
  let y := minus x (scale (k:Rat) w)
  have hy : A y := h.sub hx (h.closed.int p.mem k)
  have sy : Supported y i := by
    intro j hj
    simp only [y,minus,scale,p.supp j hj,sx j hj]; grind
  refine ⟨k,hy,?_⟩
  intro j hj
  by_cases e : j=i
  · subst j
    have low := Rat.mul_le_mul_of_nonneg_right (Rat.floor_le (x i/w i)) (Rat.le_of_lt p.pos)
    have hi := Rat.mul_lt_mul_of_pos_right (Rat.lt_floor_add_one (x i/w i)) p.pos
    rw [Rat.div_mul_cancel (Rat.ne_of_gt p.pos)] at low hi
    rw [Rat.intCast_add,Rat.intCast_one] at hi
    have a := p.least y hy sy
    simp only [y,minus,scale,k] at a ⊢
    grind
  · exact sy j (by omega)

theorem gen (h : Super A) (w : Fin m→VecQ m) (p : ∀ i, Pivot A i (w i))
    {x} (hx : A x) :
    ∃ z, End.ofRows w (End.castVec z)=x := by
  let F := End.ofRows w
  have aux (n : Nat) (hn : n≤m) (y : VecQ m) (hy : A y)
      (sy : ∀ j : Fin m, n≤j.val→y j=0) :
      ∃ z, F (End.castVec z)=y := by
    induction n generalizing y with
    | zero =>
      have e : End.castVec (fun _ : Fin m=>0)=zero := by funext j; simp [End.castVec,zero]
      exact ⟨fun _=>0,by rw [e,F.lin.zero]; funext j; exact (sy _ (by omega)).symm⟩
    | succ n ih =>
      let i : Fin m := ⟨n,by omega⟩
      obtain ⟨k,hk,eq⟩ := h.eliminate (p i) hy (fun j hj=>sy j hj)
      obtain ⟨z,hz⟩ := ih (by omega) _ hk (fun j hj=>eq j hj)
      have e : End.castVec (fun j=>z j+k*unitVec i j)=
          plus (End.castVec z) (scale (k:Rat) (End.basis i)) := by
        rw [←End.cast_basis]
        funext j; simp only [End.castVec,Rat.intCast_add,Rat.intCast_mul,plus,scale]
      have f : F (End.basis i)=w i := funext (End.entry_ofRows w i)
      refine ⟨fun j=>z j+k*unitVec i j,?_⟩
      rw [e,F.lin.add,F.lin.mul,hz,f]
      funext j; simp only [minus,plus,scale]; grind
  exact aux m (Nat.le_refl _) x hx (by intros; omega)

theorem Closed.compose (h : Closed A) (F : End m) (hF : ∀ i, A (F (End.basis i))) {x}
    (hx : Ordinary x) : A (F x) := by
  obtain ⟨z,rfl⟩ := hx
  have aux (n : Nat) (hn : n≤m) :
      A (F (fun j=>if j.val<n then (z j:Rat) else 0)) := by
    induction n with
    | zero =>
      have e : (fun j : Fin m=>if j.val<0 then (z j:Rat) else 0)=zero := by
        funext j; simp [zero]
      rw [e,F.lin.zero]; exact h.origin
    | succ n ih =>
      let i : Fin m := ⟨n,by omega⟩
      have e : (fun j : Fin m=>if j.val<n+1 then (z j:Rat) else 0)=
          plus (fun j=>if j.val<n then (z j:Rat) else 0) (scale (z i:Rat) (End.basis i)) := by
        funext j
        by_cases ij : i=j
        · subst j; simp [i,plus,scale,End.basis]; grind
        · have ne : j.val≠n := fun eq=>ij (Fin.ext eq.symm)
          by_cases lt : j.val<n
          · simp [lt,show j.val<n+1 by omega,ij,plus,scale,End.basis]; grind
          · simp [lt,show ¬j.val<n+1 by omega,ij,plus,scale,End.basis]; grind
      rw [e,F.lin.add,F.lin.mul]
      exact h.add (ih (by omega)) (h.int (hF i) _)
  simpa only [Fin.isLt,↓reduceIte,End.castVec] using aux m (Nat.le_refl _)

theorem basis (h : Super A) :
    ∃ F : U (End m), pull F.val=A ∧ (∀ i j, 0≤F.back.entry i j ∧ F.back.entry i j≤1) ∧
      (∀ i j, i<j→F.back.entry i j=0) ∧ (∀ i, 0<F.back.entry i i) := by
  obtain ⟨w,p⟩ := Classical.axiomOfChoice h.bounded
  let W := End.ofRows w
  obtain ⟨z,hz⟩ := Classical.axiomOfChoice (fun i=>h.gen w p (h.std i))
  let G := End.ofRows (fun i=>End.castVec (z i))
  have wg : W*G=1 := by
    apply End.eq_basis
    intro i j
    have e : G (End.basis i)=End.castVec (z i) := funext (End.entry_ofRows _ i)
    change W (G (End.basis i)) j=(1:End m) (End.basis i) j
    rw [e,one_eval]
    exact congrFun (hz i) j
  have gw := End.direct_finite G W wg
  have b (i : Fin m) : W (End.basis i)=w i := funext (End.entry_ofRows w i)
  refine ⟨⟨G,W,wg,gw⟩,?_,?_,?_,?_⟩
  · change pull G=A
    funext x; apply propext
    constructor
    · intro hx
      have t : A ((W*G) x) := h.closed.compose W (by intro i; rw [b]; exact (p i).mem) hx
      rwa [wg,one_eval] at t
    · intro hx
      obtain ⟨u,hu⟩ := h.gen w p hx
      refine ⟨u,?_⟩
      rw [←hu]
      change (G*W) (End.castVec u)=End.castVec u
      rw [gw,one_eval]
  · intro i j; change 0≤W (End.basis i) j ∧ W (End.basis i) j≤1
    rw [b]; exact (p i).small _
  · intro i j hij; change W (End.basis i) j=0
    rw [b]; exact (p i).supp _ hij
  · intro i; change 0<W (End.basis i) i
    rw [b]; exact (p i).pos

#print axioms basis
end Super
end SFTDimension.ClockTrace.Flex.Frame
