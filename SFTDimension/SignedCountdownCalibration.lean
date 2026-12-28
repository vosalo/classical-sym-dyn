import SFTDimension.SignedWalkBack

/-! A common presentation's weighted base vectors suffice for testing
the eventual normalized equality of any two signed paths; private
countdown tick generators need no extra hypotheses. -/
namespace SFTDimension.Signed
open Countdown Countdown.CutStrip
variable {d e : Nat}

def StageEq (A : ZMat d d) (k : Nat) (x : Vec d) (l : Nat) (y : Vec d) : Prop :=
  ∃ t : Nat,k≤t∧l≤t∧A.iter (t-k) x=A.iter (t-l) y

theorem StageEq.later {A : ZMat d d} {k l t : Nat} {x y : Vec d}
    (hk : k≤t) (hl : l≤t) (h : A.iter (t-k) x=A.iter (t-l) y)
    (s : Nat) (hs : t≤s) :
    A.iter (s-k) x=A.iter (s-l) y := by
  rw [show s-k=(t-k)+(s-t) by omega,show s-l=(t-l)+(s-t) by omega,
    Transport.iter_add,Transport.iter_add,h]

theorem StageEq.all_later {A : ZMat d d} {k l : Nat} {x y : Vec d}
    (h : StageEq A k x l y) :
    ∃ t : Nat, k≤t∧l≤t∧∀ s≥t,A.iter (s-k) x=A.iter (s-l) y := by
  obtain ⟨t,hk,hl,h⟩:=h
  exact ⟨t,hk,hl,fun s hs=>later hk hl h s hs⟩

theorem StageEq.refl (A : ZMat d d) (k : Nat) (x : Vec d) : StageEq A k x k x :=
  ⟨k,Nat.le_refl _,Nat.le_refl _,rfl⟩

theorem StageEq.symm {A : ZMat d d} {k l : Nat} {x y : Vec d}
    (h : StageEq A k x l y) : StageEq A l y k x := by
  obtain ⟨t,hk,hl,h⟩:=h; exact ⟨t,hl,hk,h.symm⟩

theorem StageEq.trans {A : ZMat d d} {k l m : Nat} {x y z : Vec d}
    (h : StageEq A k x l y) (g : StageEq A l y m z) : StageEq A k x m z := by
  obtain ⟨t,hk,hl,h⟩:=h.all_later
  obtain ⟨u,hl',hm,g⟩:=g.all_later
  exact ⟨t+u,by omega,by omega,(h _ (by omega)).trans (g _ (by omega))⟩

theorem StageEq.plus {A : ZMat d d} {k l : Nat} {x y z w : Vec d}
    (h : StageEq A k x l y) (g : StageEq A k z l w) :
    StageEq A k (fun i=>x i+z i) l (fun i=>y i+w i) := by
  obtain ⟨t,hk,hl,h⟩:=h.all_later
  obtain ⟨u,_,_,g⟩:=g.all_later
  refine ⟨t+u,by omega,by omega,?_⟩
  funext i; rw [(A.iter _).add,(A.iter _).add,h _ (by omega),g _ (by omega)]

theorem StageEq.neg {A : ZMat d d} {k l : Nat} {x y : Vec d}
    (h : StageEq A k x l y) : StageEq A k (fun i=>-x i) l (fun i=>-y i) := by
  obtain ⟨t,hk,hl,h⟩:=h
  refine ⟨t,hk,hl,?_⟩
  funext i; rw [(A.iter _).neg,(A.iter _).neg,h]

theorem StageEq.delay {A : ZMat d d} {k l : Nat} {x y : Vec d}
    (h : StageEq A k x l y) (s : Nat) : StageEq A (k+s) x (l+s) y := by
  obtain ⟨t,hk,hl,h⟩:=h
  exact ⟨t+s,by omega,by omega,by simpa only [show t+s-(k+s)=t-k by omega,show t+s-(l+s)=t-l by omega] using h⟩

theorem StageEq.advance {A : ZMat d d} (k s : Nat) (x : Vec d) :
    StageEq A (k+s) (A.iter s x) k x := by
  refine ⟨k+s,by omega,by omega,?_⟩
  simp only [Nat.sub_self,Nat.add_sub_cancel_left]; rfl

theorem StageEq.walk {A : ZMat d d} {B : ZMat e e} {P : ZMat d e} {r k l : Nat}
    (p : Walk A B P r) {x y : Vec d} (h : StageEq A k x l y) :
    StageEq B (k+r) (P x) (l+r) (P y) := by
  obtain ⟨t,hk,hl,h⟩:=h
  refine ⟨t+r,by omega,by omega,?_⟩
  rw [show t+r-(k+r)=t-k by omega,show t+r-(l+r)=t-l by omega,←walk_iter p,←walk_iter p,h]

theorem StageEq.cancelAdvance {A : ZMat d d} {k l : Nat} {x y : Vec d} (s : Nat)
    (h : StageEq A k (A.iter s x) l (A.iter s y)) : StageEq A k x l y := by
  obtain ⟨t,hk,hl,h⟩:=h
  refine ⟨t+s,by omega,by omega,?_⟩
  rw [show t+s-k=s+(t-k) by omega,show t+s-l=s+(t-l) by omega,
    Transport.iter_add,Transport.iter_add,h]

theorem coordinate_countdown {d H : Nat} (pos : 0<H) (M : Table d) (i : Fin d) (h : Fin H) :
    (clock pos M).iter h.val (unitVec (coord i h))=unitVec (base pos i) := by
  induction k : h.val using Nat.strongRecOn generalizing h with
  | ind k ih =>
    by_cases q:h.val=0
    · have he : h=(⟨0,pos⟩ : Fin H):=Fin.ext q
      rw [←k,q,he]; rfl
    · let g : Fin H := ⟨h.val-1,by omega⟩
      have e : h.val=h.val-1+1 := by omega
      rw [←k,e]
      change clock pos M ((clock pos M).iter (h.val-1) (unitVec (coord i h)))=_
      rw [←(clock pos M).turn,clock_internal pos M i h (by omega)]
      exact ih g.val (by dsimp [g]; omega) g rfl

theorem StageEq.from_base {d H e k l : Nat} (pos : 0<H) (M : Table d)
    {B : ZMat e e} {P Q : ZMat (d*H) e} (p : Walk (clock pos M) B P k)
    (q : Walk (clock pos M) B Q l)
    (base_eq : ∀ i : Fin d, StageEq B k (P (unitVec (base pos i))) l (Q (unitVec (base pos i)))) :
    ∀ x,StageEq B k (P x) l (Q x) := by
  intro x; induction x using vec_ind with
  | hz=>rw [P.zero,Q.zero]; exact ⟨k+l,by omega,by omega,by simp⟩
  | he i =>
    have eq := base_eq (chain pos i)
    have h := coordinate_countdown pos M (chain pos i) (TwoTailBoundary.second pos i)
    change (clock pos M).iter (level pos i) (unitVec (TwoTailBoundary.pair (TwoTailBoundary.first pos i) (TwoTailBoundary.second pos i)))=_ at h
    rw [TwoTailBoundary.pair_split pos i] at h
    change (clock pos M).iter (level pos i) (unitVec i)=unitVec (base pos (chain pos i)) at h
    rw [←h,walk_iter p,walk_iter q] at eq
    exact cancelAdvance (level pos i) eq
  | ha x y hx hy =>
    have h : P (fun i=>x i+y i)=fun i=>P x i+P y i := funext (P.add _ _)
    have g : Q (fun i=>x i+y i)=fun i=>Q x i+Q y i := funext (Q.add _ _)
    rw [h,g]; exact hx.plus hy
  | hn x hx =>
    have h : P (fun i=>-x i)=fun i=>-P x i := funext (P.neg _)
    have g : Q (fun i=>-x i)=fun i=>-Q x i := funext (Q.neg _)
    rw [h,g]; exact hx.neg

theorem Walk.independent_base {d H e k l n : Nat} (pos : 0<H) (M : Table d)
    {B : ZMat e e} {P Q : ZMat (d*H) e} (p : Walk (clock pos M) B P k)
    (q : Walk (clock pos M) B Q l) (hn : 0<n)
    (base_eq : ∀ i : Fin d, StageEq B k (P (unitVec (base pos i))) l (Q (unitVec (base pos i)))) :
    p.value n=q.value n := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have every := StageEq.from_base pos M p q base_eq
  let choose (i : Fin (d*H)) := Classical.choose ((every (unitVec i)).all_later)
  have spec (i : Fin (d*H)) := Classical.choose_spec ((every (unitVec i)).all_later)
  let t:=k+l+((List.finRange (d*H)).map choose).sum
  have bound (i : Fin (d*H)) : choose i≤t := by
    have mem : choose i∈(List.finRange (d*H)).map choose := List.mem_map.mpr ⟨i,by simp,rfl⟩
    have h (u : Nat) (L : List Nat) (m : u∈L) : u≤L.sum := by
      induction L with
      | nil=>simp at m
      | cons x L ih=>
        simp at m
        rcases m with e|m
        · simp only [List.sum_cons]; omega
        · have := ih m
          simp only [List.sum_cons]; omega
    dsimp [t]; have := h _ _ mem; omega
  apply p.independent q (t-k) (t-l) (by dsimp [t]; omega)
  have eq : P.mul (B.iter (t-k)) = Q.mul (B.iter (t-l)) := by
    apply LateShear.zmat_ext; intro i j
    exact congrFun ((spec i).2.2 t (bound i)) j
  exact fun x=>congrArg (fun (R : ZMat (d*H) e)=>R x) eq

#print axioms Walk.independent_base
end SFTDimension.Signed
