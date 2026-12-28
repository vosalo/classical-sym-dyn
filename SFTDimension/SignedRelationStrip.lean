import SFTDimension.SignedTailStrip

/-! Removal of the temporary comparison tail at both endpoints.
The resulting full signed walk on equally padded clocks has a
checked eventual identity action on the original board. Specifically,
after the inverse-time delay a and an additional a ticks, its product
is exactly the target clock's 2a-th power. This accounts for all
inverse-time offsets on the backwards introduction of the tail. -/
namespace SFTDimension.Signed.RelationStrip
open RelationTail TailStrip Countdown.RightRoot

variable {d a : Nat}

def advance (a : Nat) : ZMat a a where
  act x h := if q:h.val+1<a then x ⟨h.val+1,q⟩ else 0
  add x y h := by split <;> rfl

theorem tail_advance (a : Nat) : tailClock a=advance a := by
  apply LateShear.zmat_ext
  intro h t
  rw [tail_entry]
  change (if h.val=t.val+1 then 1 else 0)=(if q:t.val+1<a then unitVec h ⟨t.val+1,q⟩ else 0)
  by_cases q:t.val+1<a
  · rw [dif_pos q,unitVec]
    have he : h.val=t.val+1 ↔ h=(⟨t.val+1,q⟩ : Fin a) := by constructor; intro e; exact Fin.ext e; intro e; exact congrArg Fin.val e
    simp only [he]
  · rw [dif_neg q,if_neg (by omega)]

theorem tail_iter (a k : Nat) (x : Vec a) (h : Fin a) :
    (tailClock a).iter k x h=if q:h.val+k<a then x ⟨h.val+k,q⟩ else 0 := by
  induction k generalizing h with
  | zero=>rw [dif_pos (by omega)]; rfl
  | succ k ih=>
    change tailClock a ((tailClock a).iter k x) h=_
    rw [show tailClock a ((tailClock a).iter k x) h=advance a ((tailClock a).iter k x) h by rw [←tail_advance]]
    change (if q:h.val+1<a then (tailClock a).iter k x ⟨h.val+1,q⟩ else 0)=_
    by_cases q:h.val+1<a
    · rw [dif_pos q,ih]
      have eq : h.val+1+k=h.val+(k+1) := by omega
      simp only [eq]
    · rw [dif_neg q,dif_neg (by omega)]

theorem tail_nil (a : Nat) (x : Vec a) : (tailClock a).iter a x=fun _=>0 := by
  funext h; rw [tail_iter,dif_neg (by omega)]

theorem target_comm (A : ZMat d d) (U : ZMat d a) (D : ZMat a d)
    (comm : ∀ y,A (D y)=D (tailClock a y)) (kill : ∀ y,U (D y)=fun _=>0) :
    ∀ y,target A U D (D y)=D (tailClock a y) := by
  intro y; funext i
  change A (D y) i+D (U (D y)) i=_
  rw [kill,D.zero,Int.add_zero,comm]

theorem target_nil (A : ZMat d d) (U : ZMat d a) (D : ZMat a d)
    (comm : ∀ y,A (D y)=D (tailClock a y)) (kill : ∀ y,U (D y)=fun _=>0) :
    ∀ y,(target A U D).iter a (D y)=fun _=>0 := by
  have eq (k : Nat) (y : Vec a) : (target A U D).iter k (D y)=D ((tailClock a).iter k y) := by
    induction k with
    | zero=>rfl
    | succ k ih=>
      change target A U D ((target A U D).iter k (D y))=D (tailClock a ((tailClock a).iter k y))
      rw [ih,target_comm A U D comm kill]
  intro y; rw [eq,tail_nil,D.zero]

theorem target_agrees (A : ZMat d d) (U : ZMat d a) (D : ZMat a d)
    (comm : ∀ y,A (D y)=D (tailClock a y)) (kill : ∀ y,U (D y)=fun _=>0)
    (k : Nat) (x : Vec d) :
    (target A U D).iter a (A.iter k x)=(target A U D).iter (a+k) x := by
  let B:=target A U D
  have one (x : Vec d) : B.iter a (A x)=B.iter (a+1) x := by
    have e : B.iter a (B x)=B.iter a (A x) := by
      funext i
      change B.iter a (fun i=>A x i+D (U x) i) i=B.iter a (A x) i
      rw [(B.iter a).add,target_nil A U D comm kill,Int.add_zero]
    exact e.symm.trans (B.turn a x)
  induction k with
  | zero=>rfl
  | succ k ih=>
    change B.iter a (A (A.iter k x))=B.iter (a+(k+1)) x
    rw [one]
    change B (B.iter a (A.iter k x))=B (B.iter (a+k) x)
    exact congrArg B.act ih

theorem pad_first_iter (A : ZMat d d) (k : Nat) (x : Vec (d+a)) :
    first ((TailStrip.pad A a).iter k x)=A.iter k (first x) := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    change first (TailStrip.pad A a ((TailStrip.pad A a).iter k x))=A (A.iter k (first x))
    rw [show first (TailStrip.pad A a ((TailStrip.pad A a).iter k x))=A (first ((TailStrip.pad A a).iter k x)) from ext_first _ _ _ _,ih]

theorem pad_last_iter (A : ZMat d d) (k : Nat) (positive : 0<k) (x : Vec (d+a)) :
    last ((TailStrip.pad A a).iter k x)=fun _=>0 := by
  cases k with
  | zero=>omega
  | succ k=>
    change last (TailStrip.pad A a ((TailStrip.pad A a).iter k x))=fun _=>0
    change last (extension A (zeroMat d a) (zeroMat a a) ((TailStrip.pad A a).iter k x))=fun _=>0
    change last (join (A (first _)) (fun h=>zeroMat d a (first _) h+zeroMat a a (last _) h))=fun _=>0
    rw [last_join]; rfl

def castLag {d e k l : Nat} {A : ZMat d d} {B : ZMat e e} {R : ZMat d e}
    (eq : k=l) (w : Walk A B R k) : Walk A B R l := eq ▸ w

def castEnds {d e k : Nat} {A A' : ZMat d d} {B B' : ZMat e e} {R : ZMat d e}
    (a : A=A') (b : B=B') (w : Walk A B R k) : Walk A' B' R k := a ▸ b ▸ w

@[simp] theorem cast_value {d e k : Nat} {A A' : ZMat d d} {B B' : ZMat e e} {R : ZMat d e}
    (a : A=A') (b : B=B') (w : Walk A B R k) (n : Nat) : (castEnds a b w).value n=w.value n := by
  subst A'; subst B'; rfl

/-- The complete same-rank signed right comparison, with the temporary
tail deleted. No assumption of existence of a matching dimension
isomorphism is made: the eventual identity formula is proved. -/
theorem strip_compare (A : ZMat d d) (U : ZMat d a) (D : ZMat a d)
    (ha : 0<a) (comm : ∀ y,A (D y)=D (tailClock a y)) (kill : ∀ y,U (D y)=fun _=>0)
    (costs : ∀ n : Nat,0<n → n<a → cost (shear D) (returnFactor A U (tailClock a) D) n=0) :
    ∃ (P : ZMat (d+a) (d+a)) (w : Walk (TailStrip.pad A a) (TailStrip.pad (target A U D) a) P a),
      (∀ x,(TailStrip.pad (target A U D) a).iter a (P x)=(TailStrip.pad (target A U D) a).iter (a+a) x) ∧
      ∀ n : Nat,0<n → n<a→w.value n=0 := by
  let B := target A U D
  obtain ⟨R,S,w,v,hr,hs,cs⟩ := strip_from A U 0 (Nat.zero_le _)
  obtain ⟨R',S',w',v',hr',hs',cs'⟩ := strip_from B U 0 (Nat.zero_le _)
  -- Re-index both strip witnesses at their true endpoint matrices.
  let v₀ : Walk (stage A U a) (stage A U 0) S a := castLag (Nat.sub_zero a) v
  let vA := castEnds (stage_full A U) (stage_zero A U) v₀
  let wB := castEnds (stage_zero B U) (stage_full B U) w'
  let mid := RelationTail.walk A U (tailClock a) D comm kill
  let q : Walk (TailStrip.pad A a) (TailStrip.pad B a) ((S.mul (shear D)).mul R') ((a+0)+0) := (vA.comp mid).comp wB
  refine ⟨_,q,?_,?_⟩
  · intro x
    let y := (S.mul (shear D)).mul R' x
    apply funext
    intro j
    cases j using Fin.addCases with
    | left j =>
      have e : first y=fun k=>A.iter a (first x) k+D (last (S x)) k := by
        change first (R' (shear D (S x)))=_
        rw [(hr' _).1]
        unfold shear
        rw [first_join,hs,Nat.sub_zero]
      change first ((TailStrip.pad B a).iter a y) j=first ((TailStrip.pad B a).iter (a+a) x) j
      rw [pad_first_iter,pad_first_iter,e,(B.iter a).add,target_nil A U D comm kill,Int.add_zero,target_agrees A U D comm kill]
    | right h =>
      change last ((TailStrip.pad B a).iter a y) h=last ((TailStrip.pad B a).iter (a+a) x) h
      rw [pad_last_iter B a ha,pad_last_iter B (a+a) (by omega)]
  · intro n hn le
    have hm := costs n hn le
    have h₁ := (cs n hn).2
    have h₂ := (cs' n hn).1
    have evA : vA.value n=v.value n := by unfold vA v₀; rw [cast_value]; rfl
    have ewB : wB.value n=w'.value n := by unfold wB; rw [cast_value]
    change ((vA.value n+cost (shear D) (returnFactor A U (tailClock a) D) n)%n+wB.value n)%n=0
    rw [evA,ewB,h₁,h₂,hm]; simp


open Countdown

/-- A weighted right root now acts on the common reflected countdown
clock, not on unrelated endpoint comparison tails. Its auxiliary
slots are isolated at both endpoints. -/
theorem right_root_stripped {d H a : Nat} (pos : 0<H) (fit : a≤H) (ha : 0<a)
    {M : Table d} (bounded : WindowBound M H a) {i j : Fin d} (ne : i≠j) :
    ∃ (P : ZMat (d*H+a) (d*H+a))
      (w : Walk (TailStrip.pad (clock pos M) a)
        (TailStrip.pad (clock pos (update M i j a)) a) P a),
      (∀ x,(TailStrip.pad (clock pos (update M i j a)) a).iter a (P x)=
        (TailStrip.pad (clock pos (update M i j a)) a).iter (a+a) x) ∧
      ∀ n : Nat,0<n → n<a→w.value n=0 := by
  rw [←exact_target pos fit ha M i j]
  let A:=clock pos M
  let U:=entrance pos a j
  let K:=tailClock a
  let D:=relations pos fit M i
  apply strip_compare A U D ha (commutes pos fit bounded i) (kill pos fit M ne)
  intro n hn le
  apply comparison_cost A U K D (level pos) (base pos j) hn
    (clock_slow pos M) ?_ (level_base pos j) ?_ (support_relation pos fit M ne) (support_shifted pos fit M ne)
  · intro u h p
    change (entrance pos a j).entry u h≠0 at p
    rw [entrance_entry] at p
    split at p
    next q => exact ⟨q.1,by omega⟩
    next q => contradiction
  · intro h t p
    change (tailClock a).entry h t≠0 at p
    rw [tail_entry] at p
    split at p <;> simp_all

end SFTDimension.Signed.RelationStrip

#print axioms SFTDimension.Signed.RelationStrip.strip_compare

#print axioms SFTDimension.Signed.RelationStrip.right_root_stripped
