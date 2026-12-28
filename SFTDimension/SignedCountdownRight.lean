import SFTDimension.SignedCountdown

/-! Concrete right multiplication of a weighted relation matrix
I - M(t) by I + t^a E_ij. The comparison is one exact signed edge
between two countdown clocks with the same temporary nilpotent tail.
Its low SG is zero and its row map fixes the entire original board,
not just the base coordinates. -/
namespace SFTDimension.Signed.Countdown.RightRoot
open RelationTail Countdown

variable {d H a n : Nat}

def tailClock (a : Nat) : ZMat a a := ZMat.ofRows fun h t=>if h.val=t.val+1 then 1 else 0

@[simp] theorem tail_entry (a : Nat) (h t : Fin a) : (tailClock a).entry h t=if h.val=t.val+1 then 1 else 0 := ZMat.entry_ofRows _ _ _

theorem tail_row (h : Fin a) : tailClock a (unitVec h)=if hp:0<h.val then unitVec (⟨h.val-1,by omega⟩ : Fin a) else fun _=>0 := by
  funext t
  change (tailClock a).entry h t=_
  rw [tail_entry]
  by_cases hp : 0<h.val
  · rw [dif_pos hp,unitVec]
    have eq : h.val=t.val+1 ↔ (⟨h.val-1,by omega⟩ : Fin a)=t := by
      constructor
      · intro e; apply Fin.ext; simp; omega
      · intro e; have q:=congrArg Fin.val e; simp at q; omega
    simp only [eq]
  · rw [dif_neg hp,if_neg (by omega)]

def entrance (pos : 0<H) (a : Nat) (j : Fin d) : ZMat (d*H) a where
  act x h := if h.val+1=a then x (base pos j) else 0
  add x y h := by split <;> rfl

@[simp] theorem entrance_entry (pos : 0<H) (j : Fin d) (v : Index d H) (h : Fin a) :
    (entrance pos a j).entry v h=if v=base pos j ∧ h.val+1=a then 1 else 0 := by
  change (if h.val+1=a then unitVec v (base pos j) else 0)=_
  by_cases q:h.val+1=a <;> simp [q,unitVec]

def relationRow (pos : 0<H) (fit : a≤H) (M : Table d) (i : Fin d) (h : Fin a) : Vec (d*H) :=
    fun v=>shift pos (h.val+1) (row pos M i) v-unitVec (coord i (h.castLE fit)) v

def relations (pos : 0<H) (fit : a≤H) (M : Table d) (i : Fin d) : ZMat a (d*H) :=
    ZMat.ofRows (relationRow pos fit M i)

@[simp] theorem relation_entry (pos : 0<H) (fit : a≤H) (M : Table d) (i : Fin d) (h : Fin a) (v : Index d H) :
  (relations pos fit M i).entry h v=relationRow pos fit M i h v := ZMat.entry_ofRows _ _ _

theorem relation_basis (pos : 0<H) (fit : a≤H) (M : Table d) (i : Fin d) (h : Fin a) :
    relations pos fit M i (unitVec h)=relationRow pos fit M i h := funext (relation_entry pos fit M i h)

theorem relation_shift (pos : 0<H) (fit : a≤H) {M : Table d}
    (bounded : WindowBound M H a) (i : Fin d) (h : Fin a) :
    clock pos M (relationRow pos fit M i h) =
      if hp:0<h.val then relationRow pos fit M i (⟨h.val-1,by omega⟩ : Fin a) else fun _=>0 := by
  have shiftE := congrArg (fun T : ZMat (d*H) (d*H)=>T (row pos M i)) (clock_shift pos M h.val)
  change clock pos M (shift pos (h.val+1) (row pos M i))=
    shift pos h.val (window pos (h.val+1) (row pos M i)) at shiftE
  rw [row_window pos bounded (by have := h.isLt; omega)] at shiftE
  funext v
  have add := (clock pos M).add (shift pos (h.val+1) (row pos M i)) (fun k=>-unitVec (coord i (h.castLE fit)) k) v
  unfold relationRow
  change clock pos M (fun k=>shift pos (h.val+1) (row pos M i) k-unitVec (coord i (h.castLE fit)) k) v = _
  simp only [Int.sub_eq_add_neg,add,(clock pos M).neg,shiftE]
  by_cases hp : 0<h.val
  · rw [dif_pos hp,clock_internal pos M i (h.castLE fit) hp]
    have e : ((⟨h.val-1,by omega⟩ : Fin a).castLE fit) = (⟨h.val-1,by omega⟩ : Fin H) := Fin.ext rfl
    rw [e]
    have k : h.val-1+1=h.val := by omega
    rw [k]
    rfl
  · rw [dif_neg hp]
    have hv : h.val=0 := by omega
    have e : coord i (h.castLE fit)=base pos i := congrArg (coord i) (Fin.ext hv)
    rw [e,hv,shift_zero]
    unfold row
    omega

 theorem commutes (pos : 0<H) (fit : a≤H) {M : Table d} (bounded : WindowBound M H a) (i : Fin d) :
    ∀ y, clock pos M (relations pos fit M i y)=relations pos fit M i (tailClock a y) := by
  have eq : (relations pos fit M i).mul (clock pos M) = (tailClock a).mul (relations pos fit M i) := by
    apply LateShear.zmat_ext
    intro h v
    change clock pos M (relations pos fit M i (unitVec h)) v=relations pos fit M i (tailClock a (unitVec h)) v
    rw [relation_basis,relation_shift pos fit bounded,tail_row]
    split
    · rw [relation_basis]
    · rw [ZMat.zero]
  exact fun y=>congrArg (fun T : ZMat a (d*H)=>T y) eq

theorem support_relation (pos : 0<H) (fit : a≤H) (M : Table d) {i j : Fin d} (ne : i≠j)
    (h : Fin a) (v : Index d H) (nz : (relations pos fit M i).entry h v≠0) :
    h.val≤level pos v ∧ v≠base pos j := by
  rw [relation_entry] at nz
  constructor
  · by_cases q : h.val≤level pos v
    · exact q
    · exfalso; apply nz
      unfold relationRow
      rw [shift_at,dif_neg (by omega),unitVec,if_neg]
      · omega
      · intro e
        have t:=congrArg (level pos) e
        simp at t
        omega
  · intro eq
    subst v
    unfold relationRow at nz
    have no : ¬ h.val+1≤level pos (base pos j) := by rw [level_base]; omega
    rw [shift_at,dif_neg no,unitVec,if_neg] at nz
    · exact nz rfl
    · intro e
      exact ne (by simpa using congrArg (chain pos) e)

theorem support_shifted (pos : 0<H) (fit : a≤H) (M : Table d) {i j : Fin d} (ne : i≠j)
    (h : Fin a) (v : Index d H) (nz : relations pos fit M i (tailClock a (unitVec h)) v≠0) :
    h.val≤level pos v+1 := by
  rw [tail_row] at nz
  split at nz
  · have t := (support_relation pos fit M ne _ v nz).1
    change h.val-1≤level pos v at t
    omega
  · rw [ZMat.zero] at nz
    contradiction

theorem kill (pos : 0<H) (fit : a≤H) (M : Table d) {i j : Fin d} (ne : i≠j) :
    ∀ y, entrance pos a j (relations pos fit M i y)=fun _=>0 := by
  have eq : (relations pos fit M i).mul (entrance pos a j)=ZMat.ofRows (fun _ _=>0) := by
    apply LateShear.zmat_ext
    intro h t
    rw [ZMat.entry_ofRows]
    change (if t.val+1=a then (relations pos fit M i).entry h (base pos j) else 0)=0
    have z : (relations pos fit M i).entry h (base pos j)=0 := by
      apply Classical.byContradiction
      intro nz; exact (support_relation pos fit M ne h _ nz).2 rfl
    simp [z]
  intro y
  have e := congrArg (fun T : ZMat a a=>T y) eq
  change entrance pos a j (relations pos fit M i y)=(ZMat.ofRows (fun (_ : Fin a) (_ : Fin a)=>0)) y at e
  rw [e]
  funext t; simp [ZMat.ofRows]
  induction List.finRange a with
  | nil=>rfl
  | cons k ks ih=>simp [ih]

def update (M : Table d) (i j : Fin d) (a : Nat) : Table d :=
    fun u v h=>M u v h + if v=j then
      (if a≤h then M u i (h-a) else 0) - (if u=i ∧ h+1=a then 1 else 0) else 0

theorem exact_target (pos : 0<H) (fit : a≤H) (ha : 0<a) (M : Table d) (i j : Fin d) :
    target (clock pos M) (entrance pos a j) (relations pos fit M i)=clock pos (update M i j a) := by
  apply LateShear.zmat_ext
  intro u v
  change (clock pos M).entry u v+relations pos fit M i (entrance pos a j (unitVec u)) v=(clock pos (update M i j a)).entry u v
  let h : Fin a := ⟨a-1,by omega⟩
  have en : entrance pos a j (unitVec u)=if u=base pos j then unitVec h else fun _=>0 := by
    funext t
    change (entrance pos a j).entry u t=_
    rw [entrance_entry]
    by_cases q : u=base pos j
    · rw [if_pos q]
      simp only [q,true_and,unitVec]
      have eq : t.val+1=a ↔ h=t := by
        constructor <;> intro e
        · apply Fin.ext; simp [h]; omega
        · have g:=congrArg Fin.val e; simp [h] at g; omega
      simp only [eq]
    · rw [if_neg q,if_neg (fun e : u=base pos j ∧ t.val+1=a=>q e.1)]
  rw [en]
  by_cases q : u=base pos j
  · subst u
    rw [if_pos rfl,relation_basis]
    simp only [clock_entry,level_base,chain_base]
    unfold relationRow update
    rw [shift_at]
    have hv : h.val+1=a := by simp [h]; omega
    rw [hv]
    simp only [unitVec]
    have e : coord i (h.castLE fit)=v ↔ chain pos v=i ∧ level pos v+1=a := by
      constructor
      · intro g; rw [←g]; simp [h]; omega
      · intro g; exact equal_of_coords pos (by simp [g.1]) (by simp [h]; omega)
    simp only [e]
    by_cases q:a≤level pos v
    · simp [q]
    · simp [q]
  · rw [if_neg q,ZMat.zero,Int.add_zero,clock_entry,clock_entry]
    by_cases e:level pos u=0
    · rw [if_pos e,if_pos e]
      have g : chain pos u≠j := by
        intro g; apply q; exact equal_of_coords pos (by simp [g]) (by simp [e])
      simp [update,g]
    · rw [if_neg e,if_neg e]

/-- The actual weighted right root, with the (temporary) tail of length a.
No bound on signed coefficient magnitudes or availability is assumed. -/
theorem right_root (pos : 0<H) (fit : a≤H) (ha : 0<a) {M : Table d}
    (bounded : WindowBound M H a) {i j : Fin d} (ne : i≠j) :
    ∃ (R : ZMat (d*H+a) (d*H+a))
      (w : Walk (extension (clock pos M) (entrance pos a j) (tailClock a))
        (extension (clock pos (update M i j a)) (entrance pos a j) (tailClock a)) R 0),
      (∀ k : Index d H,R (unitVec (left (a:=a) k))=unitVec (left k)) ∧
      ∀ n : Nat,0<n → n<a→w.value n=0 := by
  let A := clock pos M
  let U := entrance pos a j
  let K := tailClock a
  let D := relations pos fit M i
  rw [←exact_target pos fit ha M i j]
  refine ⟨shear D,RelationTail.walk A U K D (commutes pos fit bounded i) (kill pos fit M ne),
    fun k=>shear_base D k,?_⟩
  intro n hn le
  change cost (shear D) (returnFactor A U K D) n=0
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

#print axioms relation_shift
#print axioms commutes
#print axioms exact_target
#print axioms right_root
end SFTDimension.Signed.Countdown.RightRoot
