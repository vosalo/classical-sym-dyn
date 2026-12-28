import SFTDimension.SignedRelationStrip

/-! Concrete left weighted roots in the very same reflected countdown
clock used for right roots. Unused top slots of the source chain are
temporarily deleted, so that a finite truncated shift intertwines
the internal countdown exactly. -/
namespace SFTDimension.Signed.Countdown.LeftRoot
open RelationTail TailStrip ProtectedFactors Countdown
open Bipartite Periodic PeriodicAction OrbitCount PrefixBasis

variable {d H a : Nat}

def cut (pos : 0<H) (M : Table d) (j : Fin d) (C : Nat) : ZMat (d*H) (d*H) :=
  ZMat.ofRows fun u v=>if chain pos u=j ∧ C≤level pos u then 0 else (clock pos M).entry u v

@[simp] theorem cut_entry (pos : 0<H) (M : Table d) (j : Fin d) (C : Nat) (u v : Index d H) :
    (cut pos M j C).entry u v=if chain pos u=j ∧ C≤level pos u then 0 else (clock pos M).entry u v :=
  ZMat.entry_ofRows _ _ _

theorem cut_full (pos : 0<H) (M : Table d) (j : Fin d) :
    cut pos M j H=clock pos M := by
  apply LateShear.zmat_ext; intro u v
  rw [cut_entry,if_neg (by have := level_lt pos u; omega)]

def move (pos : 0<H) (a : Nat) (i j : Fin d) : ZMat (d*H) (d*H) where
  act x v := if q:chain pos v=i ∧ a≤level pos v
    then x (coord j ⟨level pos v-a,by have := level_lt pos v; omega⟩) else 0
  add x y v := by split <;> rfl

theorem move_at (pos : 0<H) (a : Nat) (i j : Fin d) (x : Vec (d*H)) (v : Index d H) :
    move pos a i j x v=if q:chain pos v=i ∧ a≤level pos v
      then x (coord j ⟨level pos v-a,by have := level_lt pos v; omega⟩) else 0 := rfl

@[simp] theorem move_entry (pos : 0<H) (a : Nat) (i j : Fin d) (u v : Index d H) :
    (move pos a i j).entry u v=
      if chain pos u=j ∧ chain pos v=i ∧ level pos v=a+level pos u then 1 else 0 := by
  change move pos a i j (unitVec u) v=_
  rw [move_at]
  by_cases q:chain pos v=i ∧ a≤level pos v
  · rw [dif_pos q,unitVec]
    have e : u=coord j (⟨level pos v-a,by have := level_lt pos v; omega⟩ : Fin H) ↔
        chain pos u=j ∧ chain pos v=i ∧ level pos v=a+level pos u := by
      constructor
      · intro e; rw [e]; simp [q.1]; omega
      · intro e; apply equal_of_coords pos <;> simp [e.1]; omega
    simp only [e]
  · rw [dif_neg q,if_neg (by intro e; apply q; omega)]

theorem move_basis (pos : 0<H) (a : Nat) (i j : Fin d) (u : Index d H) :
    move pos a i j (unitVec u)=
      if q:chain pos u=j ∧ a+level pos u<H
      then unitVec (coord i (⟨a+level pos u,q.2⟩ : Fin H)) else fun _=>0 := by
  funext v
  change (move pos a i j).entry u v=_
  rw [move_entry]
  by_cases q:chain pos u=j ∧ a+level pos u<H
  · rw [dif_pos q,unitVec]
    have e : chain pos u=j ∧ chain pos v=i ∧ level pos v=a+level pos u ↔
        coord i (⟨a+level pos u,q.2⟩ : Fin H)=v := by
      constructor
      · intro e; apply equal_of_coords pos <;> simp [e.2.1,e.2.2]
      · intro e; rw [←e]; simp [q.1]
    simp only [e]
  · rw [dif_neg q,if_neg (by intro e; apply q; have := level_lt pos v; omega)]

def shear (N : ZMat (d*H) (d*H)) : ZMat (d*H) (d*H) where
  act x v := x v+N x v
  add x y v := by rw [N.add]; change x v+y v+(N x v+N y v)=_; omega

def returnFactor (A N : ZMat (d*H) (d*H)) : ZMat (d*H) (d*H) where
  act x v := A x v-A (N x) v
  add x y v := by rw [N.add |> fun e=>funext (e x y),A.add,A.add]; omega

@[simp] theorem shear_entry (N : ZMat (d*H) (d*H)) (u v : Index d H) :
    (shear N).entry u v=unitVec u v+N.entry u v := rfl
@[simp] theorem return_entry (A N : ZMat (d*H) (d*H)) (u v : Index d H) :
    (returnFactor A N).entry u v=A.entry u v-(N.mul A).entry u v := rfl

theorem move_squared (pos : 0<H) (a : Nat) {i j : Fin d} (ne : i≠j) (x : Vec (d*H)) :
    move pos a i j (move pos a i j x)=fun _=>0 := by
  funext v; rw [move_at]
  split
  · rw [move_at,dif_neg (by simp [Ne.symm ne])]
  · rfl

theorem move_clock (pos : 0<H) (ha : 0<a) {i j : Fin d} (ne : i≠j)
    (M : Table d) (u v : Index d H) :
    ((move pos a i j).mul (cut pos M j (H-a))).entry u v=
      if chain pos u=j ∧ chain pos v=i ∧ level pos v+1=a+level pos u ∧ a+level pos u<H then 1 else 0 := by
  change cut pos M j (H-a) (move pos a i j (unitVec u)) v=_
  rw [move_basis]
  by_cases q:chain pos u=j ∧ a+level pos u<H
  · rw [dif_pos q]
    change (cut pos M j (H-a)).entry (coord i ⟨a+level pos u,q.2⟩) v=_
    rw [cut_entry,if_neg (by simp [ne]),clock_entry]
    simp only [chain_coord,level_coord,if_neg (show ¬a+level pos u=0 by omega),q.1,q.2,true_and,and_true]
    simp only [eq_comm (a:=i)]
  · rw [dif_neg q,ZMat.zero,if_neg (by intro e; exact q ⟨e.1,e.2.2.2⟩)]

theorem move_clock_move (pos : 0<H) (ha : 0<a) {i j : Fin d} (ne : i≠j)
    (M : Table d) (x : Vec (d*H)) :
    move pos a i j (cut pos M j (H-a) (move pos a i j x))=fun _=>0 := by
  have eq : ((move pos a i j).mul (cut pos M j (H-a))).mul (move pos a i j)=zeroMat _ _ := by
    apply LateShear.zmat_ext; intro u v
    change move pos a i j (cut pos M j (H-a) (move pos a i j (unitVec u))) v=0
    rw [move_at]
    split
    · change ((move pos a i j).mul (cut pos M j (H-a))).entry u _=0
      rw [move_clock pos ha ne]
      simp [Ne.symm ne]
    · rfl
  exact congrArg (fun (R : ZMat (d*H) (d*H))=>R x) eq

theorem source_product (A N : ZMat (d*H) (d*H)) (nil : ∀ x,N (N x)=fun _=>0) :
    (shear N).mul (returnFactor A N)=A := by
  apply ZMat.ext; funext x v
  change A (fun k=>x k+N x k) v - A (N (fun k=>x k+N x k)) v=A x v
  rw [A.add,show N (fun k=>x k+N x k)=fun k=>N x k+N (N x) k from funext (N.add _ _),nil]
  simp

def update (M : Table d) (i j : Fin d) (a : Nat) : Table d :=
  fun u v h=>M u v h+if u=i then (if a≤h then M j v (h-a) else 0)-
    (if v=j ∧ h+1=a then 1 else 0) else 0

theorem target_entry (A N : ZMat (d*H) (d*H)) (nil : ∀ x,N (A (N x))=fun _=>0) (u v : Index d H) :
    ((returnFactor A N).mul (shear N)).entry u v=
      A.entry u v-(N.mul A).entry u v+(A.mul N).entry u v := by
  change A (unitVec u) v - A (N (unitVec u)) v +
    N (fun k=>A (unitVec u) k-A (N (unitVec u)) k) v=_
  simp only [Int.sub_eq_add_neg,N.add,N.neg,nil,Int.neg_zero,Int.add_zero,ZMat.entry,ZMat.mul]

theorem exact_target (pos : 0<H) (ha : 0<a) (fit : a<H) {i j : Fin d} (ne : i≠j)
    (M : Table d) :
    (returnFactor (cut pos M j (H-a)) (move pos a i j)).mul (shear (move pos a i j))=
      cut pos (update M i j a) j (H-a) := by
  apply LateShear.zmat_ext; intro u v
  rw [target_entry _ _ (move_clock_move pos ha ne M),move_clock pos ha ne]
  have add : ((cut pos M j (H-a)).mul (move pos a i j)).entry u v=
      if q:chain pos v=i ∧ a≤level pos v
      then (cut pos M j (H-a)).entry u (coord j ⟨level pos v-a,by have := level_lt pos v; omega⟩)
      else 0 := by rfl
  rw [add,cut_entry,cut_entry]
  by_cases skip : chain pos u=j ∧ H-a≤level pos u
  · rw [if_pos skip,if_pos skip,if_neg (by intro e; omega)]
    split
    · rw [cut_entry,if_pos skip]; rfl
    · rfl
  · rw [if_neg skip,if_neg skip,clock_entry,clock_entry]
    by_cases zero : level pos u=0
    · rw [if_pos zero,if_pos zero]; unfold update
      by_cases c : chain pos v=i
      · rw [if_pos c]
        by_cases lv : a≤level pos v
        · rw [dif_pos ⟨c,lv⟩,cut_entry,if_neg skip]; simp only [clock_entry,zero,chain_coord,level_coord,if_pos lv]
          have t : ¬ level pos v+1=a := by omega
          simp [t]
        · rw [dif_neg (fun e=>lv e.2),if_neg lv]
          simp [c,zero,fit]; omega
      · rw [if_neg c,dif_neg (fun e=>c e.1),if_neg (fun e=>c e.2.1)]; omega
    · rw [if_neg zero,if_neg zero]
      by_cases c : chain pos v=i ∧ a≤level pos v
      · rw [dif_pos c,cut_entry,if_neg skip,clock_entry,if_neg zero]
        simp only [chain_coord,level_coord]
        have e : (chain pos u=j ∧ chain pos v=i ∧ level pos v+1=a+level pos u ∧ a+level pos u<H) ↔
            chain pos u=j ∧ level pos v-a+1=level pos u := by
          constructor
          · intro e; exact ⟨e.1,by omega⟩
          · intro e; exact ⟨e.1,c.1,by omega,by omega⟩
        simp only [e]; omega
      · have nc : ¬(chain pos u=j ∧ chain pos v=i ∧ level pos v+1=a+level pos u ∧ a+level pos u<H) := by
          intro e; exact c ⟨e.2.1,by omega⟩
        rw [dif_neg c,if_neg nc]; omega


def grade (pos : 0<H) (i : Fin d) (u : Index d H) : Nat :=
  if chain pos u=i then level pos u else 0

theorem internal_return (pos : 0<H) (ha : 0<a) {i j : Fin d} (ne : i≠j)
    (M : Table d) {u v : Index d H} (hc : chain pos u=i) (hl : 0<level pos u)
    (nz : (returnFactor (cut pos M j (H-a)) (move pos a i j)).entry u v≠0) :
    chain pos v=i ∧ level pos v+1=level pos u := by
  rw [return_entry,cut_entry,move_clock pos ha ne] at nz
  simp [clock_entry,if_neg (by omega : ¬ level pos u=0),hc,ne] at nz
  exact ⟨nz.1.symm,nz.2⟩

theorem shear_jump (pos : 0<H) (a : Nat) (i j : Fin d) {u v : Index d H}
    (neq : u≠v) (nz : (shear (move pos a i j)).entry u v≠0) :
    chain pos u=j ∧ chain pos v=i ∧ level pos v=a+level pos u := by
  rw [shear_entry,move_entry,unitVec,if_neg neq,Int.zero_add] at nz
  split at nz
  · assumption
  · contradiction

theorem left_cost (pos : 0<H) (ha : 0<a) {i j : Fin d} (ne : i≠j)
    (M : Table d) {n : Nat} (hn : 0<n) (late : n<a) :
    cost (shear (move pos a i j)) (returnFactor (cut pos M j (H-a)) (move pos a i j)) n=0 := by
  let R:=shear (move pos a i j)
  let S:=returnFactor (cut pos M j (H-a)) (move pos a i j)
  let g:=grade pos i
  have jump {u v : Index d H} (h : u≠v) (nz : R.entry u v≠0) := shear_jump pos a i j h nz
  have gzero (u : Index d H) (h : chain pos u=j) : g u=0 := by simp [g,grade,h,Ne.symm ne]
  have gint {u v : Index d H} (hc : chain pos u=i) (hl : 0<level pos u) (nz : S.entry u v≠0) :
      g v+1=g u := by
    obtain ⟨cv,lv⟩ := internal_return pos ha ne M hc hl nz
    simpa [g,grade,hc,cv] using lv
  have slow : Slow ((reduce n R).thenM (reduce n S)) g := by
    intro w
    let t := unpack (R:=reduce n R) (S:=reduce n S) rfl w
    have hu := (fields (R:=reduce n R) (S:=reduce n S) rfl w).1
    have hv := (fields (R:=reduce n R) (S:=reduce n S) rfl w).2
    change t.left.src=w.src at hu
    change t.right.dst=w.dst at hv
    rw [←hu,←hv]
    by_cases q:g t.left.src=0
    · omega
    · have hc : chain pos t.left.src=i := by
        apply Classical.byContradiction; intro e; exact q (by simp [g,grade,e])
      have hl : 0<level pos t.left.src := by
        have h : g t.left.src=level pos t.left.src := by simp [g,grade,hc]
        omega
      have eq : t.left.src=t.left.dst := by
        apply Classical.byContradiction; intro e
        exact q (gzero _ (jump e (LateShear.support R n t.left)).1)
      have ee : t.right.src=t.left.src := t.ok.symm.trans eq.symm
      have h := gint (ee.symm ▸ hc) (ee.symm ▸ hl) (LateShear.support S n t.right)
      rw [ee] at h; omega
  apply zero_of_diagonal R S hn
  · intro u; change (shear (move pos a i j)).entry u u=1
    rw [shear_entry,move_entry,unitVec,if_pos rfl,if_neg (by intro h; exact ne (h.2.1.symm.trans h.1))]
    rfl
  · intro m hm le x hx k
    let t := unpack (R:=reduce n R) (S:=reduce n S) rfl (x.word k)
    change t.left.src=t.left.dst
    apply Classical.byContradiction; intro e
    obtain ⟨cj,ci,li⟩ := jump e (LateShear.support R n t.left)
    have h := gint (t.ok ▸ ci) (t.ok ▸ (show 0<level pos t.left.dst by omega))
      (LateShear.support S n t.right)
    have high : n≤g t.right.dst := by
      have eq : g t.right.src=level pos t.left.dst := by
        simp [g,grade,←t.ok,ci]
      omega
    have h₀ : g t.left.src=0 := gzero _ cj
    have hu := (fields (R:=reduce n R) (S:=reduce n S) rfl (x.word k)).1
    have hv := (fields (R:=reduce n R) (S:=reduce n S) rfl (x.word k)).2
    change t.left.src=(x.word k).src at hu
    change t.right.dst=(x.word k).dst at hv
    have sh := slow_many slow x (k+1) (m-1)
    have eq : k+1+((m-1:Nat):Int)=k+m := by omega
    rw [eq] at sh; unfold levelAt at sh
    rw [periodic_word hx k,←hu,←x.next k,←hv,h₀] at sh
    omega

/-- Left root on the temporarily clipped reflected board. -/
theorem left_root_cut (pos : 0<H) (ha : 0<a) (fit : a<H) {i j : Fin d} (ne : i≠j)
    (M : Table d) :
    ∃ w : Walk (cut pos M j (H-a)) (cut pos (update M i j a) j (H-a)) (shear (move pos a i j)) 0,
    ∀ n : Nat,0<n → n<a→w.value n=0 := by
  refine ⟨.edge _ _ (source_product _ _ (move_squared pos a ne)) (exact_target pos ha fit ne M),?_⟩
  intro n hn le; exact left_cost pos ha ne M hn le

#print axioms exact_target
#print axioms left_root_cut
end SFTDimension.Signed.Countdown.LeftRoot
