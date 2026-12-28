import SFTDimension.SignedCountdownLeft
/-! Remove unreachable top ticks of a source chain by literal
zero-column projections. Each deletion is a backwards elementary
traversal, with its precise inverse-time shift accounted for. -/
namespace SFTDimension.Signed.Countdown.CutStrip
open Countdown LeftRoot ProtectedFactors RelationStrip TailStrip
open Bipartite
variable {d H : Nat}

def bound (M : Table d) (j : Fin d) (C : Nat) : Prop := ∀ v h,C≤h→M j v h=0

theorem col_zero (pos : 0<H) {M : Table d} {j : Fin d} {C : Nat} (b : bound M j C)
    (k : Fin H) (h : C≤k.val) (u : Index d H) :
    (cut pos M j (k.val+1)).entry u (coord j k)=0 := by
  rw [cut_entry,clock_entry]
  simp only [chain_coord,level_coord]
  by_cases q:chain pos u=j ∧ k.val+1≤level pos u
  · rw [if_pos q]
  · rw [if_neg q]
    by_cases z:level pos u=0
    · rw [if_pos z,b _ _ h]
    · rw [if_neg z,if_neg (by intro e; exact q ⟨e.1,by omega⟩)]

theorem erase_source (A : ZMat d d) (q : Fin d) (col : ∀ i,A.entry i q=0) :
    A.mul (integral (erase q))=A := by
  apply LateShear.zmat_ext; intro u v
  rw [erase_right_entry]
  by_cases e:v=q
  · subst v; rw [if_pos rfl,col]
  · rw [if_neg e]

@[simp] theorem erase_left_entry (A : ZMat d d) (q u v : Fin d) :
    ((integral (erase q)).mul A).entry u v=if u=q then 0 else A.entry u v := by
  change A (erase q (unitVec u)) v=_
  by_cases eq:u=q
  · subst u; rw [if_pos rfl]
    have z : erase q (unitVec q)=fun _=>0 := by
      funext t; by_cases e:t=q
      · subst t; simp
      · simp [e,unitVec,Ne.symm e]
    rw [z,ZMat.zero]
  · rw [if_neg eq]
    have z : erase q (unitVec u)=unitVec u := by
      funext t; by_cases e:t=q
      · subst t; simp [unitVec,eq]
      · rw [erase_act,if_neg e]
    rw [z]; rfl

theorem cut_step (pos : 0<H) (M : Table d) (j : Fin d) (k : Fin H) :
    (integral (erase (coord j k))).mul (cut pos M j (k.val+1))=cut pos M j k.val := by
  apply LateShear.zmat_ext; intro u v
  rw [erase_left_entry,cut_entry,cut_entry]
  by_cases e:u=coord j k
  · subst u; simp
  · rw [if_neg e]
    have h : ¬(chain pos u=j ∧ level pos u=k.val) := by
      intro q; exact e (equal_of_coords pos (by simp [q.1]) (by simp [q.2]))
    have eq : chain pos u=j ∧ k.val+1≤level pos u ↔ chain pos u=j ∧ k.val≤level pos u := by
      constructor
      · intro q; exact ⟨q.1,by omega⟩
      · intro q; exact ⟨q.1,by omega⟩
    simp only [eq]

def removeTick (pos : 0<H) {M : Table d} {j : Fin d} {C : Nat} (b : bound M j C)
    (k : Fin H) (h : C≤k.val) :
    Walk (cut pos M j (k.val+1)) (cut pos M j k.val) (cut pos M j (k.val+1)) 1 :=
  .back _ _ (cut_step pos M j k) (erase_source _ _ (col_zero pos b k h))

def restoreTick (pos : 0<H) {M : Table d} {j : Fin d} {C : Nat} (b : bound M j C)
    (k : Fin H) (h : C≤k.val) :
    Walk (cut pos M j k.val) (cut pos M j (k.val+1)) (integral (erase (coord j k))) 0 :=
  .edge _ _ (cut_step pos M j k) (erase_source _ _ (col_zero pos b k h))

theorem walk_iter {d e l : Nat} {A : ZMat d d} {B : ZMat e e} {R : ZMat d e}
    (w : Walk A B R l) (m : Nat) (x : Vec d) : R (A.iter m x)=B.iter m (R x) := by
  induction m with
  | zero=>rfl
  | succ m ih=>
    change R (A (A.iter m x))=B (B.iter m (R x))
    rw [w.intertwines,ih]

def castAll {d e l : Nat} {A A' : ZMat d d} {B B' : ZMat e e} {R R' : ZMat d e}
    (a : A=A') (b : B=B') (r : R=R') (w : Walk A B R l) : Walk A' B' R' l := a ▸ b ▸ r ▸ w

@[simp] theorem cast_all_value {d e l : Nat} {A A' : ZMat d d} {B B' : ZMat e e} {R R' : ZMat d e}
    (a : A=A') (b : B=B') (r : R=R') (w : Walk A B R l) (n : Nat) :
    (castAll a b r w).value n=w.value n := by subst A'; subst B'; subst R'; rfl

theorem strip (pos : 0<H) {M : Table d} {j : Fin d} {C : Nat} (b : bound M j C)
    (k : Nat) (le : k≤H) (ge : C≤k) :
    ∃ (R S : ZMat (d*H) (d*H))
      (w : Walk (cut pos M j k) (cut pos M j C) R (k-C))
      (v : Walk (cut pos M j C) (cut pos M j k) S 0),
      (∀ x,R x=(cut pos M j k).iter (k-C) x) ∧
      (∀ x u,S x u=if chain pos u=j ∧ C≤level pos u ∧ level pos u<k then 0 else x u) ∧
      ∀ n : Nat,0<n → w.value n=0∧v.value n=0 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases eq:k=C
    · subst k; rw [Nat.sub_self]
      refine ⟨integral (Mat.id _),integral (Mat.id _),.nil _,.nil _,fun _=>rfl,?_,?_⟩
      · intro x u; simp [show ¬(C≤level pos u ∧ level pos u<C) by omega]; rfl
      · intro n hn; simp [Walk.value]
    · have l : 0<k := by omega
      let q : Fin H := ⟨k-1,by omega⟩
      obtain ⟨R,S,w,v,hr,hs,cs⟩ := ih (k-1) (by omega) (by omega) (by omega)
      have qe : q.val+1=k := by dsimp [q]; omega
      let A := cut pos M j k
      let B := cut pos M j (k-1)
      let f' := removeTick pos b q (show C≤q.val by dsimp [q]; omega)
      let g' := restoreTick pos b q (show C≤q.val by dsimp [q]; omega)
      have mat : cut pos M j (q.val+1)=A := congrArg (cut pos M j) qe
      let g := castEnds rfl mat g'
      let f₀ : Walk A B A 1 := castAll mat rfl mat f'
      have delay : 1+(k-1-C)=k-C := by omega
      let p : Walk A (cut pos M j C) (A.mul R) (k-C) := castLag delay (f₀.comp w)
      let v₀ : Walk (cut pos M j C) A (S.mul (integral (erase (coord j q)))) 0 := v.comp g
      refine ⟨_,_,p,v₀,?_,?_,?_⟩
      · intro x
        change R (A x)=A.iter (k-C) x
        rw [hr,←walk_iter f₀]
        have e:k-C=(k-1-C)+1 := by omega
        rw [e]; rfl
      · intro x u
        change erase (coord j q) (S x) u=_
        rw [erase_act,hs]
        by_cases e:u=coord j q
        · subst u; rw [if_pos rfl]; simp [q,show C≤k-1 by omega,show k-1<k by omega]
        · rw [if_neg e]
          have n : ¬(chain pos u=j ∧ level pos u=k-1) := by
            intro eq; exact e (equal_of_coords pos (by simp [eq.1]) (by simp [eq.2,q]))
          have h : chain pos u=j ∧ C≤level pos u ∧ level pos u<k-1 ↔
              chain pos u=j ∧ C≤level pos u ∧ level pos u<k := by
            constructor
            · intro e; exact ⟨e.1,e.2.1,by omega⟩
            · intro e; exact ⟨e.1,e.2.1,by omega⟩
          simp only [h]
      · intro n hn
        have cost := erase_cost (cut pos M j (q.val+1)) (coord j q) hn
          (Or.inr (fun u=>col_zero pos b q (show C≤q.val by dsimp [q]; omega) u))
        have ef : f'.value n=0 := by
          change (n-Signed.cost (integral (erase (coord j q))) (cut pos M j (q.val+1)) n)%n=0
          rw [cost]; simp
        have eg : g'.value n=0 := cost
        have ef₀ : f₀.value n=0 := by
          exact (cast_all_value mat rfl mat f' n).trans ef
        have e₁ : (f₀.comp w).value n=0 := by
          change (f₀.value n+w.value n)%n=0
          rw [ef₀,(cs n hn).1]; simp
        have e₂ : v₀.value n=0 := by
          change (v.value n+g.value n)%n=0
          have hg : g.value n=g'.value n := cast_value rfl mat g' n
          rw [(cs n hn).2,hg,eg]; simp
        exact ⟨(value_cast delay _ n).trans e₁,e₂⟩

#print axioms strip
end SFTDimension.Signed.Countdown.CutStrip
