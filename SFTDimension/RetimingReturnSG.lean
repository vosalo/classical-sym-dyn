import SFTDimension.SGComposition

/-! Adding fixed periodic orbits does not affect the sign-gyration
character. This is the finite-system step used in transferring a
return-letter permutation to an automorphism on the hub-hitting
periodic subset and extending by the identity. -/
namespace SFTDimension.Periodic

variable {m n : Nat}

def padAct (b : Nat) (f : Points m n→Points m n) (x : Points (m+b) n) :
    Points (m+b) n :=
  if h : x.1.val<m then
    let y:=f (⟨x.1.val,h⟩,x.2)
    (Fin.castAdd b y.1,y.2)
  else x

theorem padAct_on (b : Nat) (f : Points m n→Points m n) (x : Points m n) :
    padAct b f (Fin.castAdd b x.1,x.2)=(Fin.castAdd b (f x).1,(f x).2) := by
  simp [padAct,x.1.isLt]

theorem padAct_outside (b : Nat) (f : Points m n→Points m n) (x : Points (m+b) n)
    (h : m≤x.1.val) : padAct b f x=x := dif_neg (by omega)

def padOrbits (b : Nat) (p : Perm (Points m n)) : Perm (Points (m+b) n) where
  act := padAct b p.act
  undo := padAct b p.undo
  left x := by
    by_cases h : x.1.val<m
    · let y : Points m n := (⟨x.1.val,h⟩,x.2)
      have e : x=(Fin.castAdd b y.1,y.2) := by apply Prod.ext; apply Fin.ext; rfl; rfl
      rw [e,padAct_on,padAct_on,p.left]
    · have le : m≤x.1.val := by omega
      rw [padAct_outside _ _ _ le,padAct_outside _ _ _ le]
  right x := by
    by_cases h : x.1.val<m
    · let y : Points m n := (⟨x.1.val,h⟩,x.2)
      have e : x=(Fin.castAdd b y.1,y.2) := by apply Prod.ext; apply Fin.ext; rfl; rfl
      rw [e,padAct_on,padAct_on,p.right]
    · have le : m≤x.1.val := by omega
      rw [padAct_outside _ _ _ le,padAct_outside _ _ _ le]

theorem padOrbits_commutes (b : Nat) (p : Perm (Points m n)) (hp : Commutes p) :
    Commutes (padOrbits b p) := by
  intro x
  change padAct b p.act (step x)=step (padAct b p.act x)
  by_cases h : x.1.val<m
  · let y : Points m n := (⟨x.1.val,h⟩,x.2)
    have e : x=(Fin.castAdd b y.1,y.2) := by apply Prod.ext; apply Fin.ext; rfl; rfl
    rw [e,padAct_on]
    change padAct b p.act (Fin.castAdd b (step y).1,(step y).2)=_
    rw [padAct_on,hp]
    rfl
  · rw [padAct_outside _ _ _ (by exact Nat.le_of_not_gt h),padAct_outside _ _ _ (by exact Nat.le_of_not_gt h)]

private theorem padInversions (f : Fin m→Fin m) (b : Nat) :
    inversions (extend (fun i=>(f i).val)) (m+b) =
      inversions (extend (fun i=>(f i).val)) m := by
  induction b with
  | zero=>rfl
  | succ b ih =>
    rw [show m+(b+1)=m+b+1 by omega,inversions,ih]
    rw [extend, dif_neg (by omega : ¬m+b<m)]
    have z : larger (extend (fun i=>(f i).val)) (m+b) (m+b)=0 := by
      apply larger_zero
      intro i hi
      by_cases q:i<m
      · rw [extend,dif_pos q]; have z:=(f ⟨i,q⟩).isLt; omega
      · rw [extend,dif_neg q]; omega
    rw [z,Nat.add_zero]

theorem padOrbits_sign (b : Nat) (p : Perm (Points m n)) :
    sign (padOrbits b p)=sign p := by
  by_cases h:0<n
  · unfold sign
    rw [dif_pos h,dif_pos h]
    unfold oddSign
    have e :
        extend (fun i => ((padOrbits b p).act (atZero h i)).1.val) =
          extend (fun i => (p.act (atZero h i)).1.val) := by
      funext i
      by_cases it:i<m
      · rw [extend,dif_pos (by omega : i<m+b),extend,dif_pos it]
        change (padAct b p.act (Fin.castAdd b ⟨i,it⟩,⟨0,h⟩)).1.val=_
        exact congrArg (fun z : Points (m+b) n => z.1.val) (padAct_on b p.act (atZero h ⟨i,it⟩))
      · have eo : extend (fun i : Fin m => (p.act (atZero h i)).1.val) i=i := dif_neg it
        rw [eo]
        by_cases ib:i<m+b
        · rw [extend,dif_pos ib]
          change (padAct b p.act (atZero h ⟨i,ib⟩)).1.val=i
          rw [padAct_outside _ _ _ (by exact Nat.le_of_not_gt it)]
          rfl
        · rw [extend,dif_neg ib]
    rw [e,padInversions]
  · simp [sign,h]

theorem padOrbits_phaseSum (b : Nat) (p : Perm (Points m n)) :
    phaseSum (padOrbits b p)=phaseSum p := by
  by_cases h:0<n
  · unfold phaseSum
    rw [dif_pos h,dif_pos h]
    have eq (i : Nat) (it : i<m) :
        extend (fun j => ((padOrbits b p).act (atZero h j)).2.val) i =
          extend (fun j => (p.act (atZero h j)).2.val) i := by
      rw [extend,dif_pos (by omega : i<m+b),extend,dif_pos it]
      change (padAct b p.act (Fin.castAdd b ⟨i,it⟩,⟨0,h⟩)).2.val=_
      exact congrArg (fun z : Points (m+b) n => z.2.val) (padAct_on b p.act (atZero h ⟨i,it⟩))
    have base (k : Nat) (km : k≤m) :
        sumFirst (extend (fun j => ((padOrbits b p).act (atZero h j)).2.val)) k =
          sumFirst (extend (fun j => (p.act (atZero h j)).2.val)) k := by
      induction k with
      | zero=>rfl
      | succ k ih=>rw [sumFirst,sumFirst,ih (by omega),eq k (by omega)]
    have tail (k : Nat) (kb : k≤b) :
        sumFirst (extend (fun j => ((padOrbits b p).act (atZero h j)).2.val)) (m+k) =
          sumFirst (extend (fun j => ((padOrbits b p).act (atZero h j)).2.val)) m := by
      induction k with
      | zero=>rfl
      | succ k ih=>
        rw [show m+(k+1)=m+k+1 by omega,sumFirst,ih (by omega),extend,dif_pos (by omega : m+k<m+b)]
        change _ + (padAct b p.act (atZero h ⟨m+k,by omega⟩)).2.val = _
        rw [padAct_outside _ _ _ (by change m≤m+k; omega)]
        rfl
    exact (tail b (Nat.le_refl b)).trans (base m (Nat.le_refl m))
  · simp [phaseSum,h]

theorem padOrbits_gyration (b : Nat) (p : Perm (Points m n)) :
    gyration (padOrbits b p)=gyration p := by
  unfold gyration; rw [padOrbits_phaseSum]

theorem padOrbits_sg {a b : Nat→Nat} (p : System a) (n : Nat) :
    sg (fun i => padOrbits (b i) (p i)) n = sg p n := by
  unfold sg
  rw [padOrbits_gyration]
  have e : (fun i=>sign (padOrbits (b i) (p i)))=(fun i=>sign (p i)) :=
    funext (fun i=>padOrbits_sign _ _)
  rw [e]

#print axioms padOrbits_sg
end SFTDimension.Periodic
