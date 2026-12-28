import SFTDimension.SignedProtectedFactors

/-! Right polynomial roots can be compared on the reflected prefix
clock without switching to suffix coordinates. Attach a nilpotent
countdown tail of length a by a single entrance from a base. The
rows of D are the shifted old relations, with D U = 0 and D A = K D.
The shear from the tail into the old board retains the base action
literally. Its cost vanishes because a short periodic word cannot
visit the tail, even in a nonnegative congruent lift of BOTH factors. -/
namespace SFTDimension.Signed.RelationTail
open Bipartite Periodic PeriodicAction OrbitCount PeriodBound ProtectedFactors

variable {d a n : Nat}

abbrev left (i : Fin d) : Fin (d+a) := i.castAdd a
abbrev right (h : Fin a) : Fin (d+a) := h.natAdd d

def first (x : Vec (d+a)) : Vec d := fun i=>x (left i)
def last (x : Vec (d+a)) : Vec a := fun h=>x (right h)
def join (x : Vec d) (y : Vec a) : Vec (d+a) := Fin.addCases x y

@[simp] theorem join_left (x : Vec d) (y : Vec a) (i : Fin d) : join x y (left i)=x i := by simp [join,left]
@[simp] theorem join_right (x : Vec d) (y : Vec a) (h : Fin a) : join x y (right h)=y h := by simp [join,right]
@[simp] theorem first_join (x : Vec d) (y : Vec a) : first (join x y)=x := funext (join_left x y)
@[simp] theorem last_join (x : Vec d) (y : Vec a) : last (join x y)=y := funext (join_right x y)
@[simp] theorem join_first_last (x : Vec (d+a)) : join (first x) (last x)=x := by
  funext k; cases k using Fin.addCases <;> simp [first,last]

@[simp] theorem first_unit_left (i : Fin d) : first (unitVec (left (a:=a) i))=unitVec i := by
  funext k
  have em : (left (a:=a) i=left k)↔i=k := by constructor; intro h; exact Fin.ext (congrArg (fun z : Fin (d+a)=>z.val) h); intro h; rw [h]
  simp [first,unitVec,em]
@[simp] theorem last_unit_right (h : Fin a) : last (unitVec (right (d:=d) h))=unitVec h := by
  funext k
  have em : (right (d:=d) h=right k)↔h=k := by constructor; intro h; exact Fin.ext (by have g:=congrArg Fin.val h; simp at g; omega); intro h; rw [h]
  simp [last,unitVec,em]
@[simp] theorem last_unit_left (i : Fin d) : last (unitVec (left (a:=a) i))=fun _=>0 := by
  funext k; have ne : left (a:=a) i ≠ right k := by intro e; have h:=congrArg Fin.val e; simp at h; omega
  simp [last,unitVec,ne]
@[simp] theorem first_unit_right (h : Fin a) : first (unitVec (right (d:=d) h))=fun _=>0 := by
  funext k; have ne : right (d:=d) h ≠ left k := by intro e; have t:=congrArg Fin.val e; simp at t; omega
  simp [first,unitVec,ne]

@[simp] theorem first_sum (x y : Vec (d+a)) : first (fun k=>x k+y k)=fun i=>first x i+first y i := rfl
@[simp] theorem last_sum (x y : Vec (d+a)) : last (fun k=>x k+y k)=fun i=>last x i+last y i := rfl

/-- Triangular nilpotent extension keeping the original board first. -/
def extension (A : ZMat d d) (U : ZMat d a) (K : ZMat a a) : ZMat (d+a) (d+a) where
  act x := join (A (first x)) (fun h=>U (first x) h+K (last x) h)
  add x y k := by
    cases k using Fin.addCases <;> simp only [join_left,join_right,first_sum,last_sum,ZMat.add]
    omega

def shear (D : ZMat a d) : ZMat (d+a) (d+a) where
  act x := join (fun i=>first x i+D (last x) i) (last x)
  add x y k := by
    cases k using Fin.addCases <;> simp only [join_left,join_right,first_sum,last_sum,ZMat.add]
    omega

def returnFactor (A : ZMat d d) (U : ZMat d a) (K : ZMat a a) (D : ZMat a d) : ZMat (d+a) (d+a) where
  act x := join (fun i=>A (first x) i-D (K (last x)) i) (fun h=> U (first x) h + K (last x) h)
  add x y k := by
    cases k using Fin.addCases <;> simp only [join_left,join_right,first_sum,last_sum,ZMat.add,funext (K.add _ _)] <;> omega

def target (A : ZMat d d) (U : ZMat d a) (D : ZMat a d) : ZMat d d where
  act x i := A x i + D (U x) i
  add x y i := by rw [A.add,funext (U.add x y),D.add]; omega

/-- Exact elementary signed comparison of the two triangular
extensions. The nilpotent tail may be added/deleted separately. -/
theorem source_product (A : ZMat d d) (U : ZMat d a) (K : ZMat a a) (D : ZMat a d)
    (comm : ∀ y,A (D y)=D (K y)) (kill : ∀ y,U (D y)=fun _=>0) :
    (shear D).mul (returnFactor A U K D) = extension A U K := by
  apply ZMat.ext; funext x k
  cases k using Fin.addCases
  · simp only [ZMat.mul,shear,returnFactor,extension,first_join,last_join,join_left,ZMat.add,comm]
    omega
  · simp only [ZMat.mul,shear,returnFactor,extension,first_join,last_join,join_right,ZMat.add,kill,Int.add_zero]

theorem target_product (A : ZMat d d) (U : ZMat d a) (K : ZMat a a) (D : ZMat a d) :
    (returnFactor A U K D).mul (shear D)=extension (target A U D) U K := by
  apply ZMat.ext; funext x k
  cases k using Fin.addCases
  · simp only [ZMat.mul,shear,returnFactor,extension,target,first_join,last_join,join_left,ZMat.add]
    omega
  · simp only [ZMat.mul,shear,returnFactor,extension,target,first_join,last_join,join_right]

def walk (A : ZMat d d) (U : ZMat d a) (K : ZMat a a) (D : ZMat a d)
    (comm : ∀ y,A (D y)=D (K y)) (kill : ∀ y,U (D y)=fun _=>0) :
    Walk (extension A U K) (extension (target A U D) U K) (shear D) 0 :=
  .edge _ _ (source_product A U K D comm kill) (target_product A U K D)

/-- The selected comparison fixes each original generator exactly at
stage zero, even though its tail generators are changed. -/
@[simp] theorem shear_base (D : ZMat a d) (i : Fin d) :
    shear D (unitVec (left (a:=a) i))=unitVec (left i) := by
  change join (fun k=>first (unitVec (left i)) k+D (last (unitVec (left i))) k) _ = _
  rw [last_unit_left,D.zero]
  simp only [Int.add_zero,←last_unit_left (a:=a) i,join_first_last]

@[simp] theorem shear_ll (D : ZMat a d) (i j : Fin d) :
    (shear D).entry (left i) (left j)=unitVec i j := by
  change join (fun k=>first (unitVec (left i)) k+D (last (unitVec (left i))) k) _ (left j)=_
  simp [first_unit_left,last_unit_left]
@[simp] theorem shear_lr (D : ZMat a d) (i : Fin d) (h : Fin a) :
    (shear D).entry (left i) (right h)=0 := by
  change join (fun k=>first (unitVec (left i)) k+D (last (unitVec (left i))) k) _ (right h)=_
  simp
@[simp] theorem shear_rl (D : ZMat a d) (h : Fin a) (i : Fin d) :
    (shear D).entry (right h) (left i)=D.entry h i := by
  change join (fun k=>first (unitVec (right h)) k+D (last (unitVec (right h))) k) _ (left i)=_
  simp [ZMat.entry]
@[simp] theorem shear_rr (D : ZMat a d) (h t : Fin a) :
    (shear D).entry (right h) (right t)=unitVec h t := by
  change join (fun k=>first (unitVec (right h)) k+D (last (unitVec (right h))) k) _ (right t)=_
  simp

@[simp] theorem return_ll (A : ZMat d d) (U : ZMat d a) (K : ZMat a a) (D : ZMat a d) (i j : Fin d) :
    (returnFactor A U K D).entry (left i) (left j)=A.entry i j := by
  unfold ZMat.entry returnFactor
  simp
@[simp] theorem return_lr (A : ZMat d d) (U : ZMat d a) (K : ZMat a a) (D : ZMat a d) (i : Fin d) (h : Fin a) :
    (returnFactor A U K D).entry (left i) (right h)=U.entry i h := by
  change join (fun l=>A (first (unitVec (left i))) l-D (K (last (unitVec (left i)))) l) (fun t=>U (first (unitVec (left i))) t+K (last (unitVec (left i))) t) (right h)=_
  simp [ZMat.entry]
@[simp] theorem return_rl (A : ZMat d d) (U : ZMat d a) (K : ZMat a a) (D : ZMat a d) (h : Fin a) (i : Fin d) :
    (returnFactor A U K D).entry (right h) (left i)=-(D (K (unitVec h)) i) := by
  unfold ZMat.entry returnFactor
  simp
@[simp] theorem return_rr (A : ZMat d d) (U : ZMat d a) (K : ZMat a a) (D : ZMat a d) (h t : Fin a) :
    (returnFactor A U K D).entry (right h) (right t)=K.entry h t := by
  change join (fun l=>A (first (unitVec (right h))) l-D (K (last (unitVec (right h)))) l) (fun s=>U (first (unitVec (right h))) s+K (last (unitVec (right h))) s) (right t)=_
  simp [ZMat.entry]

/-- The tail is entered only from base j at height at least n. All
its internal arrows strictly descend. The signed rows D are spread
only along original vertices whose level is at least their tail index,
so short periodic paths cannot traverse the extra shear arrows. -/
theorem comparison_cost (A : ZMat d d) (U : ZMat d a) (K : ZMat a a) (D : ZMat a d)
    (level : Fin d→Nat) (j : Fin d) (hn : 0<n)
    (slowA : ∀ i k,A.entry i k≠0→level i≤level k+1)
    (topU : ∀ i h,U.entry i h≠0→i=j ∧ n≤h.val)
    (base : level j=0)
    (descK : ∀ h t,K.entry h t≠0→h.val=t.val+1)
    (supportD : ∀ h i,D.entry h i≠0→h.val≤level i ∧ i≠j)
    (supportKD : ∀ h i,D (K (unitVec h)) i≠0→h.val≤level i+1) :
    cost (shear D) (returnFactor A U K D) n=0 := by
  let R := reduce n (shear D)
  let S := reduce n (returnFactor A U K D)
  let grade : Fin (d+a)→Nat := Fin.addCases level Fin.val
  let tail : Fin (d+a)→Prop := Fin.addCases (fun _=>False) (fun _=>True)
  have gradeL (i : Fin d) : grade (left i)=level i := by simp [grade,left]
  have gradeR (h : Fin a) : grade (right h)=h.val := by simp [grade,right]
  have tailL (i : Fin d) : ¬tail (left i) := by simp [tail,left]
  have tailR (h : Fin a) : tail (right h) := by simp [tail,right]
  have leftG : ∀ x y, (shear D).entry x y≠0→grade x≤grade y := by
    intro x y he
    cases x using Fin.addCases <;> cases y using Fin.addCases
    · rename_i i k
      rw [show Fin.castAdd a i=left i from rfl,show Fin.castAdd a k=left k from rfl] at he ⊢
      rw [shear_ll] at he
      rw [gradeL,gradeL]
      by_cases q : i=k
      · simp [q]
      · exact False.elim (he (if_neg q))
    · rename_i i h
      exact False.elim (he (shear_lr D i h))
    · rename_i h i
      rw [gradeR,gradeL]
      exact (supportD h i (by simpa using he)).1
    · rename_i h t
      rw [show Fin.natAdd d h=right h from rfl,show Fin.natAdd d t=right t from rfl] at he ⊢
      rw [shear_rr] at he
      rw [gradeR,gradeR]
      by_cases q : h=t
      · simp [q]
      · exact False.elim (he (if_neg q))
  have rightG : ∀ x y, (returnFactor A U K D).entry x y≠0→grade x≤grade y+1 := by
    intro x y he
    cases x using Fin.addCases <;> cases y using Fin.addCases
    · rename_i i k
      rw [gradeL,gradeL]
      exact slowA i k (by simpa using he)
    · rename_i i h
      have q := topU i h (by simpa using he)
      rw [gradeL,gradeR]
      rw [q.1,base]; omega
    · rename_i h i
      have q : D (K (unitVec h)) i≠0 := by intro e; exact he (by simp [e])
      rw [gradeR,gradeL]
      exact supportKD h i q
    · rename_i h t
      have q := descK h t (by simpa using he)
      rw [gradeR,gradeR]
      omega
  have slow : Slow (R.thenM S) grade := by
    intro x
    let t := unpack (R:=R) (S:=S) rfl x
    have hl := leftG _ _ (LateShear.support _ n t.left)
    have hr := rightG _ _ (LateShear.support _ n t.right)
    rw [t.ok] at hl
    have e := fields (R:=R) (S:=S) rfl x
    change t.left.src=x.src ∧ t.right.dst=x.dst at e
    rw [e.1] at hl
    rw [e.2] at hr
    omega
  have insideSupport (u y v : Fin (d+a)) (h : tail u) (g : tail v)
      (l : (shear D).entry u y≠0) (r : (returnFactor A U K D).entry y v≠0) :
      grade v<grade u := by
    cases u using Fin.addCases with
    | left i => exact False.elim (tailL i h)
    | right q =>
      cases v using Fin.addCases with
      | left i => exact False.elim (tailL i g)
      | right v =>
        cases y using Fin.addCases with
        | left k =>
          have lne := (supportD q k (by simpa using l)).2
          have re := (topU k v (by simpa using r)).1
          exact False.elim (lne re)
        | right w =>
          have lq : q=w := by
            by_cases f:q=w
            · exact f
            · exact False.elim (l (by simp [unitVec,f]))
          have rv := descK w v (by simpa using r)
          rw [gradeR,gradeR,lq,rv]; omega
  have inside : ∀ x : Arrow (R.thenM S), tail x.src→tail x.dst→grade x.dst<grade x.src := by
    intro x h g
    let t := unpack (R:=R) (S:=S) rfl x
    have f := fields (R:=R) (S:=S) rfl x
    change t.left.src=x.src ∧ t.right.dst=x.dst at f
    have l := LateShear.support _ n t.left
    have r := LateShear.support _ n t.right
    rw [←t.ok] at r
    have e := insideSupport _ _ _ (by rw [f.1]; exact h) (by rw [f.2]; exact g) l r
    rwa [f.1,f.2] at e
  have enterSupport (u y v : Fin (d+a)) (h : ¬tail u) (g : tail v)
      (l : (shear D).entry u y≠0) (r : (returnFactor A U K D).entry y v≠0) :
      grade u=0 ∧ n≤grade v := by
    cases u using Fin.addCases with
    | right q => exact False.elim (h (tailR q))
    | left i =>
      cases v using Fin.addCases with
      | left v => exact False.elim (tailL v g)
      | right v =>
        cases y using Fin.addCases with
        | right w => exact False.elim (l (shear_lr D i w))
        | left k =>
          have eq : i=k := by
            by_cases f:i=k
            · exact f
            · exact False.elim (l (by simp [unitVec,f]))
          have e := topU k v (by simpa using r)
          rw [gradeL,gradeR]
          exact ⟨by rw [eq,e.1,base],e.2⟩
  have enter : ∀ x : Arrow (R.thenM S), ¬tail x.src→tail x.dst→grade x.src=0∧n≤grade x.dst := by
    intro x h g
    let t := unpack (R:=R) (S:=S) rfl x
    have f := fields (R:=R) (S:=S) rfl x
    change t.left.src=x.src ∧ t.right.dst=x.dst at f
    have l := LateShear.support _ n t.left
    have r := LateShear.support _ n t.right
    rw [←t.ok] at r
    have e := enterSupport _ _ _ (by rw [f.1]; exact h) (by rw [f.2]; exact g) l r
    rwa [f.1,f.2] at e
  apply zero_of_diagonal _ _ hn
  · intro v; cases v using Fin.addCases <;> simp [unitVec]
  intro m hm le x hx k
  let t := unpack (R:=R) (S:=S) rfl (x.word k)
  change t.left.src=t.left.dst
  have ht := tail_absent slow inside enter le x hx k
  have f := (fields (R:=R) (S:=S) rfl (x.word k)).1
  change t.left.src=(x.word k).src at f
  rw [←f] at ht
  have l := LateShear.support _ n t.left
  generalize he : t.left.src=u at ht l ⊢
  generalize he' : t.left.dst=v at l ⊢
  cases u using Fin.addCases with
  | right h => exact False.elim (ht (tailR h))
  | left i =>
    cases v using Fin.addCases with
    | right h => exact False.elim (l (shear_lr D i h))
    | left j =>
      have eq : i=j := by
        by_cases q:i=j
        · exact q
        · exact False.elim (l (by simp [unitVec,q]))
      rw [eq]

#print axioms source_product
#print axioms target_product
#print axioms shear_base
#print axioms comparison_cost
end SFTDimension.Signed.RelationTail
