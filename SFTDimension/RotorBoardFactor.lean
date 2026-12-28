import SFTDimension.PhysicalCountdown
import SFTDimension.PeriodicAction

/-! A literal elementary bipartite loop on a diagonal countdown board.
Selecting one active chain's clock rows for the first factor and the
other clock rows for the second factor realizes one-step rotation of
that chain at time one, with no change of the other components. -/
namespace SFTDimension.RotorBoardFactor
open Bipartite Signed Signed.Countdown PhysicalCountdown
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
/-- Row selection valid for arbitrary finite nonnegative matrices. -/
def selectRows {n : Nat} (A : Mat n n) (p : Fin n→Bool) : Mat n n :=
  Mat.fromRows (fun u=>if p u then A (unitVec u) else unitVec u) (by
    intro u
    change Pos (if p u then A (unitVec u) else unitVec u)
    split
    · exact A.pos _ (by intro j;unfold unitVec;split <;> omega)
    · intro j;unfold unitVec;split <;> omega)

theorem selectRows_unit {n : Nat} (A : Mat n n) (p : Fin n→Bool) (u : Fin n) :
    selectRows A p (unitVec u)=if p u then A (unitVec u) else unitVec u := by
  unfold selectRows;rw [Mat.fromRows_unit]

private theorem row_formula {n : Nat} (M : Mat n n) (x : Vec n) (j : Fin n) :
    M x j=((List.finRange n).map (fun i=>x i*M (unitVec i) j)).sum := by
  let N:=Mat.fromRows (fun i=>M (unitVec i)) (fun i=>M.pos _ (by intro j;unfold unitVec;split <;> omega))
  have he : M=N := by
    apply Mat.ext;apply funext;apply Mat.by_rows
    intro i;unfold N;rw [Mat.fromRows_unit]
  conv => lhs;rw [he]
  rfl

/-- On vectors whose support avoids the selected rows, row selection
acts as the identity. -/
theorem selectRows_identity {n : Nat} (M : Mat n n) (p : Fin n→Bool) (x : Vec n)
    (avoid : ∀ i,p i=true→x i=0) : selectRows M p x=x := by
  funext j
  change selectRows M p x j=Mat.id n x j
  rw [row_formula,row_formula]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [selectRows_unit]
  cases q:p i
  · simp [Mat.id]
  · simp [avoid _ q]


variable {d H : Nat} (pos : 0<H)
variable (r : Fin d→Fin d→Fin H→Nat)

abbrev A := graph pos r

def Diagonal : Prop := ∀ i j h,i≠j→r i j h=0

def UnitCounts : Prop := ∀ i j h,r i j h≤1

theorem entry_same_chain (diag : Diagonal r) (u v : Index d H)
    (nz : mult (A pos r) u v≠0) : chain pos u=chain pos v := by
  apply Classical.byContradiction
  intro q
  apply nz
  rw [mult_graph,entries]
  split
  · exact diag _ _ _ (Ne.symm q)
  · rw [if_neg (fun h=>q h.1)]

theorem entry_at_most_one (single : UnitCounts r) (u v : Index d H) :
    mult (A pos r) u v≤1 := by
  rw [mult_graph,entries]
  split
  · exact single _ _ _
  · split <;> omega

theorem arrow_same_chain (diag : Diagonal r) (e : Arrow (A pos r)) :
    chain pos e.src=chain pos e.dst :=
  entry_same_chain pos r diag _ _ (by have := e.copy.isLt;omega)

theorem arrow_key_inj (single : UnitCounts r) (e f : Arrow (A pos r))
    (src : e.src=f.src) (dst : e.dst=f.dst) : e=f := by
  apply arrow_ext pos r src dst
  have en:=e.copy.isLt;have fn:=f.copy.isLt
  have h:=entry_at_most_one pos r single e.src e.dst
  have k:=entry_at_most_one pos r single f.src f.dst
  omega

/-- Opposite choice of the same chain, at the same clock. -/
def selected (a : Fin d) (u : Index d H) : Bool := decide (chain pos u=a)
def R (a : Fin d) := selectRows (A pos r) (selected pos a)
def S (a : Fin d) := selectRows (A pos r) (fun u=> !(selected pos a u))

theorem R_unit (a : Fin d) (u : Index d H) :
    R pos r a (unitVec u)=if chain pos u=a then A pos r (unitVec u) else unitVec u := by
  rw [R,selectRows_unit]
  by_cases q:chain pos u=a <;> simp [selected,q]

theorem S_unit (a : Fin d) (u : Index d H) :
    S pos r a (unitVec u)=if chain pos u=a then unitVec u else A pos r (unitVec u) := by
  rw [S,selectRows_unit]
  by_cases q:chain pos u=a <;> simp [selected,q]

theorem row_support (diag : Diagonal r) {u v : Index d H} (ne : chain pos u≠chain pos v) :
    A pos r (unitVec u) v=0 := by
  rw [←mult_cast]
  have hz : mult (A pos r) u v=0 := by
    apply Classical.byContradiction
    intro h
    exact ne (entry_same_chain pos r diag _ _ h)
  rw [hz];rfl

/-- The factor equations on every row, not just cyclic live rows.
Dead upper levels are retained. The decomposition commutes. -/
theorem rs (diag : Diagonal r) (a : Fin d) : (R pos r a).thenM (S pos r a)=A pos r := by
  apply Mat.ext;apply funext;apply Mat.by_rows
  intro u
  change S pos r a (R pos r a (unitVec u))=A pos r (unitVec u)
  rw [R_unit]
  by_cases q:chain pos u=a
  · rw [if_pos q]
    apply selectRows_identity
    intro v hv
    apply row_support pos r diag
    have vv : chain pos v≠a := by simpa [selected] using hv
    exact fun h=>vv (h.symm.trans q)
  · rw [if_neg q,S_unit,if_neg q]

theorem sr (diag : Diagonal r) (a : Fin d) : (S pos r a).thenM (R pos r a)=A pos r := by
  apply Mat.ext;apply funext;apply Mat.by_rows
  intro u
  change R pos r a (S pos r a (unitVec u))=A pos r (unitVec u)
  rw [S_unit]
  by_cases q:chain pos u=a
  · rw [if_pos q,R_unit,if_pos q]
  · rw [if_neg q]
    apply selectRows_identity
    intro v hv
    apply row_support pos r diag
    have vv : chain pos v=a := by simpa [selected] using hv
    exact fun h=>q (h.trans vv)

/-- Each factor has same-chain support, even though its selected
identity rows need not be edges of the original countdown graph. -/
theorem R_same (diag : Diagonal r) (a : Fin d) (e : Arrow (R pos r a)) :
    chain pos e.src=chain pos e.dst := by
  have en:=mult_cast (R pos r a) e.src e.dst
  rw [R_unit] at en
  split at en
  · exact entry_same_chain pos r diag _ _ (by
      intro z;rw [←mult_cast,z] at en
      have := e.copy.isLt;omega)
  · have eq : e.src=e.dst := by
      apply Classical.byContradiction
      intro q
      rw [unitVec,if_neg q] at en
      have := e.copy.isLt;omega
    rw [eq]

theorem S_same (diag : Diagonal r) (a : Fin d) (e : Arrow (S pos r a)) :
    chain pos e.src=chain pos e.dst := by
  have en:=mult_cast (S pos r a) e.src e.dst
  rw [S_unit] at en
  split at en
  · have eq : e.src=e.dst := by
      apply Classical.byContradiction
      intro q
      rw [unitVec,if_neg q] at en
      have := e.copy.isLt;omega
    rw [eq]
  · exact entry_same_chain pos r diag _ _ (by
      intro z;rw [←mult_cast,z] at en
      have := e.copy.isLt;omega)

theorem R_is_identity (a : Fin d) (e : Arrow (R pos r a)) (q : chain pos e.src≠a) : e.src=e.dst := by
  have en:=mult_cast (R pos r a) e.src e.dst
  rw [R_unit,if_neg q] at en
  apply Classical.byContradiction
  intro h
  rw [unitVec,if_neg h] at en
  have := e.copy.isLt;omega

theorem S_is_identity (a : Fin d) (e : Arrow (S pos r a)) (q : chain pos e.src=a) : e.src=e.dst := by
  have en:=mult_cast (S pos r a) e.src e.dst
  rw [S_unit,if_pos q] at en
  apply Classical.byContradiction
  intro h
  rw [unitVec,if_neg h] at en
  have := e.copy.isLt;omega

/-- The actual code is the ordinary named bipartite elementary map. -/
def rotation (diag : Diagonal r) (a : Fin d) : BlockIso (A pos r) (A pos r) :=
  elementary (rs pos r diag a) (sr pos r diag a)

theorem point_chain_step (diag : Diagonal r) (x : Point (A pos r)) (i : Int) :
    chain pos (x.word (i+1)).src=chain pos (x.word i).src := by
  rw [←x.next]
  exact (arrow_same_chain pos r diag (x.word i)).symm

theorem point_chain_const (diag : Diagonal r) (x : Point (A pos r)) (i : Int) :
    chain pos (x.word i).src=chain pos (x.word 0).src := by
  have p (n:Nat) : chain pos (x.word (n:Int)).src=chain pos (x.word 0).src := by
    induction n with
    | zero=>rfl
    | succ n ih=>rw [show ((n+1:Nat):Int)=(n:Int)+1 by omega,point_chain_step pos r diag,ih]
  have q (n:Nat) : chain pos (x.word (-(n:Int))).src=chain pos (x.word 0).src := by
    induction n with
    | zero=>rfl
    | succ n ih=>
      have h:=point_chain_step pos r diag x (-((n+1:Nat):Int))
      rw [show -((n+1:Nat):Int)+1=-(n:Int) by omega,ih] at h
      exact h.symm
  cases i with
  | ofNat n=>exact p n
  | negSucc n=>exact q (n+1)

/-- On the selected component the physical clock shifts forward by
exactly one; off it the point is unchanged. The uniqueness of names
uses the entrywise ≤1 hypothesis, not a tacit edge relabelling. -/
theorem rotation_act (diag : Diagonal r) (single : UnitCounts r) (a : Fin d) (x : Point (A pos r)) :
    (rotation pos r diag a).act x=if chain pos (x.word 0).src=a then x.shift 1 else x := by
  apply Point.ext;funext i
  let rs0:=rs pos r diag a
  let sr0:=sr pos r diag a
  let u:=unpack rs0 (x.word i)
  let v:=unpack rs0 (x.word (i+1))
  have us:= (fields rs0 (x.word i)).1
  have ud:= (fields rs0 (x.word i)).2
  have vs:= (fields rs0 (x.word (i+1))).1
  have vd:= (fields rs0 (x.word (i+1))).2
  change u.left.src=(x.word i).src at us
  change u.right.dst=(x.word i).dst at ud
  change v.left.src=(x.word (i+1)).src at vs
  change v.right.dst=(x.word (i+1)).dst at vd
  let b : Tile (S pos r a) (R pos r a) := ⟨u.right,v.left,ud.trans ((x.next i).trans vs.symm)⟩
  have eq : ((rotation pos r diag a).act x).word i=pack sr0 b := rfl
  rw [eq]
  have src : (pack sr0 b).src=u.right.src := rfl
  have dst : (pack sr0 b).dst=v.left.dst := rfl
  have c1:=point_chain_const pos r diag x i
  have c2:=point_chain_const pos r diag x (i+1)
  by_cases q:chain pos (x.word 0).src=a
  · rw [if_pos q]
    have u1 : chain pos u.right.src=a := by
      rw [←u.ok,←R_same pos r diag a u.left,us,c1,q]
    have v1 : chain pos v.right.src=a := by
      rw [←v.ok,←R_same pos r diag a v.left,vs,c2,q]
    have u2:=S_is_identity pos r a u.right u1
    have v2:=S_is_identity pos r a v.right v1
    apply arrow_key_inj pos r single
    · rw [src,u2,ud,x.next];change (x.word (i+1)).src=(x.word (1+i)).src;rw [Int.add_comm]
    · rw [dst,v.ok,v2,vd];change (x.word (i+1)).dst=(x.word (1+i)).dst;rw [Int.add_comm]
  · rw [if_neg q]
    have u1 : chain pos u.left.src≠a := by rw [us,c1];exact q
    have v1 : chain pos v.left.src≠a := by rw [vs,c2];exact q
    have u2:=R_is_identity pos r a u.left u1
    have v2:=R_is_identity pos r a v.left v1
    apply arrow_key_inj pos r single
    · rw [src,←u.ok,←u2,us]
    · rw [dst,←v2,vs,←x.next]

/-- Internal levels of the clock always countdown by one, irrespective
of whether their chain has a live departure. -/
theorem tick_row (a : Fin d) (h : Fin H) (hp : 0<h.val) :
    A pos r (unitVec (coord a h))=unitVec (coord a ⟨h.val-1,by omega⟩) := by
  funext v
  rw [←mult_cast,mult_graph,entries,level_coord,chain_coord,if_neg (by omega)]
  by_cases q:coord a (⟨h.val-1,by omega⟩:Fin H)=v
  · subst v; simp [unitVec,level_coord,show h.val-1+1=h.val by omega]
  · have ne : ¬(a=chain pos v ∧ level pos v+1=h.val) := by
      intro he
      apply q
      exact equal_of_coords pos (by simp [he.1]) (by simp;omega)
    rw [unitVec,if_neg q,if_neg ne];rfl

theorem ticks_pow (a : Fin d) (h : Fin H) (k : Nat) (hk : k≤h.val) :
    (A pos r).pow k (unitVec (coord a h))=unitVec (coord a ⟨h.val-k,by omega⟩) := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [Mat.pow_succ,ih (by omega),tick_row pos r a _ (by change 0<h.val-k;omega)]
    congr 2

/-- The selected base has exactly the declared duration. -/
theorem base_row (diag : Diagonal r) (a : Fin d) (h : Fin H)
    (one : ∀j,r a a j=if j=h then 1 else 0) :
    A pos r (unitVec (base pos a))=unitVec (coord a h) := by
  funext v
  rw [←mult_cast,mult_graph,entries,level_base,if_pos rfl,chain_base]
  by_cases c:chain pos v=a
  · rw [c,one]
    by_cases q:TwoTailBoundary.second pos v=h
    · rw [if_pos q,unitVec,if_pos]
      · rfl
      · exact equal_of_coords pos (by simp [c]) (by simp [show level pos v=h.val from congrArg Fin.val q])
    · have ne : coord a h≠v := by
        intro eq
        apply q
        rw [←eq];exact TwoTailBoundary.second_pair pos _ _
      rw [if_neg q,unitVec,if_neg ne];rfl
  · have ne : coord a h≠v := by
      intro q
      apply c
      rw [←q];simp
    rw [diag _ _ _ c,unitVec,if_neg ne];rfl

def factorStep (diag : Diagonal r) (a : Fin d) :
    SE (A pos r) (A pos r) (R pos r a) (S pos r a) 1 :=
  elementary_of_factors _ _ (rs pos r diag a) (sr pos r diag a)

def dimAction (diag : Diagonal r) (a : Fin d) : Dim (A pos r)→Dim (A pos r) :=
  Dim.map (R pos r a) (factorStep pos r diag a).forward

theorem trajectory (diag : Diagonal r) (a : Fin d) :
    PeriodicAction.Traversal (A pos r) (A pos r) (dimAction pos r diag a) (rotation pos r diag a) := by
  exact .edge (factorStep pos r diag a)

/-- The dimension action of the same physical elementary loop on its
selected base is precisely stage h, where duration is h+1. -/
theorem selected_base_action (diag : Diagonal r) (a : Fin d) (h : Fin H)
    (one : ∀j,r a a j=if j=h then 1 else 0) :
    dimAction pos r diag a (Dim.stage (A pos r) 0 (unitVec (base pos a)))=
    Dim.stage (A pos r) h.val (unitVec (base pos a)) := by
  unfold dimAction
  rw [Dim.map_stage,R_unit,if_pos (chain_base pos a),base_row pos r diag a h one]
  have t:=Dim.stage_move (A:=A pos r) 0 h.val (unitVec (coord a h))
  rw [ticks_pow pos r a h h.val (Nat.le_refl _),Nat.zero_add] at t
  have e : coord a (⟨h.val-h.val,by omega⟩:Fin H)=base pos a := by
    congr 1;apply Fin.ext;exact Nat.sub_self _
  rw [e] at t
  exact t.symm

theorem other_base_action (diag : Diagonal r) (a j : Fin d) (ne : j≠a) (k : Nat) :
    dimAction pos r diag a (Dim.stage (A pos r) k (unitVec (base pos j)))=
    Dim.stage (A pos r) k (unitVec (base pos j)) := by
  unfold dimAction
  rw [Dim.map_stage,R_unit,chain_base,if_neg ne]

/-- Dummies use the unselected identity, not a phase on a nonexistent
orbit. This is the literal identity first factor, with all countdown
rows in the second factor. -/
def dummyStep : SE (A pos r) (A pos r) (Mat.id _) (A pos r) 1 :=
  elementary_of_factors _ _ (Mat.ext rfl) (Mat.ext rfl)

theorem dummy_dim (x : Dim (A pos r)) : Dim.map (Mat.id _) (dummyStep pos r).forward x=x := by
  obtain ⟨k,v,rfl⟩:=Dim.stage_surj x
  rw [Dim.map_stage];rfl

theorem dummy_act (single : UnitCounts r) (x : Point (A pos r)) :
    (PeriodicAction.slide (dummyStep pos r)).act x=x := by
  apply Point.ext;funext i
  let rs0 : (Mat.id _).thenM (A pos r)=A pos r:=Mat.ext rfl
  let sr0 : (A pos r).thenM (Mat.id _)=A pos r:=Mat.ext rfl
  let u:=unpack rs0 (x.word i)
  let v:=unpack rs0 (x.word (i+1))
  have us:= (fields rs0 (x.word i)).1
  have vs:= (fields rs0 (x.word (i+1))).1
  change u.left.src=(x.word i).src at us
  change v.left.src=(x.word (i+1)).src at vs
  have id_arrow (e : Arrow (Mat.id (d*H))) : e.src=e.dst := by
    apply Classical.byContradiction
    intro no
    have h:=e.copy.isLt
    change e.copy.val<(unitVec e.src e.dst).toNat at h
    rw [unitVec,if_neg no] at h;omega
  let b : Tile (A pos r) (Mat.id _) := ⟨u.right,v.left,(fields rs0 (x.word i)).2.trans ((x.next i).trans vs.symm)⟩
  have eq : ((PeriodicAction.slide (dummyStep pos r)).act x).word i=pack sr0 b := rfl
  rw [eq]
  apply arrow_key_inj pos r single
  · change u.right.src=(x.word i).src
    rw [←u.ok,←id_arrow u.left,us]
  · change v.left.dst=(x.word i).dst
    rw [←id_arrow v.left,vs,←x.next]

#print axioms rs
#print axioms sr
#print axioms rotation_act
#print axioms trajectory
#print axioms selected_base_action
#print axioms dummy_act
end
end SFTDimension.RotorBoardFactor
