import SFTDimension.TransportNormalized

/-!
Turning localized lattice equalities into signed transports at the
original clocks. To encode a rational step one can transport the source
coordinates, then clear the same denominator on both coordinate systems.
Intermediate coordinates need not be bases, and the clocks can retain
their nilpotent kernels. No particular chain of intermediate lattices
or choice of kernel splitting is needed.
-/

namespace SFTDimension.Signed.Frame
open Transport
variable {d : Nat} {T : ZMat d d} (X Y : Frame T)

/-- Each generator eventually lies in the opposite lattice. The
exponents and preimages are not data for the algorithm. -/
def Enters : Prop :=
  ∀ i, ∃ (k : Nat) (y : Vec Y.r), Y.q y = T.iter k (X.q (unitVec i))

/-- The ambient action of the transport, with its forward delay. -/
def Carries (u : Transport X.A Y.A) : Prop :=
  ∀ x, Y.q (u.R x) = T.iter u.k (X.q x)

theorem power_q (n : Nat) (x) : X.q (X.A.iter n x) = T.iter n (X.q x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (X.time _).trans (congrArg T.act ih)

theorem extend_q {n m : Nat} (le : n ≤ m) {x y}
    (eq : Y.q y = T.iter n (X.q x)) :
    Y.q (Y.A.iter (m-n) y) = T.iter m (X.q x) := by
  rw [power_q,eq,←iter_add,Nat.add_sub_of_le le]

private theorem uniform (h : X.Enters Y) :
    ∃ (n : Nat) (R : ZMat X.r Y.r), ∀ x, Y.q (R x) = T.iter n (X.q x) := by
  let k := fun i => Classical.choose (h i)
  have ys (i) : ∃ y, Y.q y = T.iter (k i) (X.q (unitVec i)) := Classical.choose_spec (h i)
  let y := fun i => Classical.choose (ys i)
  have bounded (s : List (Fin X.r)) : ∃ n, ∀ i ∈ s, k i ≤ n := by
    induction s with
    | nil => exact ⟨0,by simp⟩
    | cons i s ih =>
      obtain ⟨n,hn⟩ := ih
      refine ⟨n + k i,fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl|a
      · omega
      · have := hn _ a; omega
  obtain ⟨n,hn⟩ := bounded (List.finRange X.r)
  let R := ZMat.ofRows (fun i => Y.A.iter (n-k i) (y i))
  have p (i) : Y.q (R (unitVec i)) = T.iter n (X.q (unitVec i)) := by
    have e : R (unitVec i) = Y.A.iter (n-k i) (y i) := funext (ZMat.entry_ofRows _ _)
    rw [e]
    exact extend_q X Y (hn i (List.mem_finRange _)) (Classical.choose_spec (ys i))
  have eq : R.mul Y.q = X.q.mul (T.iter n) := by
    have en : (R.mul Y.q).entry = (X.q.mul (T.iter n)).entry := funext p
    exact (R.mul Y.q).expand.symm.trans ((congrArg ZMat.ofRows en).trans (ZMat.expand _))
  exact ⟨n,R,fun x => congrArg (fun M => ZMat.act M x) eq⟩

/-- After a single advance the lift commutes with time exactly. -/
private theorem intertwine {R : ZMat X.r Y.r} {k b : Nat} (kill : Y.Kills b)
    (p : ∀ x, Y.q (R x) = T.iter k (X.q x)) (x) :
    Y.A.iter b (R (X.A x)) = Y.A (Y.A.iter b (R x)) := by
  rw [← ZMat.turn]
  apply kill
  rw [p,X.time,Y.time,p,ZMat.turn]

/-- The returning lift kills all residual ambiguity of preimages. -/
private theorem cancel {R : ZMat X.r Y.r} {S : ZMat Y.r X.r} {k l a b : Nat}
    (kill : X.Kills a)
    (p : ∀ x, Y.q (R x) = T.iter k (X.q x))
    (q : ∀ y, X.q (S y) = T.iter l (Y.q y)) (x) :
    X.A.iter a (S (Y.A.iter b (R x))) = X.A.iter (k+b+(l+a)) x := by
  rw [← Nat.add_assoc,iter_add X.A (k+b+l) a]
  apply kill
  rw [q,Y.power_q,p,X.power_q,←iter_add,←iter_add,Nat.add_assoc]

theorem present (hx : ∃ a, X.Kills a) (hy : ∃ b, Y.Kills b)
    (f : X.Enters Y) (g : Y.Enters X) :
    ∃ u : Transport X.A Y.A, X.Carries Y u ∧ Y.Carries X u.flip := by
  obtain ⟨a,ka⟩ := hx
  obtain ⟨b,kb⟩ := hy
  obtain ⟨k,R,p⟩ := uniform X Y f
  obtain ⟨l,S,q⟩ := uniform Y X g
  let u : Transport X.A Y.A :=
    ⟨R.mul (Y.A.iter b),S.mul (X.A.iter a),k+b,l+a,
      ⟨intertwine X Y kb p,intertwine Y X ka q,cancel X Y ka p q,
        by rw [Nat.add_comm (k+b)]; exact cancel Y X kb q p⟩⟩
  refine ⟨u,fun x => ?_,fun y => ?_⟩
  · change Y.q (Y.A.iter b (R x)) = T.iter (k+b) _
    rw [Y.power_q,p,iter_add]
  · change X.q (X.A.iter a (S y)) = T.iter (l+a) _
    rw [X.power_q,q,iter_add]

theorem unique_action (hy : ∃ b, Y.Kills b) {u v : Transport X.A Y.A}
    (p : X.Carries Y u) (q : X.Carries Y v) : u.Aligned v := by
  obtain ⟨b,k⟩ := hy
  refine ⟨v.k+b,u.k+b,by omega,fun x => ?_⟩
  rw [iter_add,iter_add]
  apply k
  rw [power_q,p,power_q,q,←iter_add,←iter_add,Nat.add_comm]

theorem action_comp (Z : Frame T) {u : Transport X.A Y.A} {v : Transport Y.A Z.A}
    (p : X.Carries Y u) (q : Y.Carries Z v) : X.Carries Z (u.comp v) := by
  intro x
  change Z.q (v.R (u.R x)) = T.iter (u.k+v.k) _
  rw [q,p,iter_add]

/-! Effective extraction. Enumerate matrices and both delays, with
decidable tests over the integers. Only termination uses the (possibly
non-effective) choices of representatives in the proof of uniformity. -/

private abbrev Pair (a b : Nat) := ZMat a b × ZMat b a × Nat × Nat

private def pairs (a b n : Nat) : List (Pair a b) :=
  let ns := List.range (n+1)
  ns.flatMap fun i => (Effective.box i a b).flatMap fun R =>
    (Effective.box i b a).flatMap fun S =>
      ns.flatMap fun k => ns.map fun l => (R,S,k,l)

private theorem all_pairs {a b : Nat} (R : ZMat a b) (S : ZMat b a) (k l : Nat) :
    ∃ n, (R,S,k,l) ∈ pairs a b n := by
  let I := integral (Mat.id b)
  obtain ⟨i,h⟩ := Effective.exhaustive (⟨b,R,S,I,I⟩ : Effective.Trial a b)
  obtain ⟨m,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨U,hu,h⟩ := List.mem_flatMap.mp h
  obtain ⟨V,hv,h⟩ := List.mem_flatMap.mp h
  obtain ⟨W,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨Z,_,e⟩ := List.mem_map.mp h
  cases e
  refine ⟨i+k+l,List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),?_⟩⟩
  refine List.mem_flatMap.mpr ⟨R,hu,List.mem_flatMap.mpr ⟨S,hv,?_⟩⟩
  exact List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨l,List.mem_range.mpr (by omega),rfl⟩⟩

private def Valid (p : Pair X.r Y.r) : Prop :=
  IntegralSE X.A Y.A p.1 p.2.1 (p.2.2.1+p.2.2.2) ∧
  p.1.mul Y.q = X.q.mul (T.iter p.2.2.1) ∧
  p.2.1.mul X.q = Y.q.mul (T.iter p.2.2.2)

private instance (p : Pair X.r Y.r) : Decidable (Valid X Y p) := by
  unfold Valid
  infer_instance

private def first {α : Type} (f : Nat → Option α) (h : ∃ b, (f b).isSome)
    (n : Nat) (past : ∀ i, i < n → (f i).isSome = false) : {x // ∃ i, f i = some x} :=
  match e : f n with
  | some x => ⟨x,n,e⟩
  | none => first f h (n+1) (by
      intro i hi
      by_cases a : i = n
      · rw [a,e]; rfl
      · exact past i (by omega))
termination_by Classical.choose h - n
decreasing_by
  have ht := Classical.choose_spec h
  have hn : n < Classical.choose h := by
    rcases Nat.lt_trichotomy n (Classical.choose h) with a|a|a
    · exact a
    · rw [←a,e] at ht; contradiction
    · rw [past _ a] at ht; contradiction
  omega

/-- An executable signed transport, directly on the clocks supplied.
All four inputs after X, Y are proof-only. -/
def connect (hx : ∃ a, X.Kills a) (hy : ∃ b, Y.Kills b)
    (f : X.Enters Y) (g : Y.Enters X) :
    {u : Transport X.A Y.A // X.Carries Y u ∧ Y.Carries X u.flip} :=
  let ok := fun p => decide (Valid X Y p)
  let scan := fun n => (pairs X.r Y.r n).find? ok
  have term : ∃ n, (scan n).isSome := by
    obtain ⟨u,p,q⟩ := X.present Y hx hy f g
    obtain ⟨n,h⟩ := all_pairs u.R u.S u.k u.l
    refine ⟨n,?_⟩
    cases e : scan n with
    | some => rfl
    | none =>
      have bad := List.find?_eq_none.mp (show (pairs X.r Y.r n).find? ok = none from e)
        _ h
      exact False.elim (bad (decide_eq_true (show Valid X Y (u.R,u.S,u.k,u.l) from
        ⟨u.se,zeq p,zeq q⟩)))
  let s := first scan term 0 (fun _ g => (Nat.not_lt_zero _ g).elim)
  have a : Valid X Y s.val := by
    obtain ⟨n,hn⟩ := s.property
    have ok' : ok s.val = true := List.find?_some
      (show (pairs X.r Y.r n).find? ok = some s.val from hn)
    exact of_decide_eq_true ok'
  ⟨⟨s.val.1,s.val.2.1,s.val.2.2.1,s.val.2.2.2,a.1⟩,
    fun x => congrArg (fun M => ZMat.act M x) a.2.1,
    fun y => congrArg (fun M => ZMat.act M y) a.2.2⟩

end SFTDimension.Signed.Frame
