import SFTDimension.Shear

/-!
Sections 6 and 8. The algebra of changing cuts.
The excursion through the marked coordinate has outgoing prefix a,
return suffix b, entrance block x and departure block a y. All blocks
are additive maps commuting with t. The proofs allow noncommuting a and b,
in which case the marked block changes from I-ab to I-ba.
-/
namespace SFTDimension.Recut
open Whitehead Shear Lean.Grind AddCommMonoid AddCommGroup
variable {V X W : Space}

abbrev Core (V X : Space) := direct V (direct X X)
def core (V X : Space) := first V (direct X X)
def mark (V X : Space) := (first X X).comp (second V (direct X X))
def dummy (V X : Space) := (second X X).comp (second V (direct X X))

def block (C : Hom V V) (x : Hom X V) (y : Hom V X) (q : Hom X X) :
    Hom (direct V X) (direct V X) :=
  join ((C.comp (first V X)).plus (x.comp (second V X)).minus)
    ((q.comp (second V X)).plus (y.comp (first V X)).minus)

def matrix (C : Hom V V) (x : Hom X V) (y : Hom V X) (q : Hom X X) :
    Hom (Core V X) (Core V X) :=
  join ((C.comp (core V X)).plus (x.comp (mark V X)).minus)
    (join ((q.comp (mark V X)).plus (y.comp (core V X)).minus) (dummy V X))

def q (a b : Hom X X) := opp (a.comp b)

/-- Left change of generators obtained by splitting off the prefix,
clearing the old cut and moving the new cut into its place. -/
def A (x : Hom X V) (a b : Hom X X) : Hom (Core V X) (Core V X) :=
  let z := dummy V X
  let i := (mark V X).plus (a.comp z).minus
  join ((core V X).plus (x.comp i))
    (join ((b.comp i).plus z) i.minus)

def Ainv (x : Hom X V) (a b : Hom X X) : Hom (Core V X) (Core V X) :=
  let z := dummy V X
  let i := (mark V X).plus (b.comp z)
  join ((core V X).plus (x.comp z))
    (join (z.minus.plus (a.comp i)) i)

/-- Right change of relations, including the entrance to the new cut
from the core in the oriented formula AF = F'B. -/
def B (y : Hom V X) (a b : Hom X X) : Hom (Core V X) (Core V X) :=
  let c := core V X
  let i := ((y.comp c).plus (b.comp (mark V X))).plus (dummy V X)
  join c (join i ((mark V X).minus.plus (a.comp i)))

def Binv (y : Hom V X) (a b : Hom X X) : Hom (Core V X) (Core V X) :=
  let c := core V X
  let i := (mark V X)
  let z := (dummy V X).minus.plus (a.comp i)
  join c (join z (i.plus ((y.comp c).plus (b.comp z)).minus))

variable (C : Hom V V) (x : Hom X V) (y : Hom V X) (a b : Hom X X)

@[simp] theorem eval_A (c : V) (i z : X) :
    A x a b (c,(i,z)) = (c + x (i + -a z),(b (i + -a z) + z,-(i + -a z))) := rfl
@[simp] theorem eval_Ainv (c : V) (i z : X) :
    Ainv x a b (c,(i,z)) = (c + x z,(-z + a (i + b z),i + b z)) := rfl
@[simp] theorem eval_B (c : V) (i z : X) :
    B y a b (c,(i,z)) = (c,(y c + b i + z,-i + a (y c + b i + z))) := rfl
@[simp] theorem eval_Binv (c : V) (i z : X) :
    Binv y a b (c,(i,z)) = (c,(-z + a i,i + -(y c + b (-z + a i)))) := rfl
@[simp] theorem eval_q (i : X) : q a b i = i + -a (b i) := rfl
@[simp] theorem eval_matrix (z : Hom X X) (c : V) (i j : X) :
    matrix C x y z (c,(i,j)) = (C c + -x i,(z i + -y c,j)) := rfl

private theorem cr (u v : X) : u + v + -v = u := by rw [add_assoc,add_neg_cancel,add_zero]
private theorem cl (u v : X) : u + -v + v = u := by rw [add_assoc,neg_add_cancel,add_zero]
private theorem cp (u v : X) : u + (v + -u) = v := by rw [add_left_comm, add_neg_cancel,add_zero]
private theorem cn (u v : X) : u + v + -u = v := by rw [add_comm u v,cr]
private theorem cm (u v : X) : -(u + -v) + u = v := by
  rw [neg_add,neg_neg,add_comm,← add_assoc,add_neg_cancel,zero_add]
private theorem cd (u v : X) : -(-u + v) + v = u := by rw [neg_add,neg_neg,cl]

def left (x : Hom X V) (a b : Hom X X) : Auto (Core V X) where
  f := A x a b
  g := Ainv x a b
  left := by
    rintro ⟨c,i,z⟩
    rw [eval_A,eval_Ainv,Hom.neg,Hom.neg,cr,cn,neg_neg,cl]
  right := by
    rintro ⟨c,i,z⟩
    rw [eval_Ainv,eval_A,cr,neg_neg,Hom.neg,Hom.neg,cr,add_left_comm,neg_add_cancel,add_zero]

def right (y : Hom V X) (a b : Hom X X) : Auto (Core V X) where
  f := B y a b
  g := Binv y a b
  left := by
    rintro ⟨c,i,z⟩
    rw [eval_B,eval_Binv,cd,cn]
  right := by
    rintro ⟨c,i,z⟩
    rw [eval_Binv,eval_B,cp,cd]


/-- Exact stabilized integral equality for the recut on the entire
presentation, without inverting any block. -/
theorem intertwines (w : Core V X) :
    A x a b (matrix C x (a.comp y) (q a b) w) =
    matrix C (x.comp a) y (q b a) (B y a b w) := by
  obtain ⟨c,i,z⟩ := w
  rw [eval_matrix,eval_A,eval_B,eval_matrix,eval_q,eval_q]
  simp only [Hom.comp_fn]
  let j := y c + b i + z
  have e : (i + -a (b i) + -a (y c)) + -a z = i + -a j := by
    simp only [j,Hom.add,neg_add,add_assoc]
    rw [add_left_comm (-a (y c))]
  rw [e]
  change (C c + -x i + x (i + -a j),(b (i + -a j) + z,-(i + -a j))) =
    (C c + -x (a j),(j + -b (a j) + -y c,-i + a j))
  rw [x.add,Hom.neg,← add_assoc,cl,b.add,b.neg,neg_add,neg_neg]
  suffices b i + -b (a j) + z = j + -b (a j) + -y c by rw [this]
  rw [add_assoc,add_comm (-b (a j)) z,← add_assoc]
  conv => rhs; lhs; lhs; unfold j
  rw [add_assoc (y c), add_assoc (y c),cn]

/-- Images of the old cut and of the dummy. In particular the first
formula gives b times the new generator in isolation. -/
theorem old_mark (i : X) : A x a b (0,(i,0)) = (x i,(b i,-i)) := by
  simp [add_zero,zero_add,neg_zero]
theorem old_dummy (i : X) :
    A x a b (0,(0,i)) = (-x (a i),(q b a i,a i)) := by
  simp [zero_add,neg_neg,add_comm]


/-! Change both rectangular borders, with an invertible marked block.
There is no need to invert the core presentation. -/
variable (x' : Hom X V) (y' : Hom V X) (Q : Auto X)

def changeX (x x' : Hom X V) (Q : Auto X) :=
  moveLeft ((x'.plus x.minus).comp Q.g)

def changeY (y y' : Hom V X) (Q : Auto X) :=
  moveRight (Q.g.comp (y'.plus y.minus))

@[simp] theorem eval_block (z : Hom X X) (c : V) (i : X) :
    block C x y z (c,i) = (C c + -x i,z i + -y c) := rfl

@[simp] theorem eval_changeX (c : V) (i : X) :
    (changeX x x' Q).f (c,i) = (c + (x' (Q.g i) + -x (Q.g i)),i) := rfl

@[simp] theorem eval_changeY (c : V) (i : X) :
    (changeY y y' Q).f (c,i) = (c,i + Q.g (y' c + -y c)) := rfl

private local instance : Std.Associative (α := V.carrier) (· + ·) := ⟨add_assoc⟩
private local instance : Std.Commutative (α := V.carrier) (· + ·) := ⟨add_comm⟩

/-- All mixed-step error lies within the core, with an explicit formula. -/
theorem mixed (c : V) (i : X) :
    (changeX x x' Q).f (block C x' y' Q.f (c,i)) =
      (C c + -x i + (-x' (Q.g (y' c)) + x (Q.g (y' c))), Q.f i + -y' c) := by
  rw [eval_block,eval_changeX,Hom.add, Q.left, Hom.neg]
  simp only [Hom.add,Hom.neg,neg_add,neg_neg]
  apply Prod.ext
  case snd => rfl
  dsimp
  calc
    _ = C c + -x' i + x' i + -x i + (-x' (Q.g (y' c)) + x (Q.g (y' c))) := by ac_rfl
    _ = _ := by rw [cl]

/-- At the second step the mixed error cancels completely under the
Schur-complement condition. -/
theorem corrected (same : ∀ c, x' (Q.g (y' c)) = x (Q.g (y c))) (w : direct V X) :
    (changeX x x' Q).f (block C x' y' Q.f ((changeY y y' Q).f w)) =
      block C x y Q.f w := by
  obtain ⟨c,i⟩ := w
  rw [eval_changeY,mixed,eval_block,same,Hom.add (Q.f),Q.right,Hom.add x,Hom.add Q.g,
    Hom.neg Q.g,Hom.add x,Hom.neg x]
  apply Prod.ext <;> dsimp
  · rw [neg_add, neg_add,neg_neg,← add_assoc,add_assoc]
    calc
      _ = C c + -x i + -x (Q.g (y' c)) + x (Q.g (y' c)) + x (Q.g (y c)) + -x (Q.g (y c)) := by ac_rfl
      _ = _ := by rw [cl,cr]
  · rw [← add_assoc,add_assoc _ (-y c), add_comm (-y c), ← add_assoc, cr]

/-- Prefix/suffix exchange implies precisely the Schur-complement
condition used above, also for unequal invertible marked blocks. -/
theorem common_return (Q' : Auto X)
    (hQ : ∀ z, Q.f z = q a b z) (hQ' : ∀ z, Q'.f z = q b a z) (c : V) :
    (x.comp a) (Q'.g (y c)) = x (Q.g ((a.comp y) c)) := by
  rw [Hom.comp_fn,Hom.comp_fn]
  apply congrArg x.fn
  have E : ∀ z, Q.f (a z) = a (Q'.f z) := by
    intro z; rw [hQ,hQ',eval_q,eval_q,Hom.add,Hom.neg]
  have F : Function.Injective Q.f := by
    intro z w e; simpa [Q.left] using congrArg Q.g.fn e
  apply F
  rw [E,Q.right,Q'.right]


/-- Under simultaneous upper/lower elimination the core generators are
untouched, while the two marked coordinates transform by the isolated A.
The change on both inputs and outputs is given directly on triples. -/
theorem diagonalized_left (Q' : Auto X)
    (hQ : ∀ z, Q.f z = q a b z) (hQ' : ∀ z, Q'.f z = q b a z)
    (c : V) (i z : X) :
    let w := A x a b (c + -x (Q.g i),(i,z))
    (w.1 + x (a (Q'.g w.2.1)),w.2) = (c,(b (i + -a z) + z,-(i + -a z))) := by
  dsimp only [eval_A]
  apply Prod.ext
  case snd => rfl
  change c + -x (Q.g i) + x (i + -a z) + x (a (Q'.g (b (i + -a z) + z))) = c
  have E : ∀ y, Q.f (a y) = a (Q'.f y) := by
    intro w; rw [hQ,hQ',eval_q,eval_q,Hom.add,Hom.neg]
  have F : Function.Injective Q.f := by
    intro u v e; simpa [Q.left] using congrArg Q.g.fn e
  have eq : i + -a z + a (Q'.g (b (i + -a z) + z)) = Q.g i := by
    apply F
    rw [Hom.add,E,Q'.right,Q.right,hQ,eval_q,Hom.add a,← add_assoc,cl,cl]
  rw [add_assoc, ← x.add, eq,cl]

theorem diagonalized_right (Q' : Auto X)
    (hQ : ∀ z, Q.f z = q a b z) (hQ' : ∀ z, Q'.f z = q b a z)
    (c : V) (i z : X) :
    let w := B y a b (c,(i + Q.g (a (y c)),z))
    (w.1,(w.2.1 + -Q'.g (y c),w.2.2)) = (c,(b i + z,-i + a (b i + z))) := by
  have F : Function.Injective Q.f := by
    intro u v e; simpa [Q.left] using congrArg Q.g.fn e
  have E : ∀ w, Q.f (a w) = a (Q'.f w) := by
    intro w; rw [hQ,hQ',eval_q,eval_q,Hom.add,Hom.neg]
  have key : Q.g (a (y c)) = a (Q'.g (y c)) := by
    apply F; rw [E,Q'.right,Q.right]
  have aux : y c + b (Q.g (a (y c))) = Q'.g (y c) := by
    rw [key]
    have e := Q'.right (y c)
    rw [hQ',eval_q] at e
    exact (congrArg (fun w => w + b (a (Q'.g (y c)))) e.symm).trans (cl _ _)
  have e : y c + b (i + Q.g (a (y c))) + z = b i + z + Q'.g (y c) := by
    rw [b.add,add_left_comm, aux,add_assoc, add_comm (Q'.g (y c)),← add_assoc]
  dsimp only [eval_B]
  rw [e,cr,a.add,neg_add,key, add_assoc, add_left_comm (-(a (Q'.g (y c)))),
    neg_add_cancel,add_zero]


/-! Paired elementary lifts. The only necessary annihilation identity
is v F u = 0. No inverse of F is used anywhere in these lemmas. -/
namespace Paired

def unit {Y : Hom V V} (sq : Kills Y Y) : Auto V where
  f := step Y
  g := step Y.minus
  left x := by simp [Hom.add,sq x,add_assoc,add_zero,add_neg_cancel]
  right x := by simp [Hom.add,sq x,add_assoc,add_zero,neg_zero,neg_add_cancel]

structure Lift (F : Hom V V) (π : Hom V W) where
  L : Auto V
  R : Auto V
  preserve : ∀ w, L.f (F w) = F (R.f w)
  trivial : ∀ w, π (L.f w) = π w

variable {F : Hom V V} {π : Hom V W}

def Lift.comp (p r : Lift F π) : Lift F π where
  L := p.L.comp r.L
  R := p.R.comp r.R
  preserve w := by simp [Auto.comp,r.preserve,p.preserve]
  trivial w := by simp [Auto.comp,r.trivial,p.trivial]

def Lift.inverse (p : Lift F π) : Lift F π where
  L := p.L.inv
  R := p.R.inv
  preserve w := by
    have e := p.preserve (p.R.g w)
    rw [p.R.right] at e
    simpa [p.L.left] using congrArg p.L.g.fn e.symm
  trivial w := by
    have e := p.trivial (p.L.g w)
    rw [p.L.right] at e
    exact e.symm

def lift {u : Hom X V} {v : Hom V X} (kill : Kills π F)
    (orth : ∀ z, v (F (u z)) = 0) (h : Hom X X) : Lift F π where
  L := unit (Y := F.comp (u.comp (h.comp v))) (by intro w; simp [orth])
  R := unit (Y := u.comp (h.comp (v.comp F))) (by intro w; simp [orth])
  preserve w := by simp [unit,F.add]
  trivial w := by simp [unit,π.add,kill _,add_zero]

/-- Every lifted root with dummy row has exact orthogonality even when
the other vector is an arbitrary polynomial lift outside the dummy. -/
theorem dummy_row (F : Hom V V) (u : Hom X V) (z : X) :
    second V X (join (F.comp (first V X)) (second V X)
      (join u (Slots.nil X X) z)) = 0 := rfl

theorem dummy_col (F : Hom V V) (v : Hom V X) (z : X) :
    v (first V X (join (F.comp (first V X)) (second V X)
      (join (Slots.nil X V) (Hom.ident X) z))) = 0 := by
  change v (F 0) = 0
  rw [Hom.zero,Hom.zero]

/-- After reduction, a diagonalizing pair D,E and the row/column for
indices j,i produce the desired left elementary factor. -/
theorem diagonalize {i : Hom X V} {j : Hom V X} {D E : Auto V}
    (kill : Kills π F)
    (orth : ∀ z, j (D.f (F (E.f (i z)))) = 0) (h q d : Hom X X)
    (diag : ∀ z, D.f (F (E.f (i z))) = i (q z))
    (coef : ∀ z, q (h z) = d z) (w : V) :
    let l := lift (u := E.f.comp i) (v := j.comp D.f) kill orth h
    D.f (l.L.f (D.g w)) = w + i (d (j w)) := by
  simp [lift,unit,D.f.add,D.right,diag,coef]

end Paired
end SFTDimension.Recut

