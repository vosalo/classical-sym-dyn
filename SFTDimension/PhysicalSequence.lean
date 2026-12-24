import SFTDimension.PhysicalCoefficient

/-!
# Intermediates of an exact physical left correction

Each entry records the actual operator increment and the signed count
tables before and after the operation. They are in chronological order.
The counts are obtained from the transformed columns of I−M, including
at intermediate points where the graph need not be admissible.
-/

namespace SFTDimension.Stream.Physical
open Whitehead PresentationModel Precision LayerSymbol DirectCut Shear SeriesSlot
open Lean.Grind AddCommMonoid AddCommGroup
open Rectangle Rectangle.Positive.Coeff

variable {d e n h : Nat} {s : Fin (e+2)} {m : Fin 4 → Idx e}
  {A B C : Counts (e+2)} {U V R : Hom (Board e) (Board e)}

abbrev Operator (e : Nat) := Hom (Board e) (Board e)

/-- The columns of the start and end presentations are related by R. -/
def Sends (R : Operator e) (A B : Counts (e+2)) :=
  ∀ i, ∃ z, IsColumn z A i ∧ IsColumn (R z) B i

/-- An endpoint presented by an actual stream operator. -/
def Presents (F : Operator e) (A : Counts (e+2)) :=
  ∀ i, IsColumn (F (ins (position i) scalar)) A i

def countsOf (z : Fin (e+2) → Board e) : Counts (e+2) :=
  fun i => -atC (z i.dst) i.src (i.extra+1)

theorem countsOf_finite (z : Fin (e+2) → Board e) :
    Positive.Poly (countsOf z) := by
  have ev (i : Fin (e+2)) : ∃ n, ∀ k ≥ n, (pack e (z i)).atN (k+1) = fun _ => 0 := by
    obtain ⟨n,t⟩ := (pack e (z i)).law
    exact ⟨n,t⟩
  obtain ⟨n,p⟩ := uniform_fin ev
  refine ⟨n,fun i hi => ?_⟩
  have t : atC (z i.dst) i.src (i.extra+1) = 0 := congrFun (p i.extra hi i.dst) i.src
  rw [countsOf,t,Int.neg_zero]

theorem countsOf_eq {z : Fin (e+2) → Board e} (c : ∀ i, IsColumn (z i) A i) :
    countsOf z = A := by
  funext i
  rw [countsOf,c i.dst i.src (i.extra+1)]
  exact Int.neg_neg _

theorem Sends.finite (a : Sends R A B) : Positive.Poly A ∧ Positive.Poly B := by
  let z := fun i => Classical.choose (a i)
  have f (i) : IsColumn (z i) A i ∧ IsColumn (R (z i)) B i := Classical.choose_spec (a i)
  rw [←countsOf_eq (z:=z) (fun i => (f i).1),
    ←countsOf_eq (z:=fun i => R (z i)) (fun i => (f i).2)]
  exact ⟨countsOf_finite _,countsOf_finite _⟩

theorem delayZero (hh : 0 < h) (p : Delayed h V) (x : Board e) (i : Fin (e+2)) :
    atC (V x) i 0 = atC x i 0 := by
  have f : Deep h (V.plus (Hom.ident _).minus) := by
    intro z
    change Multiple h (V z + -z)
    rw [←sub_eq_add_neg]
    exact p z
  have t := delayed_at f hh x i
  rw [Hom.plus_fn,Hom.minus_fn,Hom.ident_fn,atC,code_add] at t
  change atC (V x) i 0 + atC (-x) i 0 = 0 at t
  rw [at_neg] at t
  omega

/-- Recover a signed intermediate from the input columns without an
assumption about the existence of an intermediate matrix. -/
theorem Sends.split (a : Sends (U.comp V) A B) (hh : 0 < h) (p : Delayed h V) :
    ∃ C, Sends V A C ∧ Sends U C B := by
  let z := fun i => Classical.choose (a i)
  have f (i) : IsColumn (z i) A i ∧ IsColumn (U (V (z i))) B i := Classical.choose_spec (a i)
  let C := countsOf (fun i => V (z i))
  have g (i) : IsColumn (V (z i)) C i := by
    intro j k
    cases k with
    | zero => rw [delayZero hh p,(f i).1 j 0]; rfl
    | succ k =>
      change _ = - -atC (V (z i)) j (k+1)
      rw [Int.neg_neg]
  exact ⟨C,fun i => ⟨z i,(f i).1,g i⟩,fun i => ⟨V (z i),g i,(f i).2⟩⟩

/-- The factor on the left is I+Y. -/
structure Stroke (e : Nat) where
  src : Counts (e+2)
  dst : Counts (e+2)
  P : Operator e
  Y : Operator e

structure Stroke.Valid (m : Fin 4 → Idx e) (s : Fin (e+2)) (h : Nat) (x : Stroke e) : Prop where
  support : Supports m x.P
  rectangle : Shear.Rect x.P x.Y
  supplier : Kills (proj (position s)) x.Y
  depth : Deep h x.Y
  acts : Acts x.Y x.src x.dst
  finite : Positive.Poly x.src ∧ Positive.Poly x.dst
  coefficients : SignedRect (coeff x.Y) ∧ ∃ N, Apply x.src x.dst (coeff x.Y) N
  move : Positive.Step s x.src x.dst
  short : ∀ i, i.extra+1 < h → x.src i = x.dst i

theorem Stroke.certify (x : Stroke e) (hm : Function.Injective m) (hh : 0 < h)
    (u : Supports m x.P) (r : Shear.Rect x.P x.Y)
    (f : Kills (proj (position s)) x.Y) (p : Deep h x.Y) (a : Acts x.Y x.src x.dst) :
    x.Valid m s h := by
  obtain ⟨rect,N,app⟩ := signed_action hm u r p hh a
  refine ⟨u,r,f,p,a,Sends.finite (R:=step x.Y) a,⟨rect,N,app⟩,?_,?_⟩
  · apply Rectangle.Positive.Coeff.left app rect
    intro i eq
    rw [coeff,code,eq,f]
    rfl
  · intro i hi
    exact (Rectangle.Positive.Coeff.short (w:=h-1) app
      (fun j hj => delayed_at p (by omega) _ _) i (by omega)).symm

def evaluate : List (Stroke e) → Operator e
  | [] => Hom.ident _
  | x :: t => (evaluate t).comp (step x.Y)

theorem evaluate_append (a b : List (Stroke e)) :
    evaluate (a++b) = (evaluate b).comp (evaluate a) := by
  induction a with
  | nil => rfl
  | cons x a i => rw [List.cons_append,evaluate,evaluate,i]; rfl

inductive Trace (m : Fin 4 → Idx e) (s : Fin (e+2)) (h : Nat) :
    Counts (e+2) → Counts (e+2) → List (Stroke e) → Prop where
  | done (A) : Trace m s h A A []
  | more {x : Stroke e} {B t} : x.Valid m s h → Trace m s h x.dst B t →
      Trace m s h x.src B (x::t)

variable {t u : List (Stroke e)}

theorem Trace.append (p : Trace m s h A B t) (q : Trace m s h B C u) :
    Trace m s h A C (t++u) := by
  induction p with
  | done => exact q
  | more a _ i => exact .more a (i q)

theorem Trace.all (p : Trace m s h A B t) : ∀ x ∈ t, x.Valid m s h := by
  induction p with
  | done => simp
  | more a _ i =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|b
    · exact a
    · exact i x b

/-- All short entries and the entire supplier row are constant along
the path, even if a table has negative entries elsewhere. -/
theorem Trace.constant (p : Trace m s h A B t) (i : Edge (e+2))
    (keep : i.src = s ∨ i.extra+1 < h) :
    A i = B i ∧ ∀ x ∈ t, A i = x.src i ∧ A i = x.dst i := by
  induction p with
  | done => exact ⟨rfl,by simp⟩
  | @more x B t a _ ih =>
    have same : x.src i = x.dst i := keep.elim (a.move.same i) (a.short i)
    refine ⟨same.trans ih.1,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|b
    · exact ⟨rfl,same⟩
    · exact ⟨same.trans (ih.2 _ b).1,same.trans (ih.2 _ b).2⟩

/-- The order of multiplication is opposite to the temporal order. Each
primitive rectangle contributes one actual stroke with a signed table. -/
theorem sequenceOfWord (hm : Function.Injective m) (hh : 0 < h)
    (w : Shear.Word (Supports m) (proj (position s)) h n R)
    (f : Sends R A B) :
    ∃ t, Trace m s h A B t ∧ t.length = n ∧ evaluate t = R := by
  induction w generalizing A B with
  | @one P Y u r k p =>
    let x : Stroke e := ⟨A,B,P,Y⟩
    exact ⟨[x],.more (x.certify hm hh u r k p f) (.done B),rfl,rfl⟩
  | @comp n₁ n₂ X Y _ wy ih jh =>
    obtain ⟨C,c,d⟩ := f.split hh wy.delay
    obtain ⟨earlier,b,eb,fb⟩ := jh c
    obtain ⟨later,a,ea,fa⟩ := ih d
    exact ⟨_,b.append a,by rw [List.length_append,eb,ea,Nat.add_comm],
      by rw [evaluate_append,fa,fb]⟩

/-- The endpoints are the two presentation operators acting on a common
right factor. This is the left-move form of (8). No transition, signed
intermediate table or auxiliary degree cutoff is part of the input. -/
theorem physicalSequence (D : Embedding d e (proj (position s)))
    (j : Fin d) (hh : 0 < h) {X Y : Auto (Board d)}
    (eq : EqualAt (4*h-1) X Y) (F : Operator e)
    (src : Presents ((D.lifted Y.f).comp F) A)
    (dst : Presents ((D.lifted X.f).comp F) B) :
    ∃ t, Trace D.m s h A B t ∧
      (evaluate t).comp (D.lifted Y.f) = D.lifted X.f := by
  obtain ⟨n,R,w,g⟩ := physicalEndpoint D j eq
  have action : Sends R A B := by
    intro i
    refine ⟨_,src i,?_⟩
    change IsColumn (((R.comp (D.lifted Y.f)).comp F) (ins (position i) scalar)) B i
    rw [g]
    exact dst i
  obtain ⟨t,a,_,b⟩ := sequenceOfWord D.distinct hh w action
  exact ⟨t,a,by rw [b,g]⟩

theorem Trace.admissible (p : Trace m s h A B t) (a : Good A)
    (ok : ∀ x ∈ t, Good x.dst) : Chain A B := by
  induction p with
  | done => exact .refl _
  | @more x B t u _ ih =>
    obtain ⟨r,n,c⟩ := u.coefficients
    have b := ok x (by simp)
    exact (Chain.row (toRow c r a b)).trans (ih b (fun y hy => ok y (List.mem_cons_of_mem _ hy)))

/-- The direct admissibility test can be replaced by the one-sided
supplier inequalities. The reference endpoint can vary by stroke. -/
theorem Trace.compare {H : Positive.Layout (e+2)} {A₀ B₀ : Counts (e+2)}
    (p : Trace m H.s h A B t)
    (ok : ∀ x ∈ t, H.Close A₀ x.src ∨ H.Close B₀ x.src)
    (tail : H.Compare A₀ B₀ B) : H.Compare A₀ B₀ A := by
  induction p with
  | done => exact tail
  | @more x B t v _ ih =>
    exact .step (ok _ (by simp)) v.move (ih (fun y hy => ok y (List.mem_cons_of_mem _ hy)) tail)

/-- The supplier row of the lifted endpoint tables is already invariant.
No equality of the distributor rows before the lift is needed. -/
theorem Trace.route {H : Positive.Layout (e+2)} {A₀ B₀ : Counts (e+2)}
    (p : Trace m H.s h A B t)
    (a : H.Reserves A₀) (b : H.Reserves B₀)
    (rowA : ∀ i : Edge (e+2), i.src = H.s → H.table A₀ i = A i)
    (rowB : ∀ i : Edge (e+2), i.src = H.s → H.table B₀ i = A i)
    (ok : ∀ x ∈ t, H.Close A₀ x.src ∨ H.Close B₀ x.src)
    (tail : Positive.Route H.F H.s H.seed B (H.table B₀)) :
    Positive.Route H.F H.s H.seed A (H.table B₀) := by
  induction p with
  | done => exact tail
  | @more x B t v _ ih =>
    refine .step ?_ v.move (ih (fun i hi => (rowA i hi).trans (v.move.same i hi))
      (fun i hi => (rowB i hi).trans (v.move.same i hi))
      (fun y hy => ok y (List.mem_cons_of_mem _ hy)) tail)
    rcases ok x (by simp) with left|right
    · exact a.buffered left rowA
    · exact b.buffered right rowB

/-- Left corrections on supplied presentations. Once the endpoint
identities and reserves are supplied, only intermediate deficit bounds
remain for conversion to a positive chain. -/
theorem suppliedSequence (H : Positive.Layout (e+2)) (D : Embedding d e (proj (position H.s)))
    (j : Fin d) (hh : 0 < h) {X Y : Auto (Board d)}
    (eq : EqualAt (4*h-1) X Y) (F : Operator e)
    (src : Presents ((D.lifted Y.f).comp F) (H.table A))
    (dst : Presents ((D.lifted X.f).comp F) (H.table B))
    (a : H.Reserves A) (b : H.Reserves B) :
    ∃ t, Trace D.m H.s h (H.table A) (H.table B) t ∧
      (evaluate t).comp (D.lifted Y.f) = D.lifted X.f ∧
      ((∀ x ∈ t, H.Close A x.src ∨ H.Close B x.src) → Chain (H.table A) (H.table B)) := by
  obtain ⟨t,p,e⟩ := physicalSequence D j hh eq F src dst
  refine ⟨t,p,e,fun ok => ?_⟩
  have r := p.route a b (fun _ _ => rfl) (fun i hi => (p.constant i (.inl hi)).1.symm)
    ok (.done (Positive.buffer_self b.ready b.table_finite))
  exact r.chain a.table_finite a.ready b.ready

end SFTDimension.Stream.Physical
