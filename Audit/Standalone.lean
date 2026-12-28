import SFTDimension.TotalDecision

/-! A statement in elementary terms. The definitions through Equivalent
use only natural numbers, finite indices, integers, functions and lists. -/
namespace Standalone
abbrev Array2 (d e : Nat) := Fin d → Fin e → Nat
variable {d e f : Nat} {A : Array2 d d} {B : Array2 e e}

structure Path (A : Array2 d d) where
  edge : Int → Fin d × Fin d × Nat
  valid : ∀ i, (edge i).2.2 < A (edge i).1 (edge i).2.1
  next : ∀ i, (edge i).2.1 = (edge (i+1)).1

def shift (x : Path A) : Path A where
  edge i := x.edge (i+1)
  valid i := x.valid (i+1)
  next i := x.next (i+1)

def continuous (F : Path A → Path B) :=
  ∀ (x : Path A) (s : Nat), ∃ r : Nat, ∀ y : Path A,
    (∀ i : Int, i.natAbs ≤ r → x.edge i = y.edge i) →
    ∀ j : Int, j.natAbs ≤ s → (F x).edge j = (F y).edge j

def conjugate (A : Array2 d d) (B : Array2 e e) :=
  ∃ (F : Path A → Path B) (G : Path B → Path A),
    (∀ x, G (F x) = x) ∧ (∀ y, F (G y) = y) ∧ continuous F ∧ continuous G ∧
    ∀ x, F (shift x) = shift (F x)

def product (R : Array2 d e) (S : Array2 e f) : Array2 d f :=
  fun i j => ((List.finRange e).map fun t => R i t * S t j).sum

inductive Equivalent : {d e : Nat} → Array2 d d → Array2 e e → Prop where
  | refl {d} (A : Array2 d d) : Equivalent A A
  | move {d e} (R : Array2 d e) (S : Array2 e d) : Equivalent (product R S) (product S R)
  | trans {d e f} {A : Array2 d d} {B : Array2 e e} {C : Array2 f f} :
      Equivalent A B → Equivalent B C → Equivalent A C

open SFTDimension SFTDimension.Signed SFTDimension.Topology
def answer (A : Array2 d d) (B : Array2 e e) : Bool := Shear.Full.run A B

def encode (x : Path A) : Point (matrix A) where
  word i := ⟨(x.edge i).1,(x.edge i).2.1,⟨(x.edge i).2.2,by rw [mult_matrix]; exact x.valid i⟩⟩
  next := x.next

def decode (x : Point (matrix A)) : Path A where
  edge i := ((x.word i).src,(x.word i).dst,(x.word i).copy.val)
  valid i := by
    have h := (x.word i).copy.isLt
    exact Nat.lt_of_lt_of_eq h (mult_matrix A _ _)
  next := x.next

theorem enc (x : Point (matrix A)) : encode (decode x) = x := rfl
theorem dec (x : Path A) : decode (encode x) = x := rfl
theorem arrow_eq {a b : Bipartite.Arrow (matrix A)}
    (h : (a.src,a.dst,a.copy.val) = (b.src,b.dst,b.copy.val)) : a = b := by
  cases a with
  | mk i j k =>
    cases b with
    | mk r s t =>
      change (i,j,k.val) = (r,s,t.val) at h
      obtain ⟨rfl,z⟩ := Prod.mk.inj h
      obtain ⟨rfl,u⟩ := Prod.mk.inj z
      exact congrArg (Bipartite.Arrow.mk i j) (show k = t from Fin.ext u)

theorem enc_shift (x : Path A) : encode (shift x) = (encode x).shift 1 := by
  apply Point.ext; funext i
  apply arrow_eq
  exact congrArg x.edge (Int.add_comm i 1)
theorem dec_shift (x : Point (matrix A)) : decode (x.shift 1) = shift (decode x) :=
  congrArg decode (enc_shift (decode x)).symm

theorem match_edges {x y : Path A} {r : Nat} :
    Agree r (encode x) (encode y) ↔ ∀ i : Int, i.natAbs ≤ r → x.edge i = y.edge i := by
  constructor
  · intro h i le
    exact congrArg (fun a => (a.src,a.dst,a.copy.val)) (h i le)
  · intro h i le
    exact arrow_eq (h i le)

theorem cont (F : Path A → Path B) :
    continuous F ↔ Continuous (fun x => encode (F (decode x))) := by
  constructor
  · intro h U u x a
    obtain ⟨s,t⟩ := u _ a
    obtain ⟨r,g⟩ := h (decode x) s
    exact ⟨r,fun y j => t _ (match_edges.mpr (g (decode y) (match_edges.mp j)))⟩
  · intro h x s
    obtain ⟨r,g⟩ := h _ (open_cylinder s (encode (F x))) (encode x) (Agree.refl _ _)
    exact ⟨r,fun y j => match_edges.mp (g (encode y) (match_edges.mpr j))⟩

theorem topology : conjugate A B ↔ Conjugate (matrix A) (matrix B) := by
  constructor
  · rintro ⟨F,G,l,r,c,t,h⟩
    refine ⟨⟨fun x => encode (F (decode x)),fun y => encode (G (decode y)),
      fun x => congrArg encode (l (decode x)), fun y => congrArg encode (r (decode y)),
      (cont F).mp c,(cont G).mp t,?_⟩⟩
    intro x
    dsimp only
    rw [dec_shift,h,enc_shift]
  · rintro ⟨H⟩
    refine ⟨fun x => decode (H.act (encode x)),fun y => decode (H.inv (encode y)),
      fun x => congrArg decode (H.left (encode x)),fun y => congrArg decode (H.right (encode y)),
      (cont _).mpr H.forward,(cont _).mpr H.backward,?_⟩
    intro x
    dsimp only
    rw [enc_shift,H.time,dec_shift]

theorem algebra : Equivalent A B ↔ RawMatrixDecision.SSE A B := by
  constructor
  · intro h
    induction h with
    | refl A => exact ⟨0,.nil A⟩
    | move R S => exact ⟨1,.cons R S (.nil _)⟩
    | trans _ _ i j =>
      obtain ⟨m,a⟩ := i
      obtain ⟨n,b⟩ := j
      exact ⟨m+n,a.append b⟩
  · rintro ⟨_,h⟩
    induction h with
    | nil A => exact .refl A
    | cons R S _ ih => exact .trans (.move R S) ih

theorem decision (A : Array2 d d) (B : Array2 e e) :
    (answer A B = true ↔ conjugate A B) ∧ (answer A B = true ↔ Equivalent A B) :=
  ⟨(Shear.Full.run_spec A B).1.trans topology.symm,(Shear.Full.run_spec A B).2.trans algebra.symm⟩

#check decision
#print axioms decision
end Standalone
