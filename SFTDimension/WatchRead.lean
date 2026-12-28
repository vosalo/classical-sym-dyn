import SFTDimension.BridgeCharacter
namespace SFTDimension.Shear
open Signed Signed.Effective
structure Observation (A : Mat d d) (B : Mat e e) where
  flags : List (ZMat d d × ZMat e e)
  good : GoodList (integral A) (integral B) flags
  K : Type
  states : List K
  key : ∀ u : Arrow A B, OK flags u → K
  test : ∀ u : Arrow A B, OK flags u → Bool
  mem : ∀ u h, key u h ∈ states
  respects : ∀ u v h g, key u h = key v g → test u h = test v g
  same : ∀ u v h g, (u.comp v.flip).NilError → key u h = key v g
  pre : ∀ a b u v : Arrow A B, ∀ (_ha : OK flags a) (_hb : OK flags b) hu hv hw hz,
    key u hu = key v hv → key ((a.comp b.flip).comp u) hw = key ((a.comp b.flip).comp v) hz
end SFTDimension.Shear
namespace SFTDimension.Shear.Observation
open Signed Signed.Effective ClockTrace.Flex
variable {d e n : Nat} {A : Mat d d} {B : Mat e e}
  (s : Observation A B)

abbrev Lift := {u : Transport (integral A) (integral B) // OK s.flags u}

def stage (n : Nat) : List s.Lift :=
  (box n d e).flatMap fun R =>
    (box n e d).flatMap fun S =>
      (List.range (n+1)).flatMap fun k =>
        (List.range (n+1)).filterMap fun l =>
          if p : IntegralSE (integral A) (integral B) R S (k+l) then
            if h : OK s.flags (A:=A) (B:=B) ⟨R,S,k,l,p⟩ then some ⟨⟨R,S,k,l,p⟩,h⟩ else none
          else none

private theorem covers (M : ZMat d e) : ∃ n, ∀ k ≥ n, M ∈ box k d e := by
  have b (i : Fin d) : ∃ n, ∀ k ≥ n, ∀ j, (M.entry i j).natAbs ≤ k :=
    uniform_fin (P:=fun j k => (M.entry i j).natAbs ≤ k)
      (fun j => ⟨(M.entry i j).natAbs,fun _ h => h⟩)
  obtain ⟨n,h⟩ := uniform_fin (P:=fun i k => ∀ j, (M.entry i j).natAbs ≤ k) b
  exact ⟨n,fun k p => SignedBox.in_box (h k p)⟩

theorem appears (u : s.Lift) : ∃ n, u ∈ s.stage n := by
  obtain ⟨⟨R,S,k,l,eq⟩,h⟩ := u
  obtain ⟨a,p⟩ := covers R
  obtain ⟨b,q⟩ := covers S
  refine ⟨a+b+k+l,List.mem_flatMap.mpr ⟨R,p _ (by omega),
    List.mem_flatMap.mpr ⟨S,q _ (by omega),List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (by omega),
    List.mem_filterMap.mpr ⟨l,List.mem_range.mpr (by omega),?_⟩⟩⟩⟩⟩
  rw [dif_pos eq,dif_pos h]

def obtainData (pass : s.Lift → Bool) (yes : ∃ u, pass u = true) :
    {u : s.Lift // pass u = true} := by
  let ok (n : Nat) := (s.stage n).any pass
  have ex : ∃ n, ok n = true := by
    obtain ⟨u,p⟩ := yes
    obtain ⟨n,m⟩ := s.appears u
    exact ⟨n,List.any_eq_true.mpr ⟨_,m,p⟩⟩
  let n := MinimalRules.least ok ex 0 (by intros; omega)
  have h : ((s.stage n.val).find? pass).isSome = true :=
    List.find?_isSome.mpr (List.any_eq_true.mp n.property.1)
  exact ⟨_,List.find?_some (Option.some_get h).symm⟩

def splice (a b u : s.Lift) : s.Lift :=
  ⟨(a.val.comp b.val.flip).comp u.val, OK.splice a.property b.property u.property⟩

structure Reader {T : Setup n} (D E : Ideal T) where
  read : s.Lift → Map T D.e E.e
  onto : ∀ x, ∃ u, read u = x
  same : ∀ u v, (read u).pair.x = (read v).pair.x → (u.val.comp v.val.flip).NilError
  triple : ∀ u v w, (read (s.splice u v w)).pair.x =
    (read w).pair.x * (read v).pair.y * (read u).pair.x

namespace Reader
variable {s} {T : Setup n} {D E : Ideal T} (R : s.Reader D E)

def lift (x : Map T D.e E.e) :
    {u : s.Lift // (R.read u).pair.x = x.pair.x} := by
  let test := fun u => decide ((R.read u).pair.x = x.pair.x)
  have ex : ∃ u, test u = true := by
    obtain ⟨u,he⟩ := R.onto x
    exact ⟨u,decide_eq_true (congrArg (fun z => z.pair.x) he)⟩
  let v := s.obtainData test ex
  exact ⟨v.val,of_decide_eq_true v.property⟩

def row (x : Map T D.e E.e) : s.K := s.key _ (R.lift x).val.property

def test (x : Map T D.e E.e) := s.test _ (R.lift x).val.property

theorem row_mem (x : Map T D.e E.e) : R.row x ∈ s.states := s.mem _ _

theorem row_test (x y : Map T D.e E.e) (eq : R.row x = R.row y) :
    R.test x = R.test y := s.respects _ _ _ _ eq

theorem row_read (u : s.Lift) :
    R.row (R.read u) = s.key _ u.property :=
  s.same _ _ _ _ (R.same _ _ (R.lift (R.read u)).property)

open Lean.Grind Semiring

theorem lift_reverse (y : Map T D.e E.e) :
    (R.read (R.lift y).val).pair.y = y.pair.y := by
  let t := (R.read (R.lift y).val).pair
  have a : t.y=t.y*y.pair.x*y.pair.y := by rw [mul_assoc,y.pair.xy,t.sy.r]
  have b : t.x=y.pair.x := (R.lift y).property
  rw [←b,t.yx,y.pair.sy.l] at a
  exact a

theorem splice_row (x y v r : Map T D.e E.e)
    (er : r.pair.x = v.pair.x * y.pair.y * x.pair.x) :
    R.row r = s.key _ (s.splice (R.lift x).val (R.lift y).val (R.lift v).val).property := by
  apply s.same _ _ _ _ (R.same _ _ ?_)
  rw [R.triple,(R.lift r).property,(R.lift x).property,(R.lift v).property,er,R.lift_reverse y]

theorem stable : StableKey R.row := by
  intro x y v w eq r t er et
  rw [R.splice_row x y v r er,R.splice_row x y w t et]
  exact s.pre _ _ _ _ (R.lift x).val.property (R.lift y).val.property
    (R.lift v).val.property (R.lift w).val.property _ _ eq

def run (ht : (ordinary T).mem (time T)) : Bool :=
  D.existsTest E ht s.states.length R.test

theorem run_iff (ht : (ordinary T).mem (time T)) : R.run ht = true ↔ ∃ u h, s.test u h = true := by
  rw [run,D.existsTest_iff E ht s.states R.row R.row_mem R.stable _ R.row_test]
  constructor
  · rintro ⟨x,t⟩
    exact ⟨_,(R.lift x).val.property,t⟩
  · rintro ⟨u,a,b⟩
    refine ⟨R.read ⟨u,a⟩,?_⟩
    exact (s.respects _ _ _ _ (R.row_read ⟨u,a⟩)).trans b
end Reader

section
open Lean.Grind Semiring

variable {C : ZMat n n} {F : Cut C}
  (D : Part F (integral A)) (E : Part F (integral B))
  (fwd : ∀ R : ZMat d e, (∀ x, R (A x) = B (R x)) → (D.Allows E R ↔ Across s.flags R))
  (rev : ∀ S : ZMat e d, (∀ x, S (B x) = A (S x)) → (E.Allows D S ↔ Back s.flags S))

def readerOfParts : s.Reader D.ideal E.ideal where
  read u := D.read E u.val
    ((fwd _ u.val.se.forward).mpr u.property.1)
    ((rev _ u.val.se.backward).mpr u.property.2)
  onto := by
    intro x
    obtain ⟨u,h,g,v⟩ := D.realize E x
    refine ⟨⟨u,(fwd _ u.se.forward).mp h,(rev _ u.se.backward).mp g⟩,v⟩
  same := by
    intro u v eq
    exact D.ratio_nil E u.val v.val _ _ _ _ eq
  triple := by
    intro u v z
    have a (k : s.Lift) : D.Allows E k.val.R :=
      (fwd _ k.val.se.forward).mpr k.property.1
    have b (k : s.Lift) : E.Allows D k.val.S :=
      (rev _ k.val.se.backward).mpr k.property.2
    have first := D.read_comp E D u.val v.val.flip (a u) (b u) (b v) (a v)
    have last := D.read_comp D E (u.val.comp v.val.flip) z.val
      (D.allows_mul E D (a u) (b v)) (D.allows_mul E D (a v) (b u)) (a z) (b z)
    rw [first,←mul_assoc] at last
    exact last
end

#print axioms readerOfParts
#print axioms Reader.run
#print axioms Reader.run_iff

def reader := s.readerOfParts (part1 s.good) (part2 s.good) (allows1 s.good) (allows2 s.good)

def run : Bool := s.reader.run (Part.ordinary_time _)

theorem run_iff : s.run = true ↔ ∃ u h, s.test u h = true := s.reader.run_iff (Part.ordinary_time _)

#print axioms run
#print axioms run_iff

end SFTDimension.Shear.Observation
