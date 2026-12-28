import SFTDimension.BridgeGrowth
import SFTDimension.DimScalars

/-!
# Encoding a prescribed dimension isomorphism by marked return data

For ordered dimension isomorphism U represented by positive SE data
(R,S,k,l), we attach one marker per source vertex. The source
mark-to-core and core-to-mark matrices are both A^L. Target attachment
matrices are R B^(L-k) and S A^(L-l). These are strictly positive for
large L, and the complete rectangular return inventory agrees. The
encoded departure classes distinguish U from every other dimension
isomorphism. The weighted symbolic extension is treated separately in
Notes/MARKED-IMAGE-ENCODING-2026-12-24.md.
-/
namespace SFTDimension.MarkedImageEncoding
open Dim Bipartite
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

def depB (B : Mat e e) (R : Mat d e) (k L : Nat) : Mat d e :=
  R.thenM (B.pow (L-k))

def arrB (A : Mat d d) (S : Mat e d) (l L : Nat) : Mat e d :=
  S.thenM (A.pow (L-l))

/-- The two return matrices agree, not just their traces or diagonal
entries. The physical duration of each collar is L. -/
theorem return_eq {R : Mat d e} {S : Mat e d} {k l L : Nat}
    (h : SE A B R S (k+l)) (hk : k≤L) (hl : l≤L) (n : Nat) :
    ((A.pow L).thenM (A.pow n)).thenM (A.pow L) =
      ((depB B R k L).thenM (B.pow n)).thenM (arrB A S l L) := by
  apply Mat.ext
  funext x
  change A.pow L (A.pow n (A.pow L x)) =
    A.pow (L-l) (S (B.pow n (B.pow (L-k) (R x))))
  rw [←Mat.pow_add A L n, ←Mat.pow_add A (L+n) L,
      ←Mat.pow_add B (L-k) n, commute_pow S h.backward, h.rs,
      ←Mat.pow_add A (k+l) (L-k+n), ←Mat.pow_add A (k+l+(L-k+n)) (L-l)]
  rw [show L+n+L=k+l+(L-k+n)+(L-l) by omega]

/-- The encoded departure class of marker i on the source side is the
stage-zero generator itself, independently of L. -/
theorem source_boundary (A : Mat d d) (L : Nat) (i : Fin d) :
    stage A L (A.pow L (unitVec i)) = stage A 0 (unitVec i) :=
  by simpa only [Nat.zero_add] using (stage_move (A:=A) 0 L (unitVec i))

/-- On the target side the associated departure class is exactly the
specified image of that source generator. -/
theorem target_boundary {U : Iso A B} {R : Mat d e} {k L : Nat}
    (rep : Represents U.act R k) (hk : k≤L) (i : Fin d) :
    stage B L (depB B R k L (unitVec i)) = U.act (stage A 0 (unitVec i)) := by
  rw [rep 0, Nat.zero_add]
  change stage B L (B.pow (L-k) (R (unitVec i))) = _
  simpa only [Nat.add_sub_of_le hk] using stage_move k (L-k) (R (unitVec i))

/-- No residual freedom of the dimension action remains once all the
marked departure classes agree. -/
theorem determines {u v : Dim A → Dim B} (hu : Morphism u) (hv : Morphism v)
    (L : Nat) (agree : ∀ i, u (stage A L (A.pow L (unitVec i))) =
      v (stage A L (A.pow L (unitVec i)))) : u = v := by
  have atZero i := by
    have h := agree i
    rw [source_boundary] at h
    exact h
  have allStages (n : Nat) : ∀ i, u (stage A n (unitVec i)) =
      v (stage A n (unitVec i)) := by
    induction n with
    | zero => exact atZero
    | succ n ih =>
      intro i
      rw [←delay_stage,hu.delay_eq,hv.delay_eq,ih]
  funext z
  obtain ⟨n,x,rfl⟩ := stage_surj z
  apply vec_ind (P:=fun y => u (stage A n y) = v (stage A n y))
  · simp [hu.zero,hv.zero]
  · exact allStages n
  · intro a b ha hb
    rw [stage_add,hu.add,hv.add,ha,hb]
  · intro a ha
    rw [stage_neg,hu.neg,hv.neg,ha]

/-- A primitive core has no empty rows in any of its powers. -/
theorem nonzero_row (h : Primitive A) (n : Nat) (i : Fin d) :
    ∃ j, 0 < mult (A.pow n) i j := by
  obtain ⟨N,_,pos⟩ := BridgeGrowth.powers_positive h
  apply Classical.byContradiction
  intro no
  have z : A.pow n (unitVec i) = fun _ => 0 := by
    funext j
    rw [←mult_cast]
    have he := Nat.eq_zero_of_not_pos (fun p => no ⟨j,p⟩)
    simp [he]
  have absurd : mult (A.pow (n+N)) i i = 0 := by
    apply Int.natCast_inj.mp
    rw [mult_cast,Mat.pow_add,z,Mat.zero]
    rfl
  have hp := pos (n+N) (by omega) i i
  omega

/-- Both intertwining matrices of any lagged SE between primitive
presentations have every row nonempty, including lag zero. -/
theorem forward_nonzero {R : Mat d e} {S : Mat e d} {m : Nat}
    (hA : Primitive A) (h : SE A B R S m) (i : Fin d) :
    ∃ j, 0 < mult R i j := by
  obtain ⟨j,hj⟩ := nonzero_row hA m i
  apply Classical.byContradiction
  intro no
  have z : R (unitVec i) = fun _ => 0 := by
    funext a
    rw [←mult_cast]
    have he := Nat.eq_zero_of_not_pos (fun p => no ⟨a,p⟩)
    simp [he]
  have hz : mult (A.pow m) i j = 0 := by
    apply Int.natCast_inj.mp
    rw [mult_cast,←h.rs,z,Mat.zero]
    rfl
  omega

/-- The constructed attachment matrices can all be made strictly
positive at one common physical duration; already enough to make each
ambient graph primitive once single unit loops are inserted. -/
theorem positive_encoding {R : Mat d e} {S : Mat e d} {k l : Nat}
    (hA : Primitive A) (hB : Primitive B) (h : SE A B R S (k+l)) :
    ∃ L, 0<L ∧ k≤L ∧ l≤L ∧
      (∀ i j, 0 < mult (A.pow L) i j) ∧
      (∀ i j, 0 < mult (depB B R k L) i j) ∧
      (∀ i j, 0 < mult (arrB A S l L) i j) := by
  obtain ⟨a,pa,ap⟩ := BridgeGrowth.powers_positive hA
  obtain ⟨b,pb,bp⟩ := BridgeGrowth.powers_positive hB
  let L := k+l+a+b+1
  have rev : SE B A S R (k+l) := ⟨h.backward,h.forward,h.sr,h.rs⟩
  refine ⟨L,by unfold L; omega,by unfold L; omega,by unfold L; omega,
    ap L (by unfold L; omega), ?_, ?_⟩
  · intro i j
    obtain ⟨t,ht⟩ := forward_nonzero hA h i
    exact Nat.lt_of_lt_of_le (Nat.mul_pos ht (bp (L-k) (by unfold L; omega) t j))
      (BridgeGrowth.via R (B.pow (L-k)) i t j)
  · intro i j
    obtain ⟨t,ht⟩ := forward_nonzero hB rev i
    exact Nat.lt_of_lt_of_le (Nat.mul_pos ht (ap (L-l) (by unfold L; omega) t j))
      (BridgeGrowth.via S (A.pow (L-l)) i t j)

/-- All input isomorphisms admit such compatible, strictly positive
return data, with their specified dimension action detected by the
marker names. This is purely algebraic, not yet existence of a physical
marked conjugacy. -/
theorem encoding (hA : Primitive A) (hB : Primitive B) (U : Iso A B) :
    ∃ (R : Mat d e) (S : Mat e d) (k l L : Nat),
      0<L ∧ k≤L ∧ l≤L ∧
      (∀ i j, 0 < mult (A.pow L) i j) ∧
      (∀ i j, 0 < mult (depB B R k L) i j) ∧
      (∀ i j, 0 < mult (arrB A S l L) i j) ∧
      (∀ n, ((A.pow L).thenM (A.pow n)).thenM (A.pow L) =
        ((depB B R k L).thenM (B.pow n)).thenM (arrB A S l L)) ∧
      (∀ u : Dim A → Dim B, Morphism u →
        ((∀ i, u (stage A L (A.pow L (unitVec i))) =
          stage B L (depB B R k L (unitVec i))) ↔ u=U.act)) := by
  obtain ⟨k,l,R,S,hr,_,h⟩ := U.shift_equivalence
  obtain ⟨L,p,hk,hl,pa,pb,ps⟩ := positive_encoding hA hB h
  refine ⟨R,S,k,l,L,p,hk,hl,pa,pb,ps,return_eq h hk hl,fun u hu => ?_⟩
  constructor
  · intro hp
    apply determines hu U.forward L
    intro i
    rw [hp i,target_boundary hr hk, source_boundary]
  · rintro rfl i
    rw [source_boundary,target_boundary hr hk]

/-- In a normalized marked system with a unique loop at every marker,
finite fibers at a future consisting of that loop enforce equal arrival
counts. Isolated mark fibers then force equal departure counts, without
a gcd-support or rational scaling hypothesis. -/
theorem unique_loop_fibers {I W V : Type} (P₁ P₂ : I → W → Nat) (Q₁ Q₂ : I → V → Nat)
    (arrival : ∀ i v, Q₁ i v = Q₂ i v)
    (pair : ∀ i v w, Q₁ i v * P₁ i w = Q₂ i v * P₂ i w)
    (nonzero : ∀ i, ∃ v, 0 < Q₁ i v) : P₁=P₂ ∧ Q₁=Q₂ := by
  refine ⟨?_,funext fun i => funext (arrival i)⟩
  funext i w
  obtain ⟨v,hv⟩ := nonzero i
  apply Nat.mul_left_cancel hv
  rw [pair,arrival]

/-- Equal return inventories and spanning departure rows also force
arrival agreement after a common stabilization, even without geometric
duality. The exact hypotheses are that all row generators of one
chosen power are integral combinations on which the arrival difference
vanishes. This form uses an abstract positive matrix D of test rows. -/
theorem arrivals_detected {m f : Nat} (C : Mat m m) (P : Mat d m)
    (Q₁ Q₂ : Mat m f) (N : Nat)
    (same : ∀ y, Q₁ (P y) = Q₂ (P y))
    (span : ∀ i, ∃ y, P y = C.pow N (unitVec i)) :
    (C.pow N).thenM Q₁ = (C.pow N).thenM Q₂ := by
  apply Mat.ext
  apply funext
  apply Mat.by_rows
  intro i
  obtain ⟨y,hy⟩ := span i
  change Q₁ (C.pow N (unitVec i)) = Q₂ (C.pow N (unitVec i))
  rw [←hy]
  exact same y

/-- The actual direct-limit generation property is sufficient: if the
common departure profiles represent a surjective dimension map at a
fixed collar stage, and all return counts agree, then the arrivals
become equal after a common further power. This needs neither rational
span tests nor the dual-action bridge. -/
theorem arrivals_detected_limit {m f : Nat} {C : Mat m m}
    {U : Iso A C} {P : Mat d m} {L : Nat} (rep : Represents U.act P L)
    (Q₁ Q₂ : Mat m f)
    (same : ∀ n y, Q₁ (C.pow n (P y)) = Q₂ (C.pow n (P y))) :
    ∃ N, (C.pow N).thenM Q₁ = (C.pow N).thenM Q₂ := by
  have basis (i : Fin m) : ∃ N, ∀ n ≥ N,
      Q₁ (C.pow n (unitVec i)) = Q₂ (C.pow n (unitVec i)) := by
    obtain ⟨k,y,hy⟩ := stage_surj (U.inv (stage C 0 (unitVec i)))
    have he : stage C 0 (unitVec i) = stage C (k+L) (P y) := by
      rw [←rep k y,hy,U.right]
    obtain ⟨N,hN⟩ := eq_stage.mp he
    refine ⟨N,fun n hn => ?_⟩
    have h := hN n hn
    rw [Nat.sub_zero] at h
    rw [h]
    exact same (n-(k+L)) y
  obtain ⟨N,h⟩ := uniform_fin basis
  refine ⟨N,Mat.ext (funext (Mat.by_rows (R:=(C.pow N).thenM Q₁)
      (S:=(C.pow N).thenM Q₂) (h N (Nat.le_refl N))))⟩

/-- The hypothesis of uniform return equality above can be stated
entrywise just for the named marker generators. -/
theorem arrivals_detected_rows {m f : Nat} {C : Mat m m}
    {U : Iso A C} {P : Mat d m} {L : Nat} (rep : Represents U.act P L)
    (Q₁ Q₂ : Mat m f)
    (same : ∀ n i, Q₁ (C.pow n (P (unitVec i))) = Q₂ (C.pow n (P (unitVec i)))) :
    ∃ N, (C.pow N).thenM Q₁ = (C.pow N).thenM Q₂ := by
  apply arrivals_detected_limit rep Q₁ Q₂
  intro n
  exact Mat.by_rows (R:=(P.thenM (C.pow n)).thenM Q₁)
    (S:=(P.thenM (C.pow n)).thenM Q₂) (same n)


section Cyclic
open Signed

private theorem mat_scale (R : Mat d e) (m : Nat) (x : Vec d) (i : Fin e) :
    R (fun j => (m:Int)*x j) i = (m:Int)*R x i := by
  induction m with
  | zero => simp
  | succ n ih =>
    simp only [Int.natCast_succ,Int.add_mul,Int.one_mul,R.add,ih]

private theorem copies_inj {m : Nat} {x y : Dim A} (hm : 0<m)
    (h : copies m x = copies m y) : x=y := by
  obtain ⟨k,v,w,rfl,rfl⟩ := same_stage x y
  rw [copies_stage,copies_stage,eq_stage] at h
  obtain ⟨N,hN⟩ := h
  apply eq_stage.mpr
  refine ⟨N,fun n hn => ?_⟩
  funext i
  have he := congrFun (hN n hn) i
  rw [mat_scale,mat_scale] at he
  exact Int.eq_of_mul_eq_mul_left (by omega : (m:Int)≠0) he

private theorem morph_copies {u : Dim A → Dim B} (h : Morphism u) (n) (x : Dim A) :
    u (copies n x) = copies n (u x) := by
  induction n with
  | zero => exact h.zero
  | succ n ih => rw [copies,h.add,ih,copies]

/-- Integer-linear span of the forward dimension-time orbit of a
single row. We need rational cyclicity only, not a single integral
cyclic generator. -/
inductive CyclicSpan (A : Mat d d) (p : Vec d) : Dim A → Prop where
  | zero : CyclicSpan A p 0
  | gen (n : Nat) : CyclicSpan A p (stage A 0 (A.pow n p))
  | add {x y} : CyclicSpan A p x → CyclicSpan A p y → CyclicSpan A p (x+y)
  | neg {x} : CyclicSpan A p x → CyclicSpan A p (-x)

def RationalCyclic (A : Mat d d) (p : Vec d) : Prop :=
    ∀ i : Fin d, ∃ m : Nat, 0<m ∧ CyclicSpan A p (copies m (stage A 0 (unitVec i)))

/-- One departure class suffices if its forward orbit rationally spans
the stable row module. This is an exact torsion-free uniqueness lemma
for arbitrary singular matrices. -/
theorem determines_cyclic {p : Vec d} (cyclic : RationalCyclic A p)
    {u v : Dim A → Dim B} (hu : Morphism u) (hv : Morphism v)
    (eq : u (stage A 0 p) = v (stage A 0 p)) : u=v := by
  have poweq (n : Nat) : u (stage A 0 (A.pow n p)) = v (stage A 0 (A.pow n p)) := by
    induction n with
    | zero => exact eq
    | succ n ih => rw [Mat.pow_succ,←time_stage,hu.equiv,hv.equiv,ih]
  have spanequal {z : Dim A} (h : CyclicSpan A p z) : u z=v z := by
    induction h with
    | zero => simp [hu.zero,hv.zero]
    | gen n => exact poweq n
    | add _ _ h1 h2 => rw [hu.add,hv.add,h1,h2]
    | neg _ ih => rw [hu.neg,hv.neg,ih]
  apply determines hu hv 0
  intro i
  rw [source_boundary]
  obtain ⟨m,hm,hs⟩ := cyclic i
  apply copies_inj hm
  rw [←morph_copies hu,←morph_copies hv]
  exact spanequal hs

end Cyclic

end SFTDimension.MarkedImageEncoding
