import SFTDimension.ArithMixReduce
import SFTDimension.ArithMixZero
import SFTDimension.UnitDecision

/-!
Arbitrary presentations reducing to two vertices. The input may
include strong equivalences to the two reduced systems. Alternatively
the algorithm finds rectangular factorizations by itself. A definite
answer is available whenever both factorizations exist and the first
reduced determinant is 0, 1 or −1. Unequal reduced invariants also
give an immediate rejection. The precise domain is proved below.
-/
namespace SFTDimension.ArithMixReduce
open TraceZero ArithMix PeriodicAction

variable {d e : Nat} {A : Mat d d} {B : Mat e e} {P Q P' Q' : Two}

def Small (P : Two) : Prop := det P = 0 ∨ UnitDet P

instance (P : Two) : Decidable (Small P) := by
  unfold Small
  infer_instance

/-- If the invariants agree, the reduced determinant must be small.
If they disagree, the pair can already be distinguished. -/
def Handles (P Q : Two) : Prop := tr P = tr Q → det P = det Q → Small P

instance (P Q : Two) : Decidable (Handles P Q) := by
  unfold Handles
  infer_instance

theorem handles_left (p : Small P) (Q : Two) : Handles P Q := fun _ _ => p

theorem handles_right (P : Two) (q : Small Q) : Handles P Q := by
  intro _ e
  unfold Small UnitDet at *
  rwa [e]

def compareTwo (P Q : Two) : Bool :=
  if tr P ≠ tr Q ∨ det P ≠ det Q then false
  else if det P = 0 then true else UnitDecision.decideTwo P Q

theorem compare_iff (h : Handles P Q) :
    compareTwo P Q = true ↔ Topology.Conjugate P Q := by
  unfold compareTwo
  split
  next bad =>
    constructor
    · intro e
      contradiction
    · intro c
      obtain ⟨_,_,_,s⟩ := se_of_conjugate c
      obtain ⟨t,u⟩ := invariants_all s
      exact False.elim (bad.elim (fun f => f t) (fun f => f u))
  next ok =>
    have t : tr P = tr Q := Classical.byContradiction fun ne => ok (.inl ne)
    have u : det P = det Q := Classical.byContradiction fun ne => ok (.inr ne)
    split
    next z => exact ⟨fun _ => (zero_iff z).mpr ⟨t,u.symm.trans z⟩,fun _ => rfl⟩
    next nz => exact UnitDecision.correct ((h t u).resolve_left nz)

/-- Decision from any pair of known strong reductions, including
multi-step paths with arbitrary intermediate dimensions. -/
theorem transfer (a : Strong A P) (b : Strong B Q) (h : Handles P Q) :
    compareTwo P Q = true ↔ Topology.Conjugate A B := by
  rw [compare_iff h,AllSFT.conjugate_iff,AllSFT.conjugate_iff]
  exact ⟨fun s => a.trans (s.trans b.symm),fun s => a.symm.trans (s.trans b)⟩

/-- Transport the specified action to the reduced pair and back.
No choices of initial strong paths affect the final action. -/
theorem transfer_path (a : Strong A P) (b : Strong B Q) (h : Handles P Q)
    (U : Iso A B) : Path A B U.act := by
  obtain ⟨V,v⟩ := strong_iff_path.mp a
  obtain ⟨W,w⟩ := strong_iff_path.mp b
  let T := (V.flip.thenIso U).thenIso W
  obtain ⟨_,_,_,_,_,_,st⟩ := T.shift_equivalence
  obtain ⟨t,u⟩ := invariants_all st
  have p : Path P Q T.act := by
    rcases h t u with z | one
    · exact zero_path z T
    · exact UnitDecision.prescribed one T
  have eq : W.inv ∘ (T.act ∘ V.act) = U.act := by
    funext x
    change W.inv (W.act (U.act (V.inv (V.act x)))) = _
    rw [V.left,W.left]
  rw [← eq]
  exact (v.append p).append w.reverse

theorem transfer_prescribed (a : Strong A P) (b : Strong B Q) (h : Handles P Q)
    (U : Iso A B) : ∃ F, Traversal A B U.act F :=
  path_iff_traversal.mp (transfer_path a b h U)

theorem transfer_iso (a : Strong A P) (b : Strong B Q) (h : Handles P Q) :
    compareTwo P Q = true ↔ Nonempty (Iso A B) := by
  rw [transfer a b h,AllSFT.conjugate_iff]
  constructor
  · intro s
    obtain ⟨U,_⟩ := strong_iff_path.mp s
    exact ⟨U⟩
  · rintro ⟨U⟩
    exact (transfer_path a b h U).strong

/-- One step through an actual nonnegative rectangle. -/
def Reduces (A : Mat d d) (P : Two) : Prop :=
  ∃ (R : Mat d 2) (S : Mat 2 d), R.thenM S = A ∧ S.thenM R = P

theorem Reduces.strong (a : Reduces A P) : Strong A P := by
  obtain ⟨R,S,h,g⟩ := a
  exact .step R S h g

theorem Reduces.block (a : Reduces A P) :
    ∃ F : BlockIso A P, F.m = 1 ∧ F.n = 1 := by
  obtain ⟨_,_,h,g⟩ := a
  exact ⟨Bipartite.elementary h g,rfl,rfl⟩

theorem Reduces.invariants (a : Reduces A P) (b : Reduces A P') :
    tr P = tr P' ∧ det P = det P' := by
  obtain ⟨_,_,_,s⟩ := se_of_conjugate
    (AllSFT.conjugate_iff.mpr (a.strong.symm.trans b.strong))
  exact invariants_all s

theorem radius (a : Reduces A P) (b : Reduces B Q) (h : Handles P Q)
    (c : Topology.Conjugate A B) :
    ∃ F : BlockIso A B, F.m ≤ 4 ∧ F.n ≤ 4 := by
  obtain ⟨X,xm,xn⟩ := a.block
  obtain ⟨Y,ym,yn⟩ := b.block
  have cp := (compare_iff h).mp ((transfer a.strong b.strong h).mpr c)
  obtain ⟨_,_,_,st⟩ := se_of_conjugate cp
  obtain ⟨t,u⟩ := invariants_all st
  have middle : ∃ F : BlockIso P Q, F.m ≤ 2 ∧ F.n ≤ 2 := by
    rcases h t u with z|one
    · obtain ⟨F,m,n⟩ := zero_block z t (u.symm.trans z)
      exact ⟨F,by omega,by omega⟩
    · obtain ⟨F,m,n⟩ := UnitDecision.radius_one one cp
      exact ⟨F,by omega,by omega⟩
  obtain ⟨F,fm,fn⟩ := middle
  refine ⟨(X.thenIso F).thenIso Y.flip,?_,?_⟩
  · change X.m + F.m + Y.n ≤ 4
    omega
  · change Y.m + (F.n + X.n) ≤ 4
    omega

/-- A computed reduction may differ from a supplied one. -/
def compress (A : Mat d d) : Option Two :=
  (factor 2 A).map (fun p => p.2.thenM p.1)

theorem compress_sound (h : compress A = some P) : Reduces A P := by
  obtain ⟨⟨R,S⟩,hp,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨R,S,factor_sound hp,rfl⟩

theorem compress_complete (a : Reduces A P) :
    ∃ T, compress A = some T ∧ tr P = tr T ∧ det P = det T := by
  obtain ⟨R,S,p,q⟩ := a
  have yes : (compress A).isSome = true := by
    rw [compress,Option.isSome_map,factor_iff]
    exact ⟨R,S,p⟩
  obtain ⟨T,ht⟩ := Option.isSome_iff_exists.mp yes
  exact ⟨T,ht,Reduces.invariants (P := P) ⟨R,S,p,q⟩ (compress_sound ht)⟩

def recognize (A : Mat d d) : Bool :=
  match compress A with
  | none => false
  | some T => decide (Small T)

theorem recognize_iff :
    recognize A = true ↔ ∃ P, Reduces A P ∧ Small P := by
  constructor
  · intro h
    unfold recognize at h
    split at h
    next => contradiction
    next p e => exact ⟨p,compress_sound e,of_decide_eq_true h⟩
  · rintro ⟨P,a,h⟩
    obtain ⟨T,t,_,eq⟩ := compress_complete a
    rw [recognize,t]
    simp only [decide_eq_true_eq]
    unfold Small UnitDet at h ⊢
    rwa [← eq]

/-- The domain is intrinsic to the input. No choice of a particular
factorization or bound on its entries appears here. -/
def Domain (A : Mat d d) (B : Mat e e) : Prop :=
  ∃ P Q, Reduces A P ∧ Reduces B Q ∧ Handles P Q

theorem domain_left (ha : recognize A = true) (b : Factors 2 B) : Domain A B := by
  obtain ⟨P,a,p⟩ := recognize_iff.mp ha
  obtain ⟨R,S,s⟩ := b
  exact ⟨P,_,a,⟨R,S,s,rfl⟩,handles_left p _⟩

theorem domain_right (a : Factors 2 A) (hb : recognize B = true) : Domain A B := by
  obtain ⟨Q,b,q⟩ := recognize_iff.mp hb
  obtain ⟨R,S,s⟩ := a
  exact ⟨_,Q,⟨R,S,s,rfl⟩,b,handles_right _ q⟩

theorem Domain.inputs (h : Domain A B) :
    ∃ P Q, compress A = some P ∧ compress B = some Q ∧ Handles P Q := by
  obtain ⟨P,Q,a,b,g⟩ := h
  obtain ⟨X,x,t,u⟩ := compress_complete a
  obtain ⟨Y,y,v,w⟩ := compress_complete b
  refine ⟨X,Y,x,y,?_⟩
  unfold Handles Small UnitDet at g ⊢
  rwa [← t,← v,← u,← w]

/-- A partial decision on unrestricted input, with an explicit
distinction between rejection and inputs outside the proved domain. -/
def solve (A : Mat d d) (B : Mat e e) : Option Bool := do
  let P ← compress A
  let Q ← compress B
  if Handles P Q then some (compareTwo P Q) else none

theorem domain_iff : (solve A B).isSome = true ↔ Domain A B := by
  constructor
  · intro hs
    cases ea : compress A with
    | none => simp [solve,ea] at hs
    | some P =>
      cases eb : compress B with
      | none => simp [solve,ea,eb] at hs
      | some Q =>
        by_cases ok : Handles P Q
        · exact ⟨_,_,compress_sound ea,compress_sound eb,ok⟩
        · simp [solve,ea,eb,ok] at hs
  · intro h
    obtain ⟨P,Q,a,b,g⟩ := h.inputs
    simp [solve,a,b,g]

instance (A : Mat d d) (B : Mat e e) : Decidable (Domain A B) :=
  decidable_of_iff _ domain_iff

theorem correct (h : Domain A B) :
    solve A B = some true ↔ Topology.Conjugate A B := by
  obtain ⟨P,Q,a,b,g⟩ := h.inputs
  simpa [solve,a,b,g] using transfer (compress_sound a).strong (compress_sound b).strong g

theorem accepts : solve A B = some true ↔ Domain A B ∧ Topology.Conjugate A B := by
  constructor
  · intro hs
    have h := domain_iff.mp (Option.isSome_iff_exists.mpr ⟨_,hs⟩)
    exact ⟨h,(correct h).mp hs⟩
  · rintro ⟨h,c⟩
    exact (correct h).mpr c

theorem rejects : solve A B = some false ↔ Domain A B ∧ ¬ Topology.Conjugate A B := by
  constructor
  · intro hs
    have h := domain_iff.mp (Option.isSome_iff_exists.mpr ⟨_,hs⟩)
    exact ⟨h,fun c => Bool.noConfusion (Option.some.inj (hs.symm.trans ((correct h).mpr c)))⟩
  · rintro ⟨h,c⟩
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (domain_iff.mpr h)
    cases x with
    | true => exact (c ((correct h).mp hx)).elim
    | false => exact hx

theorem prescribed (h : Domain A B) (U : Iso A B) : ∃ F, Traversal A B U.act F := by
  obtain ⟨_,_,a,b,g⟩ := h
  exact transfer_prescribed a.strong b.strong g U

theorem iso_iff (h : Domain A B) :
    solve A B = some true ↔ Nonempty (Iso A B) := by
  obtain ⟨P,Q,a,b,g⟩ := h.inputs
  simpa [solve,a,b,g] using transfer_iso (compress_sound a).strong (compress_sound b).strong g

theorem accepted_radius (h : solve A B = some true) :
    ∃ F : BlockIso A B, F.m ≤ 4 ∧ F.n ≤ 4 := by
  obtain ⟨⟨_,_,a,b,g⟩,c⟩ := accepts.mp h
  exact radius a b g c

end SFTDimension.ArithMixReduce
