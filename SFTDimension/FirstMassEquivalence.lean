import SFTDimension.FirstMassTransport
import SFTDimension.CommonHubMenu

/-! Exact first-return mass invariance under all within-system
hub-preserving recodings, including rank changes, without first
constructing general weighted periodic tilings. At any finite cutoff
drain the hub row, making all short first returns single loop letters;
the existing checked based-tiling counts then compare the direct loops.
The reverse drainage map is the greedy parser of named merge bundles. -/
namespace SFTDimension.ReturnPathMass
open Rectangle
variable {d : Nat} {A : Counts d} {o u : Fin d}
variable (c : Letter A)

theorem Until.collapse {w : List (Letter (changed c))}
    (h : Until o u (expandWord c w)) : Until o u w := by
  induction w generalizing u with
  | nil => exact h
  | cons z w ih =>
    have es := decode_edge c z
    unfold expandWord at h
    rw [List.flatMap_cons] at h
    cases b : decode c z with
    | single x ne =>
      rw [b] at h es
      change x.edge=z.edge at es
      have hh : Until o u (x::expandWord c w) := h
      exact ⟨hh.1,by rw [←es]; exact hh.2.1,ih (by rw [←es]; exact hh.2.2)⟩
    | pair y link =>
      rw [b] at h es
      have src : c.edge.src=z.edge.src := by simpa [Bundle.edge] using congrArg (fun e : Edge d=>e.src) es
      have dst : y.edge.dst=z.edge.dst := by simpa [Bundle.edge] using congrArg (fun e : Edge d=>e.dst) es
      have hh : Until o u (c::y::expandWord c w) := h
      exact ⟨hh.1,by rw [←src]; exact hh.2.1,ih (by rw [←dst]; exact hh.2.2.2.2)⟩

theorem Return.collapse {w : List (Letter (changed c))}
    (h : Return o (expandWord c w)) : Return o w := by
  cases w with
  | nil => exact False.elim h
  | cons z w =>
    have es := decode_edge c z
    unfold expandWord at h
    rw [List.flatMap_cons] at h
    cases b : decode c z with
    | single x ne =>
      rw [b] at h es
      change x.edge=z.edge at es
      have hh : Return o (x::expandWord c w) := h
      exact ⟨by rw [←es]; exact hh.1,Until.collapse c (by rw [←es]; exact hh.2)⟩
    | pair y link =>
      rw [b] at h es
      have src : c.edge.src=z.edge.src := by simpa [Bundle.edge] using congrArg (fun e : Edge d=>e.src) es
      have dst : y.edge.dst=z.edge.dst := by simpa [Bundle.edge] using congrArg (fun e : Edge d=>e.dst) es
      have hh : Return o (c::y::expandWord c w) := h
      exact ⟨by rw [←src]; exact hh.1,Until.collapse c (by rw [←dst]; exact hh.2.2.2)⟩

/-- Greedy parsing of a finite walk ending at the hub. A final unpaired
pivot cannot occur because its destination differs from the hub. -/
theorem expandWord_surj_walk (good : Good A) (notHub : c.edge.dst≠o)
    {w : List (Letter A)} (walk : Walk u o w) :
    ∃ z, expandWord c z=w := by
  suffices q : ∀ n : Nat, ∀ (w : List (Letter A)) (u : Fin d),
    w.length=n → Walk u o w → ∃ z,expandWord c z=w from q w.length w u rfl walk
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro w u len walk
    cases w with
    | nil => exact ⟨[],rfl⟩
    | cons a w =>
      by_cases e : a=c
      · subst a
        cases w with
        | nil =>
          have dst : c.edge.dst=o := walk.2
          exact False.elim (notHub dst)
        | cons b w =>
          have link : c.edge.dst=b.edge.src := walk.2.1.symm
          obtain ⟨z,eq⟩ := ih w.length (by simp at len; omega) w b.edge.dst rfl walk.2.2
          refine ⟨encode good (.pair b link)::z,?_⟩
          unfold expandWord at *
          rw [List.flatMap_cons,decode_encode,eq]
          rfl
      · obtain ⟨z,eq⟩ := ih w.length (by simp at len; omega) w a.edge.dst rfl walk.2
        refine ⟨encode good (.single a e)::z,?_⟩
        unfold expandWord at *
        rw [List.flatMap_cons,decode_encode,eq]
        rfl

theorem Return.walk {w : List (Letter A)} (h : Return o w) : Walk o o w := by
  cases w with
  | nil => exact False.elim h
  | cons a w => exact ⟨h.1,h.2.walk⟩

theorem expandWord_surj_return (good : Good A) (notHub : c.edge.dst≠o)
    {w : List (Letter A)} (first : Return o w) :
    ∃ z, expandWord c z=w ∧ Return o z := by
  obtain ⟨z,e⟩ := expandWord_surj_walk c good notHub first.walk
  exact ⟨z,e,Return.collapse c (e.symm ▸ first)⟩

noncomputable def collapseWord (good : Good A) (notHub : c.edge.dst≠o) (w : List (Letter A)) :
    List (Letter (changed c)) := by
  classical
  exact if h : Return o w then Classical.choose (expandWord_surj_return c good notHub h) else []

theorem collapseWord_spec (good : Good A) (notHub : c.edge.dst≠o) {w : List (Letter A)}
    (h : Return o w) :
    expandWord c (collapseWord c good notHub w)=w ∧
      Return o (collapseWord c good notHub w) := by
  classical
  unfold collapseWord
  rw [dif_pos h]
  exact Classical.choose_spec (expandWord_surj_return c good notHub h)

end SFTDimension.ReturnPathMass

namespace SFTDimension.ReturnPathMass
open Rectangle Lean.Grind Semiring Std AnalyticMatrix
variable {d : Nat} {A B : Counts d} {o : Fin d}
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {s M : K} {N : Nat}
set_option linter.unusedSectionVars false

/-- Only families with total constituent length at most N are tested. -/
def FirstMassAt (A : Counts d) (o : Fin d) (s M : K) (N : Nat) : Prop :=
  ∀ R : List (List (Letter A)), R.Nodup →
    (∀ w∈R, FirstOrLoop o w ∧ length w≤N) →
    (R.map fun w=>s^length w).sum ≤ M

theorem FullFirstMassBound.at_cut (ret : FullFirstMassBound A o s M) :
    FirstMassAt A o s M N := fun R nd h=>ret R nd (fun w hw=>(h w hw).1)

theorem FullFirstMassBound.of_cuts (ret : ∀ N,FirstMassAt A o s M N) :
    FullFirstMassBound A o s M := by
  intro R nd h
  have b : ∃ n : Nat,∀ w∈R,length w≤n := by
    induction R with
    | nil => exact ⟨0,by simp⟩
    | cons a R ih =>
      have ndR := (List.nodup_cons.mp nd).2
      obtain ⟨n,b⟩ := ih ndR (fun w hw=>h w (List.mem_cons_of_mem _ hw))
      refine ⟨max (length a) n,?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (b w hw) (Nat.le_max_right _ _)
  obtain ⟨n,b⟩ := b
  exact ret n R nd (fun w hw=>⟨h w hw,b w hw⟩)

theorem FirstMassAt.changed_iff (good : Good A) (c : Letter A) (notHub : c.edge.dst≠o) :
    FirstMassAt A o s M N ↔ FirstMassAt (changed c) o s M N := by
  constructor
  · intro ret R nd h
    have nd' : (R.map (expandWord c)).Nodup :=
      List.pairwise_map.mpr (nd.imp (fun ne eq=>ne (expandWord_injective c good eq)))
    have fst : ∀ w∈R.map (expandWord c),FirstOrLoop o w ∧ length w≤N := by
      intro w hw
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
      have q := h v hv
      exact ⟨first_iff_return.mpr (Return.expand c notHub (first_iff_return.mp q.1)),by rw [expandWord_length]; exact q.2⟩
    have bound := ret _ nd' fst
    rw [List.map_map] at bound
    simpa only [Function.comp_def,expandWord_length] using bound
  · intro ret R nd h
    let collapse := collapseWord c good notHub
    have spec (w : List (Letter A)) (hw : w∈R) :
        expandWord c (collapse w)=w ∧ Return o (collapse w) :=
      collapseWord_spec c good notHub (first_iff_return.mp (h w hw).1)
    have nd' : (R.map collapse).Nodup := by
      apply List.pairwise_map.mpr
      exact nd.imp_of_mem (fun {a b} ha hb ne eq=>ne ((spec a ha).1.symm.trans ((congrArg (expandWord c) eq).trans (spec b hb).1)))
    have len (w : List (Letter A)) (hw : w∈R) : length (collapse w)=length w := by
      rw [←expandWord_length c (collapse w),(spec w hw).1]
    have fst : ∀ w∈R.map collapse,FirstOrLoop o w ∧ length w≤N := by
      intro w hw; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
      exact ⟨first_iff_return.mpr (spec v hv).2,by rw [len v hv]; exact (h v hv).2⟩
    have bound := ret _ nd' fst
    rw [List.map_map] at bound
    have e : (R.map ((fun w=>s^length w)∘collapse)).sum=(R.map fun w=>s^length w).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro w hw
      change s^length (collapse w)=s^length w
      rw [len w hw]
    rwa [e] at bound

theorem FirstMassAt.route_iff {ok : Edge d→Prop}
    (r : RestrictedDrain.Route ok A B) (hub : ∀ i,ok i→i.dst≠o) :
    FirstMassAt A o s M N ↔ FirstMassAt B o s M N := by
  induction r with
  | done _ => rfl
  | step i good a ne pos rest ih =>
    let c : Letter _ := ⟨i,0,pos⟩
    exact (FirstMassAt.changed_iff good c (hub i a)).trans ih

#print axioms expandWord_surj_return
#print axioms FirstMassAt.route_iff
end SFTDimension.ReturnPathMass

namespace SFTDimension.ReturnPathMass
open Rectangle Retiming ReturnRenewal
open HubPaddingSupply.ReturnPrefix
variable {d e : Nat} {A : Counts d} {B : Counts e} {o : Fin d} {p : Fin e} {N : Nat}

theorem short_first_single
    (short : NoShortEntries A o N) {w : List (Letter A)}
    (first : FirstOrLoop o w) (small : length w≤N) :
    ∃ a : Letter A,w=[a] ∧ a.edge.src=o ∧ a.edge.dst=o := by
  have q := first_iff_return.mp first
  cases w with
  | nil => exact False.elim q
  | cons a w =>
    cases w with
    | nil => exact ⟨a,rfl,q.1,q.2⟩
    | cons b w =>
      have ne : a.edge.dst≠o := q.2.1
      have l : a.edge.extra<N := by
        change a.edge.extra+1+length (b::w)≤N at small
        omega
      have z := short a.edge q.1 ne l
      have := a.ok
      omega

/-- Two supplied hub-preserving recodings with no short hub departures
have exactly equal direct loop multiplicities at every short duration,
even across different rank. -/
theorem short_loop_counts_equal
    (goodA : Good A) (goodB : Good B) (shortA : NoShortEntries A o N)
    (shortB : NoShortEntries B p N)
    (f : RankTiling.Iso (lab A) (lab B)) (keep : RankTiling.Keeps o p f)
    (k : Nat) (small : k<N) :
    A ⟨o,o,k⟩=B ⟨p,p,k⟩ := by
  have pos : 0<k+1 := by omega
  have ca := Card.transport (loop_card (A:=A) (o:=o) pos) loopBased loopBased_inj
    (classify (A:=A) (o:=o) (k:=k+1) (fun j s t h=>shortA j s t (by omega)) pos)
  have cb := Card.transport (loop_card (A:=B) (o:=p) pos) loopBased loopBased_inj
    (classify (A:=B) (o:=p) (k:=k+1) (fun j s t h=>shortB j s t (by omega)) pos)
  have c := based_transport f keep ca
  have eq := Card.unique c cb
  have ea : arc o o (k+1)=⟨o,o,k⟩ := rfl
  have eb : arc p p (k+1)=⟨p,p,k⟩ := rfl
  rw [ea,eb] at eq
  have aa := Int.toNat_of_nonneg (goodA ⟨o,o,k⟩)
  have bb := Int.toNat_of_nonneg (goodB ⟨p,p,k⟩)
  omega

end SFTDimension.ReturnPathMass

namespace SFTDimension.ReturnPathMass
open Rectangle Retiming ReturnRenewal
open HubPaddingSupply.ReturnPrefix
open Lean.Grind Semiring Std AnalyticMatrix
variable {d e : Nat} {A : Counts d} {B : Counts e} {o : Fin d} {p : Fin e} {N : Nat}
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {s M : K}
set_option linter.unusedSectionVars false

/-- Name-by-name comparison of short loops: identical degree and index
in each endpoint count fibre, rather than a chosen first conjugacy. -/
def loopWordMap (count : ∀ k,k<N→A ⟨o,o,k⟩=B ⟨p,p,k⟩) :
    List (Letter B)→List (Letter A)
  | [a] =>
    if h : a.edge.src=p ∧ a.edge.dst=p ∧ a.edge.extra<N then
      [⟨⟨o,o,a.edge.extra⟩,a.idx,by
        rw [count _ h.2.2]
        have e : (⟨p,p,a.edge.extra⟩:Edge e)=a.edge := Edge.ext h.1.symm h.2.1.symm rfl
        rw [e]; exact a.ok⟩]
    else []
  | _ => []

theorem loopWordMap_good
    (count : ∀ k,k<N→A ⟨o,o,k⟩=B ⟨p,p,k⟩) (short : NoShortEntries B p N)
    {w : List (Letter B)} (first : FirstOrLoop p w) (small : length w≤N) :
    FirstOrLoop o (loopWordMap count w) ∧ length (loopWordMap count w)=length w := by
  obtain ⟨a,rfl,as,ad⟩ := short_first_single short first small
  have sm : a.edge.extra<N := by change a.edge.extra+1+0≤N at small; omega
  unfold loopWordMap
  dsimp only
  rw [dif_pos ⟨as,ad,sm⟩]
  exact ⟨Or.inr ⟨_,rfl,rfl,rfl⟩,rfl⟩

theorem loopWordMap_inj
    (count : ∀ k,k<N→A ⟨o,o,k⟩=B ⟨p,p,k⟩) (short : NoShortEntries B p N)
    {w v : List (Letter B)} (wfirst : FirstOrLoop p w) (wsmall : length w≤N)
    (vfirst : FirstOrLoop p v) (vsmall : length v≤N)
    (eq : loopWordMap count w=loopWordMap count v) : w=v := by
  obtain ⟨a,rfl,as,ad⟩ := short_first_single short wfirst wsmall
  obtain ⟨b,rfl,bs,bd⟩ := short_first_single short vfirst vsmall
  have am : a.edge.extra<N := by change a.edge.extra+1+0≤N at wsmall; omega
  have bm : b.edge.extra<N := by change b.edge.extra+1+0≤N at vsmall; omega
  unfold loopWordMap at eq
  dsimp only at eq
  rw [dif_pos ⟨as,ad,am⟩,dif_pos ⟨bs,bd,bm⟩] at eq
  have letter := List.cons.inj eq |>.1
  have len : a.edge.extra=b.edge.extra := congrArg (fun a : Letter A=>a.edge.extra) letter
  have idx : a.idx=b.idx := congrArg (fun a : Letter A=>a.idx) letter
  rw [Letter.ext (as.trans bs.symm |> fun e=>Edge.ext e (ad.trans bd.symm) len) idx]

theorem FirstMassAt.short_compare
    (ra : FirstMassAt A o s M N)
    (shortB : NoShortEntries B p N)
    (count : ∀ k,k<N→A ⟨o,o,k⟩=B ⟨p,p,k⟩) :
    FirstMassAt B p s M N := by
  intro R nd h
  let f := loopWordMap count
  have spec (w : List (Letter B)) (hw : w∈R) :
      FirstOrLoop o (f w) ∧ length (f w)=length w :=
    loopWordMap_good count shortB (h w hw).1 (h w hw).2
  have nd' : (R.map f).Nodup := by
    apply List.pairwise_map.mpr
    exact nd.imp_of_mem (fun {a b} ha hb ne eq=>ne
      (loopWordMap_inj count shortB (h a ha).1 (h a ha).2 (h b hb).1 (h b hb).2 eq))
  have fst : ∀ w∈R.map f,FirstOrLoop o w ∧ length w≤N := by
    intro w hw; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
    exact ⟨(spec a ha).1,by rw [(spec a ha).2]; exact (h a ha).2⟩
  have bound := ra _ nd' fst
  rw [List.map_map] at bound
  have eq : (R.map ((fun w=>s^length w)∘f)).sum=(R.map fun w=>s^length w).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro w hw
    change s^length (f w)=s^length w
    rw [(spec w hw).2]
  rwa [eq] at bound

end SFTDimension.ReturnPathMass

namespace SFTDimension.ReturnPathMass
open Rectangle Retiming ReturnRenewal
open HubPaddingSupply.ReturnPrefix
open Lean.Grind Semiring Std AnalyticMatrix
variable {d e : Nat} {A : Counts d} {B : Counts e} {o : Fin d} {p : Fin e} {N : Nat}
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {s M : K}
set_option linter.unusedSectionVars false

/-- Exact cutoff-by-cutoff transport across *supplied* time-one,
hub-itinerary preserving recodes, including loop extractions and
retimings across different ranks. This does not assume a comparison
conjugacy between the two systems being studied. -/
theorem FirstMassAt.rank_transport (ra : FirstMassAt A o s M N)
    (goodA : Good A) (finA : IsolateShort.FiniteTable A)
    (goodB : Good B) (finB : IsolateShort.FiniteTable B)
    (f : RankTiling.Iso (lab A) (lab B)) (keep : RankTiling.Keeps o p f) :
    FirstMassAt B p s M N := by
  obtain ⟨C,rC,_,_,zC,_,_⟩ :=
    MarkedBorder.variable_drain (o:=o) goodA finA (fun _=>N) N (fun _=>Nat.le_refl _)
  obtain ⟨D,rD,_,_,zD,_,_⟩ :=
    MarkedBorder.variable_drain (o:=p) goodB finB (fun _=>N) N (fun _=>Nat.le_refl _)
  obtain ⟨g,gkeep⟩ := rC.conj_keeps o (fun _ a=>a.2.1)
  obtain ⟨h,hkeep⟩ := rD.conj_keeps p (fun _ a=>a.2.1)
  let g' := RankTiling.Iso.ofSame g
  let h' := RankTiling.Iso.ofSame h
  have gk : RankTiling.Keeps o o g' := gkeep
  have hk : RankTiling.Keeps p p h' := hkeep
  let f' := (g'.flip.comp f).comp h'
  have fk : RankTiling.Keeps o p f' :=
    ((IsolatedInventory.RankTiling_inv_keeps gk).comp keep).comp hk
  have cshort : NoShortEntries C o N := fun i s t h=>zC i ⟨s,t,h⟩
  have dshort : NoShortEntries D p N := fun i s t h=>zD i ⟨s,t,h⟩
  have count := short_loop_counts_equal rC.good rD.good cshort dshort f' fk
  have rc : FirstMassAt C o s M N :=
    (FirstMassAt.route_iff rC (fun i a=>a.2.1)).mp ra
  have rd := rc.short_compare dshort count
  exact (FirstMassAt.route_iff rD (fun i a=>a.2.1)).mpr rd

theorem FullFirstMassBound.rank_transport (ra : FullFirstMassBound A o s M)
    (goodA : Good A) (finA : IsolateShort.FiniteTable A)
    (goodB : Good B) (finB : IsolateShort.FiniteTable B)
    (f : RankTiling.Iso (lab A) (lab B)) (keep : RankTiling.Keeps o p f) :
    FullFirstMassBound B p s M :=
  of_cuts (fun N=>(ra.at_cut (N:=N)).rank_transport goodA finA goodB finB f keep)

#print axioms short_loop_counts_equal
#print axioms FirstMassAt.rank_transport
#print axioms FullFirstMassBound.rank_transport
end SFTDimension.ReturnPathMass
