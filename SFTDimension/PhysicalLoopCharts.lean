import SFTDimension.WeightedRetimingPresentation
import SFTDimension.StreamLoop

/-! A chart of a prepared principal loop is an actual chart of the
integral dimension presentation of the weighted shift. The recutting
equations and quotient coordinates follow from the physical unit-time
code, not from assumptions on the resulting presentation. -/
namespace SFTDimension.WeightedPresentation
open Whitehead PresentationModel Stream Rectangle MergeRouteAction UnitPhase PrivateUnit Bipartite Dim Retiming
open Stream.SeriesSlot DirectCut Recut Precision Shear Interpolate
open Lean.Grind AddCommMonoid AddCommGroup
noncomputable section

variable {V W X : Space}
structure Identification (V W : Space) where
  f : Hom V W
  g : Hom W V
  left : ∀ x, g (f x)=x
  right : ∀ y, f (g y)=y

def Identification.ident (W : Space) : Identification W W :=
  ⟨Hom.ident W,Hom.ident W,fun _=>rfl,fun _=>rfl⟩

def Identification.comp (F : Identification V W) (G : Identification X V) : Identification X W where
  f := F.f.comp G.f
  g := G.g.comp F.g
  left x := by simp only [Hom.comp_fn,F.left,G.left]
  right x := by simp only [Hom.comp_fn,G.right,F.right]

variable {d n k : Nat} {A : Counts (d+2)} (G : Data (lab A))
    (I : Identification (limit G.graph) W)

/-- Present the actual weighted shift on the three-piece board, and
identify its quotient with an arbitrary already fixed dimension group. -/
def boardPresentation : Pres d W where
  F := (unpack d).comp ((relation G).comp (pack d))
  π := I.f.comp ((quotientMap G).comp (pack d))
  inj := by
    intro x y he
    have eq := congrArg (pack d).fn he
    simp only [Hom.comp_fn,packUnpack] at eq
    exact (unpackPack x).symm.trans ((congrArg (unpack d).fn (relation_inj G eq)).trans (unpackPack y))
  onto := by
    intro y
    obtain ⟨x,hx⟩ := quotient_onto G (I.g y)
    exact ⟨unpack d x,by simp only [Hom.comp_fn,packUnpack,hx,I.right]⟩
  exactAt x := by
    constructor
    · intro h
      have hh := congrArg I.g.fn h
      simp only [Hom.comp_fn,I.left,Hom.zero] at hh
      obtain ⟨z,hz⟩ := (quotient_exact G _).mp hh
      exact ⟨unpack d z,by simp only [Hom.comp_fn,packUnpack,hz,unpackPack]⟩
    · rintro ⟨z,hz⟩
      have hh := congrArg (pack d).fn hz
      simp only [Hom.comp_fn,packUnpack] at hh
      have hp := (quotient_exact G _).mpr ⟨pack d z,hh⟩
      simp only [Hom.comp_fn,hp,Hom.zero]
  normalized x := by
    change Cong 1 ((unpack d) (relation G (pack d x))) x
    have h := map_cong (unpack d) (normalized G (pack d x))
    rwa [unpackPack] at h

def shiftMark (r : Nat) : Hom (Board d) (Board d) := {
  fn := fun z=>(z.1,T.power r z.2.1,z.2.2)
  add := by intro x y; exact Prod.ext rfl (Prod.ext ((T.power r).add _ _) rfl)
  time := by intro x; exact Prod.ext rfl (Prod.ext ((T.power r).time _) rfl) }

def delayAt (L : Loop d n k) (r : Nat) (i : Fin (d+2)) : Nat :=
  if i=number (L.i .a) then r else 0

theorem shiftMark_code (r : Nat) (z : Board d) (i : Idx d) (m : Nat) :
    code (shiftMark r z) i m =
       if i=.a then (if r≤m then code z i (m-r) else 0) else code z i m := by
  cases i
  · rw [if_pos rfl]
    change (T.power r z.2.1).atN m 0=_
    rw [power_at]; rfl
  · rfl
  · rfl

theorem shiftMark_pack (L : Loop d n k) (r : Nat) (z : Board d) :
    scale (delayAt L r) (pack d (L.p.f z)) =
      pack d (L.p.f (shiftMark r z)) := by
  apply PresentationModel.ext; intro m; funext j
  rw [scale_coeff]
  change (if delayAt L r j≤m then code (L.p.f z) (position j) (m-delayAt L r j) else 0) =
    code (L.p.f (shiftMark r z)) (position j) m
  let i := L.j (position j)
  have he : L.i i=position j := L.ij _
  have ej : j=number (L.i i) := by rw [he,number_pos]
  rw [←he, L.coord,L.coord,shiftMark_code]
  have eq : delayAt L r j=if i=.a then r else 0 := by
    unfold delayAt
    rw [ej]
    have h : number (L.i i)=number (L.i .a) ↔ i=.a := by
      constructor
      · intro t; have t' := congrArg (SeriesSlot.position (d:=d)) t
        rw [pos_number,pos_number] at t'
        have e' := congrArg L.j t'
        rwa [L.ji,L.ji] at e'
      · intro h; rw [h]
    simp only [h]
  rw [eq]
  by_cases ia:i=.a <;> simp [ia]

theorem shiftMark_relation (L : Loop d n k) {r : Nat} (hr : r<n+2) (z : Board d) :
    shiftMark r (L.after r z)=L.before (shiftMark r z) := by
  rcases z with ⟨c,i,b⟩
  change shiftMark r (dst L.C L.x (suffixMap (n+2) r L.y) r (suffixMap (n+2) r L.f) (c,i,b)) =
    src L.C L.x L.y (n+2) L.f (c,T.power r i,b)
  rw [DirectCut.dst,DirectCut.src,eval_matrix,eval_matrix,eval_q,eval_q]
  change (L.C c + -((L.x.comp (T.power r)) i),
    T.power r (i + -((suffixMap (n+2) r L.f) (T.power r i)) + -((suffixMap (n+2) r L.y) c)),b) =
    (L.C c + -L.x (T.power r i),
      T.power r i + -(T.power (n+2) (L.f (T.power r i))) + -(T.power (n+2) (L.y c)),b)
  rw [Hom.comp_fn]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · change T.power r (i + -((suffixMap (n+2) r L.f) (T.power r i)) + -((suffixMap (n+2) r L.y) c)) = 
        T.power r i + -(T.power (n+2) (L.f (T.power r i))) + -(T.power (n+2) (L.y c))
      rw [Hom.add,Hom.add,Hom.neg,Hom.neg]
      have hs {V : Space} (f : Hom V T) (x : V) :
          T.power r ((suffixMap (n+2) r f) x)=T.power (n+2) (f x) := by
        exact congrArg (fun (g : Hom V T)=>g x) (suffix_eq (Nat.le_of_lt hr) f)
      rw [hs,hs]
    · rfl

variable {p : Cut (d+2)} (J : Data (lab (p.table A))) (legal : p.Legal A)

def backwardIdentification : Identification (limit J.graph) (limit G.graph) :=
  ⟨inverseChart G J legal,forwardChart G J legal,chart_right G J legal,chart_left G J legal⟩

def recutPres := boardPresentation J (I.comp (backwardIdentification G J legal))

variable (L : Loop d n k) {r : Nat} (hr : r<n+2)
  (id : ∀ j, p.σ.act j=j) (off : ∀ j, p.u j=-(delayAt L r j:Int)) (good : Good A)

include hr id off good in
/-- Once the old relation block is present, the new relation block is
not an extra hypothesis. Legal actual backwards recutting induces the
specified suffix-map block on the presentation. -/
theorem chart_new
    (old : ∀ z, (boardPresentation G I).F (L.p.f z)=L.p.f (L.before z)) :
    ∀ z, (recutPres G I J legal).F (L.p.f z)=L.p.f (L.after r z) := by
  intro z
  have eq := retime_relation (delayAt L r) G J legal good id off
  have old' := congrArg (pack d).fn (old (shiftMark r z))
  change pack d (unpack d (relation G (pack d (L.p.f (shiftMark r z))))) =
    pack d (L.p.f (L.before (shiftMark r z))) at old'
  rw [packUnpack,←shiftMark_pack] at old'
  have e := congrArg (fun (f : Hom (M (d+2)) (M (d+2)))=>f (pack d (L.p.f z))) eq
  change scale (delayAt L r) (relation J (pack d (L.p.f z))) =
    relation G (scale (delayAt L r) (pack d (L.p.f z))) at e
  have eq' := e.trans old'
  rw [←shiftMark_relation L hr,←shiftMark_pack] at eq'
  have endeq := scale_inj (delayAt L r) eq'
  change unpack d (relation J (pack d (L.p.f z)))=L.p.f (L.after r z)
  rw [endeq,unpackPack]

include id off good in
theorem chart_point
    (cover : ∀ i : Fin (d+2),
      (∃ (x : Point G.graph) (b : Letter A), starts (toSeq G.V G.N x)
          (delayAt L r i) b ∧ b.edge.src=i) ∨ (∀ j n, A ⟨i,j,n⟩=0)) :
    ∀ z, (recutPres G I J legal).π (L.p.f z) =
       (boardPresentation G I).π (L.p.f (shiftMark r z)) := by
  intro z
  have e := retime_quotient (delayAt L r) G J legal good id off cover
  change I.f (inverseChart G J legal (quotientMap J (pack d (L.p.f z)))) =
      I.f (quotientMap G (pack d (L.p.f (shiftMark r z))))
  rw [←shiftMark_pack]
  exact congrArg I.f.fn (congrArg (fun (f : Hom (M (d+2)) (limit G.graph))=>f (pack d (L.p.f z))) e)

theorem shiftMark_core (r : Nat) (c : M d) : shiftMark r (c,0,0)=(c,0,0) := by
  change (c,T.power r 0,0)=(c,0,0)
  rw [Hom.zero]

theorem shiftMark_mark (r : Nat) (i : T) : shiftMark r (0,i,0)=(Board d).power r (0,i,0) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Space.power_succ,←ih]
    change (0,T.power (r+1) i,0) = ((M d).t 0,T.t (T.power r i),T.t 0)
    rw [show (M d).t (0:M d)=0 from (M d).tMap.zero,show T.t (0:T)=0 from T.tMap.zero]
    rfl

include id off good in
theorem chart_core
    (cover : ∀ i : Fin (d+2),
      (∃ (x : Point G.graph) (b : Letter A), starts (toSeq G.V G.N x)
          (delayAt L r i) b ∧ b.edge.src=i) ∨ (∀ j n, A ⟨i,j,n⟩=0))
      (c : M d) :
    (recutPres G I J legal).π (L.p.f (c,0,0)) =
      (boardPresentation G I).π (L.p.f (c,0,0)) := by
  rw [chart_point G I J legal L id off good cover,shiftMark_core]

include id off good in
theorem chart_mark
    (cover : ∀ i : Fin (d+2),
      (∃ (x : Point G.graph) (b : Letter A), starts (toSeq G.V G.N x)
          (delayAt L r i) b ∧ b.edge.src=i) ∨ (∀ j n, A ⟨i,j,n⟩=0))
      (i : T) :
    (recutPres G I J legal).π (L.p.f (0,i,0)) =
      W.power r ((boardPresentation G I).π (L.p.f (0,i,0))) := by
  rw [chart_point G I J legal L id off good cover,shiftMark_mark,L.p.f.power,(boardPresentation G I).π.power]

end

noncomputable section
variable {W : Space} {d n k : Nat} {A : Counts (d+2)}
    (G : Data (lab A)) (I : Identification (limit G.graph) W)

/-- The backward movement of the physical marked cut. Every other
cut stays where it was, and the vertex names are unchanged. -/
def cutFor (L : Loop d n k) (s : Nat) : Cut (d+2) := {
  σ := ⟨fun i=>i,fun i=>i,fun _=>rfl,fun _=>rfl⟩
  u := fun j=>-(delayAt L s j:Int)
  radius := s
  bound := by
    intro j
    unfold delayAt
    split <;> omega }

theorem cutFor_identity (L : Loop d n k) (s : Nat) (i : Fin (d+2)) :
    (cutFor L s).σ.act i=i := rfl
theorem cutFor_off (L : Loop d n k) (s : Nat) (i : Fin (d+2)) :
    (cutFor L s).u i=-(delayAt L s i:Int) := rfl

/-- Only incoming edges from distinct vertices to the moved mark
need the lower duration bound. -/
theorem cutFor_legal (L : Loop d n k) {s : Nat} (hs : s<n+2)
    (entrance : ∀ j : Edge (d+2), j.src≠number (L.i .a) →
      j.dst=number (L.i .a) → 0<A j → n+2≤j.extra+1) :
    (cutFor L s).Legal A := by
  intro j hj
  unfold Cut.length
  rw [cutFor_off,cutFor_off]
  unfold delayAt
  have pos := j.pos
  by_cases hsrc:j.src=number (L.i .a) <;> by_cases hdst:j.dst=number (L.i .a)
  · rw [if_pos hsrc,if_pos hdst]; omega
  · rw [if_pos hsrc,if_neg hdst]; omega
  · have e := entrance j hsrc hdst hj
    unfold Edge.len at pos ⊢
    rw [if_neg hsrc,if_pos hdst]
    omega
  · rw [if_neg hsrc,if_neg hdst]; omega

/-- A finite weighted table remains explicitly finite under an
arbitrary legal cut change. No ambient search or supplied new names
are required. -/
def retimedData {p : Cut (d+2)} (legal : p.Legal A) : Data (lab (p.table A)) :=
  Data.ofList (lab (p.table A)) (G.letters.map (p.send legal))
    (fun b=>List.mem_map.mpr ⟨p.un b,G.mem_letters _,p.right legal b⟩)
    (G.bound+2*p.radius) (by
      intro b
      have h := p.bounded legal (N:=G.bound+1) (fun x=>by
        have hx : x.edge.extra≤G.bound := G.extra x
        change (x.edge.extra:Int)+1≤(G.bound+1:Nat)
        omega) b
      change ((b.edge.extra:Int)+1) ≤ _ at h
      change b.edge.extra≤G.bound+2*p.radius
      omega)

variable (Q : Loop d n k)
  (entrance : ∀ j : Edge (d+2), j.src≠number (Q.i .a) →
      j.dst=number (Q.i .a) → 0<A j → n+2≤j.extra+1)

def cutFamily (s : Nat) : Pres d W :=
  if hs:s<n+2 then
    let l := cutFor_legal Q hs entrance
    recutPres G I (retimedData G l) l
  else boardPresentation G I

/-- Actual principal-cut family. The old block decomposition and an
incoming-duration lower bound suffice; the new blocks, common
quotient charts and exact physical time-one actions are consequences.
No comparison conjugacy to the other shift is assumed. -/
theorem physical_charts (good : Good A)
    (old : ∀ z, (boardPresentation G I).F (Q.p.f z)=Q.p.f (Q.before z))
    (cover : ∀ (i : Fin (d+2)) (s : Nat),
      (∃ (x : Point G.graph) (b : Letter A), starts (toSeq G.V G.N x)
          s b ∧ b.edge.src=i) ∨ (∀ j n, A ⟨i,j,n⟩=0)) :
    Q.Charts (boardPresentation G I) (cutFamily G I Q entrance) where
  old := old
  new s hs z := by
    unfold cutFamily
    rw [dif_pos hs]
    exact chart_new G I _ _ Q hs (cutFor_identity Q _) (cutFor_off Q _) good old z
  core s hs c := by
    unfold cutFamily
    rw [dif_pos hs]
    exact chart_core G I _ _ Q (cutFor_identity Q _) (cutFor_off Q _) good
      (fun i=>cover i (delayAt Q s i)) c
  mark s hs c := by
    unfold cutFamily
    rw [dif_pos hs]
    exact chart_mark G I _ _ Q (cutFor_identity Q _) (cutFor_off Q _) good
      (fun i=>cover i (delayAt Q s i)) c

#print axioms physical_charts
#print axioms chart_new
#print axioms chart_mark
end
end SFTDimension.WeightedPresentation
