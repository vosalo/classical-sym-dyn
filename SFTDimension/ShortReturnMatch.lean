import SFTDimension.DirectReturnMatch

/-!
Arbitrary named lengthwise first-return bijections give a UNIQUE
periodic matching on the entire short hub-visit subsystem, preserving
least periods and the original shift, even when the two raw weighted
tables have different short interiors. Nothing here assumes a first
global conjugacy between them.
-/
namespace SFTDimension.Rectangle.Retiming.HubRenewal
open HubPaddingSupply.ReturnPrefix Periodic RenewalCountdown
noncomputable section

variable {d b : Nat} {A B C D : Counts d} {o : Fin d}
variable (goodC : Good C) (goodD : Good D) (o : Fin d) (b : Nat)
variable (shortC : NoShortEntries C o (b+1)) (shortD : NoShortEntries D o (b+1))
variable (f : Conj A C) (g : Conj B D) (hf : Keeps o f) (hg : Keeps o g)
variable (s : ShortBijections A B o (b+1))

def directBijection (j : Fin (b+1)) : Bijection (Fin (counts C o b j)) (Fin (counts D o b j)) :=
  ((fibre goodC o b shortC f hf j).comp (s (j.val+1) (by omega) (by have := j.isLt; omega))).comp
    (fibre goodD o b shortD g hg j).flip

def toDirect : ShortBijections C D o (b+1) :=
  (((codeCorrespondence f (fun h t=>hf.visit h t) _).flip.comp s).comp
    (codeCorrespondence g (fun h t=>hg.visit h t) _))

theorem direct_prescribed (j : Fin (b+1)) (k : Fin (counts C o b j)) :
    (toDirect o b f g hf hg s (j.val+1) (by omega) (by have := j.isLt; omega)).act
      (loopBased (loop goodC o b j k)) =
    loopBased (loop goodD o b j ((directBijection goodC goodD o b shortC shortD f g hf hg s j).act k)) := by
  let z := (s (j.val+1) (by omega) (by have := j.isLt; omega)).act ((fibre goodC o b shortC f hf j).act k)
  let q := fibre goodD o b shortD g hg j
  have H := fibre_map goodD o b shortD g hg j (q.inv z)
  have e : mapBased o g hg _ z=loopBased (loop goodD o b j (q.inv z)) := by
    change mapBased o g hg _ (q.act (q.inv z))=loopBased (loop goodD o b j (q.inv z)) at H
    rw [q.right] at H
    exact H
  exact e

include goodC goodD shortC shortD hf hg in
theorem return_copy {X : Words A} (tx : Tiled (lab A) X)
    {n : Nat} (hn : 0<n) (nb : n≤b+1) (per : shift X n=X) (hit : ∃ t,Visit o X t)
    (lf : IntervalLocal o f) (lg : IntervalLocal o g) :
    ∃ Y : Words B, Tiled (lab B) Y ∧ Corresponds s X Y ∧
      (∀ t,shift X t=X↔shift Y t=Y) ∧
      (∀ Z : Words B,Tiled (lab B) Z→Corresponds s X Z→Z=Y) := by
  let V := f.act X
  have tv := f.good tx
  have pV : shift V n=V := by unfold V; rw [←shift_code f.forward,per]
  have hV : ∃ t,Visit o V t := by obtain ⟨t,h⟩:=hit; exact ⟨t,(hf.visit tx t).mpr h⟩
  have dir := short_direct shortC tv hn nb pV hV
  have bound : ∀ i z,V i z→z.edge.extra≤b := by
    intro i z h
    have l := periodic_short tv hn pV h
    unfold Edge.len at l; omega
  let r := directBijection goodC goodD o b shortC shortD f g hf hg s
  let W := relabelWords goodC goodD o b r V
  have tw := relabelWords_tiled goodC goodD o b r tv dir bound
  let U := toDirect o b f g hf hg s
  have prescribed := direct_prescribed goodC goodD o b shortC shortD f g hf hg s
  have c := code_corresponds (K:=b+1) f (fun h t=>hf.visit h t) lf tx
  have d := relabelWords_corresponds goodC goodD o b r tv dir bound U prescribed
  let Y := g.inv W
  have ty := g.back tw
  have gY : g.act Y=W := g.right tw
  have v := code_corresponds (K:=b+1) g (fun h t=>hg.visit h t) lg ty
  have back : Corresponds (codeCorrespondence g (fun h t=>hg.visit h t) (b+1)).flip W Y := by
    have z := Corresponds.flip ty v
    rwa [gY] at z
  have ac := (c.comp d).comp back
  have equiv :
      (((codeCorrespondence f (fun h t=>hf.visit h t) (b+1)).comp U).comp
        (codeCorrespondence g (fun h t=>hg.visit h t) (b+1)).flip)=s := by
    funext j hj hK
    -- Cancellation of the two supplied chart bijections.
    have ext {α β : Type} {a c : Bijection α β}
        (h : ∀ x,a.act x=c.act x) : a=c := by
      have ac := funext h
      have iv : a.inv=c.inv := by
        funext x
        calc
          a.inv x = a.inv (a.act (c.inv x)) := by rw [ac,c.right]
          _ = c.inv x := a.left _
      cases a; cases c; simp only at ac iv; subst_vars; rfl
    apply ext
    intro z
    unfold ShortBijections.comp ShortBijections.flip Bijection.comp Bijection.flip
    dsimp [U,toDirect]
    unfold ShortBijections.comp ShortBijections.flip Bijection.comp Bijection.flip
    dsimp
    rw [(codeCorrespondence f (fun h t=>hf.visit h t) _ j hj hK).left,
      (codeCorrespondence g (fun h t=>hg.visit h t) _ j hj hK).left]
  rw [equiv] at ac
  refine ⟨Y,ty,ac,?_,?_⟩
  · intro t
    have p1 : shift V t=V↔shift X t=X := by
      unfold V; rw [←shift_code f.forward]
      constructor
      · intro h
        have h' := congrArg f.inv h
        rwa [f.left (shift_tiled tx t),f.left tx] at h'
      · exact congrArg _
    have p2 := relabelWords_period goodC goodD o b r dir bound t
    have p3 : shift W t=W↔shift Y t=Y := by
      rw [←gY,←shift_code g.forward]
      constructor
      · intro h
        have h' := congrArg g.inv h
        rwa [g.left (shift_tiled ty t),g.left ty] at h'
      · exact congrArg _
    exact (p1.symm.trans p2.symm).trans p3
  · intro Z tz hz
    have cc := Corresponds.flip tx c
    have dd := code_corresponds (K:=b+1) g (fun h t=>hg.visit h t) lg tz
    have z : Corresponds U V (g.act Z) := (cc.comp hz).comp dd
    have H := relabelWords_unique goodC goodD o b r tv (g.good tz) dir bound U prescribed z
    have e := congrArg g.inv H
    rwa [g.left tz] at e

theorem short_return_match (a : Good A) (Bgood : Good B)
    (finA : IsolateShort.FiniteTable A) (finB : IsolateShort.FiniteTable B)
    (s : ShortBijections A B o (b+1))
    {X : Words A} (tx : Tiled (lab A) X)
    {n : Nat} (hn : 0<n) (nb : n≤b+1) (per : shift X n=X) (hit : ∃ t,Visit o X t) :
    ∃ Y : Words B, Tiled (lab B) Y ∧ Corresponds s X Y ∧
      (∀ t,shift X t=X↔shift Y t=Y) ∧
      (∀ Z : Words B,Tiled (lab B) Z→Corresponds s X Z→Z=Y) := by
  obtain ⟨C,fc,gc,shortC,f,_,hf,lf⟩:=prepare_interval (o:=o) a finA (b+1)
  obtain ⟨D,fd,gd,shortD,g,_,hg,lg⟩:=prepare_interval (o:=o) Bgood finB (b+1)
  exact return_copy gc gd o b shortC shortD f g hf hg s tx hn nb per hit lf lg

#print axioms return_copy
#print axioms short_return_match
end
end SFTDimension.Rectangle.Retiming.HubRenewal
