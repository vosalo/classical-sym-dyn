import SFTDimension.RetimedSeedCommon
import SFTDimension.RetimingReturnWords

/-! Literal matching of short named periodic tilings when two tables
agree on their short coefficients. No correspondence of long paths
or global conjugacy is assumed. -/
namespace SFTDimension.Rectangle.Retiming
variable {d b : Nat} {A B : Counts d}

def namedMatch (X : Words A) : Words B :=
  fun i y => ∃ x : Letter A,X i x ∧ y.edge=x.edge ∧ y.idx=x.idx

theorem namedMatch_same (eq : ∀j : Edge d,j.extra<b→A j=B j)
    {X : Words A} (small : ∀i x,X i x→x.edge.extra<b) :
    Same X (namedMatch (B:=B) X) := by
  constructor
  · intro i x hx
    let y : Letter B := ⟨x.edge,x.idx,by rw [←eq _ (small i x hx)]; exact x.ok⟩
    exact ⟨y,⟨x,hx,rfl,rfl⟩,rfl,rfl⟩
  · intro i y hy
    obtain ⟨x,h,e,n⟩:=hy
    exact ⟨x,h,e.symm,n.symm⟩

theorem namedMatch_unique {X : Words A} {Y : Words B} (h : Same X Y) :
    Y=namedMatch X := by
  funext i y
  apply propext
  constructor
  · intro hY
    obtain ⟨x,hx,e,n⟩:=h.2 i y hY
    exact ⟨x,hx,e.symm,n.symm⟩
  · rintro ⟨x,hx,e,n⟩
    obtain ⟨z,hz,f,g⟩:=h.1 i x hx
    have H : y=z := Letter.ext (e.trans f.symm) (n.trans g.symm)
    rwa [H]

theorem Same.tiled {X : Words A} {Y : Words B}
    (h : Same X Y) (tx : Tiled (lab A) X) : Tiled (lab B) Y where
  cover i := by
    obtain ⟨j,x,hx,l,r⟩:=tx.cover i
    obtain ⟨y,hy,e,_⟩:=h.1 j x hx
    exact ⟨j,y,hy,l,by change i<j+x.edge.len at r; change i<j+y.edge.len; rwa [e]⟩
  sep := by
    intro i y j z hy hz
    obtain ⟨x,hx,e,n⟩:=h.2 i y hy
    obtain ⟨w,hw,g,m⟩:=h.2 j z hz
    rcases tx.sep hx hw with ⟨ij,xw⟩|lt|gt
    · subst w
      exact .inl ⟨ij,Letter.ext (e.symm.trans g) (n.symm.trans m)⟩
    · right; left
      change i+x.edge.len≤j at lt
      change i+y.edge.len≤j; rwa [←e]
    · right; right
      change j+w.edge.len≤i at gt
      change j+z.edge.len≤i; rwa [←g]
  join := by
    intro i y j z hy hz ij
    obtain ⟨x,hx,e,_⟩:=h.2 i y hy
    obtain ⟨w,hw,g,_⟩:=h.2 j z hz
    change i+y.edge.len=j at ij
    rw [←e] at ij
    have H := tx.join hx hw ij
    change x.edge.dst=w.edge.src at H
    change y.edge.dst=z.edge.src
    rwa [←e,←g]

theorem Same.visit {X : Words A} {Y : Words B}
    (h : Same X Y) (o : Fin d) (i : Int) :
    Visit o Y i ↔ Visit o X i := by
  constructor
  · rintro ⟨y,hy,s⟩
    obtain ⟨x,hx,e,_⟩:=h.2 i y hy
    exact ⟨x,hx,by rwa [e]⟩
  · rintro ⟨x,hx,s⟩
    obtain ⟨y,hy,e,_⟩:=h.1 i x hx
    exact ⟨y,hy,by rwa [e]⟩

theorem namedMatch_shift (X : Words A) (t : Int) :
    namedMatch (B:=B) (shift X t) = shift (namedMatch X) t := rfl

theorem Same.period {X : Words A} {Y : Words B}
    (h : Same X Y) (t : Int) : shift X t=X ↔ shift Y t=Y := by
  constructor
  · intro p
    have e := namedMatch_unique h
    rw [e,←namedMatch_shift,p]
  · intro p
    have e := namedMatch_unique (X:=Y) (Y:=X) ⟨h.2,h.1⟩
    rw [e,←namedMatch_shift,p]

/-- Short periodic streams have an exact unique matched literal stream,
with the same least period and visits to the common hub. -/
theorem shortMatch (eq : ∀j : Edge d,j.extra<b→A j=B j)
    {X : Words A} (til : Tiled (lab A) X) (k : Nat) (kp : 0<k)
    (kb : k≤b) (per : shift X k=X) :
    ∃ Y : Words B, Tiled (lab B) Y ∧ Same X Y ∧
      (∀ Z : Words B, Same X Z→Z=Y) ∧ (∀ t : Int,shift X t=X ↔ shift Y t=Y) ∧
      (∀ o i,Visit o Y i ↔ Visit o X i) := by
  have sm : ∀ i x,X i x→x.edge.extra<b := by
    intro i x hx
    have l:=periodic_short til kp per hx
    have e:=x.edge.pos
    change (x.edge.extra:Int)+1≤k at l
    omega
  have h:=namedMatch_same (B:=B) eq sm
  exact ⟨namedMatch X,h.tiled til,h,fun _ z=>namedMatch_unique z,h.period,h.visit⟩

#print axioms shortMatch
end SFTDimension.Rectangle.Retiming
