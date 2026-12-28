import SFTDimension.ShortRenewalSG

/-!
The auxiliary drain need not appear in the proposed positive route.
Any genuine lengthwise permutation of based return words on the
original short periodic subset is already SG-neutral: transport it
through the drain to direct loop names and use the shared countdown
presentation. The ambient period coordinates are not changed.
-/
namespace SFTDimension.Rectangle.Retiming.HubRenewal
open HubPaddingSupply.ReturnPrefix Periodic PeriodicAction
noncomputable section

variable {d b : Nat} {A B : Counts d} {o : Fin d}

structure Bijection (α β : Type) where
  act : α→β
  inv : β→α
  left : ∀ x,inv (act x)=x
  right : ∀ y,act (inv y)=y

def Bijection.ofBij {α β : Type} (f : α→β) (inj : Function.Injective f)
    (surj : Function.Surjective f) : Bijection α β where
  act := f
  inv y := Classical.choose (surj y)
  left x := inj (Classical.choose_spec (surj (f x)))
  right y := Classical.choose_spec (surj y)

def Bijection.flip {α β : Type} (e : Bijection α β) : Bijection β α :=
  ⟨e.inv,e.act,e.right,e.left⟩

def Bijection.comp {α β γ : Type} (e : Bijection α β) (f : Bijection β γ) : Bijection α γ where
  act x := f.act (e.act x)
  inv z := e.inv (f.inv z)
  left x := by rw [f.left,e.left]
  right z := by rw [e.right,f.right]

def Bijection.pull {α β : Type} (e : Bijection α β) (p : Perm β) : Perm α where
  act x := e.inv (p.act (e.act x))
  undo x := e.inv (p.undo (e.act x))
  left x := by rw [e.right,p.left,e.left]
  right y := by rw [e.right,p.right,e.left]

theorem Bijection.pull_act {α β : Type} (e : Bijection α β) (p : Perm β) (x : α) :
    e.act ((e.pull p).act x)=p.act (e.act x) := e.right _

variable (good : Good B) (o : Fin d) (b : Nat)
variable (short : NoShortEntries B o (b+1))

def loop (j : Fin (b+1)) (k : Fin (counts B o b j)) : LoopName B o (j.val+1) :=
  ⟨actual good o b ⟨j,k⟩,rfl,rfl,by simp [actual,Edge.len,Int.natCast_add]⟩

theorem loop_inj (j : Fin (b+1)) : Function.Injective (loop good o b j) := by
  intro i k h
  exact Fin.ext (congrArg (fun x : LoopName B o (j.val+1)=>x.val.idx) h)

theorem loop_surj (j : Fin (b+1)) : Function.Surjective (loop good o b j) := by
  intro x
  have e : x.val.edge=⟨o,o,j.val⟩ := Edge.ext x.property.1 x.property.2.1 (by
    have l := x.property.2.2
    change x.val.edge.extra=j.val
    unfold Edge.len at l; simp only [Int.natCast_add,Int.natCast_one] at l; omega)
  let k : Fin (counts B o b j) := ⟨x.val.idx,by
    unfold counts; rw [←e]; have := x.val.ok; omega⟩
  exact ⟨k,Subtype.ext (Letter.ext e.symm rfl)⟩

def names (j : Fin (b+1)) : Bijection (Fin (counts B o b j)) (Based B o (j.val+1)) :=
  Bijection.ofBij (fun k=>loopBased (loop good o b j k))
    (fun x y h=>loop_inj good o b j (loopBased_inj h))
    (fun Z=>by
      obtain ⟨x,hx⟩ := loop_surj good o b j (directName short (by omega) (by have := j.isLt; omega) Z)
      exact ⟨x,by change loopBased (loop good o b j x)=Z; rw [hx,directName_spec]⟩)

variable (g : Conj A B) (keep : Keeps o g)

def mapBased (n : Nat) (Z : Based A o n) : Based B o n :=
  basedMap (RankTiling.Iso.ofSame g) (fun _ h i=>keep.visit h i) Z

theorem mapBased_inj (n : Nat) : Function.Injective (mapBased o g keep n) :=
  basedMap_inj (RankTiling.Iso.ofSame g) (fun _ h i=>keep.visit h i)

theorem mapBased_surj (n : Nat) : Function.Surjective (mapBased o g keep n) :=
  basedMap_surj (RankTiling.Iso.ofSame g) (fun _ h i=>keep.visit h i)

def chartBased (n : Nat) : Bijection (Based A o n) (Based B o n) :=
  Bijection.ofBij (mapBased o g keep n) (mapBased_inj o g keep n) (mapBased_surj o g keep n)

def fibre (j : Fin (b+1)) : Bijection (Fin (counts B o b j)) (Based A o (j.val+1)) :=
  (names good o b short j).comp (chartBased o g keep (j.val+1)).flip

theorem fibre_map (j : Fin (b+1)) (k : Fin (counts B o b j)) :
    mapBased o g keep _ ((fibre good o b short g keep j).act k)=loopBased (loop good o b j k) :=
  (chartBased o g keep _).right _

variable (s : ∀ n : Nat,Perm (Based A o n))

def fiberPerm (j : Fin (b+1)) : Perm (Fin (counts B o b j)) :=
  (fibre good o b short g keep j).pull (s (j.val+1))

theorem fibre_perm_map (j : Fin (b+1)) (k : Fin (counts B o b j)) :
    mapBased o g keep _ ((s (j.val+1)).act ((fibre good o b short g keep j).act k)) =
      loopBased (loop good o b j ((fiberPerm good o b short g keep s j).act k)) := by
  rw [←(fibre good o b short g keep j).pull_act (s (j.val+1)) k]
  exact fibre_map good o b short g keep j _

/-- An abstract permutation of based return words, acting on a pair
of actual tilings, means the clock is unchanged and the output
agrees on the ENTIRE half-open segment with the replacement word.
This condition is imposed only on gaps of the input tiling. -/
structure Substitution (o : Fin d) (s : ∀n,Perm (Based A o n)) (X Y : Words A) : Prop where
  visits : ∀ i,Visit o Y i↔Visit o X i
  intervals : ∀ {i n},(gap : Gap o X i n)→(Z : Based A o n)→
    (∀ k : Int,0≤k→k<(n:Int)→∀ z,Z.val k z↔X (i+k) z)→
    ∀ k : Int,0≤k→k<(n:Int)→∀ z,((s n).act Z).val k z↔Y (i+k) z

theorem gap_loop {X : Words B} (tx : Tiled (lab B) X) {i : Int}
    (j : Fin (b+1)) (k : Fin (counts B o b j))
    (h : X i (actual good o b ⟨j,k⟩)) : Gap o X i (j.val+1) := by
  let a := actual good o b ⟨j,k⟩
  have len : a.edge.len=(j.val+1:Nat) := (loop good o b j k).property.2.2
  obtain ⟨c,hc,link⟩:=tx.next h
  change X (i+a.edge.len) c at hc
  change o=c.edge.src at link
  refine ⟨by omega,⟨a,h,rfl⟩,⟨c,by rwa [len] at hc,link.symm⟩,?_⟩
  rintro t lo hi ⟨z,hz,_⟩
  have e := Merge.before tx h hz lo
  change i+a.edge.len≤t at e
  omega

/-- A direct loop that starts at i occupies the corresponding based
return segment with its exact name and no other start. -/
theorem loop_segment {X : Words B} (tx : Tiled (lab B) X) {i : Int}
    (j : Fin (b+1)) (k : Fin (counts B o b j))
    (h : X i (actual good o b ⟨j,k⟩)) :
    ∀ l : Int,0≤l→l<((j.val+1:Nat):Int)→∀ z,
      (loopBased (loop good o b j k)).val l z↔X (i+l) z := by
  let a := actual good o b ⟨j,k⟩
  have len : a.edge.len=(j.val+1:Nat) := (loop good o b j k).property.2.2
  intro l lo hi z
  change (z=a ∧ (l+0)%a.edge.len=0)↔X (i+l) z
  rw [Int.add_zero,Int.emod_eq_of_lt lo (by omega)]
  constructor
  · rintro ⟨rfl,rfl⟩; simpa using h
  · intro hz
    rcases tx.sep h hz with ⟨eq,e⟩|lt|lt
    · exact ⟨e.symm,by omega⟩
    · change i+a.edge.len≤i+l at lt; omega
    · change i+l+z.edge.len≤i at lt; have := z.edge.pos; omega

theorem Gap.pull_clock {X : Words A} {Y : Words B} {i : Int} {n : Nat}
    (eq : ∀ t,Visit o Y t↔Visit o X t) (G : Gap o Y i n) : Gap o X i n :=
  ⟨G.pos,(eq _).mp G.left,(eq _).mp G.right,
    fun t l r h=>G.interior t l r ((eq _).mpr h)⟩

/-- The actual local code of the auxiliary drain conjugates every
based-word substitution to a lengthwise renaming of its short loops;
it never needs to know adjacent excursions. -/
theorem substitution_after_chart (loc : IntervalLocal o g)
    {X Y : Words A} (tx : Tiled (lab A) X) (ty : Tiled (lab A) Y)
    (hsub : Substitution o s X Y) (i : Int) (a : RenewalCountdown.Name (counts B o b)) :
    g.act X i (actual good o b a) →
      g.act Y i (actual good o b (RenewalCountdown.renameName (fiberPerm good o b short g keep s) a)) := by
  intro h
  rcases a with ⟨j,k⟩
  let n := j.val+1
  let Z := (fibre good o b short g keep j).act k
  have G := gap_loop good o b (g.good tx) j k h
  have Gx := Gap.pull_clock o (fun t=>keep.visit tx t) G
  have Gy : Gap o Y i n := ⟨Gx.pos,(hsub.visits _).mpr Gx.left,(hsub.visits _).mpr Gx.right,
    fun t l r h=>Gx.interior t l r ((hsub.visits _).mp h)⟩
  obtain ⟨W,hw⟩ := Gx.segment tx
  have hx := IntervalLocal.substitutes (fun h t=>keep.visit h t) loc tx Gx W hw
  have eq : mapBased o g keep n W=loopBased (loop good o b j k) := by
    apply based_equal G.pos
    intro l lo hi z
    exact (hx l lo hi z).trans (loop_segment good o b (g.good tx) j k h l lo hi z).symm
  have zw : W=Z := mapBased_inj o g keep n (eq.trans (fibre_map good o b short g keep j k).symm)
  have rep := hsub.intervals Gx W hw
  have hy := IntervalLocal.substitutes (fun h t=>keep.visit h t) loc ty Gy (s n |>.act W) rep
  rw [zw] at hy
  let a' := (fiberPerm good o b short g keep s j).act k
  have z : (mapBased o g keep n ((s n).act Z)).val 0 (actual good o b ⟨j,a'⟩) := by
    rw [fibre_perm_map good o b short g keep s j k]
    simp [loopBased,loop,orbit,a']
  exact (by simpa only [Int.add_zero] using (hy 0 (by omega) (by omega) _).mp z)

variable {e : Nat} {M : Mat e e} {u : e≤d}
variable (p : TilingIso (unit M u) (lab A))

/-- The neutrality criterion on the ORIGINAL graph. It suffices that
the actual point action fixes the hub-avoiding points through the
cutoff and is a single lengthwise substitution of each raw reflected
or unreflected first-return word.
No hypothesis about signed low classes or ordered dimension maps. -/
theorem short_based_sg (a : Good A) (f : IsolateShort.FiniteTable A)
    (s : ∀ n : Nat,Perm (Based A o n)) (v : System (OrbitCount.count M))
    {n : Nat} (hn : 0<n)
    (away : ∀ j,0<j→j≤n→∀ x,(¬∃ t,Visit o (rawIndex p j x) t)→(v j).act x=x)
    (sub : ∀ j,0<j→j≤n→∀ x,(∃ t,Visit o (rawIndex p j x) t)→
      Substitution o s (rawIndex p j x) (rawIndex p j ((v j).act x))) :
    sg v n=0 := by
  obtain ⟨B,hf,good,short,g,move,keep,loc⟩ := prepare_interval (o:=o) a f (n+1)
  let c := p.thenIso g
  apply neutral_short_sg good o n (fiberPerm good o n short g keep s) c short v hn (by omega)
  · intro j hj hN x notVisit
    apply away j hj hN x
    intro ⟨t,hit⟩
    apply notVisit
    exact ⟨t,(keep.visit (rawIndex_tiled p j x) t).mpr hit⟩
  · intro j hj hN x hit i a h
    obtain ⟨t,ht⟩:=hit
    have hitX := (keep.visit (rawIndex_tiled p j x) t).mp ht
    exact substitution_after_chart good o n short g keep s loc
      (rawIndex_tiled p j x) (rawIndex_tiled p j ((v j).act x)) (sub j hj hN x ⟨t,hitX⟩) i a h

#print axioms substitution_after_chart
#print axioms short_based_sg
end
end SFTDimension.Rectangle.Retiming.HubRenewal
