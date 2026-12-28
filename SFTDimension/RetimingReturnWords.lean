import SFTDimension.WeightedBasedTiling
import SFTDimension.RetimingInterval

/-! A chart that is local on every hub interval is exactly a relabelling
of first-return words on hub-hitting periodic points. The return
alphabet is represented by its periodic repetitions; the length is a
parameter, not changed by the map. -/
namespace SFTDimension.Rectangle.Retiming
open WeightedBasedTiling
open HubPaddingSupply.ReturnPrefix

variable {d : Nat} {A B : Counts d} {o : Fin d}

theorem shift_tiled {X : Words A} (til : Tiled (lab A) X) (t : Int) :
    Tiled (lab A) (shift X t) where
  cover i := by
    obtain ⟨j,a,h,l,r⟩:=til.cover (i+t)
    refine ⟨j-t,a,?_,by omega,by omega⟩
    change X (j-t+t) a; simpa using h
  sep := by
    intro i a j b hi hj
    have e := til.sep hi hj
    rcases e with ⟨ij,ab⟩|lt|gt
    · exact .inl ⟨by omega,ab⟩
    · exact .inr (.inl (by omega))
    · exact .inr (.inr (by omega))
  join := by
    intro i a j b hi hj ij
    apply til.join hi hj
    omega

/-- Cut a delimited first-return segment out of a (possibly
nonperiodic) stream. -/
structure Gap (o : Fin d) (X : Words A) (l : Int) (n : Nat) : Prop where
  pos : 0<n
  left : Visit o X l
  right : Visit o X (l+n)
  interior : ∀ i, l<i→i<l+n→¬Visit o X i

/-- Recover precisely the finite word between the two visits and
repeat it at phase zero. The result is a named first-return symbol. -/
theorem Gap.segment {X : Words A} {l : Int} {n : Nat}
    (til : Tiled (lab A) X) (g : Gap o X l n) :
    ∃ Z : Based A o n, ∀ i : Int, 0≤i→i<(n:Int)→∀ x, Z.val i x ↔ X (l+i) x := by
  obtain ⟨a,ha,sa⟩ := g.left
  obtain ⟨b,hb,sb⟩ := g.right
  obtain ⟨w,W,len,sub⟩ := collect til n l a b ha hb
  rw [sa,sb] at W
  have eq (i : Int) (lo : 0≤i) (hi : i<n) (x : Letter A) :
      cut w i x ↔ X (l+i) x := by
    constructor
    · exact sub i x
    · intro hx
      obtain ⟨j,y,hy,lo',hi'⟩ := cut_cover (w:=w) lo (by omega)
      rcases til.sep hx (sub j y hy) with ⟨e,xy⟩|e|e
      · have ij : i=j := by omega
        rwa [ij,xy]
      · change l+i+x.edge.len≤l+j at e
        have := x.edge.pos; omega
      · change l+j+y.edge.len≤l+i at e; omega
  have period : shift (repeatCuts n w) n = repeatCuts n w := by
    funext i x; unfold shift repeatCuts; rw [Int.add_emod_right]
  have visits : ∀ j : Int, Visit o (repeatCuts n w) j ↔ j%(n:Int)=0 := by
    intro j
    have np : 0<(n:Int) := by have := g.pos; omega
    have lo := Int.emod_nonneg j (show (n:Int)≠0 by omega)
    have hi := Int.emod_lt_of_pos j np
    constructor
    · rintro ⟨x,hx,hs⟩
      change cut w (j%(n:Int)) x at hx
      by_cases h : j%(n:Int)=0
      · exact h
      · exact False.elim (g.interior (l+j%(n:Int)) (by omega) (by omega)
          ⟨x,(eq _ lo hi x).mp hx,hs⟩)
    · intro hz
      refine ⟨a,?_,sa⟩
      change cut w (j%(n:Int)) a
      rw [hz]
      exact (eq 0 (by omega) np a).mpr (by simpa using ha)
  let Z : Based A o n := ⟨repeatCuts n w,repeat_tiled W len g.pos,period,visits⟩
  refine ⟨Z,?_⟩
  intro i lo hi x
  change cut w (i%(n:Int)) x ↔ _
  rw [Int.emod_eq_of_lt lo hi]
  exact eq i lo hi x

theorem based_equal {n : Nat} (pos : 0<n) {Z W : Based A o n}
    (eq : ∀ i : Int,0≤i→i<(n:Int)→∀ x,Z.val i x ↔ W.val i x) : Z=W := by
  apply Subtype.ext
  funext i x
  apply propext
  have lo := Int.emod_nonneg i (show (n:Int)≠0 by omega)
  have hi := Int.emod_lt_of_pos i (show 0<(n:Int) by omega)
  exact (periodic_at_residue Z.property.2.1 i x).trans
    ((eq _ lo hi x).trans (periodic_at_residue W.property.2.1 i x).symm)

theorem Gap.segment_unique {X : Words A} {l : Int} {n : Nat}
    (g : Gap o X l n) {Z W : Based A o n}
    (eqZ : ∀ i : Int, 0≤i→i<(n:Int)→∀ x,Z.val i x ↔ X (l+i) x)
    (eqW : ∀ i : Int, 0≤i→i<(n:Int)→∀ x,W.val i x ↔ X (l+i) x) :
    Z=W :=
  based_equal g.pos (fun i lo hi x=>(eqZ i lo hi x).trans (eqW i lo hi x).symm)

variable {f : Conj A B}

/-- A code preserving hub visits and local on their delimited intervals
acts by one independent length-preserving substitution of first-return
symbols, also on streams that are not periodic. No bounded excursion
hypothesis is needed. The bijection on each return alphabet is the
restriction to based periodic repetitions. -/
theorem IntervalLocal.substitutes (_keep : ClockPreserving o f) (loc : IntervalLocal o f)
    {X : Words A} {l : Int} {n : Nat} (tx : Tiled (lab A) X) (g : Gap o X l n)
    (Z : Based A o n)
    (eqZ : ∀ i : Int, 0≤i→i<(n:Int)→∀ x,Z.val i x ↔ X (l+i) x) :
    ∀ i : Int, 0≤i→i<(n:Int)→∀ x, f.act Z.val i x ↔ f.act X (l+i) x := by
  let Y := shift X l
  have ty := shift_tiled tx l
  have xl : Visit o Y 0 := by
    obtain ⟨a,h,ha⟩:=g.left
    exact ⟨a,by change X (0+l) a; simpa using h,ha⟩
  have xr : Visit o Y n := by
    obtain ⟨a,h,ha⟩:=g.right
    exact ⟨a,by change X ((n:Int)+l) a; rwa [Int.add_comm],ha⟩
  have zl : Visit o Z.val 0 := (Z.property.2.2 0).mpr (by simp)
  have zr : Visit o Z.val n := (Z.property.2.2 n).mpr (by simp)
  have agree : AgreeOn Z.val Y 0 n := by
    intro i lo hi x
    change Z.val i x ↔ X (i+l) x
    rw [Int.add_comm]; exact eqZ i lo hi x
  have H := loc Z.val Y Z.property.1 ty 0 n zl zr xl xr agree
  intro i lo hi x
  have H' := H i lo hi x
  unfold Y at H'
  rw [shift_code f.forward] at H'
  change f.act Z.val i x ↔ f.act X (i+l) x at H'
  rwa [Int.add_comm] at H'

/-- The action really is a permutation between length fibres. This
fact uses the inverse code and hub preservation only; interval locality
is needed for the action on successive excursions. -/
theorem IntervalLocal.based_bijection (_keep : ClockPreserving o f) (n : Nat) :
    ∃ p : Based A o n→Based B o n, (∀ Z,(p Z).val=f.act Z.val) ∧
      Function.Injective p ∧ Function.Surjective p := by
  let F := RankTiling.Iso.ofSame f
  have kh : RankTiling.Keeps o o F := fun _ h _=>_keep h _
  exact ⟨basedMap F kh,fun _=>rfl,basedMap_inj F kh,basedMap_surj F kh⟩

#print axioms Gap.segment
#print axioms Gap.segment_unique
#print axioms IntervalLocal.substitutes
#print axioms IntervalLocal.based_bijection
end SFTDimension.Rectangle.Retiming
