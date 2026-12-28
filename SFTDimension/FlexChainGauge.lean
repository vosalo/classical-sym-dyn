import SFTDimension.FlexGauge
import SFTDimension.FlexPreparation

/-! A chain of ordered comparisons. Add h in small equal increments to g,
then reverse the analogous path from h to h+g. Both halves preserve the
original lower bound, and every comparison has a single direction
simultaneously for all vectors. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
variable {m n K D : Nat} {T : Setup n} {p : Node m (count T)}
variable {g h : Gauge m} {A : Lat m}

private theorem gauge_eq_len (e : ∀ x, g.len x=h.len x) : g=h := by
  cases g; cases h; congr; exact funext e

private theorem gauge_ratio (u : ProperGauge g) (h : Gauge m) :
    ∃ r : Nat, 0<r ∧ ∀ x, h.len x ≤ (r:Rat)*g.len x := by
  obtain ⟨c,_,b⟩ := u
  obtain ⟨C,pC,e⟩ := gauge_upper h
  let r := (C*c).floor.natAbs+1
  have t : C*c < (r:Rat) := by
    rw [←Rat.intCast_natCast,←Rat.floor_lt_iff]
    dsimp [r]; omega
  refine ⟨r,Nat.succ_pos _,?_⟩
  intro x
  apply Rat.le_trans (e x)
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (b x) (Rat.le_of_lt pC))
  rw [←mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt t) (g.nonneg x)

private def augment (g h : Gauge m) (t : Rat) (ht : 0≤t) : Gauge m where
  len x := g.len x + t*h.len x
  nonneg x := Rat.add_nonneg (g.nonneg _) (Rat.mul_nonneg ht (h.nonneg _))
  zero := by rw [g.zero,h.zero,Rat.mul_zero,Rat.add_zero]
  tri x y := by
    have e := OrderedAdd.add_le_add (g.tri x y) (Rat.mul_le_mul_of_nonneg_left (h.tri x y) ht)
    apply Rat.le_trans e
    grind
  scale k x := by
    rw [g.scale,h.scale,nsmul_eq_natCast_mul,nsmul_eq_natCast_mul,nsmul_eq_natCast_mul]
    grind

private theorem aug_le (g h : Gauge m) (t : Rat) (ht : 0≤t) (x : VecQ m) :
    g.len x ≤ (augment g h t ht).len x := by
  have e := Rat.mul_nonneg ht (h.nonneg x)
  change g.len x ≤ g.len x + t*h.len x
  grind

private theorem aug_ready (u : Ready (T:=T) p K A D g) (v : Ready (T:=T) p K A D h)
    (t : Rat) (ht : 0≤t) : Ready (T:=T) p K A D (augment g h t ht) := by
  have ctl (R : End m) (f : controls K g R) (j : controls K h R) :
      controls K (augment g h t ht) R := by
    intro x
    have e := OrderedAdd.add_le_add (f x) (Rat.mul_le_mul_of_nonneg_left (j x) ht)
    apply Rat.le_trans e
    change _ ≤ (K:Rat)*(g.len x + t*h.len x)
    grind
  obtain ⟨c,pc,w⟩ := u.proper
  refine ⟨⟨c,pc,fun x=>Rat.le_trans (w x)
    (Rat.mul_le_mul_of_nonneg_left (aug_le g h t ht x) (Rat.le_of_lt pc))⟩,
    ⟨ctl _ u.control.time v.control.time,fun i=>ctl _ (u.control.mark i) (v.control.mark i)⟩,?_⟩
  intro x hx ne
  exact Rat.le_trans (u.lower x hx ne)
    (Rat.mul_le_mul_of_nonneg_left (aug_le g h t ht x) Rat.natCast_nonneg)

private theorem rise (u : Ready (T:=T) p K A D g) (v : Ready (T:=T) p K A D h) :
    ∃ r : Nat, 0<r ∧ ∃ f : Nat → Gauge m, f 0=g ∧
      (∀ x, (f r).len x=g.len x + h.len x) ∧
      (∀ i, Ready (T:=T) p K A D (f i)) ∧
      ∀ i, Close (f i) (f (i+1)) ∧ (∀ x, (f i).len x ≤ (f (i+1)).len x) := by
  obtain ⟨r,pr,b⟩ := gauge_ratio u.proper h
  have pos := Rat.natCast_pos.mpr pr
  let d := (r:Rat)⁻¹
  have pd : 0≤d := Rat.le_of_lt (Rat.inv_pos.mpr pos)
  let f (i : Nat) := augment g h ((i:Rat)*d) (Rat.mul_nonneg Rat.natCast_nonneg pd)
  refine ⟨r,pr,f,gauge_eq_len ?_,?_,fun i=>aug_ready u v _ _,?_⟩
  · intro x
    change g.len x + ((0:Nat):Rat)*d*h.len x=g.len x
    simp [Rat.add_zero]
  · intro x
    change g.len x + (r:Rat)*(r:Rat)⁻¹*h.len x=_
    rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt pos),Rat.one_mul]
  · intro i
    have inc (x : VecQ m) : (f (i+1)).len x=(f i).len x + d*h.len x := by
      dsimp only [f,augment]
      rw [Rat.natCast_add]; simp; grind
    have mon (x : VecQ m) : (f i).len x ≤ (f (i+1)).len x := by
      rw [inc]; have e := Rat.mul_nonneg pd (h.nonneg x); grind
    refine ⟨⟨fun x=>?_,fun x=>?_⟩,mon⟩
    · have e := mon x
      have z := (f (i+1)).nonneg x
      grind
    · have e : d*h.len x ≤ g.len x := by
        have j := Rat.mul_le_mul_of_nonneg_left (b x) pd
        rw [←mul_assoc,show d*(r:Rat)=1 from Rat.inv_mul_cancel _ (Rat.ne_of_gt pos),Rat.one_mul] at j
        exact j
      have z : g.len x ≤ (f i).len x := aug_le _ _ _ _ _
      rw [inc]; grind

theorem chain_gauge (u : Ready (T:=T) p K A D g) (v : Ready (T:=T) p K A D h) :
    ∃ r : Nat, 0<r ∧ ∃ f : Nat → Gauge m, f 0=g ∧ f r=h ∧
      (∀ i, i≤r → Ready (T:=T) p K A D (f i)) ∧
      ∀ i, i<r → Close (f i) (f (i+1)) ∧
        ((∀ x, (f i).len x ≤ (f (i+1)).len x) ∨ (∀ x, (f (i+1)).len x ≤ (f i).len x)) := by
  obtain ⟨r,pr,F,f0,fr,rf,mf⟩ := rise u v
  obtain ⟨s,ps,G,g0,gs,rg,mg⟩ := rise v u
  have join : F r=G s := gauge_eq_len (fun x=>by rw [fr,gs,Rat.add_comm])
  let f (i : Nat) := if i≤r then F i else G (r+s-i)
  have left (i) (e : i≤r) : f i=F i := if_pos e
  have right (i) (e : r≤i) : f i=G (r+s-i) := by
    unfold f; split
    · rw [show i=r by omega,show r+s-r=s by omega,join]
    · rfl
  refine ⟨r+s,by omega,f,by rw [left _ (by omega),f0],
    by rw [right _ (by omega),Nat.sub_self,g0],?_,?_⟩
  · intro i _
    unfold f; split
    · exact rf _
    · exact rg _
  · intro i hi
    by_cases t : i<r
    · rw [left _ (by omega),left _ t]
      exact ⟨(mf i).1,.inl (mf i).2⟩
    · rw [right _ (by omega),right _ (by omega),show r+s-i=r+s-(i+1)+1 by omega]
      obtain ⟨⟨a,b⟩,c⟩ := mg (r+s-(i+1))
      exact ⟨⟨b,a⟩,.inr c⟩

#print axioms chain_gauge
end SFTDimension.ClockTrace.Flex.Frame
