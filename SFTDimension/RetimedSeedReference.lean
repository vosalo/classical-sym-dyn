import SFTDimension.RetimedSeedMass

/-! Actual seed-weighted capped chart after prescribed recuts. -/
namespace SFTDimension.MarkedBorder
open Rectangle CoreSchedule CoreExtract Lean.Grind Semiring Std AnalyticMatrix SeriesInverse
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
open RankFreeCapNorm WeightFilteredAlgebra
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {c h n E t : Nat} {X : State c} {v : Fin c} {D W : Fin X.rank→Nat}

/-- Actual positive graph preparation with a uniformly bounded
ordinary column norm and seed-weighted right operator norm in analytic
transpose coordinates. All traces of the physical preparation, the
retained seed and entrance edges, the exact old-block preservation, the
individual tail estimates and the original first-return mass are
included in the conclusion. -/
theorem SeedProfile.capped_two_border_reference
    (g : SeedProfile c (X.hub v) D W h n E t X.table) (clr : Cleared v X h) (hn : h≤n)
    (w : Fin X.rank→Nat) (oldw : ∀j,j.val<c→w j=0) (wd : ∀j,w j≤W j)
    (I O : Fin X.rank→Nat) (HI HO : Nat) (bi : ∀j,I j≤HI) (bo : ∀j,O j≤HO)
    (li : ∀j,E<I j) (lo : ∀j,E+W j<O j)
    (s u M a b e x y S : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1)
    (mp : 0≤M) (ap : 0≤a) (bp : 0≤b) (ep : 0≤e) (xp : 0≤x) (yp : 0≤y)
    (massW : sum X.rank (fun j=>(s*u)^w j)≤S)
    (budOld : u^(h+1)*M≤s^(2*(E+1))*a)
    (budMark : u^(n+1)*M≤s^(2*(E+1)+2*h)*(b*(s*u)^(2*h)))
    (budEntry : ∀j,u^(I j+1)*M≤s^(E+W j+1)*e)
    (budExit : M≤s^(E+1)*x)
    (budExitTail : ∀j,u^(O j+1)*M≤s^(E+1)*(y*(s*u)^w j))
    (ret : FullFirstMassBound X.table (X.hub v) s M) :
    ∃ B, Retiming.Passage (X.hub v) X.table B ∧
      IsolateShort.FiniteTable B ∧ Good B ∧
      (∀ j, Entry (X.hub v) I j→B j=(if j.extra=E then 1 else 0)) ∧
      (∀ j, Exit (X.hub v) O j→B j=(if j.extra=E+W j.src then 1 else 0)) ∧
      (∀ j : Edge X.rank,j.src≠X.hub v→j.dst≠X.hub v→B j=X.table j) ∧
      (∀ j,¬Entry (X.hub v) I j→¬Exit (X.hub v) O j→X.table j≤B j) ∧
      (∀ j,j≠X.hub v→B ⟨X.hub v,j,E⟩=1 ∧ B ⟨j,X.hub v,E+W j⟩=1) ∧
      (∃ f : Conj X.table B,Retiming.Keeps (X.hub v) f ∧ Retiming.IntervalLocal (X.hub v) f) ∧
      FullFirstMassBound B (X.hub v) s M ∧
      NormBound (s*u) e (fun i j=>selectedAdj B (EntryTail (X.hub v) I) j i) ∧
      (∀ N j,mass (s*u) (selectedAdj B (ExitTail (X.hub v) O) j (X.hub v)) N≤y*(s*u)^w j) ∧
      NormBound (s*u) (1+((s*u+(a+b))+(x+((1+e)+M)))) (sub AnalyticMatrix.I (fun i j=>fullAdj B j i)) ∧
      RightWeightBound (s*u) (1+((s*u+(a+b))+((1+y)+(((1+e)+M)*S))))
        (fun j=>(s*u)^w j) (sub AnalyticMatrix.I (fun i j=>fullAdj B j i)) := by
  obtain ⟨B,p,fin,good,bIn,bOut,deleted,protect,one,f,fkeep,flocal⟩ := g.capped_two_border X.good X.finite I O HI HO bi bo li lo
  have seed (j : Fin X.rank) : W j≤2*h := by
    by_cases q:j.val<c
    · rw [(g.ordinary j q).2]; omega
    · have a := (g.marked j (by omega)); omega
  have wh (j : Fin X.rank) : w j≤2*h := Nat.le_trans (wd j) (seed j)
  have wHub : w (X.hub v)=0 := oldw _ v.isLt
  have rp : 0≤s*u := OrderedRing.mul_nonneg (by grind) up
  have r1 : s*u≤1 := by
    have z := OrderedRing.mul_le_mul_of_nonneg_left hu (show 0≤s by grind)
    rw [mul_one] at z
    exact IsPreorder.le_trans _ _ _ z hs
  have wp (j : Fin X.rank) : 0≤(s*u)^w j := power_nonneg rp (w j)
  have w1 (j : Fin X.rank) : (s*u)^w j≤1 := by
    simpa only [pow_zero] using StableTrackingNorm.power_antitone _ rp r1 (Nat.zero_le (w j))
  have keep : RankTiling.Keeps (X.hub v) (X.hub v) (RankTiling.Iso.ofSame f) :=
    fun X' h' t'=>fkeep.visit h' t'
  have retB := ret.rank_transport X.good X.finite p.good fin _ keep
  let en (j : Other (X.hub v)) : Letter B :=
    ⟨⟨X.hub v,j.val,E⟩,0,by rw [(one j.val j.property).1]; omega⟩
  let ex (j : Other (X.hub v)) : Letter B :=
    ⟨⟨j.val,X.hub v,E+W j.val⟩,0,by rw [(one j.val j.property).2]; omega⟩
  have ext := exit_tail_entry_bound good en (fun _=>⟨rfl,rfl⟩)
    (b:=E+1) (fun _=>Nat.le_refl _) O s u M (fun j=>y*(s*u)^w j) sp hs up hu
    (fun j=>OrderedRing.mul_nonneg yp (wp j)) budExitTail retB
  have ent := entry_tail_col_bound good ex (fun _=>⟨rfl,rfl⟩)
    (fun j=>E+W j+1) I (fun _=>Nat.le_refl _) s u M e sp hs up hu ep budEntry retB
  have enfull := capped_entry_col_bound I (fun _=>E) rp r1 e ep bIn li ent
  have exfull := exit_col_bound good en (fun _=>⟨rfl,rfl⟩)
    (b:=E+1) (fun _=>Nat.le_refl _) s u M x sp hs up hu xp budExit retB
  have mbound := hub_loop_col_bound good s u M sp hs up hu mp retB
  have hb : (s*u)^(2*h)≤1 := by
    simpa only [pow_zero] using StableTrackingNorm.power_antitone _ rp r1 (Nat.zero_le (2*h))
  have budMark' := IsPreorder.le_trans _ _ _ budMark
    (OrderedRing.mul_le_mul_of_nonneg_left (show b*(s*u)^(2*h)≤b by
      have z := OrderedRing.mul_le_mul_of_nonneg_left hb bp; rwa [mul_one] at z)
      (power_nonneg (show 0≤s by grind) _))
  have nbound := g.deletion_col_bound clr hn s u M a b sp hs up hu ap bp budOld budMark' ret.first
  have nb : selectedAdj (K:=K) B (Nonhub (X.hub v))=CoreExtract.deletion X v := by
    funext i j k
    cases k with
    | zero=>rfl
    | succ k=>
      change (if Nonhub (X.hub v) ⟨i,j,k⟩ then (B ⟨i,j,k⟩:K) else 0)=
        (if Nonhub (X.hub v) ⟨i,j,k⟩ then (X.table ⟨i,j,k⟩:K) else 0)
      split
      next q=>rw [deleted _ q.1 q.2]
      next _=>rfl
  have unorm := full_col_bound_from_blocks (o:=X.hub v) (s*u) (s*u+(a+b)) x (1+e) M rp
    (by simpa only [nb] using nbound) exfull enfull mbound
  have nw : RightWeightBound (s*u) (s*u+(a+b)) (fun j=>(s*u)^w j)
      (fun i j=>selectedAdj B (Nonhub (X.hub v)) j i) := by
    simp only [nb]
    exact g.deletion_right_weight clr hn w oldw wh s u M a b sp hs up hu ap bp budOld budMark ret.first
  have ew := capped_exit_right_weight w O (fun j=>E+W j) (fun j=>by change w j≤E+W j+1; have := wd j; omega)
    wHub rp r1 y yp bOut lo ext
  have enmark : ∀ i j n,w j≠0→selectedAdj (K:=K) B (Entries (X.hub v)) j i n=0 := by
    intro i j k ne; exact congrFun (entry_nonhubsource_zero j i (fun q=>ne (q ▸ wHub))) k
  have lb : ∀ i j n,w j≠0→selectedAdj (K:=K) B (HubLoops (X.hub v)) j i n=0 := by
    intro i j k ne; cases k with
    | zero=>rfl
    | succ k=> unfold selectedAdj HubLoops; simp [show j≠X.hub v from fun q=>ne (q ▸ wHub)]
  have ee : 0≤1+e := by grind
  have eh := RightWeightBound.zero_weight_columns w rp ee enfull enmark
  have mh := RightWeightBound.zero_weight_columns w rp mp mbound lb
  have adjBound : RightWeightBound (s*u) (s*u+(a+b)+((1+y)+(((1+e)+M)*S)))
      (fun j=>(s*u)^w j) (fun i j=>fullAdj B j i) := by
    rw [full_split (o:=X.hub v)]
    have em : RightWeightBound (s*u) (((1+e)+M)*S) (fun j=>(s*u)^w j)
        (fun i j=>AnalyticMatrix.add (selectedAdj B (Entries (X.hub v))) (selectedAdj B (HubLoops (X.hub v))) j i) := by
      intro n j
      have z := (eh.add rp wp mh) n j
      have q := OrderedRing.mul_le_mul_of_nonneg_left massW (show 0≤(1+e)+M by grind)
      exact IsPreorder.le_trans _ _ _ z (OrderedRing.mul_le_mul_of_nonneg_right (by grind :
        (1+e)*sum X.rank (fun j=>(s*u)^w j)+M*sum X.rank (fun j=>(s*u)^w j)≤((1+e)+M)*S) (wp j))
    exact nw.add rp wp (ew.add rp wp em)
  refine ⟨B,p,fin,good,bIn,bOut,deleted,protect,one,⟨f,fkeep,flocal⟩,retB,ent,ext,?_,?_⟩
  · exact norm_sub rp (norm_I _) unorm
  · exact (RightWeightBound.ident w rp).add rp wp adjBound.neg

#print axioms SeedProfile.capped_two_border_reference
end SFTDimension.MarkedBorder
