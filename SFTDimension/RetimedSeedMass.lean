import SFTDimension.RetimedSeedJet
import SFTDimension.CommonWeightedReference

/-! Analytic control with independent seed and duration marks. -/
namespace SFTDimension.MarkedBorder
open CoreExtract
open Rectangle CoreSchedule ReturnPathMass
variable {c h n E t : Nat} {X : State c} {o : Fin c} {D W : Fin X.rank → Nat}


def SeedProfile.reserved  (g : SeedProfile c (X.hub o) D W h n E t X.table) :
    ReturnPathMass.Connectors X.table (X.hub o) where
  start v := ⟨⟨X.hub o,v.val,E⟩,0,by simpa using (g.connectors v.val v.property 0 (Nat.zero_le _)).1⟩
  stop v := ⟨⟨v.val,X.hub o,E+W v.val⟩,0,by simpa using (g.connectors v.val v.property 0 (Nat.zero_le _)).2⟩
  start_at _ := ⟨rfl,rfl⟩
  stop_at _ := ⟨rfl,rfl⟩

theorem SeedProfile.reserved_bound  (g : SeedProfile c (X.hub o) D W h n E t X.table)
    (p : ReturnPathMass.Path X.table (X.hub o)) :
    ReturnPathMass.connectorLen g.reserved p≤2*(E+1)+2*h := by
  have b : W p.dst.val≤2*h := by
    by_cases q : p.dst.val.val<c
    · rw [(g.ordinary _ q).2]; omega
    · have z := g.marked p.dst.val (by omega); omega
  change E+1+(E+W p.dst.val+1)≤2*(E+1)+2*h
  omega



theorem SeedProfile.ordinary_edge (_g : SeedProfile c (X.hub o) D W h n E t X.table) (clr : Cleared o X h)
    (a : Letter X.table) (src : a.edge.src≠X.hub o) (dst : a.edge.dst≠X.hub o)
    (os : a.edge.src.val<c) (od : a.edge.dst.val<c) : h+1≤a.edge.extra+1 := by
  let e : Edge c := ⟨⟨a.edge.src.val,os⟩,⟨a.edge.dst.val,od⟩,a.edge.extra⟩
  have eq : RankTiling.incEdge X.core e=a.edge := Edge.ext (Fin.ext rfl) (Fin.ext rfl) rfl
  by_cases late : h≤a.edge.extra
  · omega
  · have z := clr e ⟨fun b=>src (Fin.ext (congrArg (fun z : Fin c => z.val) b)),
      fun b=>dst (Fin.ext (congrArg (fun z : Fin c => z.val) b))⟩ (by dsimp [e]; omega)
    change X.table (RankTiling.incEdge X.core e)=0 at z
    rw [eq] at z
    have := a.ok
    omega

theorem SeedProfile.nonprincipal_edge (g : SeedProfile c (X.hub o) D W h n E t X.table) (a : Letter X.table)
    (src : a.edge.src≠X.hub o) (dst : a.edge.dst≠X.hub o)
    (mark : c≤a.edge.src.val ∨ c≤a.edge.dst.val) (notprincipal : ¬Principal D a) :
    n+1≤a.edge.extra+1 := by
  by_cases late : n≤a.edge.extra
  · omega
  · by_cases eq : a.edge.src=a.edge.dst
    · have ms : c≤a.edge.src.val := by rw [←eq] at mark; omega
      have z := g.loops a.edge ms eq (by omega)
      have ne : a.edge.extra+1≠D a.edge.src := fun b=>notprincipal ⟨ms,eq,b⟩
      rw [if_neg ne] at z
      have := a.ok
      omega
    · have z := g.sparse a.edge (by omega) src dst eq mark
      have := a.ok
      omega

theorem SeedProfile.principal_unique (g : SeedProfile c (X.hub o) D W h n E t X.table) (hn : h≤n)
    {a b : Letter X.table} (pa : Principal D a) (pb : Principal D b)
    (same : a.edge.src=b.edge.src) : a=b := by
  obtain ⟨ma,la,da⟩ := pa
  obtain ⟨mb,lb,db⟩ := pb
  have ae : a.edge=b.edge := Edge.ext same (la.symm.trans (same.trans lb))
    (by rw [same] at da; omega)
  have short : a.edge.extra<n := by have q := (g.marked a.edge.src ma).2.1; rw [←da] at q; omega
  have cnt := g.loops a.edge ma la short
  rw [if_pos da] at cnt
  have aok := a.ok
  have bok := b.ok
  rw [←ae] at bok
  exact Letter.ext ae (by omega)

theorem SeedProfile.connector_ordinary (g : SeedProfile c (X.hub o) D W h n E t X.table)
    (p : ReturnPathMass.Path X.table (X.hub o)) (ordinary : p.dst.val.val<c) :
    connectorLen g.reserved p=2*(E+1) := by
  change E+1+(E+W p.dst.val+1)=_
  rw [(g.ordinary _ ordinary).2]
  omega


end SFTDimension.MarkedBorder
namespace SFTDimension.MarkedBorder
open CoreExtract
open Rectangle CoreSchedule Lean.Grind Semiring Std SeriesInverse AnalyticMatrix
open IntegralRounding (sum sum_zero sum_add magnitude power_nonneg)
open ReturnPathMass hiding Path
attribute [local instance] Semiring.natCast Ring.intCast
variable {c h n E t : Nat} {X : State c} {o : Fin c} {D W : Fin X.rank → Nat}
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

theorem SeedProfile.old_adj_bound (g : SeedProfile c (X.hub o) D W h n E t X.table) (clr : Cleared o X h)
    (s u M ε : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1) (en : 0≤ε)
    (budget : u^(h+1)*M≤s^(2*(E+1))*ε) (ret : FirstMassBound X.table (X.hub o) s M) :
    NormBound (s*u) ε (oldAdj X o) := by
  apply selected_norm X.good (OldEdge X o) (fun _ q=>q.1) g.reserved s u M ε sp hs up hu en
    (2*(E+1)) (h+1) budget ret
  · intro i N p hp
    obtain ⟨a,q,src,k,w⟩ := mem_rowPaths hp
    have d : p.dst.val=a.edge.dst := by
      have e := p.path
      rw [w] at e
      exact e.2.symm
    rw [g.connector_ordinary p (by rw [d]; exact q.2.2)]
    omega
  · intro a q
    exact g.ordinary_edge clr a q.1.1 q.1.2 q.2.1 q.2.2

theorem SeedProfile.mark_tail_bound (g : SeedProfile c (X.hub o) D W h n E t X.table)
    (s u M ε : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1) (en : 0≤ε)
    (budget : u^(n+1)*M≤s^(2*(E+1)+2*h)*ε) (ret : FirstMassBound X.table (X.hub o) s M) :
    NormBound (s*u) ε (markTailAdj X o D) := by
  apply selected_norm X.good (MarkTail X o D) (fun _ q=>q.1) g.reserved s u M ε sp hs up hu en
    (2*(E+1)+2*h) (n+1) budget ret
  · intro i N p hp; exact g.reserved_bound p
  · intro a q
    exact g.nonprincipal_edge a q.1.1 q.1.2 q.2.1 q.2.2

theorem SeedProfile.principal_adj_bound (g : SeedProfile c (X.hub o) D W h n E t X.table) (hn : h≤n)
    (r : K) (rp : 0≤r) (r1 : r≤1) : NormBound r r (principalAdj X o D) := by
  intro N i
  cases N with
  | zero =>
    have z (j : Fin X.rank) : mass r (principalAdj X o D i j) 0=0 := rfl
    rw [sum_zero _ z]; exact rp
  | succ N =>
    rw [principalAdj,←rowPaths_mass X.good (PrincipalNonhub X o D) (fun _ q=>q.1) i N]
    let P := rowPaths (A:=X.table) (PrincipalNonhub X o D) (fun _ q=>q.1) i N
    have all_eq : ∀ p∈P,∀ q∈P,p=q := by
      intro p hp q hq
      obtain ⟨a,qa,ai,k,aw⟩ := mem_rowPaths hp
      obtain ⟨b,qb,bi,l,bw⟩ := mem_rowPaths hq
      have ab := g.principal_unique hn qa.2 qb.2 (ai.trans bi.symm)
      subst b
      have psrc : p.src.val=a.edge.src := by
        have z := p.path; rw [aw] at z; exact z.1.symm
      have qsrc : q.src.val=a.edge.src := by
        have z := q.path; rw [bw] at z; exact z.1.symm
      have pdst : p.dst.val=a.edge.dst := by
        have z := p.path; rw [aw] at z; exact z.2.symm
      have qdst : q.dst.val=a.edge.dst := by
        have z := q.path; rw [bw] at z; exact z.2.symm
      have es : p.src=q.src := Subtype.ext (psrc.trans qsrc.symm)
      have et : p.dst=q.dst := Subtype.ext (pdst.trans qdst.symm)
      have ew := aw.trans bw.symm
      cases p; cases q; simp_all
    have nd : P.Nodup := rowPaths_nodup _ _ _ _
    have le : ∀ p∈P,r^length p.word≤r := by
      intro p hp
      obtain ⟨a,q,ai,k,w⟩ := mem_rowPaths hp
      have pos : 1≤length p.word := by rw [w]; simp [length]
      have z := StableTrackingNorm.power_antitone r rp r1 pos
      rw [pow_one] at z
      exact z
    change (P.map fun p=>r^length p.word).sum≤r
    cases pp : P with
    | nil => simp; exact rp
    | cons a l =>
      have emp : l=[] := by
        cases e : l with
        | nil => rfl
        | cons b l' =>
          have ha : a∈P := by rw [pp]; simp
          have hb : b∈P := by rw [pp,e]; simp
          have eq := all_eq a ha b hb
          rw [pp,e] at nd
          exact False.elim ((List.nodup_cons.mp nd).1 (by simp [eq]))
      rw [emp]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Semiring.add_zero]
      exact le a (by rw [pp]; simp)

/-- The marked spectator rank is unrestricted. Independent precisions
h and n control the two tails, while each principal loop costs at
most r in the row norm. This is the actual deleted adjacency, not
identity padding or a determinant estimate. -/
theorem SeedProfile.deletion_bound (g : SeedProfile c (X.hub o) D W h n E t X.table) (clr : Cleared o X h) (hn : h≤n)
    (s u M a b : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1)
    (ap : 0≤a) (bp : 0≤b) (bud₁ : u^(h+1)*M≤s^(2*(E+1))*a)
    (bud₂ : u^(n+1)*M≤s^(2*(E+1)+2*h)*b)
    (ret : FirstMassBound X.table (X.hub o) s M) :
    NormBound (s*u) ((s*u)+(a+b)) (deletion X o) := by
  have rp : 0≤s*u := OrderedRing.mul_nonneg (by grind) up
  have r1 : s*u≤1 := by
    have z := OrderedRing.mul_le_mul_of_nonneg_left hu (show 0≤s by grind)
    rw [mul_one] at z
    exact IsPreorder.le_trans _ _ _ z hs
  rw [deletion_split (D:=D)]
  exact norm_add rp (g.principal_adj_bound hn _ rp r1)
    (norm_add rp (g.old_adj_bound clr s u M a sp hs up hu ap bud₁ ret)
      (g.mark_tail_bound s u M b sp hs up hu bp bud₂ ret))

theorem SeedProfile.deletion_inverse_bound (g : SeedProfile c (X.hub o) D W h n E t X.table) (clr : Cleared o X h) (hn : h≤n)
    (s u M a b C : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1)
    (ap : 0≤a) (bp : 0≤b) (cp : 0≤C)
    (bud₁ : u^(h+1)*M≤s^(2*(E+1))*a) (bud₂ : u^(n+1)*M≤s^(2*(E+1)+2*h)*b)
    (ret : FirstMassBound X.table (X.hub o) s M) (small : 1+((s*u)+(a+b))*C≤C) :
    NormBound (s*u) C (seriesSum (deletion X o)) := by
  have rp : 0≤s*u := OrderedRing.mul_nonneg (by grind) up
  have bb : 0≤s*u+(a+b) := by grind
  apply sum_norm_any rp bb cp small (g.deletion_bound clr hn s u M a b sp hs up hu ap bp bud₁ bud₂ ret)
  intro i j k late
  have eq : k=0 := by omega
  subst k
  rfl

theorem SeedProfile.old_adj_col_bound (g : SeedProfile c (X.hub o) D W h n E t X.table) (clr : Cleared o X h)
    (s u M ε : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1) (en : 0≤ε)
    (budget : u^(h+1)*M≤s^(2*(E+1))*ε) (ret : FirstMassBound X.table (X.hub o) s M) :
    NormBound (s*u) ε (fun i j=>oldAdj X o j i) := by
  apply selected_col_norm X.good (OldEdge X o) (fun _ q=>q.1) g.reserved s u M ε sp hs up hu en
    (2*(E+1)) (h+1) budget ret
  · intro i N p hp
    obtain ⟨a,q,src,k,w⟩ := mem_colPaths hp
    have d : p.dst.val=a.edge.dst := by
      have e := p.path
      rw [w] at e
      exact e.2.symm
    rw [g.connector_ordinary p (by rw [d]; exact q.2.2)]
    omega
  · intro a q
    exact g.ordinary_edge clr a q.1.1 q.1.2 q.2.1 q.2.2

theorem SeedProfile.mark_tail_col_bound (g : SeedProfile c (X.hub o) D W h n E t X.table)
    (s u M ε : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1) (en : 0≤ε)
    (budget : u^(n+1)*M≤s^(2*(E+1)+2*h)*ε) (ret : FirstMassBound X.table (X.hub o) s M) :
    NormBound (s*u) ε (fun i j=>markTailAdj X o D j i) := by
  apply selected_col_norm X.good (MarkTail X o D) (fun _ q=>q.1) g.reserved s u M ε sp hs up hu en
    (2*(E+1)+2*h) (n+1) budget ret
  · intro i N p hp; exact g.reserved_bound p
  · intro a q
    exact g.nonprincipal_edge a q.1.1 q.1.2 q.2.1 q.2.2

theorem SeedProfile.principal_adj_col_bound (g : SeedProfile c (X.hub o) D W h n E t X.table) (hn : h≤n)
    (r : K) (rp : 0≤r) (r1 : r≤1) : NormBound r r (fun i j=>principalAdj X o D j i) := by
  intro N i
  cases N with
  | zero =>
    have z (j : Fin X.rank) : mass r (principalAdj X o D j i) 0=0 := rfl
    rw [sum_zero _ z]; exact rp
  | succ N =>
    rw [principalAdj,←colPaths_mass X.good (PrincipalNonhub X o D) (fun _ q=>q.1) i N]
    let P := colPaths (A:=X.table) (PrincipalNonhub X o D) (fun _ q=>q.1) i N
    have all_eq : ∀ p∈P,∀ q∈P,p=q := by
      intro p hp q hq
      obtain ⟨a,qa,ai,k,aw⟩ := mem_colPaths hp
      obtain ⟨b,qb,bi,l,bw⟩ := mem_colPaths hq
      have ab := g.principal_unique hn qa.2 qb.2 (qa.2.2.1.trans ((ai.trans bi.symm).trans qb.2.2.1.symm))
      subst b
      have psrc : p.src.val=a.edge.src := by
        have z := p.path; rw [aw] at z; exact z.1.symm
      have qsrc : q.src.val=a.edge.src := by
        have z := q.path; rw [bw] at z; exact z.1.symm
      have pdst : p.dst.val=a.edge.dst := by
        have z := p.path; rw [aw] at z; exact z.2.symm
      have qdst : q.dst.val=a.edge.dst := by
        have z := q.path; rw [bw] at z; exact z.2.symm
      have es : p.src=q.src := Subtype.ext (psrc.trans qsrc.symm)
      have et : p.dst=q.dst := Subtype.ext (pdst.trans qdst.symm)
      have ew := aw.trans bw.symm
      cases p; cases q; simp_all
    have nd : P.Nodup := colPaths_nodup _ _ _ _
    have le : ∀ p∈P,r^length p.word≤r := by
      intro p hp
      obtain ⟨a,q,ai,k,w⟩ := mem_colPaths hp
      have pos : 1≤length p.word := by rw [w]; simp [length]
      have z := StableTrackingNorm.power_antitone r rp r1 pos
      rw [pow_one] at z
      exact z
    change (P.map fun p=>r^length p.word).sum≤r
    cases pp : P with
    | nil => simp; exact rp
    | cons a l =>
      have emp : l=[] := by
        cases e : l with
        | nil => rfl
        | cons b l' =>
          have ha : a∈P := by rw [pp]; simp
          have hb : b∈P := by rw [pp,e]; simp
          have eq := all_eq a ha b hb
          rw [pp,e] at nd
          exact False.elim ((List.nodup_cons.mp nd).1 (by simp [eq]))
      rw [emp]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Semiring.add_zero]
      exact le a (by rw [pp]; simp)

theorem SeedProfile.deletion_col_bound (g : SeedProfile c (X.hub o) D W h n E t X.table) (clr : Cleared o X h) (hn : h≤n)
    (s u M a b : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1)
    (ap : 0≤a) (bp : 0≤b) (bud₁ : u^(h+1)*M≤s^(2*(E+1))*a)
    (bud₂ : u^(n+1)*M≤s^(2*(E+1)+2*h)*b)
    (ret : FirstMassBound X.table (X.hub o) s M) :
    NormBound (s*u) ((s*u)+(a+b)) (fun i j=>deletion X o j i) := by
  have rp : 0≤s*u := OrderedRing.mul_nonneg (by grind) up
  have r1 : s*u≤1 := by
    have z := OrderedRing.mul_le_mul_of_nonneg_left hu (show 0≤s by grind)
    rw [mul_one] at z
    exact IsPreorder.le_trans _ _ _ z hs
  rw [deletion_split (D:=D)]
  exact norm_add rp (g.principal_adj_col_bound hn _ rp r1)
    (norm_add rp (g.old_adj_col_bound clr s u M a sp hs up hu ap bud₁ ret)
      (g.mark_tail_col_bound s u M b sp hs up hu bp bud₂ ret))

theorem SeedProfile.deletion_inverse_col_bound (g : SeedProfile c (X.hub o) D W h n E t X.table) (clr : Cleared o X h) (hn : h≤n)
    (s u M a b C : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1)
    (ap : 0≤a) (bp : 0≤b) (cp : 0≤C)
    (bud₁ : u^(h+1)*M≤s^(2*(E+1))*a) (bud₂ : u^(n+1)*M≤s^(2*(E+1)+2*h)*b)
    (ret : FirstMassBound X.table (X.hub o) s M) (small : 1+((s*u)+(a+b))*C≤C) :
    NormBound (s*u) C (seriesSum (fun i j=>deletion X o j i)) := by
  have rp : 0≤s*u := OrderedRing.mul_nonneg (by grind) up
  have bb : 0≤s*u+(a+b) := by grind
  apply sum_norm_any rp bb cp small (g.deletion_col_bound clr hn s u M a b sp hs up hu ap bp bud₁ bud₂ ret)
  intro i j k late
  have eq : k=0 := by omega
  subst k
  rfl


end SFTDimension.MarkedBorder

namespace SFTDimension.MarkedBorder
open CoreExtract
open Rectangle CoreSchedule Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
open RankFreeCapNorm WeightFilteredAlgebra
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {c h n E t : Nat} {X : State c} {o : Fin c} {D W : Fin X.rank→Nat}

private theorem weight_le_one {r : K} (rp : 0≤r) (r1 : r≤1) (m : Nat) : r^m≤1 := by
  simpa only [pow_zero] using StableTrackingNorm.power_antitone r rp r1 (Nat.zero_le m)

/-- Uniform column-summed source caps on the old and marked tails of
the physical hub deletion, in analytical transpose coordinates.
The ordinary weights must vanish. The duration-weights of spectators
may be arbitrarily large up to the extraction threshold; choosing the
fine precision n later shrinks the marked tail by r^h. -/
theorem SeedProfile.discounted_deletion_tails (g : SeedProfile c (X.hub o) D W h n E t X.table) (clr : Cleared o X h)
    (w : Fin X.rank→Nat) (oldw : ∀i,i.val<c→w i=0) (wh : ∀i,w i≤2*h)
    (s u M a b : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1)
    (ap : 0≤a) (bp : 0≤b)
    (bo : u^(h+1)*M≤s^(2*(E+1))*a)
    (bm : u^(n+1)*M≤s^(2*(E+1)+2*h)*(b*(s*u)^(2*h)))
    (ret : FirstMassBound X.table (X.hub o) s M) :
    (∀ N j,sum X.rank (fun i=>mass (s*u) (oldAdj (K:=K) X o j i) N)≤a*(s*u)^w j) ∧
    (∀ N j,sum X.rank (fun i=>mass (s*u) (markTailAdj (K:=K) X o D j i) N)≤b*(s*u)^w j) := by
  have rp : 0≤s*u := OrderedRing.mul_nonneg (by grind) up
  have r1 : s*u≤1 := by
    have x := OrderedRing.mul_le_mul_of_nonneg_left hu (show 0≤s by grind)
    rw [mul_one] at x
    exact IsPreorder.le_trans _ _ _ x hs
  have old := g.old_adj_bound clr s u M a sp hs up hu ap bo ret
  have tail := g.mark_tail_bound s u M (b*(s*u)^(2*h)) sp hs up hu
    (OrderedRing.mul_nonneg bp (power_nonneg rp (2*h))) bm ret
  constructor
  · intro N j
    by_cases ow : j.val<c
    · rw [oldw j ow,pow_zero,mul_one]; exact old N j
    · have eq (i : Fin X.rank) : oldAdj (K:=K) X o j i=fun _=>0 := by
        funext k; cases k with
        | zero => rfl
        | succ k => unfold oldAdj selectedAdj OldEdge; simp [ow]
      simp only [eq,SeriesDeterminant.mass_zero,sum_zero _ (fun _=>rfl)]
      exact OrderedRing.mul_nonneg ap (power_nonneg rp (w j))
  · intro N j
    exact IsPreorder.le_trans _ _ _ (tail N j) (OrderedRing.mul_le_mul_of_nonneg_left
      (StableTrackingNorm.power_antitone _ rp r1 (wh j)) bp)

/-- The extra right-weight estimate needed by seed-discounted physical
tracking holds for the actual deletion (not a hypothetical model). -/
theorem SeedProfile.deletion_right_weight (g : SeedProfile c (X.hub o) D W h n E t X.table) (clr : Cleared o X h) (hn : h≤n)
    (w : Fin X.rank→Nat) (oldw : ∀i,i.val<c→w i=0) (wh : ∀i,w i≤2*h)
    (s u M a b : K) (sp : 0<s) (hs : s≤1) (up : 0≤u) (hu : u≤1)
    (ap : 0≤a) (bp : 0≤b)
    (bo : u^(h+1)*M≤s^(2*(E+1))*a)
    (bm : u^(n+1)*M≤s^(2*(E+1)+2*h)*(b*(s*u)^(2*h)))
    (ret : FirstMassBound X.table (X.hub o) s M) :
    RightWeightBound (s*u) ((s*u)+(a+b)) (fun j=>(s*u)^w j)
      (fun i j=>deletion X o j i) := by
  have rp : 0≤s*u := OrderedRing.mul_nonneg (by grind) up
  have r1 : s*u≤1 := by
    have x := OrderedRing.mul_le_mul_of_nonneg_left hu (show 0≤s by grind)
    rw [mul_one] at x
    exact IsPreorder.le_trans _ _ _ x hs
  have wp (i : Fin X.rank) : 0≤(s*u)^w i := power_nonneg rp (w i)
  have w1 (i : Fin X.rank) : (s*u)^w i≤1 := weight_le_one rp r1 (w i)
  obtain ⟨old,tail⟩ := g.discounted_deletion_tails clr w oldw wh s u M a b sp hs up hu ap bp bo bm ret
  have op := RightWeightBound.physical_rows rp w1 old
  have tp := RightWeightBound.physical_rows rp w1 tail
  have principal := RightWeightBound.diagonal (A:=fun i j=>principalAdj X o D j i) rp wp (b:=s*u)
    (by
      intro i j ne; funext k; cases k with
      | zero=>rfl
      | succ k=>unfold principalAdj selectedAdj PrincipalNonhub PrincipalEdge; simp [Ne.symm ne])
    (by
      intro N j
      have b := entry_from_col_mass rp (A:=fun i j=>principalAdj X o D j i)
        (c:=fun _=>s*u) (g.principal_adj_bound hn _ rp r1) (fun _=>rp)
      exact b.2 N j j)
  rw [deletion_split (D:=D)]
  exact principal.add rp wp (op.add rp wp tp)

#print axioms SeedProfile.discounted_deletion_tails
#print axioms SeedProfile.deletion_right_weight
end SFTDimension.MarkedBorder
