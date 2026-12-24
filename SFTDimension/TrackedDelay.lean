import SFTDimension.TrackedRecut
import SFTDimension.Rectangle

/-! Countdown and countup linearizations, with a tracked elementary SSE
which slides a terminal source layer into the destination countdown.
No assertion about a block map's action is inferred from count equality. -/
namespace SFTDimension.TrackedDelay
open Dim Rectangle TrackedRecut
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
abbrev Size (L : Nat) := 4*(2*L+1)+1
abbrev State (L : Nat) := Fin (Size L)
def lev {L} (x : State L) : Nat := x.val / 4
def vert {L} (x : State L) : Fin 4 := ⟨x.val % 4, Nat.mod_lt _ (by decide)⟩
def atLevel (L : Nat) (i : Fin 4) (k : Nat) (hk : k≤2*L) : State L :=
  ⟨4*k+i.val,by have := i.isLt; unfold Size; omega⟩
def base (L : Nat) (i : Fin 4) := atLevel L i 0 (by omega)
def down (L : Nat) (i : Fin 4) (k : Nat) (hk : k≤L) := atLevel L i k (by omega)
def up (L : Nat) (i : Fin 4) (k : Nat) (hk : k≤L) :=
  atLevel L i (if k=0 then 0 else L+k) (by split <;> omega)
def spare (L : Nat) : State L := ⟨4*(2*L+1),by unfold Size; omega⟩

@[simp] theorem lev_at (L i k h) : lev (atLevel L i k h) = k := by
  change (4*k+i.val)/4=k
  have := i.isLt
  omega
@[simp] theorem vert_at (L i k h) : vert (atLevel L i k h) = i := by
  apply Fin.ext
  unfold vert atLevel
  change (4*k+i.val)%4=i.val
  have := i.isLt
  omega
@[simp] theorem lev_base (L i) : lev (base L i)=0 := lev_at .. 
@[simp] theorem vert_base (L i) : vert (base L i)=i := vert_at ..
@[simp] theorem lev_down (L i k h) : lev (down L i k h)=k := lev_at ..
@[simp] theorem vert_down (L i k h) : vert (down L i k h)=i := vert_at ..
@[simp] theorem lev_up (L i k h) : lev (up L i k h)=(if k=0 then 0 else L+k) := lev_at ..
@[simp] theorem vert_up (L i k h) : vert (up L i k h)=i := vert_at ..
@[simp] theorem lev_spare (L) : lev (spare L) = 2*L+1 := by change (4*(2*L+1))/4=2*L+1; omega

theorem state_ext {L} {x y : State L} (a : lev x=lev y) (b : vert x=vert y) : x=y := by
  apply Fin.ext
  have b := congrArg Fin.val b
  unfold lev at a
  unfold vert at b
  dsimp at b
  omega

theorem spare_iff {L} (x : State L) : x=spare L ↔ 2*L<lev x := by
  constructor
  · intro h; rw [h,lev_spare]; omega
  · intro h; apply Fin.ext; have hx := x.isLt; unfold Size at hx; unfold lev at h
    change x.val = 4*(2*L+1)
    omega

theorem level_bound {L} (x : State L) (h : x≠spare L) : lev x≤2*L :=
  Nat.le_of_not_gt (fun e => h ((spare_iff x).2 e))

theorem base_ne_spare (L i) : base L i ≠ spare L := by
  intro h; have := congrArg lev h; simp at this
theorem down_ne_spare (L i k h) : down L i k h ≠ spare L := by
  intro e; have := congrArg lev e; simp at this; omega
theorem up_ne_spare (L i k h) : up L i k h ≠ spare L := by
  intro e; have := congrArg lev e; simp at this; split at this <;> omega

/-- Synchronous hybrid: a source prefix of length a(i) followed by a
destination countdown of length at most c.  Positions not in use are
isolated. -/
def entry {L} (M : Counts 4) (a : Fin 4 → Nat) (c : Nat) (x y : State L) : Int :=
  if x=spare L ∨ y=spare L then 0 else
  if 0<lev x ∧ lev x≤L then
    if lev x≤c ∧ lev y+1=lev x ∧ vert x=vert y then 1 else 0
  else
    let r := if lev x=0 then 0 else lev x-L
    if a (vert x)<r then 0
    else if r<a (vert x) then
      if lev y=0 then M ⟨vert x,vert y,r⟩
      else if lev y=L+r+1 ∧ vert x=vert y then 1 else 0
    else if lev y≤c ∧ lev y≤L then M ⟨vert x,vert y,r+lev y⟩ else 0

def hybrid {L} (M : Counts 4) (hM : Good M) (a : Fin 4 → Nat) (c : Nat) : Mat (Size L) (Size L) :=
  rows (entry M a c) (by
    intro x y
    unfold entry
    dsimp
    repeat' split
    all_goals first | omega | exact hM _)

@[simp] theorem en_hybrid {L M hM a c} (x y : State L) :
    en (hybrid M hM a c) x y = entry M a c x y := en_rows _ _ _ _

theorem chain_entry {L M a c} (x y : State L) (hx : 0<lev x) (hL : lev x≤L)
    (hy : y≠spare L) :
    entry M a c x y = if lev x≤c ∧ lev y+1=lev x ∧ vert x=vert y then 1 else 0 := by
  have hn : x≠spare L := fun e => by rw [e,lev_spare] at hL; omega
  simp [entry,hx,hL,hn,hy]

theorem source_entry {L M a c} (x y : State L) (hx : x≠spare L) (hy : y≠spare L)
    (hL : lev x=0 ∨ L<lev x) :
    entry M a c x y =
      let r := if lev x=0 then 0 else lev x-L
      if a (vert x)<r then 0
      else if r<a (vert x) then
        if lev y=0 then M ⟨vert x,vert y,r⟩
        else if lev y=L+r+1 ∧ vert x=vert y then 1 else 0
      else if lev y≤c ∧ lev y≤L then M ⟨vert x,vert y,r+lev y⟩ else 0 := by
  unfold entry
  rw [if_neg (by simp [hx,hy]),if_neg (by omega)]

def bounded (M : Counts 4) (L : Nat) : Prop := ∀ j, L<j.extra → M j=0


theorem up_zero (L i h) : up L i 0 h = base L i := rfl
theorem down_zero (L i h) : down L i 0 h = base L i := rfl

theorem state_cases {L} (x : State L) :
    x=spare L ∨ (∃ i k, ∃ hk : k≤L, 0<k ∧ x=down L i k hk) ∨
      ∃ i k, ∃ hk : k≤L, x=up L i k hk := by
  by_cases h : x=spare L
  · exact .inl h
  · have hb := level_bound x h
    by_cases hz : lev x=0
    · exact .inr (.inr ⟨vert x,0,by omega,state_ext (by simpa) (by simp)⟩)
    · by_cases hh : lev x≤L
      · exact .inr (.inl ⟨vert x,lev x,hh,by omega,state_ext (by simp) (by simp)⟩)
      · exact .inr (.inr ⟨vert x,lev x-L,by omega,state_ext (by simp; split <;> omega) (by simp)⟩)

theorem up_eq {L i j k l} {hk : k≤L} {hl : l≤L} :
    up L i k hk = up L j l hl ↔ i=j ∧ k=l := by
  constructor
  · intro h
    have e := congrArg lev h
    have v := congrArg vert h
    simp at e v
    refine ⟨v,?_⟩
    split at e <;> split at e <;> omega
  · rintro ⟨rfl,rfl⟩; rfl

theorem down_eq {L i j k l} {hk : k≤L} {hl : l≤L} :
    down L i k hk = down L j l hl ↔ i=j ∧ k=l := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg vert h, by simpa using congrArg lev h⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem up_down_ne {L i j k l} {hk : k≤L} {hl : l≤L} (h : 0<k ∨ 0<l) :
    up L i k hk ≠ down L j l hl := by
  intro e; have t := congrArg lev e; simp at t; split at t <;> omega

@[simp] theorem spare_src {L M a c} (y : State L) : entry M a c (spare L) y=0 := by simp [entry]
@[simp] theorem spare_dst {L M a c} (x : State L) : entry M a c x (spare L)=0 := by simp [entry]

theorem down_row {L M a c i k} (hk : k≤L) (hp : 0<k) (y : State L) :
    entry M a c (down L i k hk) y =
      if k≤c then unitVec (down L i (k-1) (by omega)) y else 0 := by
  by_cases hy : y=spare L
  · subst y; simp [unitVec,down_ne_spare]
  rw [chain_entry _ _ (by simpa) (by simpa) hy]
  simp only [lev_down,vert_down]
  by_cases hc : k≤c
  · simp only [hc,true_and,if_true,unitVec]
    have eq : (lev y+1=k ∧ i=vert y) ↔ down L i (k-1) (by omega)=y := by
      constructor
      · rintro ⟨a,b⟩; apply state_ext; simp; omega; simpa
      · intro e; rw [←e]; simp; omega
    simp [eq]
  · simp [hc]

theorem up_row {L M a c i k} (hk : k≤L) (y : State L) (hy : y≠spare L) :
    entry M a c (up L i k hk) y =
      if a i<k then 0
      else if k<a i then
        if lev y=0 then M ⟨i,vert y,k⟩
        else if lev y=L+k+1 ∧ i=vert y then 1 else 0
      else if lev y≤c ∧ lev y≤L then M ⟨i,vert y,k+lev y⟩ else 0 := by
  rw [source_entry _ _ (up_ne_spare L i k hk) hy (by simp; split <;> omega)]
  simp only [lev_up,vert_up]
  by_cases h : k=0
  · simp [h]
  · simp [h,show L+k≠0 by omega,show L+k-L=k by omega]

theorem up_up_pos {L M a c i j k l} (hk : k≤L) (hl : l≤L) (hp : 0<l) :
    entry M a c (up L i k hk) (up L j l hl) =
      if k<a i ∧ k+1=l ∧ i=j then 1 else 0 := by
  rw [up_row hk _ (up_ne_spare L j l hl)]
  simp only [lev_up,vert_up,show l≠0 by omega,if_false,show L+l≠0 by omega,
    show ¬ L+l≤L by omega,and_false,show (L+l=L+k+1) = (k+1=l) by apply propext; omega]
  by_cases h : k<a i
  · simp [h,show ¬ a i<k by omega]
  · by_cases b : a i<k <;> simp [h,b]

theorem up_down {L M a c i j k l} (hk : k≤L) (hl : l≤L) :
    entry M a c (up L i k hk) (down L j l hl) =
      if a i<k then 0 else if k<a i then
        if l=0 then M ⟨i,j,k⟩ else 0
      else if l≤c then M ⟨i,j,k+l⟩ else 0 := by
  rw [up_row hk _ (down_ne_spare L j l hl)]
  simp [hl,show ¬ l=L+k+1 by omega]

def setDepth (a : Fin 4 → Nat) (i : Fin 4) (s : Nat) (j : Fin 4) :=
  if j=i then s else a j

/-- A terminal source row can be put one tick earlier by pushing every
exit one tick into the destination countdown. -/
def raised {L} (M : Counts 4) (i : Fin 4) (s : Nat) (y : State L) : Int :=
  if 0<lev y ∧ lev y≤L then M ⟨i,vert y,s+lev y-1⟩ else 0

theorem raised_pos {L M} (hM : Good M) (i s) : Pos (raised (L:=L) M i s) := by
  intro y; unfold raised; split; exact hM _; omega

section Transfer
variable {L : Nat} {M : Counts 4} (hM : Good M) {a : Fin 4 → Nat} {i : Fin 4}
  {s : Nat} (hs : 0<s) (hL : s≤L) (ha : a i=s)
  (hb : bounded M L)

def sourcePivot := up L i s hL
def sourcePrev := up L i (s-1) (by omega)

def transferR : Mat (Size L) (Size L) :=
  replace (sourcePivot hL (i:=i)) (raised M i s) (raised_pos hM _ _)

def transferS : Mat (Size L) (Size L) :=
  rows (fun x y => if x=sourcePivot hL (i:=i) then 0 else entry M a L x y)
    (by intro x y; dsimp; split; omega; simpa using en_nonneg (hybrid M hM a L) x y)

include hs ha hb in
theorem transferS_on_raised :
    transferS hM (a:=a) hL (i:=i) (raised M i s) =
      hybrid M hM a L (unitVec (sourcePivot hL (i:=i))) := by
  funext y
  rw [apply_entries]
  simp only [transferS,en_rows,sourcePivot]
  change ((List.finRange (Size L)).map (fun x =>
    raised M i s x * (if x=up L i s hL then 0 else entry M a L x y))).sum =
      en (hybrid M hM a L) (up L i s hL) y
  rw [en_hybrid]
  by_cases hy : lev y<L
  · have yn : y≠spare L := fun e => by rw [e,lev_spare] at hy; omega
    let x₀ := down L (vert y) (lev y+1) (by omega)
    have term : ∀ x : State L,
        raised M i s x * (if x=up L i s hL then 0 else entry M a L x y) =
          if x=x₀ then M ⟨i,vert y,s+lev y⟩ else 0 := by
      intro x
      by_cases hx : 0<lev x ∧ lev x≤L
      · rw [raised,if_pos hx,if_neg (fun e => by
          have := congrArg lev e; simp [show s≠0 by omega] at this; omega),
          chain_entry _ _ hx.1 hx.2 yn]
        simp only [hx.2,true_and]
        have he : (lev y+1=lev x ∧ vert x=vert y) ↔ x=x₀ := by
          constructor
          · rintro ⟨t,v⟩; exact state_ext (by simpa [x₀] using t.symm) (by simpa [x₀] using v)
          · rintro rfl; simp [x₀]
        simp only [he]; split <;> rename_i eq
        · subst x; simp [x₀]
        · simp
      · rw [raised,if_neg hx,Int.zero_mul,if_neg]
        intro e; subst x; simp [x₀] at hx; omega
    rw [show (fun x => raised M i s x * (if x=up L i s hL then 0 else entry M a L x y)) =
         fun x => if x=x₀ then M ⟨i,vert y,s+lev y⟩ else 0 from funext term,sum_basis]
    rw [up_row hL _ yn]
    simp [ha,show lev y≤L by omega]
  · have term : ∀ x : State L,
      raised M i s x * (if x=up L i s hL then 0 else entry M a L x y)=0 := by
      intro x
      by_cases hx : 0<lev x ∧ lev x≤L
      · by_cases yn : y=spare L
        · subst y; split <;> simp
        · rw [chain_entry _ _ hx.1 hx.2 yn]
          split <;> simp [show ¬lev y+1=lev x by omega]
      · simp [raised,hx]
    rw [show (fun x => raised M i s x * (if x=up L i s hL then 0 else entry M a L x y)) = fun _ => 0 from funext term]
    have zero : ((List.finRange (Size L)).map (fun _ => (0:Int))).sum = 0 := by
      induction List.finRange (Size L) with
      | nil => rfl
      | cons k ks ih => simp [ih]
    rw [zero]
    by_cases yn : y=spare L
    · simp [yn]
    · rw [up_row hL _ yn]
      simp only [ha,Nat.lt_irrefl,if_false]
      split
      · symm; exact hb _ (by change L < s+lev y; omega)
      · rfl

include hs ha hb in
theorem transfer_left : (transferR hM hL (i:=i)).thenM (transferS hM (a:=a) hL (i:=i)) =
    hybrid M hM a L := by
  apply mat_ext
  intro x y
  change transferS hM (a:=a) hL (i:=i) (transferR hM hL (i:=i) (unitVec x)) y = _
  rw [transferR,replace_unit]
  by_cases hx : x=sourcePivot hL (i:=i)
  · subst x
    rw [if_pos rfl,transferS_on_raised hM hs hL ha hb]
    rfl
  · rw [if_neg hx]
    change en (transferS hM (a:=a) hL (i:=i)) x y = _
    simp [transferS,hx]


theorem transfer_product_entry (x y : State L) :
    en ((transferS hM (a:=a) hL (i:=i)).thenM (transferR hM hL (i:=i))) x y =
      if x=sourcePivot hL (i:=i) then 0 else
        (if sourcePivot hL (i:=i)=y then 0 else entry M a L x y) +
          entry M a L x (sourcePivot hL (i:=i))*raised M i s y := by
  change (if sourcePivot hL (i:=i)=y then 0 else en (transferS hM (a:=a) hL (i:=i)) x y) +
    en (transferS hM (a:=a) hL (i:=i)) x (sourcePivot hL (i:=i))*raised M i s y = _
  simp only [transferS,en_rows]
  by_cases h : x=sourcePivot hL (i:=i) <;> simp [h]

include hs ha in
theorem transfer_right :
    (transferS hM (a:=a) hL (i:=i)).thenM (transferR hM hL (i:=i)) =
      hybrid M hM (setDepth a i (s-1)) L := by
  apply mat_ext; intro x y
  rw [en_hybrid,transfer_product_entry]
  rcases state_cases x with rfl | ⟨j,k,hk,hk₀,rfl⟩ | ⟨j,k,hk,rfl⟩
  · simp [sourcePivot,up_ne_spare]
  · have ne := up_down_ne (i:=i) (j:=j) (hk:=hL) (hl:=hk) (Or.inl hs)
    have col : entry M a L (down L j k hk) (sourcePivot hL (i:=i))=0 := by
      rw [down_row hk hk₀]
      simp only [hk,if_true,unitVec,sourcePivot]
      exact if_neg (up_down_ne (hk:=hL) (hl:=show k-1≤L by omega) (i:=i) (j:=j) (.inl hs)).symm
    rw [if_neg (show down L j k hk ≠ sourcePivot hL (i:=i) from ne.symm),col,Int.zero_mul,Int.add_zero,
      down_row hk hk₀,down_row hk hk₀]
    split <;> rename_i eq
    · rw [←eq]; simp [down_row,hk₀,hk,unitVec,sourcePivot,
        (up_down_ne (hk:=hL) (hl:=show k-1≤L by omega) (i:=i) (j:=j) (.inl hs)).symm]
    · rfl
  · simp only [sourcePivot,up_eq]
    rw [up_up_pos hk hL hs]
    rcases state_cases y with rfl | ⟨l,m,hm,hm₀,rfl⟩ | ⟨l,m,hm,rfl⟩
    · simp [raised,hs,up_ne_spare,show ¬ 2*L+1≤L by omega]
    · rw [if_neg (up_down_ne (hk:=hL) (hl:=hm) (i:=i) (j:=l) (.inl hs)),up_down hk hm,up_down hk hm]
      simp only [raised,lev_down,vert_down,hm,hm₀,if_true,true_and]
      by_cases ji : j=i
      · subst j
        simp only [ha,setDepth,if_true,true_and,and_true]
        by_cases k₁ : k=s
        · simp [k₁,show s-1<s by omega]
        · by_cases k₂ : k+1=s
          · have kk : k=s-1 := by omega
            simp [k₁,k₂,kk,show m≠0 by omega,show s-1<s by omega,show s+m-1=s-1+m by omega,show s-1≠s by omega,show ¬ s<s-1 by omega,show s-1+1=s by omega]
          · by_cases k₃ : k<s
            · have := show k<s-1 by omega
              simp [k₁,k₂,k₃,this,hm₀,show ¬ s-1<k by omega,show ¬ s<k by omega]
            · have := show s<k by omega
              simp [k₁,k₂,k₃,this,show s-1<k by omega]
      · simp [ji,setDepth]
    · by_cases m₀ : m=0
      · subst m
        rw [up_zero,← down_zero L l (show 0≤L by omega)]
        rw [if_neg (up_down_ne (hk:=hL) (hl:=show 0≤L by omega) (i:=i) (j:=l) (.inl hs)),
          up_down hk (show 0≤L by omega),up_down hk (show 0≤L by omega)]
        simp only [raised,lev_down,Nat.lt_irrefl,false_and,if_false,Int.mul_zero,Int.add_zero,
          Nat.zero_le,if_true,Nat.add_zero]
        by_cases ji : j=i
        · subst j; simp only [ha,setDepth,if_true,true_and]
          by_cases k₁ : k=s
          · simp [k₁,show s-1<s by omega]
          · by_cases k₂ : k<s
            · simp [k₁,k₂,show ¬ s-1<k by omega,show ¬ s<k by omega]
            · simp [k₁,k₂,show s<k by omega,show s-1<k by omega]
        · simp [ji,setDepth]
      · rw [up_up_pos hk hm (by omega),up_up_pos hk hm (by omega)]
        simp only [raised,lev_up,m₀,if_false,show ¬ L+m≤L by omega,and_false,Int.mul_zero,Int.add_zero,up_eq]
        by_cases ji : j=i
        · subst j; simp only [ha,setDepth,if_true,true_and]
          by_cases k₁ : k=s
          · simp [k₁,show ¬ s<s-1 by omega]
          · by_cases k₂ : k+1=s
            · simp [k₁,k₂,show ¬ k<s-1 by omega,show k<s by omega]
              by_cases il : i=l <;> by_cases ml : m=s <;> simp_all
            · by_cases k₃ : k<s
              · have kk : k<s-1 := by omega
                simp [k₁,k₂,k₃,kk]
                by_cases il : i=l <;> by_cases ml : m=s <;> simp_all
                all_goals omega
              · simp [k₁,k₂,k₃,show ¬ k<s-1 by omega]
        · simp [ji,setDepth]
          by_cases il : i=l <;> by_cases ml : s=m
          all_goals simp_all


/-- A path which fixes the four identified cross-section generators. -/
def BasePath {L : Nat} (A B : Mat (Size L) (Size L)) : Prop :=
  ∃ F : Iso A B, Path A B F.act ∧
    ∀ i : Fin 4, F.act (stage A 0 (unitVec (base L i))) =
      stage B 0 (unitVec (base L i))

namespace BasePath
variable {A B C : Mat (Size L) (Size L)}
theorem refl (A : Mat (Size L) (Size L)) : BasePath A A :=
  ⟨Iso.ident A,.nil A,fun _ => rfl⟩
theorem trans (p : BasePath A B) (q : BasePath B C) : BasePath A C := by
  obtain ⟨F,hF,gF⟩ := p
  obtain ⟨G,hG,gG⟩ := q
  exact ⟨F.thenIso G,hF.append hG,fun i => by change G.act (F.act _) = _; rw [gF,gG]⟩
theorem symm (p : BasePath A B) : BasePath B A := by
  obtain ⟨F,h,g⟩ := p
  exact ⟨F.flip,h.reverse,fun i => by change F.inv _ = _; rw [←g,F.left]⟩
end BasePath

include hs hL ha hb in
theorem slide : BasePath (hybrid (L:=L) M hM a L) (hybrid M hM (setDepth a i (s-1)) L) ∧
    BasePath (tr (hybrid (L:=L) M hM a L)) (tr (hybrid M hM (setDepth a i (s-1)) L)) := by
  let R := transferR hM hL (i:=i)
  let S := transferS hM (a:=a) hL (i:=i)
  let A := hybrid (L:=L) M hM a L
  let B := hybrid (L:=L) M hM (setDepth a i (s-1)) L
  have rs : R.thenM S=A := transfer_left hM hs hL ha hb
  have sr : S.thenM R=B := transfer_right hM hs hL ha
  have eq (j : Fin 4) : R (unitVec (base L j)) = unitVec (base L j) := by
    change replace _ _ _ _ = _
    rw [replace_unit]
    exact if_neg (show base L j ≠ sourcePivot hL (i:=i) from fun e => by
      have := congrArg lev e; simp [sourcePivot,show s≠0 by omega] at this; omega)
  constructor
  · let h := elementary_of_factors R S rs sr
    refine ⟨SE.iso (k:=0) (l:=1) h,.edge h,fun j => ?_⟩
    rw [show (SE.iso (k:=0) (l:=1) h).act (stage A 0 (unitVec (base L j))) =
        stage B 0 (R (unitVec (base L j))) from map_rep _ h.forward 0 0 _,eq]
  · have h := elementary_of_factors (tr R) (tr S)
        (show (tr R).thenM (tr S)=tr B by rw [←tr_mul,sr])
        (show (tr S).thenM (tr R)=tr A by rw [←tr_mul,rs])
    apply BasePath.symm
    refine ⟨SE.iso (k:=0) (l:=1) h,.edge h,fun j => ?_⟩
    rw [show (SE.iso (k:=0) (l:=1) h).act (stage (tr B) 0 (unitVec (base L j))) =
        stage (tr A) 0 (tr R (unitVec (base L j))) from map_rep _ h.forward 0 0 _]
    congr 1; funext k
    change en (tr R) (base L j) k = unitVec (base L j) k
    rw [en_tr]
    change replace _ _ _ (unitVec k) (base L j) = _
    rw [replace_unit]
    by_cases h : k=sourcePivot hL (i:=i)
    · subst k
      simp [raised,unitVec,sourcePivot,show s≠0 by omega,show ¬ base L j=up L i s hL from fun e => by
        have := congrArg lev e; simp [show s≠0 by omega] at this; omega]
    · simp [if_neg h,unitVec,eq_comm]

def mass (a : Fin 4 → Nat) := a 0+a 1+a 2+a 3

theorem finite_four (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
  have := i.isLt; omega

theorem lower_all {L M} (hM : Good M) (hb : bounded M L) (a : Fin 4 → Nat)
    (bounds : ∀ i, a i≤L) :
    BasePath (hybrid (L:=L) M hM a L) (hybrid M hM (fun _=>0) L) ∧
    BasePath (tr (hybrid (L:=L) M hM a L)) (tr (hybrid M hM (fun _=>0) L)) := by
  have aux (n : Nat) : ∀ a : Fin 4 → Nat, mass a≤n → (∀ i, a i≤L) →
      BasePath (hybrid (L:=L) M hM a L) (hybrid M hM (fun _=>0) L) ∧
      BasePath (tr (hybrid (L:=L) M hM a L)) (tr (hybrid M hM (fun _=>0) L)) := by
    induction n with
    | zero =>
      intro a h _
      have eq : a=fun _=>0 := by
        funext i; rcases finite_four i with rfl|rfl|rfl|rfl <;> unfold mass at h <;> omega
      subst a
      exact ⟨BasePath.refl _,BasePath.refl _⟩
    | succ n ih =>
      intro a hn bounds
      by_cases z : mass a=0
      · exact ih a (by omega) bounds
      · have some : ∃ i, 0<a i := by
          unfold mass at z
          by_cases h0 : 0<a 0
          · exact ⟨0,h0⟩
          by_cases h1 : 0<a 1
          · exact ⟨1,h1⟩
          by_cases h2 : 0<a 2
          · exact ⟨2,h2⟩
          exact ⟨3,by omega⟩
        obtain ⟨i,hi⟩ := some
        let b := setDepth a i (a i-1)
        have lower : mass b+1=mass a := by
          unfold mass b setDepth
          rcases finite_four i with rfl|rfl|rfl|rfl <;> simp <;> omega
        have bounds' (j : Fin 4) : b j≤L := by
          unfold b setDepth; split <;> have := bounds j <;> have := bounds i <;> omega
        obtain ⟨p,q⟩ := slide hM hi (bounds i) rfl hb
        obtain ⟨r,t⟩ := ih b (by omega) bounds'
        exact ⟨p.trans r,q.trans t⟩
  exact aux (mass a) a (Nat.le_refl _) bounds


end Transfer

def cutLevel (L : Nat) (c : Nat) : Mat (Size L) (Size L) where
  act x y := if lev (L:=L) y=c then 0 else x y
  add x y j := by dsimp; split <;> simp
  pos x hx j := by dsimp; split; omega; exact hx j

theorem cutLevel_row {L} (c) (x : State L) : cutLevel L c (unitVec x) =
    if lev x=c then fun _=>0 else unitVec x := by
  funext y
  change (if lev y=c then 0 else unitVec x y) = _
  by_cases e : x=y
  · subst y; simp [unitVec]; split <;> simp [unitVec]
  · simp [unitVec,e]; split <;> simp [unitVec,e]

theorem cutLevel_tr {L} (c) : tr (cutLevel L c) = cutLevel L c := by
  apply mat_ext; intro x y
  rw [en_tr]
  change (if lev x=c then 0 else unitVec y x) = (if lev y=c then 0 else unitVec x y)
  by_cases e : x=y
  · subst y; rfl
  · simp [unitVec,e,Ne.symm e]

theorem unused_col {L M} (hb : bounded M L) {c : Nat} (hc : 0<c) (hL : c≤L)
    (x y : State L) (hy : lev y=c) : entry M (fun _=>L) c x y=0 := by
  rcases state_cases x with rfl | ⟨j,k,hk,hk₀,rfl⟩ | ⟨j,k,hk,rfl⟩
  · simp
  · have yn : y≠spare L := fun e => by rw [e,lev_spare] at hy; omega
    rw [chain_entry _ _ (by simpa) (by simpa) yn]
    simp [hy,show ¬ (k≤c ∧ c+1=k ∧ j=vert y) by omega]
  · have yn : y≠spare L := fun e => by rw [e,lev_spare] at hy; omega
    rw [up_row hk _ yn]
    simp only [show ¬L<k by omega,if_false,hy,show c≠0 by omega,show ¬ c=L+k+1 by omega,false_and,
      hL,Nat.le_refl,true_and,and_true,if_true]
    by_cases h : k<L
    · simp [h]
    · have eq : k=L := by omega
      simp [h,eq,hb ⟨j,vert y,L+c⟩ (by change L<L+c; omega)]

theorem trim {L M} (hM : Good M) (hb : bounded M L) (c : Nat) (hc : 0<c) (hL : c≤L) :
    BasePath (hybrid (L:=L) M hM (fun _=>L) c) (hybrid M hM (fun _=>L) (c-1)) ∧
    BasePath (tr (hybrid (L:=L) M hM (fun _=>L) c)) (tr (hybrid M hM (fun _=>L) (c-1))) := by
  let A := hybrid (L:=L) M hM (fun _=>L) c
  let B := hybrid (L:=L) M hM (fun _=>L) (c-1)
  let R := cutLevel L c
  have rs : R.thenM A=B := by
    apply mat_ext; intro x y
    change A (R (unitVec x)) y = _
    rw [show R (unitVec x) = if lev x=c then fun _=>0 else unitVec x from cutLevel_row c x]
    rcases state_cases x with rfl | ⟨j,k,hk,hk₀,rfl⟩ | ⟨j,k,hk,rfl⟩
    · rw [if_neg (show lev (spare L)≠c by simp; omega)]
      change en A (spare L) y = en B (spare L) y
      simp [A,B]
    · simp only [lev_down]
      by_cases e : k=c
      · simp only [e,if_true,Mat.zero,B,en_hybrid]
        rw [down_row hL hc]
        simp [e,show ¬ c≤c-1 by omega]
      · simp only [e,if_false]
        change en A (down L j k hk) y = en B (down L j k hk) y
        simp only [A,B,en_hybrid,down_row hk hk₀]
        have eq : (k≤c) = (k≤c-1) := propext (by omega)
        simp [eq]
    · have e : lev (up L j k hk)≠c := by simp; split <;> omega
      rw [if_neg e]
      change en A (up L j k hk) y = en B (up L j k hk) y
      by_cases yn : y=spare L
      · subst y; simp [A,B]
      · simp only [A,B,en_hybrid,up_row hk _ yn]
        by_cases kL : k<L
        · simp [kL,show ¬ L<k by omega]
        · have eq : k=L := by omega
          simp only [eq,Nat.lt_irrefl,if_false]
          by_cases hy : lev y=0
          · simp [hy]
          · have zero := hb ⟨j,vert y,L+lev y⟩ (by change L<L+lev y; omega)
            simp [zero]
  have sr : A.thenM R=A := by
    apply mat_ext; intro x y
    change (if lev y=c then 0 else en A x y) = en A x y
    by_cases h : lev y=c
    · simp [h,A,unused_col hb hc hL x y h]
    · simp [h]
  have bfix (i : Fin 4) : R (unitVec (base L i))=unitVec (base L i) := by
    rw [show R (unitVec (base L i)) = if lev (base L i)=c then fun _=>0 else unitVec (base L i) from cutLevel_row c _]
    simp [show 0≠c by omega]
  constructor
  · apply BasePath.symm
    let h := elementary_of_factors R A rs sr
    refine ⟨SE.iso (k:=0) (l:=1) h,.edge h,fun i => ?_⟩
    exact (map_rep _ h.forward 0 0 _).trans (congrArg (stage A 0) (bfix i))
  · let h := elementary_of_factors (tr R) (tr A)
        (show (tr R).thenM (tr A)=tr A by rw [←tr_mul,sr])
        (show (tr A).thenM (tr R)=tr B by rw [←tr_mul,rs])
    refine ⟨SE.iso (k:=0) (l:=1) h,.edge h,fun i => ?_⟩
    exact (map_rep _ h.forward 0 0 _).trans (congrArg (stage (tr B) 0) (by rw [show tr R=R from cutLevel_tr c,bfix]))

theorem unused_col_gen {L M a} {c : Nat} (hc : 0<c) (hL : c≤L)
    (zeros : ∀ i j, M ⟨i,j,a i+c⟩=0)
    (x y : State L) (hy : lev y=c) : entry M a c x y=0 := by
  rcases state_cases x with rfl | ⟨j,k,hk,hk₀,rfl⟩ | ⟨j,k,hk,rfl⟩
  · simp
  · have yn : y≠spare L := fun e => by rw [e,lev_spare] at hy; omega
    rw [chain_entry _ _ (by simpa) (by simpa) yn]
    simp [hy,show ¬ (k≤c ∧ c+1=k ∧ j=vert y) by omega]
  · have yn : y≠spare L := fun e => by rw [e,lev_spare] at hy; omega
    rw [up_row hk _ yn]
    simp only [hy,show c≠0 by omega,if_false,show ¬ c=L+k+1 by omega,false_and,
      hL,Nat.le_refl,true_and,and_true,if_true]
    by_cases h : k<a j
    · simp [h]
    · by_cases g : a j<k
      · simp [g]
      · have eq : k=a j := by omega
        simp [h,g,eq,zeros]

theorem trim_gen {L M a} (hM : Good M) (c : Nat) (hc : 0<c) (hL : c≤L)
    (zeros : ∀ i j, M ⟨i,j,a i+c⟩=0) :
    BasePath (hybrid (L:=L) M hM a c) (hybrid M hM a (c-1)) ∧
    BasePath (tr (hybrid (L:=L) M hM a c)) (tr (hybrid M hM a (c-1))) := by
  let A := hybrid (L:=L) M hM a c
  let B := hybrid (L:=L) M hM a (c-1)
  let R := cutLevel L c
  have rs : R.thenM A=B := by
    apply mat_ext; intro x y
    change A (R (unitVec x)) y = _
    rw [show R (unitVec x) = if lev x=c then fun _=>0 else unitVec x from cutLevel_row c x]
    rcases state_cases x with rfl | ⟨j,k,hk,hk₀,rfl⟩ | ⟨j,k,hk,rfl⟩
    · rw [if_neg (show lev (spare L)≠c by simp; omega)]
      change en A (spare L) y = en B (spare L) y
      simp [A,B]
    · simp only [lev_down]
      by_cases e : k=c
      · simp only [e,if_true,Mat.zero,B,en_hybrid]
        rw [down_row hL hc]
        simp [e,show ¬ c≤c-1 by omega]
      · simp only [e,if_false]
        change en A (down L j k hk) y = en B (down L j k hk) y
        simp only [A,B,en_hybrid,down_row hk hk₀]
        have eq : (k≤c) = (k≤c-1) := propext (by omega)
        simp [eq]
    · have e : lev (up L j k hk)≠c := by simp; split <;> omega
      rw [if_neg e]
      change en A (up L j k hk) y = en B (up L j k hk) y
      by_cases yn : y=spare L
      · subst y; simp [A,B]
      · simp only [A,B,en_hybrid,up_row hk _ yn]
        by_cases kL : k<a j
        · simp [kL,show ¬a j<k by omega]
        · by_cases h : a j<k
          · simp [h]
          · have eq : k=a j := by omega
            simp only [h,kL,if_false,eq]
            by_cases hy : lev y=c
            · simp [hy,zeros,hL,show ¬ c≤c-1 by omega]
            · have same : (lev y≤c ∧ lev y≤L) ↔ (lev y≤c-1 ∧ lev y≤L) := by omega
              simp [same]
  have sr : A.thenM R=A := by
    apply mat_ext; intro x y
    change (if lev y=c then 0 else en A x y) = en A x y
    by_cases h : lev y=c
    · simp [h,A,unused_col_gen hc hL zeros x y h]
    · simp [h]
  have bfix (i : Fin 4) : R (unitVec (base L i))=unitVec (base L i) := by
    rw [show R (unitVec (base L i)) = if lev (base L i)=c then fun _=>0 else unitVec (base L i) from cutLevel_row c _]
    simp [show 0≠c by omega]
  constructor
  · apply BasePath.symm
    let h := elementary_of_factors R A rs sr
    refine ⟨SE.iso (k:=0) (l:=1) h,.edge h,fun i => ?_⟩
    exact (map_rep _ h.forward 0 0 _).trans (congrArg (stage A 0) (bfix i))
  · let h := elementary_of_factors (tr R) (tr A)
        (show (tr R).thenM (tr A)=tr A by rw [←tr_mul,sr])
        (show (tr A).thenM (tr R)=tr B by rw [←tr_mul,rs])
    refine ⟨SE.iso (k:=0) (l:=1) h,.edge h,fun i => ?_⟩
    exact (map_rep _ h.forward 0 0 _).trans (congrArg (stage (tr B) 0) (by rw [show tr R=R from cutLevel_tr c,bfix]))

theorem trim_all {L M} (hM : Good M) (hb : bounded M L) (c : Nat) (hL : c≤L) :
    BasePath (hybrid (L:=L) M hM (fun _=>L) c) (hybrid M hM (fun _=>L) 0) ∧
    BasePath (tr (hybrid (L:=L) M hM (fun _=>L) c)) (tr (hybrid M hM (fun _=>L) 0)) := by
  induction c with
  | zero => exact ⟨BasePath.refl _,BasePath.refl _⟩
  | succ c ih =>
    obtain ⟨p,q⟩ := trim hM hb (c+1) (by omega) hL
    obtain ⟨r,t⟩ := ih (by omega)
    exact ⟨p.trans r,q.trans t⟩


def exchange {L} (x : State L) : State L :=
  if h : x=spare L ∨ lev x=0 then x else
    if b : lev x≤L then atLevel L (vert x) (L+lev x) (by omega)
    else atLevel L (vert x) (lev x-L) (by have := level_bound x (fun e => h (.inl e)); omega)

@[simp] theorem exchange_spare (L) : exchange (spare L)=spare L := by simp [exchange]
@[simp] theorem exchange_base (L i) : exchange (base L i)=base L i := by simp [exchange]
theorem exchange_down {L i k} (hk : k≤L) (hp : 0<k) :
    exchange (down L i k hk)=up L i k hk := by
  simp [exchange,down_ne_spare,show k≠0 by omega,hk,up]
theorem exchange_up {L i k} (hk : k≤L) (hp : 0<k) :
    exchange (up L i k hk)=down L i k hk := by
  simp [exchange,up_ne_spare,show k≠0 by omega,show L+k≠0 by omega,show ¬ L+k≤L by omega,down]

theorem exchange_invol {L} (x : State L) : exchange (exchange x)=x := by
  rcases state_cases x with rfl | ⟨i,k,hk,hp,rfl⟩ | ⟨i,k,hk,rfl⟩
  · simp
  · rw [exchange_down hk hp,exchange_up hk hp]
  · by_cases hp : k=0
    · subst k; simp [up_zero]
    · rw [exchange_up hk (by omega),exchange_down hk (by omega)]

def exchangeMat (L : Nat) : Mat (Size L) (Size L) where
  act x y := x (exchange y)
  add _ _ _ := rfl
  pos _ h y := h (exchange y)

theorem exchange_unit {L} (x : State L) :
    exchangeMat L (unitVec x) = unitVec (exchange x) := by
  funext y
  change unitVec x (exchange y) = unitVec (exchange x) y
  have eq : x=exchange y ↔ exchange x=y := by
    constructor <;> intro e
    · rw [e,exchange_invol]
    · rw [←e,exchange_invol]
  simp [unitVec,eq]

def countdown {L} (M : Counts 4) (hM : Good M) : Mat (Size L) (Size L) :=
  hybrid M hM (fun _=>0) L

/-- Transposition of the table reverses arrows but does not change any
length.  Switching all up and down slots also fixes the four base indices. -/
def opp (M : Counts 4) : Counts 4 := fun e => M ⟨e.dst,e.src,e.extra⟩
theorem opp_good {M} (h : Good M) : Good (opp M) := fun _ => h _
theorem opp_bound {M L} (h : bounded M L) : bounded (opp M) L := fun e he => h _ he

theorem swap_entries {L M} (x y : State L) :
    entry (opp M) (fun _=>L) 0 (exchange y) (exchange x) =
      entry M (fun _=>0) L x y := by
  rcases state_cases x with rfl | ⟨i,k,hk,hp,rfl⟩ | ⟨i,k,hk,rfl⟩
  · simp
  · rw [exchange_down hk hp]
    rcases state_cases y with rfl | ⟨j,l,hl,hl₀,rfl⟩ | ⟨j,l,hl,rfl⟩
    · simp
    · rw [exchange_down hl hl₀,up_up_pos hl hk hp,down_row hk hp]
      simp only [hk,if_true,unitVec,down_eq]
      have eq : (l<L ∧ l+1=k ∧ j=i) ↔ i=j ∧ k-1=l := by
        constructor
        · rintro ⟨_,e,rfl⟩; exact ⟨rfl,by omega⟩
        · rintro ⟨rfl,e⟩; exact ⟨by omega,by omega,rfl⟩
      simp [eq]
    · by_cases l₀ : l=0
      · subst l; rw [up_zero,exchange_base,←up_zero L j (show 0≤L by omega),up_up_pos (show 0≤L by omega) hk hp,down_row hk hp]
        change _ = if k≤L then unitVec (down L i (k-1) (by omega)) (down L j 0 (by omega)) else 0
        simp only [hk,if_true,unitVec,down_eq]
        have eq : (0<L ∧ 0+1=k ∧ j=i) ↔ i=j ∧ k-1=0 := by
          constructor
          · rintro ⟨_,e,rfl⟩; exact ⟨rfl,by omega⟩
          · rintro ⟨rfl,e⟩; exact ⟨by omega,by omega,rfl⟩
        simp [eq]
      · rw [exchange_up hl (by omega),down_row hl (by omega),down_row hk hp]
        simp [l₀,hk,unitVec,(up_down_ne (i:=j) (j:=i) (hk:=hl) (hl:=show k-1≤L by omega) (.inl (by omega))).symm]
  · by_cases k₀ : k=0
    · subst k; rw [up_zero,exchange_base]
      rcases state_cases y with rfl | ⟨j,l,hl,hl₀,rfl⟩ | ⟨j,l,hl,rfl⟩
      · simp
      · rw [exchange_down hl hl₀,←down_zero L i (show 0≤L by omega),
          up_down hl (show 0≤L by omega)]
        change _ = entry M (fun _=>0) L (up L i 0 (by omega)) (down L j l hl)
        rw [up_down (show 0≤L by omega) hl]
        simp [opp,hl]
        intro h; omega
      · by_cases l₀ : l=0
        · subst l; rw [up_zero,exchange_base]
          rw [←up_zero L j (show 0≤L by omega),←down_zero L i (show 0≤L by omega),
            up_down (show 0≤L by omega) (show 0≤L by omega)]
          change _ = entry M (fun _=>0) L (up L i 0 (by omega)) (down L j 0 (by omega))
          rw [up_down (show 0≤L by omega) (show 0≤L by omega)]
          simp [opp]
        · rw [exchange_up hl (by omega),down_row hl (by omega),←up_zero L i (show 0≤L by omega),
            up_up_pos (show 0≤L by omega) hl (by omega)]
          simp [l₀]
    · rw [exchange_up hk (by omega)]
      rcases state_cases y with rfl | ⟨j,l,hl,hl₀,rfl⟩ | ⟨j,l,hl,rfl⟩
      · simp
      · rw [exchange_down hl hl₀,up_down hl hk,up_down hk hl]
        simp [k₀,hl₀]
      · by_cases l₀ : l=0
        · subst l; rw [up_zero,exchange_base,←up_zero L j (show 0≤L by omega),up_down (show 0≤L by omega) hk,
             ]
          change _ = entry M (fun _=>0) L (up L i k hk) (down L j 0 (by omega))
          rw [up_down hk (show 0≤L by omega)]
          simp [k₀]
        · rw [exchange_up hl (by omega),down_row hl (by omega),up_up_pos hk hl (by omega)]
          simp [l₀,k₀]

theorem swap_path {L M} (hM : Good M) :
    BasePath (tr (hybrid (L:=L) (opp M) (opp_good hM) (fun _=>L) 0)) (countdown M hM) := by
  let A := tr (hybrid (L:=L) (opp M) (opp_good hM) (fun _=>L) 0)
  let B := countdown (L:=L) M hM
  let R := exchangeMat L
  let S := R.thenM A
  have rs : R.thenM S=A := by
    apply Mat.ext; funext x
    change A (R (R x)) = A x
    congr 1; funext y
    exact congrArg x (exchange_invol y)
  have sr : S.thenM R=B := by
    apply mat_ext; intro x y
    change A (R (unitVec x)) (exchange y) = en B x y
    rw [show R (unitVec x)=unitVec (exchange x) from exchange_unit x]
    change en A (exchange x) (exchange y) = en B x y
    simp only [A,B,countdown,en_tr,en_hybrid]
    exact swap_entries x y
  let h := elementary_of_factors R S rs sr
  refine ⟨SE.iso (k:=0) (l:=1) h,.edge h,fun i => ?_⟩
  exact (map_rep _ h.forward 0 0 _).trans (congrArg (stage B 0) (by rw [show R (unitVec (base L i))=unitVec (exchange (base L i)) from exchange_unit _,exchange_base]))

theorem orientation {L M} (hM : Good M) (hb : bounded M L) :
    BasePath (tr (countdown (L:=L) (opp M) (opp_good hM))) (countdown M hM) := by
  have p := (lower_all (opp_good hM) (opp_bound hb) (fun _=>L) (fun _ => Nat.le_refl L)).2.symm
  have q := (trim_all (opp_good hM) (opp_bound hb) L (Nat.le_refl L)).2
  exact p.trans (q.trans (swap_path hM))

end SFTDimension.TrackedDelay
