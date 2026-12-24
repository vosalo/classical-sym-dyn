import SFTDimension.TrackedDelay

/-! A legal weighted successor/predecessor recut lifts to an actual
positive elementary SSE path, with exact tracking on the stationary
dimension generators. -/
namespace SFTDimension.TrackedWeighted
open Dim Rectangle TrackedRecut TrackedDelay
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def after (M : Counts 4) (e : Edge 4) : Counts 4 := fun j => M j + change M e j

theorem after_good {M e} (hM : Good M) (has : 0<M e) : Good (after M e) := by
  intro j
  have hp : 0≤produce M e j := by unfold produce; split; exact hM _; omega
  have h := hM j
  unfold after change
  split
  · rename_i eq; subst j; omega
  · omega

def depth (e : Edge 4) (i : Fin 4) : Nat := if i=e.src then e.extra+1 else 0

def p {L : Nat} (e : Edge 4) (dL : e.extra+1≤L) := up L e.src e.extra (by omega)
def z {L : Nat} (e : Edge 4) (dL : e.extra+1≤L) := up L e.src (e.extra+1) dL
def j {L : Nat} (e : Edge 4) := base L e.dst

section Move
variable {L : Nat} {M : Counts 4} (hM : Good M) (e : Edge 4)
  (dL : e.extra+1≤L) (ne : e.src≠e.dst) (has : 0<M e)

def moveGraph : Mat (Size L) (Size L) := hybrid M hM (depth e) L

include dL in
theorem pivot_in (x : State L) : en (moveGraph (L:=L) hM e) x (z e dL) =
    if x=p e dL then 1 else 0 := by
  simp only [moveGraph,en_hybrid,z,p]
  rcases state_cases x with rfl | ⟨i,k,hk,hp,rfl⟩ | ⟨i,k,hk,rfl⟩
  · simp [Ne.symm (up_ne_spare L e.src e.extra (by omega))]
  · rw [down_row hk hp]
    simp [hk,unitVec,up_down_ne (i:=e.src) (j:=i) (hk:=dL) (hl:=show k-1≤L by omega) (.inl (by omega)),
      (up_down_ne (i:=e.src) (j:=i) (hk:=show e.extra≤L by omega) (hl:=hk) (.inr hp)).symm,
      (up_down_ne (i:=e.src) (j:=i) (hk:=dL) (hl:=show k-1≤L by omega) (.inl (by omega))).symm]
  · rw [up_up_pos hk dL (by omega)]
    simp only [up_eq]
    by_cases h : i=e.src
    · subst i; simp [depth]
      by_cases q : k=e.extra <;> simp [q,show (k+1=e.extra+1) = (k=e.extra) by apply propext; omega]
    · simp [h]

include ne has in
def setup : Setup (moveGraph (L:=L) hM e) (p e dL) (j (L:=L) e) (z e dL) (spare L) where
  pj := by
    intro eq
    have := congrArg vert eq
    simp [p,j] at this
    exact ne this
  pz := by
    simp [p,z,up_eq]
  pw := up_ne_spare L e.src e.extra (by omega)
  jz := (up_down_ne (i:=e.src) (j:=e.dst) (hk:=dL) (hl:=show 0≤L by omega) (.inl (by omega))).symm
  jw := base_ne_spare L e.dst
  zw := up_ne_spare L e.src (e.extra+1) dL
  has := by
    rw [moveGraph,en_hybrid]
    change 1≤entry M (depth e) L (up L e.src e.extra (by omega)) (down L e.dst 0 (by omega))
    rw [up_down (show e.extra≤L by omega) (show 0≤L by omega)]
    simp [depth,show ¬e.extra+1<e.extra by omega]
    exact has
  inZ := pivot_in hM e dL
  inW _ := by simp [moveGraph]
  outW _ := by simp [moveGraph]

include ne has in
theorem recut_eq :
    recut (setup hM e dL ne has)=hybrid (L:=L) (after M e) (after_good hM has) (depth e) L := by
  have Eeq (a b : Fin 4) (k : Nat) : (e = ⟨a,b,k⟩) ↔ e.src=a ∧ e.dst=b ∧ e.extra=k := by cases e; simp [Edge.mk.injEq]
  apply mat_ext; intro x y
  rw [recut_row,en_hybrid]
  simp only [p,z,j,moveGraph,en_hybrid]
  rcases state_cases x with rfl | ⟨i,k,hk,hp,rfl⟩ | ⟨i,k,hk,rfl⟩
  · simp
  · have zp := up_down_ne (i:=e.src) (j:=i) (hk:=dL) (hl:=hk) (.inr hp)
    have pp := up_down_ne (i:=e.src) (j:=i) (hk:=show e.extra≤L by omega) (hl:=hk) (.inr hp)
    simp only [zp.symm,pp.symm,false_and,if_false,Int.sub_zero,Int.add_zero,down_ne_spare,false_or]
    rw [down_row hk hp,down_row hk hp]
    by_cases h : y=spare L <;> simp [h,unitVec,down_ne_spare]
  · simp only [up_ne_spare,false_or,up_eq]
    by_cases ys : y=spare L
    · simp [ys]
    · rw [if_neg ys,up_row hk _ ys]
      have eq := up_row (M:=after M e) (a:=depth e) (c:=L) (i:=i) hk y ys
      rw [eq]
      have jr : entry M (depth e) L (base L e.dst) y =
        if lev y≤L then M ⟨e.dst,vert y,lev y⟩ else 0 := by
        change entry M (depth e) L (up L e.dst 0 (by omega)) y = _
        rw [up_row (show 0≤L by omega) _ ys]
        simp [depth,ne.symm]
      rw [jr]
      have yj : (y=base L e.dst) ↔ lev y=0 ∧ vert y=e.dst := by
        constructor
        · intro h; rw [h]; simp
        · rintro ⟨a,b⟩; exact state_ext (by simpa) (by simpa)
      simp only [yj]
      by_cases ie : i=e.src
      · subst i
        simp only [depth,if_true,true_and]
        by_cases klt : k<e.extra+1
        · have nz : k≠e.extra+1 := by omega
          simp only [show ¬ e.extra+1<k by omega,klt,nz,if_false,if_true,Int.add_zero]
          by_cases y₀ : lev y=0
          · simp only [y₀,true_and,if_true]
            unfold after change produce
            simp only [Eeq,Edge.mk.injEq,true_and,show ¬e.extra<k by omega,if_false,Int.zero_sub]
            by_cases a : k=e.extra <;> by_cases b : vert y=e.dst <;> simp [a,b,eq_comm (a:=e.extra),eq_comm (a:=e.dst)] <;> omega
          · simp [y₀]
        · by_cases ke : k=e.extra+1
          · simp only [ke,Nat.lt_irrefl,if_false,if_true,show e.extra+1≠e.extra by omega,false_and,Int.sub_zero]
            by_cases yl : lev y≤L
            · simp only [yl,and_self,if_true,after,change,produce,true_and,show e.extra<e.extra+1+lev y by omega,
                Eeq,Edge.mk.injEq,show e.extra≠e.extra+1+lev y by omega,and_false,if_false,Int.sub_zero]
              rw [show e.extra+1+lev y-e.extra-1=lev y by omega]
            · simp [yl]
          · simp [show e.extra+1<k by omega,ke,show k≠e.extra by omega]
      · simp only [ie,if_false,false_and,Int.sub_zero,Int.add_zero,Nat.lt_irrefl,depth]
        split
        · rfl
        · split
          · omega
          · split
            · simp [after,change,produce,ie,Ne.symm ie,Edge.mk.injEq,Eeq]
            · rfl

end Move
end SFTDimension.TrackedWeighted

namespace SFTDimension.TrackedWeighted
open Dim Rectangle TrackedRecut TrackedDelay
set_option linter.unusedSimpArgs false

theorem morph_late {d e} {A : Mat d d} {B : Mat e e} {F : Dim A → Dim B}
    (h : Morphism F) (n) (x : Dim A) : F (late n x)=late n (F x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [late,Function.comp_apply,h.delay_eq,ih]

theorem morph_stage {d e} {A : Mat d d} {B : Mat e e} {F : Dim A → Dim B}
    (h : Morphism F) (n) (x : Vec d) :
    F (stage A n x)=late n (F (stage A 0 x)) := by
  rw [←show late n (stage A 0 x)=stage A n x by simpa using late_stage (A:=A) n 0 x, morph_late h]

theorem up_col {L M a c i k} (hM : Good M) (hk : k≤L) (hp : 0<k)
    (act : k≤a i) :
    tr (hybrid M hM a c) (unitVec (up L i k hk)) =
      unitVec (up L i (k-1) (by omega)) := by
  funext y
  change en (tr (hybrid M hM a c)) (up L i k hk) y = _
  rw [en_tr,en_hybrid]
  rcases state_cases y with rfl | ⟨j,l,hl,hl₀,rfl⟩ | ⟨j,l,hl,rfl⟩
  · simp [unitVec,up_ne_spare]
  · rw [down_row hl hl₀]
    simp [unitVec,(up_down_ne (i:=i) (j:=j) (hk:=hk) (hl:=show l-1≤L by omega) (.inl hp)).symm,
      (up_down_ne (i:=i) (j:=j) (hk:=show k-1≤L by omega) (hl:=hl) (.inr hl₀))]
  · rw [up_up_pos hl hk hp]
    simp only [unitVec,up_eq]
    have eq : (l<a j ∧ l+1=k ∧ j=i) ↔ i=j ∧ k-1=l := by
      constructor
      · rintro ⟨_,e,rfl⟩; exact ⟨rfl,by omega⟩
      · rintro ⟨rfl,e⟩; exact ⟨by omega,by omega,rfl⟩
    simp [eq]

theorem up_class {L M a c i k} (hM : Good M) (hk : k≤L) (act : k≤a i) :
    stage (tr (hybrid M hM a c)) 0 (unitVec (up L i k hk)) =
      stage (tr (hybrid M hM a c)) k (unitVec (base L i)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let A := tr (hybrid (L:=L) M hM a c)
    have h := stage_move (A:=A) 0 1 (unitVec (up L i (k+1) hk))
    change stage A 1 (A (unitVec (up L i (k+1) hk))) = _ at h
    rw [show A (unitVec (up L i (k+1) hk)) = unitVec (up L i k (by omega)) from up_col hM hk (by omega) act] at h
    have e := congrArg (delay (A:=A)) (ih (by omega) (by omega))
    rw [delay_stage,delay_stage] at e
    exact h.symm.trans e

theorem depth_bound {L} (e : Edge 4) (h : e.extra+1≤L) :
    ∀ i, depth e i≤L := by intro i; unfold depth; split <;> omega

theorem row_step {L M} (hM : Good M) (hb : bounded M L) (e : Edge 4)
    (dL : e.extra+1≤L) (ne : e.src≠e.dst) (has : 0<M e)
    (hb' : bounded (after M e) L) :
    BasePath (countdown (L:=L) M hM) (countdown (after M e) (after_good hM has)) := by
  let h := setup hM e dL ne has
  obtain ⟨F,pf,hf⟩ := row_recut h
  have p : BasePath (moveGraph (L:=L) hM e) (recut h) := by
    refine ⟨F,pf,fun i => hf (base L i) ?_ (base_ne_spare L i)⟩
    exact (up_down_ne (i:=e.src) (j:=i) (hk:=dL) (hl:=show 0≤L by omega) (.inl (by omega))).symm
  rw [recut_eq hM e dL ne has] at p
  exact ((lower_all hM hb _ (depth_bound e dL)).1.symm.trans p).trans
    (lower_all (after_good hM has) hb' _ (depth_bound e dL)).1

/-- The transpose-side step acts on the base generator at e.dst by adding
one copy of the e.src generator at delay e.extra+1. -/
theorem col_step {L M} (hM : Good M) (hb : bounded M L) (e : Edge 4)
    (dL : e.extra+1≤L) (ne : e.src≠e.dst) (has : 0<M e)
    (hb' : bounded (after M e) L) :
    ∃ F : Iso (countdown (L:=L) (opp M) (opp_good hM))
        (countdown (opp (after M e)) (opp_good (after_good hM has))),
      Path _ _ F.act ∧ ∀ i : Fin 4,
      F.act (stage _ 0 (unitVec (base L i))) =
        stage _ 0 (unitVec (base L i)) +
          (if i=e.dst then stage _ (e.extra+1) (unitVec (base L e.src)) else 0) := by
  let h := setup hM e dL ne has
  obtain ⟨F,pf,hf⟩ := col_recut h
  have mid :
      ∃ G : Iso (tr (moveGraph (L:=L) hM e))
          (tr (moveGraph (L:=L) (after_good hM has) e)),
        Path _ _ G.act ∧ ∀ i : Fin 4,
          G.act (stage _ 0 (unitVec (base L i))) =
            stage _ 0 (unitVec (base L i)) +
              (if i=e.dst then stage _ (e.extra+1) (unitVec (base L e.src)) else 0) := by
    have eq : recut h=moveGraph (L:=L) (after_good hM has) e := recut_eq hM e dL ne has
    revert F pf hf
    rw [eq]
    intro F pf hf
    refine ⟨F,pf,fun i => ?_⟩
    have hi : base L i ≠ z e dL :=
      (up_down_ne (i:=e.src) (j:=i) (hk:=dL) (hl:=show 0≤L by omega) (.inl (by omega))).symm
    rw [hf (base L i) hi (base_ne_spare L i),stage_add]
    have eq : base L i=j (L:=L) e ↔ i=e.dst := by
      constructor
      · intro h; simpa [j] using congrArg vert h
      · intro h; simp [h,j]
    by_cases ie : i=e.dst
    · simp [ie,eq,j]
      change _ + stage (tr (hybrid (after M e) (after_good hM has) (depth e) L)) 0 (unitVec (up L e.src (e.extra+1) dL)) = _
      rw [up_class (after_good hM has) dL (by simp [depth])]
      rfl
    · simp [ie,eq]
  obtain ⟨G,pg,gg⟩ := mid
  have startPath :=  (orientation (opp_good hM) (opp_bound hb) (L:=L)).symm
  have dest := orientation (opp_good (after_good hM has)) (opp_bound hb') (L:=L)
  -- Double transposition of the table is literally the same table.
  have oo (X : Counts 4) : opp (opp X)=X := by funext j; cases j; rfl
  change BasePath (countdown (L:=L) (opp M) (opp_good hM)) (tr (countdown M hM)) at startPath
  change BasePath (tr (countdown (L:=L) (after M e) (after_good hM has))) (countdown (opp (after M e)) (opp_good (after_good hM has))) at dest
  have a := startPath.trans (lower_all hM hb _ (depth_bound e dL)).2.symm
  have b := (lower_all (after_good hM has) hb' _ (depth_bound e dL)).2.trans dest
  obtain ⟨U,pu,gu⟩ := a
  obtain ⟨V,pv,gv⟩ := b
  refine ⟨(U.thenIso G).thenIso V,(pu.append pg).append pv,fun i => ?_⟩
  change V.act (G.act (U.act _)) = _
  unfold moveGraph at gg
  rw [gu,gg,V.forward.add,gv]
  by_cases ie : i=e.dst
  · simp only [ie,if_true]
    rw [morph_stage V.forward,gv,late_stage]
    simp
  · simp [ie,V.forward.zero]

end SFTDimension.TrackedWeighted
