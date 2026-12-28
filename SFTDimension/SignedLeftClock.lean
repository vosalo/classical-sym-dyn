import SFTDimension.SignedCountdownCut

/-! Complete left weighted root on the original common reflected
countdown clock, with no dangling clipped slots at its endpoints.
The base action and all inverse-time offsets are checked explicitly. -/
namespace SFTDimension.Signed.Countdown.LeftClock
open Countdown LeftRoot CutStrip RelationStrip
open Bipartite
variable {d H a : Nat}

def retained (pos : 0<H) (j : Fin d) (C : Nat) (x : Vec (d*H)) : Prop :=
  ∀ u, chain pos u=j→C≤level pos u→x u=0

theorem cut_eq (pos : 0<H) (M : Table d) {j : Fin d} {C : Nat} {x : Vec (d*H)}
    (keep : retained pos j C x) : cut pos M j C x=clock pos M x := by
  funext v
  have c := congrArg (fun (Z : ZMat (d*H) (d*H))=>Z x v) (cut pos M j C).expand.symm
  have b := congrArg (fun (Z : ZMat (d*H) (d*H))=>Z x v) (clock pos M).expand.symm
  change cut pos M j C x v=ZMat.ofRows (cut pos M j C).entry x v at c
  change clock pos M x v=ZMat.ofRows (clock pos M).entry x v at b
  rw [c,b]
  change ((List.finRange _).map (fun u=>x u*(cut pos M j C).entry u v)).sum=
    ((List.finRange _).map (fun u=>x u*(clock pos M).entry u v)).sum
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  rw [cut_entry]
  by_cases q:chain pos u=j ∧ C≤level pos u
  · rw [if_pos q,keep u q.1 q.2]; simp
  · rw [if_neg q]

theorem cut_output (pos : 0<H) {M : Table d} {j : Fin d} {C : Nat} (b : bound M j C)
    (x : Vec (d*H)) : retained pos j C (cut pos M j C x) := by
  intro u hc hl
  have z (v : Index d H) : (cut pos M j C).entry v u=0 := by
    rw [cut_entry,clock_entry,hc]
    by_cases q:chain pos v=j ∧ C≤level pos v
    · rw [if_pos q]
    · rw [if_neg q]
      by_cases e:level pos v=0
      · rw [if_pos e,b _ _ hl]
      · rw [if_neg e,if_neg (by intro h; exact q ⟨h.1,by omega⟩)]
  have eq := congrArg (fun (Z : ZMat (d*H) (d*H))=>Z x u) (cut pos M j C).expand.symm
  change cut pos M j C x u=ZMat.ofRows (cut pos M j C).entry x u at eq
  rw [eq]
  change ((List.finRange _).map (fun v=>x v*(cut pos M j C).entry v u)).sum=0
  simp only [z,Int.mul_zero]
  induction List.finRange (d*H) with
  | nil=>rfl
  | cons k ks ih=>simp [ih]

theorem cut_iter (pos : 0<H) {M : Table d} {j : Fin d} {C : Nat} (b : bound M j C)
    (x : Vec (d*H)) (keep : retained pos j C x) (k : Nat) :
    (cut pos M j C).iter k x=(clock pos M).iter k x ∧
    retained pos j C ((clock pos M).iter k x) := by
  induction k with
  | zero=>exact ⟨rfl,keep⟩
  | succ k ih=>
    change cut pos M j C ((cut pos M j C).iter k x)=clock pos M ((clock pos M).iter k x) ∧
      retained pos j C (clock pos M ((clock pos M).iter k x))
    rw [ih.1]
    have eq := cut_eq pos M ih.2
    exact ⟨eq,eq ▸ cut_output pos b _⟩

theorem shear_retained (pos : 0<H) (a : Nat) {i j : Fin d} (ne : i≠j) {C : Nat}
    (x : Vec (d*H)) (keep : retained pos j C x) :
    retained pos j C (shear (move pos a i j) x) := by
  intro u hc hl
  change x u+move pos a i j x u=0
  rw [keep u hc hl,move_at,dif_neg (by simp [hc,Ne.symm ne])]
  rfl

theorem updated_bound {M : Table d} {i j : Fin d} {a C : Nat}
    (ne : i≠j) (b : bound M j C) : bound (update M i j a) j C := by
  intro v h ge; simp [update,Ne.symm ne,b _ _ ge]

/-- Every retained vector has the exact expected normalized shear
action after the inverse delay a. In particular every base generator
is retained, and e_j is replaced by e_j+e_(i,a), all other base
generators are unchanged. -/
theorem left_root_full (pos : 0<H) (ha : 0<a) (fit : a<H) {M : Table d}
    {i j : Fin d} (ne : i≠j) (b : bound M j (H-a)) :
    ∃ (P : ZMat (d*H) (d*H))
      (w : Walk (clock pos M) (clock pos (update M i j a)) P a),
      (∀ x,retained pos j (H-a) x→P x=(clock pos (update M i j a)).iter a (shear (move pos a i j) x)) ∧
      ∀ n : Nat,0<n → n<a→w.value n=0 := by
  let C:=H-a
  let M' := update M i j a
  let U:=shear (move pos a i j)
  obtain ⟨R,S,w,v,hr,hs,cs⟩ := strip pos b H (Nat.le_refl _) (by omega)
  obtain ⟨R',S',w',v',hr',hs',cs'⟩ := strip pos (updated_bound ne b) H (Nat.le_refl _) (by omega)
  obtain ⟨mid,hm⟩ := left_root_cut pos ha fit ne M
  have delay : H-(H-a)=a := by omega
  let p:=castLag delay (castEnds (cut_full pos M j) rfl w)
  let q:=castEnds rfl (cut_full pos M' j) v'
  let whole : Walk (clock pos M) (clock pos M') ((R.mul U).mul S') ((a+0)+0) := (p.comp mid).comp q
  refine ⟨_,whole,?_,?_⟩
  · intro x keep
    change S' (U (R x))=(clock pos M').iter a (U x)
    rw [hr,cut_full,delay,←(cut_iter pos b x keep a).1,walk_iter mid]
    have h := cut_iter pos (updated_bound (a:=a) ne b) (U x) (shear_retained pos a ne x keep) a
    rw [h.1]
    funext u; rw [hs']
    split
    · rename_i e; exact (h.2 _ e.1 e.2.1).symm
    · rfl
  · intro n hn le
    have ep : p.value n=w.value n := by unfold p castLag; rw [TailStrip.value_cast,cast_value]
    have eq : q.value n=v'.value n := cast_value rfl (cut_full pos M' j) v' n
    change ((p.value n+mid.value n)%n+q.value n)%n=0
    rw [ep,eq,(cs n hn).1,(cs' n hn).2,hm n hn le]; simp

theorem base_retained (pos : 0<H) (j k : Fin d) (C : Nat) (hc : 0<C) :
    retained pos j C (unitVec (base pos k)) := by
  intro u _ hl
  rw [unitVec,if_neg]
  intro e; subst u; have := level_base pos k; omega

theorem left_base_unit (pos : 0<H) (a : Nat) (fit : a<H) (i j k : Fin d) :
    shear (move pos a i j) (unitVec (base pos k))=
      fun u=>unitVec (base pos k) u+if k=j then unitVec (coord i (⟨a,fit⟩ : Fin H)) u else 0 := by
  funext u
  change unitVec (base pos k) u+move pos a i j (unitVec (base pos k)) u=_
  rw [move_basis]
  simp only [chain_base,level_base,Nat.add_zero,fit,and_true]
  by_cases e:k=j <;> simp [e]

#print axioms left_root_full
#print axioms left_base_unit
end SFTDimension.Signed.Countdown.LeftClock
