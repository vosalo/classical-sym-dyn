import SFTDimension.FourState
import SFTDimension.TrackedRect

/-! Dimension action of the explicit four-state weighted recodings.
All paths here consist of positive elementary RS moves at time one. -/
namespace SFTDimension.FourState
open Dim Rectangle TrackedRecut TrackedDelay TrackedWeighted TrackedRect
open Lean.Grind AddCommMonoid AddCommGroup
set_option linter.unusedSimpArgs false

theorem cd_eq {L M T} (hM : Good M) (hT : Good T) (h : M=T) :
    countdown (L:=L) M hM = countdown T hT := by cases h; rfl

theorem seed_pair (m : Nat) : Pair (prepared m) ⟨0,2,m⟩ ⟨1,2,m⟩ := by
  constructor <;> try (first | decide | (simp only [Edge.src,Edge.dst]; decide))
  all_goals
    have h := entries_large 2 2
    have h0 := entries_large 0 2
    have h1 := entries_large 1 2
    by_cases hm : m=0 <;> simp [prepared,hm] <;> omega

theorem seed_count (m : Nat) :
    twice (prepared m) ⟨0,2,m⟩ ⟨1,2,m⟩ = prepared (m+1) := by
  funext j
  rw [twice_eq (by decide : (0:Fin 4)≠2)]
  have h := seed_algebra m j
  simp only [seeds,Rectangle.sum,Int.add_zero,Int.sub_zero] at h
  omega

theorem prep_path (L m : Nat) (hL : 3*m+2≤L) :
    BasePath (countdown (L:=L) (pad A 4) (padGood A))
      (countdown (prepared m) (prepared_good m)) := by
  induction m with
  | zero =>
    rw [cd_eq (L:=L) (prepared_good 0) (padGood A) prepared_zero]
    exact .refl _
  | succ m ih =>
    have p := row_pair (L:=L) (n:=m) (prepared_good m) (at_bound m)
      (seed_pair m) (Nat.le_refl _) (Nat.le_refl _) (by omega)
    rw [cd_eq _ (prepared_good (m+1)) (seed_count m)] at p
    exact (ih (by omega)).trans p

theorem supply (q : Nat) (hq : 0<q) (i j : Fin 4) (hi : i.val<2) :
    998 < prepared (q+2) ⟨i,j,q⟩ := by
  have h := entries_large 2 j
  simp [prepared,hi,show q≠0 by omega,show q≤q+2 by omega,show q<q+2 by omega]
  split <;> omega

theorem supply_changed (q : Nat) (hq : 0<q) (i j : Fin 4) (hi : i.val<2) :
    0 < changed q ⟨i,j,q⟩ := by
  have h := supply q hq i j hi
  have hN := (by decide : ∀ i j : Fin 4, N i j ≤ 1) i j
  simp [changed,show q≠q+1 by omega]
  omega

theorem plus_pair (q : Nat) (hq : 0<q) :
    Pair (prepared (q+2)) ⟨0,2,q⟩ ⟨1,3,q⟩ := by
  constructor <;> try (first | decide | (simp only [Edge.src,Edge.dst]; decide))
  · have := supply q hq 0 2 (by decide); omega
  · have := supply q hq 1 3 (by decide); omega

theorem minus_pair (q : Nat) (hq : 0<q) :
    Pair (changed q) ⟨0,3,q⟩ ⟨1,2,q⟩ := by
  constructor <;> try (first | decide | (simp only [Edge.src,Edge.dst]; decide))
  · exact supply_changed q hq 0 3 (by decide)
  · exact supply_changed q hq 1 2 (by decide)

theorem plus_opp_pair (q : Nat) (hq : 0<q) :
    Pair (opp (prepared (q+2))) ⟨2,0,q⟩ ⟨3,1,q⟩ := by
  constructor <;> try (first | decide | (simp only [Edge.src,Edge.dst]; decide))
  · exact (plus_pair q hq).xhas
  · exact (plus_pair q hq).yhas

theorem minus_opp_pair (q : Nat) (hq : 0<q) :
    Pair (opp (changed q)) ⟨3,0,q⟩ ⟨2,1,q⟩ := by
  constructor <;> try (first | decide | (simp only [Edge.src,Edge.dst]; decide))
  · exact (minus_pair q hq).xhas
  · exact (minus_pair q hq).yhas

theorem common_row (q : Nat) :
    twice (prepared (q+2)) ⟨0,2,q⟩ ⟨1,3,q⟩ =
      twice (changed q) ⟨0,3,q⟩ ⟨1,2,q⟩ := by
  apply common
  · exact signs_rect q
  · intro j
    have h := left_algebra q j
    simp only [plusEdges,minusEdges,Rectangle.sum,Int.add_zero] at h
    omega

theorem common_col (q : Nat) :
    twice (opp (prepared (q+2))) ⟨2,0,q⟩ ⟨3,1,q⟩ =
      twice (opp (changed q)) ⟨3,0,q⟩ ⟨2,1,q⟩ := by
  apply common
  · exact reverse_rect q
  · intro j
    have h := right_algebra q j
    simp only [reverseList,plusEdges,minusEdges,List.map_cons,List.map_nil,
      Rectangle.sum,Edge.rev,Int.add_zero] at h
    change opp (changed q) j = opp (prepared (q+2)) j +
      (change (opp (prepared (q+2))) ⟨2,0,q⟩ j + change (opp (prepared (q+2))) ⟨3,1,q⟩ j) -
      (change (opp (prepared (q+2))) ⟨3,0,q⟩ j + change (opp (prepared (q+2))) ⟨2,1,q⟩ j) at h
    omega

theorem row_middle (L q : Nat) (hq : 0<q) (hL : 3*(q+2)+2≤L) :
    BasePath (countdown (L:=L) (prepared (q+2)) (prepared_good _))
      (countdown (changed q) (changed_good q hq)) := by
  have p := row_pair (L:=L) (n:=q+2) (prepared_good _) (at_bound _) (plus_pair q hq)
    (by change q≤q+2; omega) (by change q≤q+2; omega) hL
  have r := row_pair (L:=L) (n:=q+2) (changed_good q hq) (changed_bound q) (minus_pair q hq)
    (by change q≤q+2; omega) (by change q≤q+2; omega) hL
  rw [cd_eq (pairGood (prepared_good _) (plus_pair q hq))
    (pairGood (changed_good q hq) (minus_pair q hq)) (common_row q)] at p
  exact p.trans r.symm

end SFTDimension.FourState

namespace SFTDimension.FourState
open Dim Rectangle TrackedRecut TrackedDelay TrackedWeighted TrackedRect
open Lean.Grind AddCommMonoid AddCommGroup
set_option linter.unusedSimpArgs false

theorem morph_cls {L} {B C : Mat (Size L) (Size L)} {F : Dim B → Dim C}
    (hF : Morphism F) (k : Nat) (i : Fin 4)
    (e : F (cls B 0 i)=cls C 0 i) : F (cls B k i)=cls C k i := by
  unfold cls at *
  rw [morph_stage hF,e,late_stage,Nat.zero_add]

def shearDelta {d} (B : Mat d d) (b : Fin 4 → Fin d) (k : Nat) (i : Fin 4) : Dim B :=
  if i=0 then stage B k (unitVec (b 2)) + -(stage B k (unitVec (b 3)))
  else if i=1 then stage B k (unitVec (b 3)) + -(stage B k (unitVec (b 2)))
  else 0

/-- Cancel the two opposite recut paths to a common presentation,
with exact action on the four base groups. -/
theorem cancel_cols {L} {B C Z Z' : Mat (Size L) (Size L)} (e : Z'=Z) (k : Nat)
    (F : Iso B Z) (G : Iso C Z') (f : Path _ _ F.act) (g : Path _ _ G.act)
    (ff : ∀ i, F.act (cls B 0 i) = cls Z 0 i +
        (if i=0 then cls Z k 2 else 0) + (if i=1 then cls Z k 3 else 0))
    (gg : ∀ i, G.act (cls C 0 i) = cls Z' 0 i +
        (if i=0 then cls Z' k 3 else 0) + (if i=1 then cls Z' k 2 else 0)) :
    ∃ H : Iso B C, Path _ _ H.act ∧ ∀ i,
      H.act (cls B 0 i)=cls C 0 i + shearDelta C (base L) k i := by
  subst Z'
  have g2 : G.act (cls C k 2)=cls Z k 2 :=
    morph_cls G.forward k 2 (by simpa [add_zero] using gg 2)
  have g3 : G.act (cls C k 3)=cls Z k 3 :=
    morph_cls G.forward k 3 (by simpa [add_zero] using gg 3)
  refine ⟨F.thenIso G.flip,f.append g.reverse,fun i => ?_⟩
  apply (show Function.Injective G.act from fun a b eq => by rw [←G.left a,←G.left b,eq])
  change G.act (G.inv (F.act (cls B 0 i))) = _
  rw [G.right,ff]
  unfold cls at *
  rcases finite_cases i with rfl|rfl|rfl|rfl
  all_goals
    simp [shearDelta,G.forward.add,G.forward.neg,G.forward.zero,gg,g2,g3,add_zero]
    try rw [add_assoc,add_comm (stage Z k _) _,add_assoc,neg_add_cancel,add_zero]

theorem col_middle (L q : Nat) (hq : 0<q) (hL : 3*(q+2)+2≤L) :
    ∃ F : Iso (countdown (L:=L) (prepared (q+2)) (prepared_good _))
      (countdown (changed q) (changed_good q hq)),
      Path _ _ F.act ∧ ∀ i,
        F.act (cls _ 0 i) = cls _ 0 i +
          shearDelta _ (base L) (q+1) i := by
  have p := plus_opp_pair q hq
  have r := minus_opp_pair q hq
  obtain ⟨F,f,ff⟩ := col_pair (L:=L) (n:=q+2) (opp_good (prepared_good _))
    (opp_bound (at_bound _)) p (by change q≤q+2; omega)
    (by change q≤q+2; omega) hL
  obtain ⟨G,g,gg⟩ := col_pair (L:=L) (n:=q+2) (opp_good (changed_good q hq))
    (opp_bound (changed_bound q)) r (by change q≤q+2; omega)
    (by change q≤q+2; omega) hL
  exact cancel_cols (cd_eq _ _ (congrArg opp (common_col q).symm)) (q+1) F G f g ff gg

end SFTDimension.FourState

namespace SFTDimension.FourState
open Dim Rectangle TrackedRecut TrackedDelay TrackedWeighted TrackedRect Signed
open Lean.Grind AddCommMonoid AddCommGroup
set_option linter.unusedSimpArgs false

theorem morph_delta {d e} {B : Mat d d} {C : Mat e e}
    {F : Dim B → Dim C} (h : Morphism F) {b : Fin 4 → Fin d} {c : Fin 4 → Fin e}
    (eq : ∀ i, F (stage B 0 (unitVec (b i)))=stage C 0 (unitVec (c i)))
    (k : Nat) (i : Fin 4) :
    F (shearDelta B b k i)=shearDelta C c k i := by
  have move (j : Fin 4) : F (stage B k (unitVec (b j)))=stage C k (unitVec (c j)) := by
    rw [morph_stage h,eq,late_stage,Nat.zero_add]
  unfold shearDelta
  split
  · rw [h.add,h.neg,move,move]
  · split
    · rw [h.add,h.neg,move,move]
    · exact h.zero

theorem recut_loop (q : Nat) (hq : 0<q) :
    ∃ H : Iso A A, Path A A H.act ∧ ∀ i : Fin 4,
      H.act (stage A 0 (unitVec i))=stage A 0 (unitVec i) + shearDelta A id (q+1) i := by
  let L := 3*(q+2)+2
  obtain ⟨E,e,ee⟩ := base_embed L A
  obtain ⟨P,p,pp⟩ := prep_path L (q+2) (Nat.le_refl _)
  let U := E.thenIso P
  have u : Path _ _ U.act := e.append p
  have uu (i : Fin 4) : U.act (stage A 0 (unitVec i))=cls _ 0 i := by
    change P.act (E.act _) = _
    rw [ee]; exact pp i
  obtain ⟨V,v,vv⟩ := col_middle L q hq (Nat.le_refl _)
  obtain ⟨W,a,aa⟩ := (row_middle L q hq (Nat.le_refl _)).symm
  have back (i : Fin 4) : U.inv (cls _ 0 i)=stage A 0 (unitVec i) := by
    rw [←uu,U.left]
  refine ⟨((U.thenIso V).thenIso W).thenIso U.flip,((u.append v).append a).append u.reverse,fun i => ?_⟩
  change U.inv (W.act (V.act (U.act _))) = _
  rw [uu,vv,W.forward.add]
  rw [show W.act (cls _ 0 i)=cls _ 0 i from aa i,morph_delta W.forward aa,U.backward.add,back]
  rw [morph_delta U.backward (b:=base L) (c:=id) back]

theorem shear_base (q : Nat) (i : Fin 4) :
    (shearIso q).act (stage A 0 (unitVec i))=
      stage A 0 (unitVec i) + shearDelta A id (q+1) i := by
  rw [shearIso_stage, stage_add,stage_move]
  have e0 : nilMat (unitVec 0) = fun j => unitVec 2 j + -unitVec 3 j := by
    funext j
    rcases finite_cases j with rfl|rfl|rfl|rfl <;> decide
  have e1 : nilMat (unitVec 1) = fun j => unitVec 3 j + -unitVec 2 j := by
    funext j
    rcases finite_cases j with rfl|rfl|rfl|rfl <;> decide
  have e2 : nilMat (unitVec 2) = fun _ => 0 := by
    funext j
    rcases finite_cases j with rfl|rfl|rfl|rfl <;> decide
  have e3 : nilMat (unitVec 3) = fun _ => 0 := by
    funext j
    rcases finite_cases j with rfl|rfl|rfl|rfl <;> decide
  rcases finite_cases i with rfl|rfl|rfl|rfl <;>
    simp [shearDelta,e0,e1,e2,e3]

theorem morph_basis_unique {d e} {B : Mat d d} {C : Mat e e}
    {F G : Dim B → Dim C} (f : Morphism F) (g : Morphism G)
    (eq : ∀ i, F (stage B 0 (unitVec i))=G (stage B 0 (unitVec i))) : F=G := by
  funext x
  obtain ⟨k,v,rfl⟩ := stage_surj x
  rw [morph_stage f,morph_stage g]
  congr 1
  apply vec_ind (P:=fun v => F (stage B 0 v)=G (stage B 0 v))
  · simp [f.zero,g.zero]
  · exact eq
  · intro x y hx hy
    rw [stage_add,f.add,g.add,hx,hy]
  · intro x hx
    rw [stage_neg,f.neg,g.neg,hx]

/-- Every cofinal-depth shear of the four-state example is actually in the
image, not merely an ordered time automorphism with a plausible lift. -/
theorem shear_image (q : Nat) (hq : 0<q) : InImage (shearIso q) := by
  obtain ⟨H,h,hh⟩ := recut_loop q hq
  have eq := morph_basis_unique H.forward (shearIso q).forward
    (fun i => (hh i).trans (shear_base q i).symm)
  change Path A A (shearIso q).act
  rwa [←eq]

end SFTDimension.FourState
