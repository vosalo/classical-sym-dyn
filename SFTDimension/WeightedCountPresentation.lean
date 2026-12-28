import SFTDimension.WeightedPresentation

/-! The exact weighted relations are independent of all names of the
private subdivision. Read the coefficients directly from the count table. -/
namespace SFTDimension.WeightedPresentation
open Whitehead PresentationModel Stream Rectangle MergeRouteAction UnitPhase PrivateUnit Bipartite Dim
open Lean.Grind AddCommMonoid AddCommGroup
noncomputable section

variable {d : Nat} {A : Counts d} (D : Data (lab A))

private theorem nd (n : Nat) : (List.finRange n).Nodup := by
  unfold List.Nodup; rw [List.pairwise_iff_getElem]; simp; intros; omega

private theorem nodup_perm {α : Type} [DecidableEq α] {l m : List α}
    (hl : l.Nodup) (hm : m.Nodup) (e : ∀ a, a∈l ↔ a∈m) : l.Perm m := by
  apply List.perm_iff_count.mpr
  intro a
  rw [hl.count,hm.count]
  simp [e]

def hits (edge : Edge d) :=
  (List.finRange D.N.size).filter (fun j=>decide ((D.N.read j).offset=0 ∧ (D.N.read j).letter.edge=edge))

def enumerateHit (edge : Edge d) (i : Fin ((A edge).toNat)) : Fin D.N.size :=
  D.N.name (UnitPhase.first (lab A) (⟨edge,i.val,by have := i.isLt; omega⟩ : Letter A))

theorem enumerateHit_inj (edge : Edge d) : Function.Injective (enumerateHit D edge) := by
  intro i j h
  have he := congrArg D.N.read h
  dsimp only [enumerateHit] at he
  rw [D.N.right,D.N.right] at he
  apply Fin.ext
  exact congrArg (fun p : Phase (lab A)=>p.letter.idx) he

theorem hits_count (edge : Edge d) :
    (hits D edge).length=(A edge).toNat := by
  have hi : ∀ j, j∈hits D edge ↔ (D.N.read j).offset=0 ∧ (D.N.read j).letter.edge=edge := by
    intro j; simp [hits]
  have h : (hits D edge).Perm ((List.finRange ((A edge).toNat)).map (enumerateHit D edge)) := by
    apply nodup_perm
    · exact List.Nodup.sublist List.filter_sublist (nd _)
    · apply List.pairwise_map.mpr
      exact (nd _).imp (fun e h=>e ((enumerateHit_inj D edge) h))
    · intro j
      constructor
      · intro hj
        have ⟨hz,he⟩ := (hi _).mp hj
        have hidx : (D.N.read j).letter.idx < (A edge).toNat := by
          have h := (D.N.read j).letter.ok
          rw [he] at h; omega
        refine List.mem_map.mpr ⟨⟨(D.N.read j).letter.idx,hidx⟩,by simp,?_⟩
        unfold enumerateHit
        have ep : UnitPhase.first (lab A)
            (⟨edge,(D.N.read j).letter.idx,by have := (D.N.read j).letter.ok; rw [he] at this; exact this⟩ : Letter A)=D.N.read j := by
          apply Phase.ext
          · exact Letter.ext he.symm rfl
          · exact hz.symm
        rw [ep,D.N.left]
      · intro hj
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
        apply (hi _).mpr
        unfold enumerateHit
        rw [D.N.right]; exact ⟨rfl,rfl⟩
  simpa only [List.length_map,List.length_finRange] using h.length_eq

private theorem sum_test {α : Type} (l : List α) (p : α → Bool) :
    (l.map (fun x=>if p x then (1:Int) else 0)).sum=(l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,ih,List.filter_cons]
    cases p a <;> simp <;> omega

theorem e_coeff (i j : Fin d) (n : Nat) :
    (e i : M d).atN n j=if i=j ∧ n=0 then (1:Int) else 0 := by
  change (seed (Z d) (unitVec i)).atN n j=_
  cases n with
  | zero => change unitVec i j=_; simp [unitVec]
  | succ n => simp only [Nat.succ_ne_zero,and_false,if_false]; rfl

theorem sum_coord (l : List (M d)) (n : Nat) (j : Fin d) :
    l.sum.atN n j=(l.map (fun x=>x.atN n j)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.sum_cons,List.map_cons]
    change a.atN n j + l.sum.atN n j = _
    rw [ih]

theorem weighted_coefficient_positive (i j : Fin d) (n : Nat)
    (good : Good A) :
    (relation D (e i)).atN (n+1) j= -A ⟨i,j,n⟩ := by
  rw [weighted_relation]
  change (e i : M d).atN (n+1) j +
    -(((List.finRange D.N.size).map (fun b =>
      if (D.N.read b).offset=0 ∧ i=(D.N.read b).letter.edge.src then
        (M d).power ((D.N.read b).letter.edge.extra+1)
          (e (D.N.read b).letter.edge.dst) else 0)).sum.atN (n+1) j)=_
  rw [e_coeff,if_neg (by simp),zero_add,sum_coord,List.map_map]
  have hfun : ∀ b : Fin D.N.size,
      (if (D.N.read b).offset=0 ∧ i=(D.N.read b).letter.edge.src then
        (M d).power ((D.N.read b).letter.edge.extra+1)
          (e (D.N.read b).letter.edge.dst) else 0).atN (n+1) j =
      if decide ((D.N.read b).offset=0 ∧ (D.N.read b).letter.edge=⟨i,j,n⟩)
        then 1 else 0 := by
    intro b
    split <;> rename_i h
    · rw [power_at]
      split <;> rename_i h'
      · rw [e_coeff]
        have eq : ((D.N.read b).letter.edge.dst=j ∧
            n+1-((D.N.read b).letter.edge.extra+1)=0) ↔
          (D.N.read b).offset=0 ∧ (D.N.read b).letter.edge=⟨i,j,n⟩ := by
          constructor
          · intro t
            exact ⟨h.1,Edge.ext h.2.symm t.1 (by change (D.N.read b).letter.edge.extra=n; omega)⟩
          · intro t
            have hd : (D.N.read b).letter.edge.dst=j := congrArg Edge.dst t.2
            have hn : (D.N.read b).letter.edge.extra=n := congrArg Edge.extra t.2
            exact ⟨hd,by omega⟩
        simp only [eq,decide_eq_true_eq]
      · rw [if_neg]
        intro g
        have hn : (D.N.read b).letter.edge.extra=n := congrArg Edge.extra (_root_.of_decide_eq_true g).2
        omega
    · rw [if_neg]
      · rfl
      · intro g
        exact h ⟨(_root_.of_decide_eq_true g).1,(congrArg Edge.src (_root_.of_decide_eq_true g).2).symm⟩
  have eq := List.map_congr_left (l:=List.finRange D.N.size) (fun b _ => hfun b)
  unfold Function.comp
  rw [eq,sum_test]
  change -((hits D ⟨i,j,n⟩).length : Int)=_ 
  rw [hits_count]
  have g := good ⟨i,j,n⟩
  omega

theorem weighted_coefficient_zero (i j : Fin d) :
    (relation D (e i)).atN 0 j=if i=j then (1:Int) else 0 := by
  obtain ⟨u,hu⟩ := normalized D (e i)
  have hc := congrArg (fun (x : M d)=>x.atN 0 j) hu
  change (relation D (e i)).atN 0 j + -((e i : M d).atN 0 j) = ((M d).power 1 u).atN 0 j at hc
  rw [power_at,if_neg (by omega),e_coeff] at hc
  simp only [and_true] at hc
  omega

/-- Two arbitrary private unit subdivisions of the same weighted
table have identical presentation operators on the original free
module. -/
theorem weighted_names (J : Data (lab A)) (good : Good A) :
    relation D=relation J := by
  apply (basis (Z d)).unique
  intro i
  apply PresentationModel.ext
  intro n
  funext j
  change (relation D (e i)).atN n j=(relation J (e i)).atN n j
  cases n with
  | zero => rw [weighted_coefficient_zero,weighted_coefficient_zero]
  | succ n => rw [weighted_coefficient_positive D i j n good,weighted_coefficient_positive J i j n good]

#print axioms weighted_coefficient_positive
#print axioms weighted_names
end
end SFTDimension.WeightedPresentation
