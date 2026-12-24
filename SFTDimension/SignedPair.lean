import SFTDimension.SignedBasis
namespace SFTDimension.Signed
variable {d e : Nat}

theorem pair_basis (H : Vec d → Vec e → Prop) (zero : H (fun _ => 0) (fun _ => 0))
    (add : ∀ {x y u v}, H x y → H u v → H (fun i => x i + u i) (fun i => y i + v i))
    (neg : ∀ {x y}, H x y → H (fun i => -x i) (fun i => -y i)) :
    ∃ (m : Nat) (P : ZMat m d) (Q : ZMat m e),
      (∀ x y, P x = P y → Q x = Q y → x = y) ∧
      (∀ x y, H x y ↔ ∃ z, P z = x ∧ Q z = y) := by
  let l : Fin d → Fin (d+e) := fun i => ⟨i.val,by omega⟩
  let r : Fin e → Fin (d+e) := fun i => ⟨d+i.val,by omega⟩
  let G : Subgroup (d+e) := {
    has := fun z => H (z ∘ l) (z ∘ r)
    zero := zero
    add := fun a b => add a b
    neg := fun a => neg a }
  obtain ⟨m,M,h,hM⟩ := G.basis
  let P : ZMat m d := ⟨fun x => M x ∘ l,fun x y i => M.add x y (l i)⟩
  let Q : ZMat m e := ⟨fun x => M x ∘ r,fun x y i => M.add x y (r i)⟩
  refine ⟨m,P,Q,?_,?_⟩
  · intro x y a b
    apply h
    funext i
    by_cases c : i.val < d
    · have eq : i = l ⟨i.val,c⟩ := Fin.ext rfl
      rw [eq]
      exact congrFun a _
    · have eq : i = r ⟨i.val-d,by omega⟩ := Fin.ext (by simp [r]; omega)
      rw [eq]
      exact congrFun b _
  · intro x y
    constructor
    · intro a
      let z : Vec (d+e) := fun i => if w : i.val < d then x ⟨i.val,w⟩ else y ⟨i.val-d,by omega⟩
      have hl : z ∘ l = x := by funext i; simp [z,l]
      have hr : z ∘ r = y := by funext i; simp [z,r]; intro h; omega
      have hz : G.has z := by change H (z ∘ l) (z ∘ r); rw [hl,hr]; exact a
      obtain ⟨w,hw⟩ := (hM z).mp hz
      exact ⟨w,(congrArg (· ∘ l) hw).trans hl,(congrArg (· ∘ r) hw).trans hr⟩
    · rintro ⟨z,rfl,rfl⟩
      exact (hM _).mpr ⟨z,rfl⟩
end SFTDimension.Signed
