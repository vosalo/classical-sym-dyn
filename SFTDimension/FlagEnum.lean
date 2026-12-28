import SFTDimension.FlagTriangle
import SFTDimension.SignedBox
import SFTDimension.TerminalReadout

/-! Terminating selection in a provably inhabited terminal fibre.
We enumerate both signed rectangles and both delays. The proof of
existence is erased. Neither a lift nor a search limit is an input. -/
namespace SFTDimension.FlagTriangle
open Bridge Signed Signed.Effective

variable {d e r f : Nat}
  {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f}

abbrev Lift (P : Mat d d) (X : Mat d e) (H : Mat e e)
    (Q : Mat r r) (Y : Mat r f) (G : Mat f f) :=
  {u : Transport (integral (upper P X H)) (integral (upper Q Y G)) // Preserves u}

def stage (P : Mat d d) (X : Mat d e) (H : Mat e e)
    (Q : Mat r r) (Y : Mat r f) (G : Mat f f) (n : Nat) :
    List (Lift P X H Q Y G) :=
  (box n (d+e) (r+f)).flatMap fun R =>
    (box n (r+f) (d+e)).flatMap fun S =>
      (List.range (n+1)).flatMap fun k =>
        (List.range (n+1)).filterMap fun l =>
          if p : IntegralSE (integral (upper P X H)) (integral (upper Q Y G)) R S (k+l) then
            if h : Tri R ∧ Tri S then some ⟨⟨R,S,k,l,p⟩,h⟩ else none
          else none

private theorem covers (M : ZMat d r) : ∃ n, ∀ k ≥ n, M ∈ box k d r := by
  have b (i : Fin d) : ∃ n, ∀ k ≥ n, ∀ j, (M.entry i j).natAbs ≤ k :=
    uniform_fin (P:=fun j k => (M.entry i j).natAbs ≤ k)
      (fun j => ⟨(M.entry i j).natAbs,fun _ h => h⟩)
  obtain ⟨n,h⟩ := uniform_fin (P:=fun i k => ∀ j, (M.entry i j).natAbs ≤ k) b
  exact ⟨n,fun k p => SignedBox.in_box (h k p)⟩

theorem appears (s : Lift P X H Q Y G) : ∃ n, s ∈ stage P X H Q Y G n := by
  obtain ⟨⟨R,S,k,l,eq⟩,h⟩ := s
  obtain ⟨a,p⟩ := covers R
  obtain ⟨b,q⟩ := covers S
  refine ⟨a+b+k+l,List.mem_flatMap.mpr ⟨R,p _ (by omega),
    List.mem_flatMap.mpr ⟨S,q _ (by omega),List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (by omega),
    List.mem_filterMap.mpr ⟨l,List.mem_range.mpr (by omega),?_⟩⟩⟩⟩⟩
  rw [dif_pos eq,dif_pos (show Tri R ∧ Tri S from h)]

def obtainData (test : (u : Transport (integral (upper P X H)) (integral (upper Q Y G))) →
      Preserves u → Bool) (yes : ∃ u h, test u h = true) :
    {s : Lift P X H Q Y G // test s.val s.property = true} := by
  let pass (s : Lift P X H Q Y G) := test s.val s.property
  let ok (n : Nat) := (stage P X H Q Y G n).any pass
  have ex : ∃ n, ok n = true := by
    obtain ⟨u,h,p⟩ := yes
    obtain ⟨n,m⟩ := appears (P:=P) (X:=X) (H:=H) (Q:=Q) (Y:=Y) (G:=G) ⟨u,h⟩
    exact ⟨n,List.any_eq_true.mpr ⟨_,m,p⟩⟩
  let n := MinimalRules.least ok ex 0 (by intros; omega)
  have h : ((stage P X H Q Y G n.val).find? pass).isSome = true :=
    List.find?_isSome.mpr (List.any_eq_true.mp n.property.1)
  exact ⟨_,List.find?_some (Option.some_get h).symm⟩

#print axioms obtainData
end SFTDimension.FlagTriangle
