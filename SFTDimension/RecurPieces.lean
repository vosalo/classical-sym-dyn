import SFTDimension.RecurAlign
import SFTDimension.RecurMarkCut

/-! Extract both diagonal equivalences from a selected cut, retaining the
original delays and the full forward and backward connecting blocks. -/
namespace SFTDimension.Shear.Recur.Split
open Bridge Signed Signed.Effective VertexRelabel LoopTransfer Bipartite
open BridgeTransport BridgeDecompose
variable {d e m n r f : Nat} {A : Mat d d} {B : Mat e e} {v : Data A B}

private def lead (M : Mat (m+n) (r+f)) : Mat m r :=
  block M (fun i => i.castAdd n) (fun j => j.castAdd f)

private def cross (M : Mat (m+n) (r+f)) : Mat m f :=
  block M (fun i => i.castAdd n) (fun j => j.natAdd r)

private def tailBlock (M : Mat (m+n) (r+f)) : Mat n f :=
  block M (fun i => i.natAdd m) (fun j => j.natAdd r)

private theorem extract (D : Mat m r) (Z : Mat m f) (E : Mat n f) :
    lead (upper D Z E) = D ∧ cross (upper D Z E) = Z ∧ tailBlock (upper D Z E) = E := by
  refine ⟨?_,?_,?_⟩ <;> apply AllSFT.by_mult <;> intro i j
  · rw [lead,block_mult,tl]
  · rw [cross,block_mult,BridgeDecompose.tr]
  · rw [tailBlock,block_mult,br]

variable (s : Split v)

private def forward : Mat (s.m+s.n) (s.r+s.f) :=
  (duplication s.a).thenM (v.P.thenM (duplication (flipped s.b)))

private def backward : Mat (s.r+s.f) (s.m+s.n) :=
  (duplication s.b).thenM (v.Q.thenM (duplication (flipped s.a)))

private theorem rotated : SE (upper s.P s.X s.H) (upper s.Q s.Y s.G)
    s.forward s.backward (v.k+v.l) := by
  have h := compose_se (compose_se (rename_zero s.a A) v.h) (rename_zero s.b B).flip
  rw [Nat.zero_add,Nat.add_zero,s.left,s.right] at h
  exact h

private theorem pieces :
    s.forward = upper (lead s.forward) (cross s.forward) (tailBlock s.forward) ∧
    s.backward = upper (lead s.backward) (cross s.backward) (tailBlock s.backward) ∧
    SE s.P s.Q (lead s.forward) (lead s.backward) (v.k+v.l) ∧
    SE s.H s.G (tailBlock s.forward) (tailBlock s.backward) (v.k+v.l) := by
  obtain ⟨D,Z,E,F,W,J,a,b,c,h⟩ := aligned_parts s.rotated s.fw s.bw
  obtain ⟨d₁,d₂,d₃⟩ := extract D Z E
  obtain ⟨f₁,f₂,f₃⟩ := extract F W J
  rw [a,b,d₁,d₂,d₃,f₁,f₂,f₃]
  exact ⟨rfl,rfl,c,h⟩

def srcData : Data s.P s.Q :=
  ⟨lead s.forward,lead s.backward,v.k,v.l,s.pieces.2.2.1⟩

def dstData : Data s.H s.G :=
  ⟨tailBlock s.forward,tailBlock s.backward,v.k,v.l,s.pieces.2.2.2⟩

def T : Mat s.m s.f := cross s.forward

def V : Mat s.r s.n := cross s.backward

theorem turned :
    (duplication s.a).thenM (v.P.thenM (duplication (flipped s.b))) =
      upper s.srcData.P s.T s.dstData.P := s.pieces.1

theorem upper_se : SE (upper s.P s.X s.H) (upper s.Q s.Y s.G)
    (upper s.srcData.P s.T s.dstData.P) (upper s.srcData.Q s.V s.dstData.Q) (v.k+v.l) := by
  have h := s.rotated
  rw [s.pieces.1,s.pieces.2.1] at h
  exact h

theorem attains_iff : Attains A B (integral v.P) ↔
    Attains (upper s.P s.X s.H) (upper s.Q s.Y s.G)
      (integral (upper s.srcData.P s.T s.dstData.P)) := by
  rw [←s.left,←s.right,←s.turned]
  exact (Rename.turn_attains s.a s.b (Transport.ofData v)).symm

#print axioms upper_se
#print axioms attains_iff
end SFTDimension.Shear.Recur.Split
