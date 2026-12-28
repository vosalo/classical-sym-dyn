import SFTDimension.ForkDecision

namespace SFTDimension.Shear
open Bipartite
variable {d p : Nat} {A : Mat d d}

/-- A global clock, with no irreducibility condition. -/
structure Layers (A : Mat d d) (p : Nat) where
  pos : 0 < p
  color : Fin d → Nat
  bound : ∀ i, color i < p
  step : ∀ i j, 0 < mult A i j → color j = (color i + 1) % p

def Layers.base (c : Layers A p) : Mat d d :=
  BridgeTransport.mask (fun i => decide (c.color i = 0)) (fun i => decide (c.color i = 0)) true (A.pow p)

end SFTDimension.Shear
