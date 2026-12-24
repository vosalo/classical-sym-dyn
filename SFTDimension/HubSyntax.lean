import SFTDimension.HubBits
import SFTDimension.HubCircuit

/-!
## Prefix coding of the adjacency circuits

Every gate has a four-bit tag. A literal carries exactly b additional
bits. The other constructors have fixed arities, so the parser need
neither separators nor guesses. It reads children in order, passing the
unconsumed suffix to the next child. Fuel bounds nesting depth.
-/

namespace SFTDimension.Hub.Succinct.Bits

def tree (b : Nat) : Circuit → List Bool
  | .src => field 4 0
  | .dst => field 4 1
  | .num k => field 4 2 ++ field b k
  | .eq x y => field 4 3 ++ tree b x ++ tree b y
  | .lt x y => field 4 4 ++ tree b x ++ tree b y
  | .sub x y => field 4 5 ++ tree b x ++ tree b y
  | .quot x y => field 4 6 ++ tree b x ++ tree b y
  | .rem x y => field 4 7 ++ tree b x ++ tree b y
  | .mux c x y => field 4 8 ++ tree b c ++ tree b x ++ tree b y
  | .call c x y => field 4 9 ++ tree b c ++ tree b x ++ tree b y

theorem tree_length (b : Nat) (C : Circuit) :
    C.nodes ≤ (tree b C).length ∧ (tree b C).length ≤ (b+4)*C.nodes := by
  induction C <;>
    simp only [tree,List.length_append,field_length,Circuit.nodes,Nat.mul_add,Nat.mul_one] at * <;>
    omega

def twoArgs (parse : List Bool → Option (Circuit × List Bool))
    (op : Circuit → Circuit → Circuit) (xs : List Bool) : Option (Circuit × List Bool) := do
  let (x,ys) ← parse xs
  let (y,zs) ← parse ys
  return (op x y,zs)

def threeArgs (parse : List Bool → Option (Circuit × List Bool))
    (op : Circuit → Circuit → Circuit → Circuit) (xs : List Bool) :
    Option (Circuit × List Bool) := do
  let (c,ys) ← parse xs
  twoArgs parse (op c) ys

def readOp (b : Nat) (parse : List Bool → Option (Circuit × List Bool)) :
    Nat → List Bool → Option (Circuit × List Bool)
  | 0, xs => some (.src,xs)
  | 1, xs => some (.dst,xs)
  | 2, xs => (takeField b xs).map fun (k,ys) => (.num k,ys)
  | 3, xs => twoArgs parse .eq xs
  | 4, xs => twoArgs parse .lt xs
  | 5, xs => twoArgs parse .sub xs
  | 6, xs => twoArgs parse .quot xs
  | 7, xs => twoArgs parse .rem xs
  | 8, xs => threeArgs parse .mux xs
  | 9, xs => threeArgs parse .call xs
  | _, _ => none

def readTree (b : Nat) : Nat → List Bool → Option (Circuit × List Bool)
  | 0, _ => none
  | fuel+1, xs => (takeField 4 xs).bind fun (tag,ys) => readOp b (readTree b fuel) tag ys

private theorem read_node (b fuel tag : Nat) (xs : List Bool) (ht : tag < 2^4) :
    readTree b (fuel+1) (field 4 tag ++ xs) = readOp b (readTree b fuel) tag xs := by
  rw [readTree,read_field _ _ _ ht]
  rfl

theorem read_tree (b fuel : Nat) (C : Circuit) (xs : List Bool)
    (hc : C.fits (2^b)) (h : C.nodes ≤ fuel) :
    readTree b fuel (tree b C ++ xs) = some (C,xs) := by
  induction C generalizing fuel xs with
  | src | dst =>
    cases fuel with
    | zero => simp [Circuit.nodes] at h
    | succ k => rw [tree,read_node _ _ _ _ (by decide)]; rfl
  | num n =>
    cases fuel with
    | zero => simp [Circuit.nodes] at h
    | succ k =>
      rw [tree,List.append_assoc,read_node _ _ _ _ (by decide),readOp,read_field b n xs hc]
      rfl
  | eq x y ix iy | lt x y ix iy | sub x y ix iy | quot x y ix iy | rem x y ix iy =>
    simp only [Circuit.nodes] at h
    cases fuel with
    | zero => omega
    | succ k =>
      simp only [tree,List.append_assoc]
      rw [read_node _ _ _ _ (by decide),readOp]
      simp [twoArgs,ix k _ hc.1 (by omega),iy k _ hc.2 (by omega)]
  | mux t x y it ix iy | call t x y it ix iy =>
    simp only [Circuit.nodes] at h
    cases fuel with
    | zero => omega
    | succ k =>
      simp only [tree,List.append_assoc]
      rw [read_node _ _ _ _ (by decide),readOp]
      simp [threeArgs,twoArgs,it k _ hc.1 (by omega),ix k _ hc.2.1 (by omega),
        iy k _ hc.2.2 (by omega)]

end SFTDimension.Hub.Succinct.Bits
