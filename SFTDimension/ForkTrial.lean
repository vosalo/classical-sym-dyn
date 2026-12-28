import SFTDimension.ForkExtend
import SFTDimension.ForkChange
import SFTDimension.ForkBoth
import SFTDimension.ForkPrune
import SFTDimension.FiniteTimeLocalization
namespace SFTDimension.Shear
open Bridge Signed Signed.Effective FlagTriangle BridgeGrowth Components
open BridgeDecompose MultiBridgeImage BridgeEnds BridgeTransport Bipartite
variable {d e r f m : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e}
  {Q : Mat r r} {Y : Mat r f} {G : Mat f f}

open VertexRelabel LoopTransfer
variable {A : Mat d d} {B : Mat e e}

theorem names_le (a : Names d e) : d ≤ e := by
  by_cases le : d ≤ e
  · exact le
  let t (i : Nat) := if h : i < d then a.sigma ⟨i,h⟩ else a.sigma ⟨0,by omega⟩
  obtain ⟨i,j,k,l,v⟩ := FiniteTimeLocalization.repeats_bounded (List.finRange e) t
    (fun _ _ => List.mem_finRange _)
  rw [List.length_finRange] at l
  unfold t at v
  rw [dif_pos (by omega),dif_pos (by omega)] at v
  have g := congrArg a.rho v
  rw [a.left,a.left] at g
  exact False.elim ((Nat.ne_of_lt k) (congrArg Fin.val g))

def emptyPanel (A B : Mat 0 0) : Panel A B where
  flags := []
  good := by simp [GoodList]
  K := Unit
  states := [()]
  key _ _ := ()
  test _ _ := true
  mem _ _ := by simp
  respects _ _ _ _ _ := rfl
  same _ _ _ _ _ := rfl
  pre _ _ _ _ _ _ _ _ _ _ _ := rfl
  correct u _ := by
    have eq : A = B := by apply AllSFT.by_mult; intro i; exact Fin.elim0 i
    exact iff_of_true rfl ⟨u.se.forward,0,Mat.id 0,eq ▸ Product.nil A,
      fun x => funext fun i => Fin.elim0 i⟩

def nilList : {d e : Nat} → (A : Mat d d) → (B : Mat e e) → List (Panel A B)
  | 0,0,A,B => [emptyPanel A B]
  | _,_,_,_ => []

theorem nilCover {M : Mat 0 0} (w : Wait B) : Covered (nilList M B) := by
  intro v
  cases e with
  | zero => exact ⟨emptyPanel M B,List.mem_cons_self,by simp [emptyPanel,OK,Across,Back]⟩
  | succ e =>
    obtain ⟨i,_⟩ := se_column v.h w.recurs ⟨0,by omega⟩
    exact Fin.elim0 i

abbrev Menu := ∀ {d e : Nat} (A : Mat d d) (B : Mat e e), List (Panel A B)
private instance dec (A B : Mat d e) : Decidable (A = B) :=
  decidable_of_iff (∀ i j, mult A i j = mult B i j)
    ⟨AllSFT.by_mult,fun h => by rw [h]; intros; rfl⟩

def nw (M : Mat (d+e) (d+e)) := block M (fun i : Fin d => i.castAdd e) (fun j : Fin d => j.castAdd e)
def ne (M : Mat (d+e) (d+e)) := block M (fun i : Fin d => i.castAdd e) (fun j : Fin e => j.natAdd d)
def seBlock (M : Mat (d+e) (d+e)) := block M (fun i : Fin e => i.natAdd d) (fun j : Fin e => j.natAdd d)

theorem blocks :
    nw (d:=d) (e:=e) (upper P X H) = P ∧ ne (d:=d) (e:=e) (upper P X H) = X ∧
    seBlock (d:=d) (e:=e) (upper P X H) = H := by
  refine ⟨?_,?_,?_⟩ <;> apply AllSFT.by_mult <;> intro i j
  · rw [nw,block_mult,tl]
  · rw [ne,block_mult,BridgeDecompose.tr]
  · rw [seBlock,block_mult,br]

def matchAt (g : Menu) (d e r f : Nat) (M : Mat (d+e) (d+e)) (N : Mat (r+f) (r+f))
    (P : Mat d d) (X : Mat d e) (H : Mat e e) (Q : Mat r r) (Y : Mat r f) (G : Mat f f) :
    List (Panel M N) :=
  if t : M = upper P X H ∧ N = upper Q Y G ∧ isPrimitive P = true ∧ isPrimitive Q = true ∧
      hasWait (upper Q Y G) = true then
    Eq.mpr (congrArg (fun Z => List (Panel Z N)) t.1)
      (Eq.mpr (congrArg (fun Z => List (Panel (upper P X H) Z)) t.2.1)
        ((g H G).map fun s => s.more (isPrimitive_iff.mp t.2.2.1) (isPrimitive_iff.mp t.2.2.2.1)
          X Y (hasWait_iff.mp t.2.2.2.2)))
  else []

def tryCut (g : Menu) (d e r f : Nat) (M : Mat (d+e) (d+e)) (N : Mat (r+f) (r+f)) :=
  matchAt g d e r f M N (nw M) (ne M) (seBlock M) (nw N) (ne N) (seBlock N)

theorem tryCut_ok (g : Menu) {M : Mat (d+e) (d+e)} {N : Mat (r+f) (r+f)}
    (a : M = upper P X H) (b : N = upper Q Y G) (p : Primitive P) (q : Primitive Q)
    (w : Wait N) (c : Covered (g H G)) (v : Data M N)
    (j : Carries (down d e) (down r f) v.P) (k : Carries (down r f) (down d e) v.Q) :
    ∃ s ∈ tryCut g d e r f M N, OK s.flags (Transport.ofData v) := by
  subst M N
  obtain ⟨a1,a2,a3⟩ := blocks (X:=X) (P:=P) (H:=H)
  obtain ⟨b1,b2,b3⟩ := blocks (X:=Y) (P:=Q) (H:=G)
  rw [tryCut,a1,a2,a3,b1,b2,b3,matchAt,dif_pos ⟨rfl,rfl,isPrimitive_iff.mpr p,isPrimitive_iff.mpr q,hasWait_iff.mpr w⟩]
  exact covered_cut c p q w v j k

end SFTDimension.Shear
