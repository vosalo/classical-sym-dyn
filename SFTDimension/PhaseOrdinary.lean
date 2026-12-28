import SFTDimension.PhaseSE
import SFTDimension.PhaseRich
import SFTDimension.PhasePacket
import SFTDimension.PhaseGraph

namespace SFTDimension.Shear
open Bipartite Components Signed Bridge BridgeEnds BridgeTransport MultiBridgeImage
variable {d e n k : Nat} {A : Mat d d} {B : Mat e e} {R : Mat d e} {S : Mat e d}

theorem twice_wait (w : Wait A) : Wait (twice A) := by
  intro i
  cases i using Fin.addCases with
  | left i =>
    obtain ⟨k,h⟩ := w i
    exact ⟨k,fun j le => by simpa only [twice,doubleMap,power_upper,upper_ll] using h j le⟩
  | right i =>
    obtain ⟨k,h⟩ := w i
    exact ⟨k,fun j le => by simpa only [twice,doubleMap,power_upper,upper_rr] using h j le⟩

private theorem leftRead (i : Fin d) : top (d:=d) (e:=d) (unitVec (i.castAdd d)) = unitVec i := by
  funext j; simp [top,unitVec,Fin.ext_iff]

theorem double_inj {R T : Mat d e} (h : doubleMap R = doubleMap T) : R = T := by
  apply mult_ext; intro i j
  have z := congrArg (fun U => mult U (i.castAdd d) (j.castAdd e)) h
  simpa only [doubleMap,mult,upper,cat,Fin.addCases_left,leftRead i] using z

theorem double_pow (A : Mat d d) (k) : (twice A).pow k = doubleMap (A.pow k) := diag_pow A A k

theorem single_se (a : SE (twice (A.pow n)) (twice (B.pow n)) (doubleMap R) (doubleMap S) k)
    (u : ∀ x, R (A x) = B (R x)) (v : ∀ x, S (B x) = A (S x)) :
    SE (A.pow n) (B.pow n) R S k := by
  have b : (doubleMap R).thenM (doubleMap S) = (twice (A.pow n)).pow k := Mat.ext (funext a.rs)
  have c : (doubleMap S).thenM (doubleMap R) = (twice (B.pow n)).pow k := Mat.ext (funext a.sr)
  rw [doubleMap_mul,double_pow] at b c
  exact ⟨Dim.commute_pow R u n,Dim.commute_pow S v n,
    fun x => congrArg (fun M => M.act x) (double_inj b),
    fun x => congrArg (fun M => M.act x) (double_inj c)⟩

def markedPower (A : Mat d d) (B : Mat e e) (n : Nat) :=
  constrained (twice (A.pow n)) (twice (B.pow n)) (graphFlags A B) (graph_good A B n)

theorem markedPower_iff (x : Wait (A.pow n)) (y : Wait (B.pow n)) :
    markedPower A B n = true ↔ Coupled A B n := by
  rw [markedPower,constrained_iff (twice_wait x) (twice_wait y)]
  constructor
  · rintro ⟨U,V,k,a,g,f,b⟩
    obtain ⟨R,rfl,u⟩ := (graph_across _ _ _).mp f
    obtain ⟨S,rfl,v⟩ := (graph_back _ _ _).mp b
    have s := single_se a u v
    refine ⟨R,S,k,s,?_,u,v⟩
    let w : Signed.Effective.Data (twice (A.pow n)) (twice (B.pow n)) :=
      ⟨_,_,k,0,a⟩
    have pr : FlagTriangle.Preserves (P:=A.pow n) (Q:=B.pow n) (H:=A.pow n) (G:=B.pow n) (X:=zero d d) (Y:=zero e e) (Signed.Transport.ofData w) := by
      exact ⟨FlagTriangle.tri_upper _ _ _,FlagTriangle.tri_upper _ _ _⟩
    obtain ⟨P,T,Q,z,h,_⟩ := restrict_exact (twice_wait y) (X:=zero d d) (Y:=zero e e)
      (P:=A.pow n) (Q:=B.pow n) (H:=A.pow n) (G:=B.pow n) (Signed.Transport.ofData w) pr 0 rfl g
    have eq : R = P := by
      apply mult_ext; intro i j
      have l := congrArg (fun M => mult M (i.castAdd d) (j.castAdd e)) z
      simpa only [doubleMap,mult,upper,cat,Fin.addCases_left,leftRead i] using l
    rwa [eq]
  · rintro ⟨R,S,k,a,g,f,b⟩
    exact ⟨doubleMap R,doubleMap S,k,diag_se a a,product_diag g g,
      (graph_across _ _ _).mpr ⟨R,rfl,f⟩,(graph_back _ _ _).mpr ⟨S,rfl,b⟩⟩

def decideSE (A : Mat d d) (B : Mat e e) : Bool :=
  let X := prune A
  let Y := prune B
  let n := richExponent X.M X.recurrent
  hasWait (Y.M.pow n) && markedPower X.M Y.M n

theorem decideSE_iff (A : Mat d d) (B : Mat e e) : decideSE A B = true ↔ Ordinary A B := by
  let X := prune A
  let Y := prune B
  let n := richExponent X.M X.recurrent
  obtain ⟨hn,x,q⟩ := rich_spec X.M X.recurrent
  rw [←ordinary_prune]
  change (hasWait (Y.M.pow n) && markedPower X.M Y.M n) = true ↔ Ordinary X.M Y.M
  rw [Bool.and_eq_true,hasWait_iff]
  have z (y : Wait (Y.M.pow n)) : markedPower X.M Y.M n = true ↔ Ordinary X.M Y.M :=
    (markedPower_iff x y).trans (coupled_iff hn (wait_components.mp x).2 q)
  exact ⟨fun ⟨y,h⟩ => (z y).mp h,fun h => by
    have y := se_power_wait hn h x Y.recurrent
    exact ⟨y,(z y).mpr h⟩⟩

#print axioms decideSE
#print axioms decideSE_iff
end SFTDimension.Shear
