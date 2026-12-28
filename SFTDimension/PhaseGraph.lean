import SFTDimension.ForkFinal

/-! Recover one-step commutation inside the paired-flag algebra of
two copies of the return time. All four projections are integral. -/
namespace SFTDimension.Shear
open Signed Bridge BridgeUnpad
variable {d e f : Nat}

def doubleMap (R : Mat d e) := upper R (zero d e) R
def twice (A : Mat d d) := doubleMap A

theorem doubleMap_apply (R : Mat d e) (x : Vec (d+d)) :
    doubleMap R x = cat (R (top x)) (R (bot x)) := by
  simp [doubleMap,upper,zero]

theorem doubleMap_mul (R : Mat d e) (S : Mat e f) :
    (doubleMap R).thenM (doubleMap S) = doubleMap (R.thenM S) := by
  simp [doubleMap,Bridge.product]

def graphProj (A : Mat d d) := integral (upper (Mat.id d) A (zero d d))
def secondProj (d : Nat) := integral (upper (zero d d) (zero d d) (Mat.id d))

def graphFlags (A : Mat d d) (B : Mat e e) :
    List (ZMat (d+d) (d+d) × ZMat (e+e) (e+e)) :=
  [(graphProj (zero d d),graphProj (zero e e)),(secondProj d,secondProj e),
    (graphProj (Mat.id d),graphProj (Mat.id e)),(graphProj A,graphProj B)]

private theorem graph_apply (A : Mat d d) (x : Vec (d+d)) :
    graphProj A x = cat (top x) (A (top x)) := by
  simp [graphProj,integral,upper,Mat.id,zero]

private theorem second_apply (x : Vec (d+d)) :
    secondProj d x = cat (fun _ : Fin d => 0) (bot x) := by
  simp [secondProj,integral,upper,Mat.id,zero]

private theorem good_graph (T A : Mat d d) (h : ∀ x, A (T x) = T (A x)) :
    Good (integral (twice T)) (graphProj A) := by
  constructor
  · apply ZMat.ext; funext x
    change graphProj A (graphProj A x) = graphProj A x
    simp only [graph_apply,top_cat]
  · apply ZMat.ext; funext x
    change graphProj A (doubleMap T (graphProj A x)) = doubleMap T (graphProj A x)
    simp only [graph_apply,doubleMap_apply,top_cat,bot_cat,h]

private theorem good_second (T : Mat d d) :
    Good (integral (twice T)) (secondProj d) := by
  constructor
  · apply ZMat.ext; funext x
    change secondProj d (secondProj d x) = secondProj d x
    simp only [second_apply,bot_cat]
  · apply ZMat.ext; funext x
    change secondProj d (doubleMap T (secondProj d x)) = doubleMap T (secondProj d x)
    simp only [second_apply,doubleMap_apply,top_cat,bot_cat,Mat.zero]

theorem graph_good (A : Mat d d) (B : Mat e e) (n : Nat) :
    GoodList (integral (twice (A.pow n))) (integral (twice (B.pow n))) (graphFlags A B) := by
  simp [GoodList,graphFlags]
  exact ⟨⟨good_graph _ _ (fun _ => (A.pow n).zero.symm),good_graph _ _ (fun _ => (B.pow n).zero.symm)⟩,
    ⟨good_second _,good_second _⟩,⟨good_graph _ _ (fun _ => rfl),good_graph _ _ (fun _ => rfl)⟩,
    ⟨good_graph _ _ (fun x => (A.pow_turn n x).symm),
      good_graph _ _ (fun x => (B.pow_turn n x).symm)⟩⟩

private theorem graph_pair (A : Mat d d) (B : Mat e e) (U : Mat (d+d) (e+e)) :
    ((graphProj A).mul (integral U)).mul (graphProj B) = (graphProj A).mul (integral U) ↔
      ∀ x, U (cat x (A x)) = cat (top (U (cat x (A x)))) (B (top (U (cat x (A x))))) := by
  constructor
  · intro h x
    have eq := congrArg (fun M : ZMat (d+d) (e+e) => M (cat x x)) h
    change graphProj B (U (graphProj A (cat x x))) = U (graphProj A (cat x x)) at eq
    simpa only [graph_apply,top_cat] using eq.symm
  · intro h
    apply ZMat.ext; funext x
    change graphProj B (U (graphProj A x)) = U (graphProj A x)
    rw [graph_apply,graph_apply]
    exact (h _).symm

private theorem second_pair (U : Mat (d+d) (e+e)) :
    ((secondProj d).mul (integral U)).mul (secondProj e) = (secondProj d).mul (integral U) ↔
      ∀ x, U (cat (fun _ : Fin d => 0) x) =
        cat (fun _ : Fin e => 0) (bot (U (cat (fun _ : Fin d => 0) x))) := by
  constructor
  · intro h x
    have eq := congrArg (fun M : ZMat (d+d) (e+e) => M (cat x x)) h
    change secondProj e (U (secondProj d (cat x x))) = U (secondProj d (cat x x)) at eq
    simpa only [second_apply,bot_cat] using eq.symm
  · intro h
    apply ZMat.ext; funext x
    change secondProj e (U (secondProj d x)) = U (secondProj d x)
    rw [second_apply,second_apply]
    exact (h _).symm

private theorem split_map (U : Mat (d+d) (e+e))
    (h : Across (graphFlags (zero d d) (zero e e)) (integral U)) :
    ∃ R : Mat d e, U = doubleMap R := by
  simp [Across,graphFlags] at h
  obtain ⟨hl,hr,hi,_⟩ := h
  let R := ((putLeft d d).thenM U).thenM (takeLeft e e)
  let T := ((putRight d d).thenM U).thenM (takeRight e e)
  have f (x : Vec d) : U (cat x (fun _ : Fin d => 0)) = cat (R x) (fun _ : Fin e => 0) :=
    (graph_pair _ _ _).mp hl x
  have g (y : Vec d) : U (cat (fun _ : Fin d => 0) y) = cat (fun _ : Fin e => 0) (T y) :=
    (second_pair _).mp hr y
  have act (x y : Vec d) : U (cat x y) = cat (R x) (T y) := by
    have a : cat x y = fun j => cat x (fun _ : Fin d => 0) j + cat (fun _ : Fin d => 0) y j := by
      funext j; cases j using Fin.addCases <;> simp only [cat,Fin.addCases_left,Fin.addCases_right,Int.add_zero,Int.zero_add]
    rw [a,show U _ = _ from funext (U.add (cat x (fun _ : Fin d => 0)) (cat (fun _ : Fin d => 0) y)),f,g]
    funext j; cases j using Fin.addCases <;> simp only [cat,Fin.addCases_left,Fin.addCases_right,Int.add_zero,Int.zero_add]
  have same (x : Vec d) : T x = R x := by
    have a : U (cat x x) = cat (top (U (cat x x))) (top (U (cat x x))) := (graph_pair _ _ _).mp hi x
    rw [act,top_cat] at a
    simpa using congrArg (bot (d:=e) (e:=e)) a
  refine ⟨R,?_⟩
  apply Mat.ext; funext x
  rw [doubleMap_apply,←same (bot (d:=d) (e:=d) x),←act]
  have eq : cat (top (d:=d) (e:=d) x) (bot (d:=d) (e:=d) x) = x := by
    funext j; cases j using Fin.addCases <;> simp only [cat,Fin.addCases_left,Fin.addCases_right,top,bot]
  rw [eq]

theorem graph_across (A : Mat d d) (B : Mat e e) (U : Mat (d+d) (e+e)) :
    Across (graphFlags A B) (integral U) ↔
      ∃ R : Mat d e, U = doubleMap R ∧ ∀ x, R (A x) = B (R x) := by
  constructor
  · intro h
    have a : Across (graphFlags (zero d d) (zero e e)) (integral U) := by
      simp [Across,graphFlags] at h ⊢
      exact ⟨h.1,h.2.1,h.2.2.1,h.1⟩
    obtain ⟨R,rfl⟩ := split_map U a
    refine ⟨R,rfl,fun x => ?_⟩
    simp [Across,graphFlags] at h
    have b := (graph_pair _ _ _).mp h.2.2.2 x
    simp only [doubleMap_apply,top_cat,bot_cat] at b
    simpa using congrArg (bot (d:=e) (e:=e)) b
  · rintro ⟨R,rfl,h⟩
    simp [Across,graphFlags,graph_pair,second_pair,doubleMap_apply,h,zero,Mat.id]

theorem graph_back (A : Mat d d) (B : Mat e e) (V : Mat (e+e) (d+d)) :
    Back (graphFlags A B) (integral V) ↔
      ∃ S : Mat e d, V = doubleMap S ∧ ∀ x, S (B x) = A (S x) := by
  rw [←graph_across]
  simp [Back,Across,graphFlags]

#print axioms graph_good
#print axioms graph_across
#print axioms graph_back
end SFTDimension.Shear
