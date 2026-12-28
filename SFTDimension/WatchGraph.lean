import SFTDimension.BridgeCharacter

/-! Signed doubling and recovery of the original time from invariant
graph subspaces for a positive power. -/
namespace SFTDimension.Shear.Watch
open Signed Bridge FlagTriangle
variable {d e f : Nat}

def zdouble (R : ZMat d e) : ZMat (d+d) (e+e) where
  act x := cat (R (top x)) (R (bot x))
  add x y i := by
    cases i using Fin.addCases with
    | left i => simp only [cat,Fin.addCases_left]; exact R.add (top x) (top y) i
    | right i => simp only [cat,Fin.addCases_right]; exact R.add (bot x) (bot y) i

theorem zdouble_apply (R : ZMat d e) (x : Vec (d+d)) :
    zdouble R x = cat (R (top x)) (R (bot x)) := rfl

def zfirst (U : ZMat (d+d) (e+e)) := src U

theorem zfirst_apply (R : ZMat (d+d) (e+e)) (x : Vec d) :
    zfirst R x = top (R (cat x (fun _ : Fin d => 0))) := rfl

theorem zfirst_double (R : ZMat d e) : zfirst (zdouble R) = R := by
  apply ZMat.ext; funext x
  rw [zfirst_apply,zdouble_apply,top_cat,top_cat]

theorem zdouble_tri (R : ZMat d e) : Tri (zdouble R) := by
  apply ZMat.ext; funext x
  change top (zdouble R (cat (fun _ : Fin d => 0) x)) = (fun _ => 0)
  rw [zdouble_apply,top_cat,top_cat,ZMat.zero]

theorem zdouble_inj {R S : ZMat d e} (h : zdouble R = zdouble S) : R = S := by
  simpa only [zfirst_double] using congrArg zfirst h

theorem zdouble_mul (R : ZMat d e) (S : ZMat e f) :
    (zdouble R).mul (zdouble S) = zdouble (R.mul S) := by
  apply ZMat.ext; funext x
  change zdouble S (zdouble R x) = _
  rw [zdouble_apply,zdouble_apply,top_cat,bot_cat]
  rfl

theorem zdouble_integral (R : Mat d e) : zdouble (integral R) = integral (doubleMap R) := by
  apply ZMat.ext; funext x
  exact (doubleMap_apply R x).symm

theorem zdouble_iter (R : ZMat d d) (n : Nat) :
    (zdouble R).iter n = zdouble (R.iter n) := by
  induction n with
  | zero =>
    apply ZMat.ext; funext x i
    cases i using Fin.addCases <;>
      simp only [ZMat.iter,integral,Mat.id,zdouble_apply,cat,top,bot,Fin.addCases_left,Fin.addCases_right]
  | succ n ih => rw [ZMat.iter,ih,zdouble_mul,ZMat.iter]

private theorem graph_apply (A : Mat d d) (x : Vec (d+d)) :
    graphProj A x = cat (top x) (A (top x)) := by
  simp [graphProj,integral,upper,Mat.id,zero]

private theorem second_apply (x : Vec (d+d)) :
    secondProj d x = cat (fun _ : Fin d => 0) (bot x) := by
  simp [secondProj,integral,upper,Mat.id,zero]

private theorem graph_pair (A : Mat d d) (B : Mat e e) (U : ZMat (d+d) (e+e)) :
    ((graphProj A).mul U).mul (graphProj B) = (graphProj A).mul U ↔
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

private theorem second_pair (U : ZMat (d+d) (e+e)) :
    ((secondProj d).mul U).mul (secondProj e) = (secondProj d).mul U ↔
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

private theorem split_map (U : ZMat (d+d) (e+e))
    (h : Across (graphFlags (zero d d) (zero e e)) U) :
    ∃ R : ZMat d e, U = zdouble R := by
  simp [Across,graphFlags] at h
  obtain ⟨hl,hr,hi,_⟩ := h
  let R := zfirst U
  let T := dst U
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
  apply ZMat.ext; funext x
  rw [zdouble_apply,←same (bot (d:=d) (e:=d) x),←act]
  have eq : cat (top (d:=d) (e:=d) x) (bot (d:=d) (e:=d) x) = x := by
    funext j; cases j using Fin.addCases <;> simp only [cat,Fin.addCases_left,Fin.addCases_right,top,bot]
  rw [eq]

theorem graph_across (A : Mat d d) (B : Mat e e) (U : ZMat (d+d) (e+e)) :
    Across (graphFlags A B) U ↔
      ∃ R : ZMat d e, U = zdouble R ∧ ∀ x, R (A x) = B (R x) := by
  constructor
  · intro h
    have a : Across (graphFlags (zero d d) (zero e e)) U := by
      simp [Across,graphFlags] at h ⊢
      exact ⟨h.1,h.2.1,h.2.2.1,h.1⟩
    obtain ⟨R,rfl⟩ := split_map U a
    refine ⟨R,rfl,fun x => ?_⟩
    simp [Across,graphFlags] at h
    have b := (graph_pair _ _ _).mp h.2.2.2 x
    simp only [zdouble_apply,top_cat,bot_cat] at b
    simpa using congrArg (bot (d:=e) (e:=e)) b
  · rintro ⟨R,rfl,h⟩
    simp [Across,graphFlags,graph_pair,second_pair,zdouble_apply,h,zero,Mat.id]

theorem graph_back (A : Mat d d) (B : Mat e e) (V : ZMat (e+e) (d+d)) :
    Back (graphFlags A B) V ↔
      ∃ S : ZMat e d, V = zdouble S ∧ ∀ x, S (B x) = A (S x) := by
  rw [←graph_across]
  simp [Back,Across,graphFlags]

#print axioms graph_across
#print axioms graph_back
end SFTDimension.Shear.Watch
