import SFTDimension.SignedNormalizedWords

/-! Explicit bounds on every polynomial intermediate, including the
intermediate target of an inverse elementary update. -/
namespace SFTDimension.Signed.Countdown
open LayerSymbol.Poly DelaySort
variable {d : Nat}

def wordDegree : W (Fin d)→Nat
  | .one=>0
  | .e _ _ a _=>a
  | .mul u v=>wordDegree u+wordDegree v

@[simp] theorem wordDegree_inv (w : W (Fin d)) : wordDegree w⁻¹=wordDegree w := by
  induction w with
  | one=>rfl
  | e=>rfl
  | mul u v hu hv=>
    change wordDegree v⁻¹+wordDegree u⁻¹=wordDegree u+wordDegree v
    rw [hu,hv,Nat.add_comm]

@[simp] theorem wordDegree_transpose (w : W (Fin d)) : wordDegree (transposeWord w)=wordDegree w := by
  induction w with
  | one=>rfl
  | e=>rfl
  | mul u v hu hv=>
    change wordDegree (transposeWord v)+wordDegree (transposeWord u)=wordDegree u+wordDegree v
    rw [hu,hv,Nat.add_comm]

def TableBound (M : Table d) (D : Nat) : Prop := ∀ i j n,D≤n→M i j n=0

theorem TableBound.mono {M : Table d} {D E : Nat} (h : TableBound M D) (de : D≤E) :
    TableBound M E := fun i j n hn=>h i j n (Nat.le_trans de hn)

theorem word_bound (w : W (Fin d)) (x : V (Fin d)) (D : Nat)
    (bound : ∀ i n,D≤n→x i n=0) :
    ∀ i n,D+wordDegree w≤n→w.act x i n=0 := by
  induction w generalizing x D with
  | one=>exact bound
  | e i j a s=>
    intro k n hn
    simp only [wordDegree] at hn
    simp only [W.act,bound k n (by omega)]
    split
    · have h:=bound j (n-a) (by omega)
      simp [h]
    · rfl
  | mul u v hu hv=>
    intro i n hn
    change D+(wordDegree u+wordDegree v)≤n at hn
    exact hu (v.act x) (D+wordDegree v) (hv x D bound) i n (by omega)

theorem presentation_bound {M : Table d} {D : Nat} (h : TableBound M D) :
    ∀ i j n,D+1≤n→presentation M i j n=0 := by
  intro i j n hn
  simp [presentation,show n≠0 by omega,h i j (n-1) (by omega)]

theorem leftTable_bound {M : Table d} {D : Nat} (h : TableBound M D) (w : W (Fin d)) :
    TableBound (leftTable w M) (D+wordDegree w) := by
  intro i j n hn
  show -(w.act (fun i a=>presentation M i j a) i (n+1))=0
  rw [word_bound w _ (D+1) (fun k a ha=>presentation_bound h k j a ha) _ _ (by omega)]
  rfl

theorem rightTable_bound {M : Table d} {D : Nat} (h : TableBound M D) (w : W (Fin d)) :
    TableBound (rightTable w M) (D+wordDegree w) := by
  intro i j n hn
  show -( (transposeWord w).act (fun k a=>presentation M i k a) j (n+1))=0
  rw [word_bound (transposeWord w) _ (D+1) (fun k a ha=>presentation_bound h i k a ha) _ _ (by simpa using show D+1+wordDegree w≤n+1 by omega)]
  rfl

#print axioms leftTable_bound
#print axioms rightTable_bound
end SFTDimension.Signed.Countdown
